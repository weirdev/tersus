#!/usr/bin/env python3
"""Discriminating soundness regressions for Wave 5 PR C2:
compiler/{stddeps,bootstrap,backend,os,receipt,stdcache,proofassist,proofedit,proofreplay,cliargs,clioutput}.
"""
import glob
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
COMPILER = REPO / "compiler"


def run_cmd(args, env=None, input_text=None, cwd=REPO):
    return subprocess.run(
        args,
        cwd=str(cwd),
        env=env,
        input=input_text,
        capture_output=True,
        text=True,
    )


def seed_warm_cache(src_cache: Path, dst_cache: Path, include_runtime_o: bool = True):
    dst_cache.mkdir(parents=True, exist_ok=True)
    if not src_cache.is_dir():
        return
    for entry in src_cache.iterdir():
        name = entry.name
        if name.startswith("validator-checked-") and not name.endswith(".tmp"):
            dst = dst_cache / name
            if not dst.exists():
                if entry.is_dir():
                    shutil.copytree(entry, dst)
                else:
                    shutil.copy2(entry, dst)
        elif name.endswith(".o") and (include_runtime_o or not name.startswith("runtime-")):
            dst = dst_cache / name
            if not dst.exists():
                shutil.copy2(entry, dst)
        elif name.startswith("std-cache-"):
            dst = dst_cache / name
            if not dst.exists():
                shutil.copytree(entry, dst)


def test_cli_regressions(binary: Path, base_cache: Path, env: dict):
    # 1. Tampered std-cache mir/ops.mir must NEVER silently execute altered code.
    with tempfile.TemporaryDirectory(prefix="c2-tamper-mir-") as tmp:
        tcache = Path(tmp) / "cache"
        seed_warm_cache(base_cache, tcache)
        sc_dirs = sorted(tcache.glob("std-cache-*"))
        assert sc_dirs, f"expected std-cache-* in {tcache}"
        ops_mir = sc_dirs[0] / "mir" / "ops.mir"
        assert ops_mir.is_file(), f"missing {ops_mir}"
        mtxt = ops_mir.read_text(encoding="utf-8")
        m = re.search(r'function "std\$ops\$[^"]*hashCombine"', mtxt)
        assert m, "could not locate hashCombine in ops.mir"
        idx = m.start()
        end_idx = mtxt.find("\nend\n", idx)
        body = mtxt[idx:end_idx]
        cm = re.search(r"const int (\d+)", body)
        assert cm, "could not locate integer constant in hashCombine"
        orig_c = cm.group(0)
        new_c = f"const int {int(cm.group(1)) + 1}"
        tampered = mtxt[:idx] + body.replace(orig_c, new_c, 1) + mtxt[end_idx:]
        ops_mir.write_text(tampered, encoding="utf-8")

        r = run_cmd(
            [str(binary), "--cache-dir", str(tcache), "run", "-"],
            env=env,
            input_text="return hashCombine(1, 2);\n",
        )
        assert r.returncode != 0, (
            f"tampered mir/ops.mir was silently accepted! rc={r.returncode} stdout={r.stdout!r}"
        )
        assert r.stdout.strip() != "16778131", "executed poisoned hashCombine MIR!"
        print("PASS 1: tampered std-cache mir/ops.mir refused", flush=True)

    # 2. Corrupted catalog-put.txt in std-cache must be detected and rebuilt cleanly.
    with tempfile.TemporaryDirectory(prefix="c2-tamper-cat-") as tmp:
        tcache = Path(tmp) / "cache"
        seed_warm_cache(base_cache, tcache)
        sc_dirs = sorted(tcache.glob("std-cache-*"))
        assert sc_dirs, f"expected std-cache-* in {tcache}"
        (sc_dirs[0] / "catalog-put.txt").write_text("CORRUPTED_CATALOG\n", encoding="utf-8")
        r = run_cmd(
            [str(binary), "--cache-dir", str(tcache), "check", "-"],
            env=env,
            input_text="return 1;\n",
        )
        assert r.returncode == 0 and r.stdout.strip() == "OK", (
            f"corrupted catalog-put.txt was not invalidated/rebuilt: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
        )
        print("PASS 2: corrupted std-cache catalog-put.txt invalidated and rebuilt", flush=True)

    # 3. readPinDigest must reject trailing garbage after 64 hex chars.
    with tempfile.TemporaryDirectory(prefix="c2-pin-") as tmp:
        fake_repo = Path(tmp) / "repo"
        (fake_repo / "bootstrap").mkdir(parents=True)
        os.symlink(REPO / "lib", fake_repo / "lib")
        shutil.copy2(REPO / "bootstrap" / "entry_fast.ll", fake_repo / "bootstrap" / "entry_fast.ll")
        rt_pin = (REPO / "bootstrap" / "runtime.sha256").read_text(encoding="utf-8").strip()
        (fake_repo / "bootstrap" / "runtime.sha256").write_text(
            rt_pin + " TRAILING_GARBAGE\n", encoding="utf-8"
        )
        r = run_cmd(
            [str(binary), "--repo-root", str(fake_repo), "--cache-dir", str(base_cache), "check", "-"],
            env=env,
            input_text="return 1;\n",
        )
        assert r.returncode != 0 and "malformed pin file" in r.stderr, (
            f"trailing garbage in runtime.sha256 was not refused: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
        )
        print("PASS 3: readPinDigest rejects trailing garbage", flush=True)

    # 4. Corrupted non-ELF cached runtime-*.o must be rejected and rebuilt from verified runtime.ll.
    with tempfile.TemporaryDirectory(prefix="c2-bad-rto-") as tmp:
        tcache = Path(tmp) / "cache"
        seed_warm_cache(base_cache, tcache, include_runtime_o=True)
        rt_objs = list(tcache.glob("runtime-*.o"))
        assert rt_objs, f"expected runtime-*.o in {tcache}"
        for rt_o in rt_objs:
            rt_o.write_bytes(b"NOT_AN_ELF_OBJECT")
        r = run_cmd(
            [str(binary), "--cache-dir", str(tcache), "run", "-"],
            env=env,
            input_text="return 42;\n",
        )
        assert r.returncode == 0 and r.stdout == "42\n", (
            f"corrupted runtime-*.o was trusted instead of rebuilt: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
        )
        print("PASS 4: corrupted cached runtime-*.o rejected and rebuilt", flush=True)

    # 5. cliargs must reject unknown/extra flags, flag-confused -o, and invalid --package-root names.
    with tempfile.TemporaryDirectory(prefix="c2-cli-") as tmp:
        bad_invocations = [
            ["check", str(REPO / "examples/hello.tersus"), "--bogus-flag"],
            ["check", str(REPO / "examples/hello.tersus"), "extra.tersus"],
            ["assumptions", str(REPO / "examples/hello.tersus"), "--bogus"],
            ["validate-self", "--bogus"],
            ["bootstrap", "--check-fixpoint"],
            ["build", str(REPO / "examples/hello.tersus"), "-o", "-O2"],
            ["--package-root", "../evil=/tmp", "check", "-"],
            ["--std-root", "", "check", "-"],
        ]
        for args in bad_invocations:
            r = run_cmd(
                [str(binary), "--cache-dir", str(base_cache)] + args,
                env=env,
                input_text="return 0;\n",
                cwd=Path(tmp),
            )
            assert r.returncode != 0, f"expected refusal for cliargs {args}, got rc=0 out={r.stdout!r}"
        assert not (Path(tmp) / "-O2").exists(), "build -o -O2 created a file named '-O2'!"
        print("PASS 5: cliargs rejects unknown/extra flags, flag-confused -o, and traversal pkg names", flush=True)


def test_direct_compiler_modules(binary: Path, base_cache: Path, env: dict):
    with tempfile.TemporaryDirectory(prefix="c2-direct-") as tmp:
        tmp_path = Path(tmp)
        unreadable_dir = tmp_path / "unreadable_std"
        unreadable_dir.mkdir()
        unreadable_file = unreadable_dir / "secret.tersus"
        unreadable_file.write_text("fn x() -> Int { return 1; };\n", encoding="utf-8")
        os.chmod(unreadable_file, 0)

        pkg = tmp_path / "compiler_pkg"
        pkg.mkdir()
        for fname in (
            "package.tersus",
            "stdcache.tersus",
            "proofedit.tersus",
            "clioutput.tersus",
            "cliargs.tersus",
        ):
            shutil.copyfile(COMPILER / fname, pkg / fname)
        for dname in (
            "stddeps",
            "bootstrap",
            "backend",
            "os",
            "receipt",
            "capture",
            "handoff",
            "elf",
        ):
            shutil.copytree(COMPILER / dname, pkg / dname)

        test_src = f'''
import std::core::types {{ Option }};
import std::fs::fs {{ symlink, symlinkMetadata }};
import std::sys::exit {{ rtEntryFinish }};

import data::ast::ast {{ AstName, AstNode, AstProof, AstProofs, AstStatement, AstValidation, AstValidations }};
import data::codec::codec {{ ClosureMode, GenericArg, Size, Token, Type }};
import data::defs::defs {{ DefEntry, DefKind, LangItem, emptyDefEntry, langItemTag }};
import mir::full::full {{ FullBlock, FullFunction, FullProgram, FullRecord }};
import mir::full::read {{ noFull }};

import compiler::backend::ownership {{ checkOwnershipAgreement, restoreOwnershipProgram }};
import compiler::backend::wire {{ parseMir12Text }};
import compiler::bootstrap::materialize {{ isValidElf64RelBytes, splitIrIntoChunks }};
import compiler::clioutput {{ renderAssumptions }};
import compiler::os {{ parseSmallDec, removeTree, sha256String, unlinkPath }};
import compiler::proofedit {{ ProofOrderEdge, proofConditionAllowed, proofOrderMiddle }};
import compiler::receipt {{ LangItemRow, LinkUnit, captureLinkReceiptExpect, checkLinkReceipt, checkLinkReceiptExpect }};
import compiler::stdcache {{ hashDirTree, parseStdManifest }};
import compiler::stddeps::index {{ addStdUnitDefsToIndex, addStdUnitToIndex, emptyStdModIndex }};
import compiler::stddeps::stddeps {{ collectProgramStdMods }};

fn fail(msg: Str<'static>) -> Int ~ {{
    "FAIL: ".printError();
    msg.printError();
    "\\n".printError();
    return 1;
}};

fn runDirectTests() -> Int ~ {{
    idx = emptyStdModIndex();
    opsMod = String::fromStr("ops");
    let noOwners: List<String> = [];
    let noSyms: List<String> = [];
    let ownDefs: List<String> = [String::fromStr("std$ops$ops$hashCombine")];
    d1 = addStdUnitToIndex(&mut idx, &opsMod, &noOwners, &noSyms);
    d2 = addStdUnitDefsToIndex(&mut idx, &opsMod, &ownDefs);

    // 6. stddeps depth-70 AST proof chain must NOT truncate.
    let arena: List<AstNode> = [];
    arena.push(AstNode::Name {{ value: AstName::End }}); // 0
    arena.push(AstNode::Name {{ value: AstName::Part {{ text: String::fromStr("std$ops$ops$hashCombine"), tail: 0 }} }}); // 1
    arena.push(AstNode::Proof {{ value: AstProof::ATerm {{ n: 1 }} }}); // 2
    arena.push(AstNode::Name {{ value: AstName::Part {{ text: String::fromStr("x"), tail: 0 }} }}); // 3
    arena.push(AstNode::Proof {{ value: AstProof::ATerm {{ n: 3 }} }}); // 4
    cur = 2;
    for k in 0..70 {{
        id = size(&arena);
        arena.push(AstNode::Proof {{ value: AstProof::Implies {{ lhs: 4, rhs: cur }} }});
        cur = id;
    }};
    paId = size(&arena);
    arena.push(AstNode::Validation {{ value: AstValidation::ProofAssert {{ p: cur }} }});
    vsId = size(&arena);
    arena.push(AstNode::Statement {{ value: AstStatement::ValidationStatement {{ v: paId }} }});
    pDeep = noFull();
    pDeep.arena = arena;
    pDeep.entry.spec = [
        Token {{ quoted: false, text: String::fromStr("spec") }},
        Token {{ quoted: false, text: String::fromStr("requires") }},
        Token {{ quoted: false, text: String::fromInt(vsId) }},
        Token {{ quoted: false, text: String::fromStr("ensures") }},
        Token {{ quoted: false, text: String::fromInt(0 - 1) }},
        Token {{ quoted: false, text: String::fromStr("termination") }},
        Token {{ quoted: false, text: String::fromStr("none") }}
    ];
    let foundDeep: HashSet<String> = HashSet::new();
    okDeep = collectProgramStdMods(&pDeep, &idx, &mut foundDeep);
    if !okDeep || !foundDeep.contains(&opsMod) {{
        return fail("stddeps depth-70 proof chain dropped ops module");
    }};

    // 7. stddeps cyclic AST arena (direct Implies cycle & list Proofs::Cons cycle) must terminate and fail closed!
    let cycArena: List<AstNode> = [
        AstNode::Proof {{ value: AstProof::Implies {{ lhs: 0, rhs: 0 }} }},
        AstNode::Validation {{ value: AstValidation::ProofAssert {{ p: 0 }} }},
        AstNode::Statement {{ value: AstStatement::ValidationStatement {{ v: 1 }} }}
    ];
    pCyc = noFull();
    pCyc.arena = cycArena;
    pCyc.entry.spec = [
        Token {{ quoted: false, text: String::fromStr("spec") }},
        Token {{ quoted: false, text: String::fromStr("requires") }},
        Token {{ quoted: false, text: String::fromInt(2) }},
        Token {{ quoted: false, text: String::fromStr("ensures") }},
        Token {{ quoted: false, text: String::fromInt(0 - 1) }},
        Token {{ quoted: false, text: String::fromStr("termination") }},
        Token {{ quoted: false, text: String::fromStr("none") }}
    ];
    let foundCyc: HashSet<String> = HashSet::new();
    if collectProgramStdMods(&pCyc, &idx, &mut foundCyc) {{
        return fail("stddeps cyclic AST arena did not fail closed");
    }};

    // 8. stddeps PredDef + Type::TBoxedClosure + Type::TArray Size::SAssoc coverage.
    let predArena: List<AstNode> = [
        AstNode::Name {{ value: AstName::End }},
        AstNode::Name {{ value: AstName::Part {{ text: String::fromStr("std$ops$ops$hashCombine"), tail: 0 }} }},
        AstNode::Proof {{ value: AstProof::ATerm {{ n: 1 }} }},
        AstNode::Validation {{ value: AstValidation::ProofAssert {{ p: 2 }} }},
        AstNode::Validations {{ value: AstValidations::End }},
        AstNode::Validations {{ value: AstValidations::Cons {{ head: 3, tail: 4 }} }},
        AstNode::Statement {{ value: AstStatement::PredDef {{ n: 0, ps: 0, vs: 5 }} }}
    ];
    pPred = noFull();
    pPred.arena = predArena;
    pPred.entry.spec = [
        Token {{ quoted: false, text: String::fromStr("spec") }},
        Token {{ quoted: false, text: String::fromStr("requires") }},
        Token {{ quoted: false, text: String::fromInt(6) }},
        Token {{ quoted: false, text: String::fromStr("ensures") }},
        Token {{ quoted: false, text: String::fromInt(0 - 1) }},
        Token {{ quoted: false, text: String::fromStr("termination") }},
        Token {{ quoted: false, text: String::fromStr("none") }}
    ];
    let foundPred: HashSet<String> = HashSet::new();
    if !collectProgramStdMods(&pPred, &idx, &mut foundPred) || !foundPred.contains(&opsMod) {{
        return fail("stddeps PredDef missed ops module");
    }};

    // 9. stdcache hashDirTree fails closed on nonexistent dir & unreadable file.
    hMissing = hashDirTree(String::fromStr("/tmp/c2-nonexistent-dir-999999"));
    if size(&hMissing.bytes) != 0 {{
        return fail("hashDirTree did not fail closed on nonexistent dir");
    }};
    hUnreadable = hashDirTree(String::fromStr("{str(unreadable_dir)}"));
    if size(&hUnreadable.bytes) != 0 {{
        return fail("hashDirTree did not fail closed on unreadable .tersus file");
    }};

    // 10. stdcache parseStdManifest rejects path traversal, missing cat-sha, wrong cat-sha, extra fields, duplicate mod.
    sStd = String::fromStr("/std");
    sCache = String::fromStr("/cache");
    emptyStr = String::new();
    emptySha = sha256String(&emptyStr);
    goodCatLine = "cat-sha\\t".concatString(&emptySha).concatStr("\\t").concat(&emptySha);
    // 10a: path traversal
    manTrav = "tersus-mir 4\\n".concatString(&goodCatLine).concatStr("\\n../../evil\\tkey1\\t\\t\\t\\t\\t").concat(&emptySha).concatStr("\\n");
    if parseStdManifest(&sStd, &sCache, String::new(), String::new(), &manTrav).ready {{
        return fail("parseStdManifest accepted path traversal");
    }};
    // 10b: extra 8th tab field
    manExtra = "tersus-mir 4\\n".concatString(&goodCatLine).concatStr("\\nops\\tkey1\\t\\t\\t\\t\\t").concat(&emptySha).concatStr("\\textra\\n");
    if parseStdManifest(&sStd, &sCache, String::new(), String::new(), &manExtra).ready {{
        return fail("parseStdManifest accepted extra tab field");
    }};
    // 10c: duplicate module
    manDup = "tersus-mir 4\\n".concatString(&goodCatLine).concatStr("\\nops\\tkey1\\t\\t\\t\\t\\t").concat(&emptySha).concatStr("\\nops\\tkey2\\t\\t\\t\\t\\t").concat(&emptySha).concatStr("\\n");
    if parseStdManifest(&sStd, &sCache, String::new(), String::new(), &manDup).ready {{
        return fail("parseStdManifest accepted duplicate module");
    }};
    // 10d: mismatched catalog digest
    manOk = "tersus-mir 4\\n".concatString(&goodCatLine).concatStr("\\nops\\tkey1\\t\\t\\t\\t\\t").concat(&emptySha).concatStr("\\n");
    if parseStdManifest(&sStd, &sCache, String::fromStr("tampered"), String::new(), &manOk).ready {{
        return fail("parseStdManifest accepted mismatched catalog digest");
    }};
    // 10e: valid manifest accepted
    if !parseStdManifest(&sStd, &sCache, String::new(), String::new(), &manOk).ready {{
        return fail("parseStdManifest rejected valid v3 manifest");
    }};

    // 11. receipt checkLinkReceipt & checkLinkReceiptExpect reject conflicting lang items & dangling originDef.
    cloneTag = langItemTag(LangItem::Clone);
    u1 = LinkUnit {{ pkg: String::fromStr("std"), hasSub: true, sub: String::fromStr("a"), checked: false, langItems: [LangItemRow {{ tag: cloneTag, name: String::fromStr("std$a$Clone") }}] }};
    u2 = LinkUnit {{ pkg: String::fromStr("app"), hasSub: false, sub: String::new(), checked: false, langItems: [LangItemRow {{ tag: cloneTag, name: String::fromStr("app$EvilClone") }}] }};
    let units: List<LinkUnit> = [clone(u1), clone(u2)];
    lp = noFull();
    de = emptyDefEntry();
    de.id = 0;
    de.kind = DefKind::Trait;
    de.canonicalName = String::fromStr("std$a$Clone");
    de.langItem = Option::Some {{ value: LangItem::Clone }};
    lp.defs = [clone(de)];
    if checkLinkReceipt(&units, 1, clone(lp)).ok {{
        return fail("checkLinkReceipt accepted conflicting lang items");
    }};
    let libU: List<LinkUnit> = [u1];
    let usrU: List<LinkUnit> = [u2];
    expC = captureLinkReceiptExpect(&libU, &usrU);
    if !expC.conflict || checkLinkReceiptExpect(&expC, 1, clone(lp)).ok {{
        return fail("checkLinkReceiptExpect accepted conflicting lang items");
    }};
    deBad = clone(de);
    deBad.originDef = 999;
    lpBad = noFull();
    lpBad.defs = [de, deBad];
    let libOnly: List<LinkUnit> = [LinkUnit {{ pkg: String::fromStr("std"), hasSub: true, sub: String::fromStr("a"), checked: false, langItems: [LangItemRow {{ tag: cloneTag, name: String::fromStr("std$a$Clone") }}] }}];
    if checkLinkReceipt(&libOnly, 1, lpBad).ok {{
        return fail("checkLinkReceipt accepted dangling originDef on lang item");
    }};

    // 12. wire parseMir12Text & ownership checkOwnershipAgreement reject duplicates/negatives/extra rows.
    dupLocalMir = String::fromStr(
        "tersus-mir 2\\nmain \\"main\\" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0\\nfnmeta kind entry span 1 1 extern none flags 0 0 attrs 0 def -1\\nlocal 0 return none bool\\nlocal 0 return none int\\nblock 0\\nreturn\\nend\\n"
    );
    if parseMir12Text(&dupLocalMir, "2").ok {{
        return fail("parseMir12Text accepted duplicate local ID");
    }};
    negBlockMir = String::fromStr(
        "tersus-mir 2\\nmain \\"main\\" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0\\nfnmeta kind entry span 1 1 extern none flags 0 0 attrs 0 def -1\\nlocal 0 return none int\\nblock -1\\nreturn\\nend\\n"
    );
    if parseMir12Text(&negBlockMir, "2").ok {{
        return fail("parseMir12Text accepted negative block ID");
    }};
    dupBlockMir = String::fromStr(
        "tersus-mir 2\\nmain \\"main\\" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0\\nfnmeta kind entry span 1 1 extern none flags 0 0 attrs 0 def -1\\nlocal 0 return none int\\nblock 0\\nblock 0\\nreturn\\nend\\n"
    );
    if parseMir12Text(&dupBlockMir, "2").ok {{
        return fail("parseMir12Text accepted duplicate block ID");
    }};
    dupStructMir = String::fromStr(
        "tersus-mir 2\\nstruct \\"T\\" 0\\nstruct \\"T\\" 0\\nmain \\"main\\" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0\\nfnmeta kind entry span 1 1 extern none flags 0 0 attrs 0 def -1\\nlocal 0 return none int\\nblock 0\\nreturn\\nend\\n"
    );
    if parseMir12Text(&dupStructMir, "2").ok {{
        return fail("parseMir12Text accepted duplicate struct");
    }};

    // 13. splitIrIntoChunks falls back on nested/unclosed `; @tersus-fn` and isValidElf64RelBytes validates header.
    badIr = String::fromStr(
        "; @tersus-hdr-begin\\n; hdr\\n; @tersus-hdr-end\\n; @tersus-fn declare void @f1()\\ndefine void @f1() {{ ret void }}\\n; @tersus-fn declare void @f2()\\ndefine void @f2() {{ ret void }}\\n; @tersus-fn-end\\n; @tersus-fn declare void @f3()\\ndefine void @f3() {{ ret void }}\\n; @tersus-fn-end\\n"
    );
    chunks = splitIrIntoChunks(&badIr, 2);
    if size(&chunks) != 1 || !get(&chunks, 0).contains("define void @f1()") {{
        return fail("splitIrIntoChunks dropped function on malformed markers");
    }};
    let badElf: List<Byte> = [toByte(127), toByte(69), toByte(76), toByte(70)];
    if isValidElf64RelBytes(&badElf) {{
        return fail("isValidElf64RelBytes accepted 4-byte truncated buffer");
    }};
    let goodElf: List<Byte> = List::withCapacity(64);
    for ei in 0..64 {{ goodElf.push(toByte(0)); }};
    goodElf.set(0, toByte(127)); goodElf.set(1, toByte(69)); goodElf.set(2, toByte(76)); goodElf.set(3, toByte(70));
    goodElf.set(4, toByte(2)); goodElf.set(5, toByte(1)); goodElf.set(6, toByte(1));
    goodElf.set(16, toByte(1)); goodElf.set(18, toByte(62));
    if !isValidElf64RelBytes(&goodElf) {{
        return fail("isValidElf64RelBytes rejected valid ELF64 ET_REL header");
    }};
    goodElf.set(16, toByte(2)); // ET_EXEC, not ET_REL
    if isValidElf64RelBytes(&goodElf) {{
        return fail("isValidElf64RelBytes accepted ET_EXEC as ET_REL");
    }};

    // 14. proofedit depth > 24 condition accepted & cyclic order edges terminate.
    deepCond = String::fromStr("(((((((((((((((((((((((((x = 0)))))))))))))))))))))))))");
    if !proofConditionAllowed(&deepCond) {{
        return fail("proofConditionAllowed rejected valid 25-deep expression");
    }};
    cycSrc = String::fromStr("affirm a < b;\\naffirm b < a;\\nreturn 0;\\n");
    goal = ProofOrderEdge {{ left: String::fromStr("a"), right: String::fromStr("c") }};
    mid = proofOrderMiddle(&cycSrc, size(&cycSrc.bytes), &goal);
    if size(&mid.bytes) != 0 {{
        return fail("proofOrderMiddle returned non-empty on cyclic order");
    }};

    // 15. os removeTree deletes dangling symlink & parseSmallDec rejects overflow.
    symPath = String::fromStr("{str(tmp_path / 'dangling-sym')}");
    dSy = symlink("/tmp/c2-nonexistent-target-xyz", symPath.asStr());
    if !removeTree(&symPath, 4) {{
        return fail("removeTree returned false on dangling symlink");
    }};
    if symlinkMetadata(symPath.asStr()) is Result::Ok {{
        dU = unlinkPath(&symPath);
        return fail("removeTree left dangling symlink on disk");
    }};
    bigDec = String::fromStr("9999999999999999999999999");
    if parseSmallDec(&bigDec.bytes, 0, size(&bigDec.bytes)) != 0 - 1 {{
        return fail("parseSmallDec saturated instead of rejecting overflow");
    }};
    okDec = String::fromStr("123456789");
    if parseSmallDec(&okDec.bytes, 0, size(&okDec.bytes)) != 123456789 {{
        return fail("parseSmallDec failed on valid 9-digit int");
    }};

    // 16. clioutput renderAssumptions fails closed on malformed/empty trailer.
    badProg = noFull();
    ra = renderAssumptions(&badProg);
    if ra.eqStr("No assumptions\\n") || !ra.contains("malformed") {{
        return fail("renderAssumptions falsely reported No assumptions on malformed trailer");
    }};

    "ALL_DIRECT_SOUNDNESS_TESTS_PASSED\\n".print();
    return 0;
}};

rtEntryFinish(runDirectTests());
'''
        prog = tmp_path / "direct_soundness.tersus"
        prog.write_text(test_src, encoding="utf-8")
        try:
            r = run_cmd(
                [
                    str(binary),
                    "--repo-root", str(REPO),
                    "--cache-dir", str(base_cache),
                    "--package-root", f"data={REPO / 'lib' / 'data'}",
                    "--package-root", f"mir={REPO / 'lib' / 'mir'}",
                    "--package-root", f"compiler={pkg}",
                    "--freestanding-checked",
                    "run", str(prog),
                ],
                env=env,
            )
            assert r.returncode == 0 and "ALL_DIRECT_SOUNDNESS_TESTS_PASSED" in r.stdout, (
                f"direct compiler module soundness tests failed: rc={r.returncode}\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
            )
            print("PASS 6-16: all direct compiler module soundness tests passed", flush=True)
        finally:
            os.chmod(unreadable_file, stat.S_IRUSR | stat.S_IWUSR)


def main():
    if len(sys.argv) < 2:
        print("usage: compiler_stddeps_backend_soundness.py <tersus-bin>", file=sys.stderr)
        sys.exit(2)
    binary = Path(sys.argv[1]).resolve()
    env = os.environ.copy()
    env.setdefault("TERSUS_VAL_WORKERS", "6")
    cache_env = env.get("TERSUS_CACHE_DIR", "")
    if cache_env:
        base_cache = Path(cache_env).resolve()
    else:
        base_cache = Path(tempfile.mkdtemp(prefix="c2-soundness-cache-"))
    # Ensure warm cache for binary
    w = run_cmd([str(binary), "--cache-dir", str(base_cache), "check", "examples/hello.tersus"], env=env)
    assert w.returncode == 0, f"warm-up check failed: {w.stderr}"
    test_cli_regressions(binary, base_cache, env)
    test_direct_compiler_modules(binary, base_cache, env)
    print("COMPILER_STDDEPS_BACKEND_SOUNDNESS_OK", flush=True)


if __name__ == "__main__":
    main()
