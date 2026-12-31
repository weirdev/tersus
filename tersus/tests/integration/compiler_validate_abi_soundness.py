#!/usr/bin/env python3
"""Integration test verifying Wave 4 C1 compiler/validate/ABI/ELF/handoff soundness fixes."""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

TERSUS = Path(sys.argv[1]).resolve()
REPO = Path(__file__).resolve().parents[2]


def run_cmd(args, env, timeout=240):
    return subprocess.run(
        [str(TERSUS), *args],
        cwd=REPO,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=timeout,
    )


def seed_warm_cache(dst: Path):
    src_env = os.environ.get("TERSUS_CACHE_DIR")
    if not src_env:
        return
    src = Path(src_env).resolve()
    if not src.is_dir():
        return
    for item in src.iterdir():
        name = item.name
        if name.startswith(("runtime-", "entry-", "hosted-", "validator-checked-")) and item.is_file():
            target = dst / name
            if not target.exists():
                shutil.copy2(item, target)
        elif name.startswith("std-cache-") and item.is_dir() and (item / "READY").is_file():
            target = dst / name
            if not target.exists():
                try:
                    target.symlink_to(item)
                except OSError:
                    pass


def test_validate_cache_and_cert_soundness(tmp: Path, base_env: dict):
    vcache = tmp / "vcache"
    vcache.mkdir()
    seed_warm_cache(vcache)
    env = dict(base_env, TERSUS_CACHE_DIR=str(vcache), TERSUS_PROFILE="1", TERSUS_VAL_WORKERS="4")

    ok_src = tmp / "ok.tersus"
    ok_src.write_text("fn f(x: Int) -> Int [{ }] [{ affirm return = x; }] { return x; };\nreturn f(1);\n", encoding="utf-8")

    # 1. Cold check warms outer + frame markers with exact contents ("VERIFIED\n" and "ok\n").
    p1 = run_cmd(["--cache-dir", str(vcache), "--no-prelude", "check", str(ok_src)], env)
    assert p1.returncode == 0 and p1.stdout.strip() == "OK", (p1.returncode, p1.stdout, p1.stderr)
    assert "[PROF] val_encode:" in p1.stderr, p1.stderr

    outer_markers = list(vcache.glob("verdicts-v2-*/prog-plain-v3-*"))
    assert len(outer_markers) == 1, outer_markers
    outer = outer_markers[0]
    assert outer.read_bytes() == b"VERIFIED\n", repr(outer.read_bytes())

    frame_markers = [p for p in outer.parent.iterdir() if re.fullmatch(r"[0-9a-f]{64}", p.name)]
    assert frame_markers, list(outer.parent.iterdir())
    for fm in frame_markers:
        assert fm.read_bytes() == b"ok\n", (fm, repr(fm.read_bytes()))

    # 2. Warm check hits outer cache.
    p2 = run_cmd(["--cache-dir", str(vcache), "--no-prelude", "check", str(ok_src)], env)
    assert p2.returncode == 0 and "[PROF] val_prog_cache_hit:" in p2.stderr, p2.stderr

    # 3. Every invalid outer marker payload MUST NOT hit cache; must re-encode and restore "VERIFIED\n".
    for label, bad_payload in [
        ("empty", b""),
        ("bare_newline", b"\n"),
        ("spaces_newline", b"   \n"),
        ("fail_line", b"FAIL\n"),
        ("bogus_line", b"BOGUS\n"),
        ("partial_ver", b"VER"),
    ]:
        outer.write_bytes(bad_payload)
        proc = run_cmd(["--cache-dir", str(vcache), "--no-prelude", "check", str(ok_src)], env)
        assert proc.returncode == 0, (label, proc.returncode, proc.stderr)
        assert "[PROF] val_prog_cache_hit:" not in proc.stderr and "[PROF] val_encode:" in proc.stderr, (label, proc.stderr)
        assert outer.read_bytes() == b"VERIFIED\n", (label, repr(outer.read_bytes()))

    # 4. Every invalid frame marker payload (with outer removed) MUST NOT count as a frame hit.
    for label, bad_payload in [
        ("empty", b""),
        ("bare_newline", b"\n"),
        ("spaces_newline", b"   \n"),
        ("fail_line", b"FAIL\n"),
        ("bogus_line", b"BOGUS\n"),
    ]:
        outer.unlink()
        frame_markers[0].write_bytes(bad_payload)
        proc = run_cmd(["--cache-dir", str(vcache), "--no-prelude", "check", str(ok_src)], env)
        assert proc.returncode == 0 and "[PROF] val_encode:" in proc.stderr, (label, proc.stderr)
        assert "misses=0" not in proc.stderr, (label, proc.stderr)
        assert frame_markers[0].read_bytes() == b"ok\n", (label, repr(frame_markers[0].read_bytes()))

    # 5. Appending trailing garbage to validator-checked-*.cert MUST reject the cert and trigger 3-side re-cert.
    certs = sorted(vcache.glob("validator-checked-*.cert"))
    assert certs, list(vcache.iterdir())
    orig_certs = {c: c.read_bytes() for c in certs}
    for c, orig in orig_certs.items():
        c.write_bytes(orig + b"TAMPERED_TRAILING_GARBAGE\n")
    p6 = run_cmd(["--cache-dir", str(vcache), "--no-prelude", "check", str(ok_src)], env, timeout=480)
    assert p6.returncode == 0, (p6.returncode, p6.stdout, p6.stderr)
    val_phys_count = p6.stderr.count("[PROF] val_phys:")
    assert val_phys_count == 3, f"expected 3 val_phys runs on tampered cert recertification, got {val_phys_count}\n{p6.stderr}"
    restored = [c for c, orig in orig_certs.items() if c.read_bytes() == orig]
    assert len(restored) == 1, {c.name: c.read_bytes() for c in certs}
    print("PASS test_validate_cache_and_cert_soundness", flush=True)


def test_selected_check_fail_closed(tmp: Path, base_env: dict):
    cases = [
        (
            "non_int_fields",
            'SEL "p$m$f" "cfp" "nfp" notanint 0 0 0 -1 1 0 0 1 3\n'
            'PARAM 0 "x" owned int\nRESULT int\nFROM\nWRITES\nBIND "x" 0\n'
            'tersus-ast 2 mir\nStatementsEnd\nroot 0\n',
            "non-integer field",
        ),
        (
            "non_bool_flag_2",
            'SEL "p$m$f" "cfp" "nfp" 2 0 0 0 -1 1 0 0 1 3\n'
            'PARAM 0 "x" owned int\nRESULT int\nFROM\nWRITES\nBIND "x" 0\n'
            'tersus-ast 2 mir\nStatementsEnd\nroot 0\n',
            "invalid boolean flag",
        ),
        (
            "non_int_req_node",
            'SEL "p$m$f" "cfp" "nfp" 0 0 badreq 0 -1 1 0 0 1 3\n'
            'PARAM 0 "x" owned int\nRESULT int\nFROM\nWRITES\nBIND "x" 0\n'
            'tersus-ast 2 mir\nStatementsEnd\nroot 0\n',
            "non-integer field",
        ),
        (
            "oob_contract_node",
            'SEL "p$m$f" "cfp" "nfp" 0 0 99 0 -1 1 0 0 1 3\n'
            'PARAM 0 "x" owned int\nRESULT int\nFROM\nWRITES\nBIND "x" 0\n'
            'tersus-ast 2 mir\nStatementsEnd\nroot 0\n',
            "out-of-range contract AST node id",
        ),
        (
            "param_trailing_garbage",
            'SEL "p$m$f" "cfp" "nfp" 0 0 0 0 -1 1 0 0 1 3\n'
            'PARAM 0 "x" owned int trailing garbage\nRESULT int\nFROM\nWRITES\nBIND "x" 0\n'
            'tersus-ast 2 mir\nStatementsEnd\nroot 0\n',
            "invalid PARAM type",
        ),
        (
            "result_trailing_garbage",
            'SEL "p$m$f" "cfp" "nfp" 0 0 0 0 -1 1 0 0 1 3\n'
            'PARAM 0 "x" owned int\nRESULT int trailing\nFROM\nWRITES\nBIND "x" 0\n'
            'tersus-ast 2 mir\nStatementsEnd\nroot 0\n',
            "invalid RESULT type",
        ),
        (
            "bad_from_index",
            'SEL "p$m$f" "cfp" "nfp" 0 0 0 0 -1 1 1 0 1 3\n'
            'PARAM 0 "x" owned int\nRESULT int\nFROM 5\nWRITES\nBIND "x" 0\n'
            'tersus-ast 2 mir\nStatementsEnd\nroot 0\n',
            "out-of-range FROM index",
        ),
        (
            "bad_writes_index",
            'SEL "p$m$f" "cfp" "nfp" 0 0 0 0 -1 1 0 1 1 3\n'
            'PARAM 0 "x" owned int\nRESULT int\nFROM\nWRITES bad\nBIND "x" 0\n'
            'tersus-ast 2 mir\nStatementsEnd\nroot 0\n',
            "invalid WRITES index",
        ),
        (
            "bad_bind_index",
            'SEL "p$m$f" "cfp" "nfp" 0 0 0 0 -1 1 0 0 1 3\n'
            'PARAM 0 "x" owned int\nRESULT int\nFROM\nWRITES\nBIND "x" 3\n'
            'tersus-ast 2 mir\nStatementsEnd\nroot 0\n',
            "out-of-range BIND parameter index",
        ),
        (
            "duplicate_sel_decl",
            'SEL "p$m$f" "cfp1" "nfp1" 0 0 0 0 -1 1 0 0 1 3\n'
            'PARAM 0 "x" owned int\nRESULT int\nFROM\nWRITES\nBIND "x" 0\n'
            'tersus-ast 2 mir\nStatementsEnd\nroot 0\n'
            'SEL "p$m$f" "cfp2" "nfp2" 0 0 0 0 -1 1 0 0 1 3\n'
            'PARAM 0 "x" owned int\nRESULT int\nFROM\nWRITES\nBIND "x" 0\n'
            'tersus-ast 2 mir\nStatementsEnd\nroot 0\n',
            "duplicate SEL declaration",
        ),
    ]
    for name, body, expect in cases:
        sel = tmp / f"{name}.sel"
        sel.write_text(body, encoding="utf-8")
        proc = run_cmd(["--no-prelude", "__internal-selected-check", "--selected-file", str(sel)], base_env)
        assert proc.returncode != 0, (name, proc.stdout, proc.stderr)
        assert expect in proc.stdout or expect in proc.stderr, (name, expect, proc.stdout, proc.stderr)
    print(f"PASS test_selected_check_fail_closed ({len(cases)} cases)", flush=True)


DIRECT_HARNESS = r'''
import std::os::linux { Memfd };
import std::map::map { HashMap };
import std::set::set { HashSet };

import data::ast::ast {
    AstEntries, AstEntry, AstName, AstNames, AstNode, AstProgram,
    AstProof, AstStatements, AstValidation, AstValidations
};
import data::codec::codec { Parsed };
import mir::full::read { noFull };

import compiler::elf::elf { AuditResult, auditElfSealedMemfd };
import compiler::elf::reloc { RelocAuditResult, auditRelocObjectSealedMemfd, defaultAllowedRuntimeUndefined };
import compiler::handoff::handoff {
    ElaboratedUnit, extractTransportRowsChecked, parseLibraryReplyText, parsePackageUnitsFromPos, parseResolverFile
};
import compiler::nativeabi::obligations {
    ExpectedObligations, VerifiedBridgeEntry, astNodeHasAssume,
    parseExpectedObligationsFromE0, reconcileAndFilterObligations, unitGenerationDigest
};
import compiler::nativeabi::store { isHexSha256, verifyPublishedArtifact };
import compiler::os { ensureDir, joinPath, joinPathStr, sha256String, writeFileMode };
import compiler::proof { EncodedFrame };

fn fail(msg: &Str<'static>) -> Int ~ {
    d1 = "FAIL direct_tcb: ".printError();
    d2 = msg.printError();
    d3 = "\n".printError();
    return 1;
};

fn put8(bs: List<Byte>, off: Int, v: Int) -> List<Byte> ~ {
    if off >= 0 && off < size(&bs) && v >= 0 && v <= 255 { bs.set(off, toByte(v)); };
    return bs;
};
fn put16(bs: List<Byte>, off: Int, v: Int) -> List<Byte> ~ {
    bs = put8(bs, off, intrinsic::bitAnd(v, 255));
    return put8(bs, off +% 1, intrinsic::bitAnd(v / 256, 255));
};
fn put32(bs: List<Byte>, off: Int, v: Int) -> List<Byte> ~ {
    bs = put16(bs, off, intrinsic::bitAnd(v, 65535));
    return put16(bs, off +% 2, intrinsic::bitAnd(v / 65536, 65535));
};
fn putStr(bs: List<Byte>, off: Int, s: &Str<'static>) -> List<Byte> ~ {
    for i in 0..s.bytes.len { bs = put8(bs, off +% i, toInt(s.get(i))); };
    return bs;
};

fn auditExecBytes(bytes: &List<Byte>) -> AuditResult ~ {
    mr = Memfd::fromBytes("e", bytes, true);
    if mr is Result::Err { return AuditResult { ok: false, code: 2, error: String::fromStr("memfd") }; };
    sr = mr.unwrap().sealImmutable();
    if sr is Result::Err { return AuditResult { ok: false, code: 2, error: String::fromStr("seal") }; };
    sealed = sr.unwrap();
    return auditElfSealedMemfd(&sealed);
};

fn auditRelocBytes(bytes: &List<Byte>, exp: &HashSet<String>) -> RelocAuditResult ~ {
    mr = Memfd::fromBytes("r", bytes, true);
    if mr is Result::Err { return RelocAuditResult { ok: false, code: 2, error: String::fromStr("memfd"), definedGlobals: [], undefinedSymbols: [] }; };
    sr = mr.unwrap().sealImmutable();
    if sr is Result::Err { return RelocAuditResult { ok: false, code: 2, error: String::fromStr("seal"), definedGlobals: [], undefinedSymbols: [] }; };
    sealed = sr.unwrap();
    allowed = defaultAllowedRuntimeUndefined();
    return auditRelocObjectSealedMemfd(&sealed, exp, &allowed);
};

fn execZeroSymtab() -> List<Byte> ~ {
    let bs: List<Byte> = [];
    for i in 0..384 { bs.push(toByte(0)); };
    bs = put8(bs, 0, 127); bs = put8(bs, 1, 69); bs = put8(bs, 2, 76); bs = put8(bs, 3, 70);
    bs = put8(bs, 4, 2); bs = put8(bs, 5, 1); bs = put8(bs, 6, 1);
    bs = put16(bs, 16, 2); bs = put16(bs, 18, 62); bs = put32(bs, 20, 1);
    bs = put32(bs, 32, 64); bs = put32(bs, 40, 128);
    bs = put16(bs, 52, 64); bs = put16(bs, 54, 56); bs = put16(bs, 56, 1);
    bs = put16(bs, 58, 64); bs = put16(bs, 60, 3);
    bs = put32(bs, 64, 1); bs = put32(bs, 68, 5); bs = put32(bs, 64 + 32, 64); bs = put32(bs, 64 + 40, 64);
    bs = put32(bs, 192 + 4, 2); bs = put32(bs, 192 + 24, 320); bs = put32(bs, 192 + 32, 0);
    bs = put32(bs, 192 + 40, 2); bs = put32(bs, 192 + 56, 24);
    bs = put32(bs, 256 + 4, 3); bs = put32(bs, 256 + 24, 320); bs = put32(bs, 256 + 32, 4);
    return bs;
};

fn execWithExtra(extraShType: Int, symInfo: Int, symShndx: Int, undefOther: Int, undefVal: Int) -> List<Byte> ~ {
    let bs: List<Byte> = [];
    for i in 0..448 { bs.push(toByte(0)); };
    bs = put8(bs, 0, 127); bs = put8(bs, 1, 69); bs = put8(bs, 2, 76); bs = put8(bs, 3, 70);
    bs = put8(bs, 4, 2); bs = put8(bs, 5, 1); bs = put8(bs, 6, 1);
    bs = put16(bs, 16, 2); bs = put16(bs, 18, 62); bs = put32(bs, 20, 1);
    bs = put32(bs, 32, 64); bs = put32(bs, 40, 128);
    bs = put16(bs, 52, 64); bs = put16(bs, 54, 56); bs = put16(bs, 56, 1);
    bs = put16(bs, 58, 64); bs = put16(bs, 60, 4);
    bs = put32(bs, 64, 1); bs = put32(bs, 68, 5); bs = put32(bs, 64 + 32, 64); bs = put32(bs, 64 + 40, 64);
    bs = put32(bs, 192 + 4, 2); bs = put32(bs, 192 + 24, 384); bs = put32(bs, 192 + 32, 48);
    bs = put32(bs, 192 + 40, 2); bs = put32(bs, 192 + 56, 24);
    bs = put32(bs, 256 + 4, 3); bs = put32(bs, 256 + 24, 432); bs = put32(bs, 256 + 32, 4);
    bs = put32(bs, 320 + 4, extraShType); bs = put32(bs, 320 + 24, 436); bs = put32(bs, 320 + 32, 0);
    // Sym 0 (384): STN_UNDEF
    bs = put8(bs, 384 + 5, undefOther); bs = put32(bs, 384 + 8, undefVal);
    // Sym 1 (408)
    bs = put32(bs, 408, 1); bs = put8(bs, 408 + 4, symInfo); bs = put16(bs, 408 + 6, symShndx);
    bs = put8(bs, 433, 102);
    return bs;
};

fn makeReloc(extraNameOff: Int, extraFlags: Int, extraOff: Int, locNameOff: Int, locVal: Int, locSize: Int, globOther: Int) -> List<Byte> ~ {
    let bs: List<Byte> = [];
    for i in 0..560 { bs.push(toByte(0)); };
    bs = put8(bs, 0, 127); bs = put8(bs, 1, 69); bs = put8(bs, 2, 76); bs = put8(bs, 3, 70);
    bs = put8(bs, 4, 2); bs = put8(bs, 5, 1); bs = put8(bs, 6, 1);
    bs = put16(bs, 16, 1);
    bs = put16(bs, 18, 62); bs = put32(bs, 20, 1);
    bs = put32(bs, 40, 64);
    bs = put16(bs, 52, 64); bs = put16(bs, 54, 0); bs = put16(bs, 56, 0);
    bs = put16(bs, 58, 64); bs = put16(bs, 60, 5); bs = put16(bs, 62, 4);
    bs = putStr(bs, 481, ".text");
    bs = putStr(bs, 487, ".rodata");
    bs = putStr(bs, 495, ".symtab");
    bs = putStr(bs, 503, ".shstrtab");
    bs = putStr(bs, 513, "foo");
    bs = put32(bs, 128, 1); bs = put32(bs, 128 + 4, 1); bs = put32(bs, 128 + 8, 6);
    bs = put32(bs, 128 + 24, 384); bs = put32(bs, 128 + 32, 16);
    bs = put32(bs, 192, extraNameOff); bs = put32(bs, 192 + 4, 1); bs = put32(bs, 192 + 8, extraFlags);
    bs = put32(bs, 192 + 24, extraOff); bs = put32(bs, 192 + 32, 8);
    bs = put32(bs, 256, 15); bs = put32(bs, 256 + 4, 2);
    bs = put32(bs, 256 + 24, 408); bs = put32(bs, 256 + 32, 72);
    bs = put32(bs, 256 + 40, 4); bs = put32(bs, 256 + 44, 2); bs = put32(bs, 256 + 56, 24);
    bs = put32(bs, 320, 23); bs = put32(bs, 320 + 4, 3);
    bs = put32(bs, 320 + 24, 480); bs = put32(bs, 320 + 32, 64);
    bs = put32(bs, 432, locNameOff); bs = put8(bs, 432 + 4, 2); bs = put16(bs, 432 + 6, 1);
    bs = put32(bs, 432 + 8, locVal); bs = put32(bs, 432 + 16, locSize);
    bs = put32(bs, 456, 33); bs = put8(bs, 456 + 4, 18); bs = put8(bs, 456 + 5, globOther);
    bs = put16(bs, 456 + 6, 1); bs = put32(bs, 456 + 8, 0); bs = put32(bs, 456 + 16, 4);
    return bs;
};

// ET_REL with 6 sections including SHT_RELA (.rela.text) targeting .text (sec 1) with configurable relType/relSym.
fn makeRelocWithRela(relType: Int, relSym: Int) -> List<Byte> ~ {
    let bs: List<Byte> = [];
    for i in 0..640 { bs.push(toByte(0)); };
    bs = put8(bs, 0, 127); bs = put8(bs, 1, 69); bs = put8(bs, 2, 76); bs = put8(bs, 3, 70);
    bs = put8(bs, 4, 2); bs = put8(bs, 5, 1); bs = put8(bs, 6, 1);
    bs = put16(bs, 16, 1); bs = put16(bs, 18, 62); bs = put32(bs, 20, 1);
    bs = put32(bs, 40, 64);
    bs = put16(bs, 52, 64); bs = put16(bs, 58, 64); bs = put16(bs, 60, 6); bs = put16(bs, 62, 4);
    // Strtab at 544 (size 80)
    bs = putStr(bs, 545, ".text");
    bs = putStr(bs, 551, ".rela.text");
    bs = putStr(bs, 562, ".symtab");
    bs = putStr(bs, 570, ".shstrtab");
    bs = putStr(bs, 580, "foo");
    // Shdr 1 (128): .text at 448, size 16
    bs = put32(bs, 128, 1); bs = put32(bs, 128 + 4, 1); bs = put32(bs, 128 + 8, 6);
    bs = put32(bs, 128 + 24, 448); bs = put32(bs, 128 + 32, 16);
    // Shdr 2 (192): .rela.text (SHT_RELA=4) at 464, size 24, link=3 (.symtab), info=1 (.text), entsize=24
    bs = put32(bs, 192, 7); bs = put32(bs, 192 + 4, 4); bs = put32(bs, 192 + 8, 0);
    bs = put32(bs, 192 + 24, 464); bs = put32(bs, 192 + 32, 24);
    bs = put32(bs, 192 + 40, 3); bs = put32(bs, 192 + 44, 1); bs = put32(bs, 192 + 56, 24);
    // Shdr 3 (256): .symtab at 488, size 48 (2 syms: 0=UNDEF, 1=GLOBAL foo), link=4, info=1, entsize=24
    bs = put32(bs, 256, 18); bs = put32(bs, 256 + 4, 2);
    bs = put32(bs, 256 + 24, 488); bs = put32(bs, 256 + 32, 48);
    bs = put32(bs, 256 + 40, 4); bs = put32(bs, 256 + 44, 1); bs = put32(bs, 256 + 56, 24);
    // Shdr 4 (320): .shstrtab at 544, size 80
    bs = put32(bs, 320, 26); bs = put32(bs, 320 + 4, 3);
    bs = put32(bs, 320 + 24, 544); bs = put32(bs, 320 + 32, 80);
    // Shdr 5 (384): .note.GNU-stack (PROGBITS, flags 0, size 0)
    bs = putStr(bs, 584, ".note.GNU-stack");
    bs = put32(bs, 384, 40); bs = put32(bs, 384 + 4, 1); bs = put32(bs, 384 + 24, 536); bs = put32(bs, 384 + 32, 0);
    // Rela entry 0 at 464: r_offset=0, r_type=relType, r_sym=relSym
    bs = put32(bs, 464, 0); bs = put32(bs, 464 + 8, relType); bs = put32(bs, 464 + 12, relSym);
    // Sym 1 at 512: GLOBAL STT_FUNC foo in sec 1
    bs = put32(bs, 512, 36); bs = put8(bs, 512 + 4, 18); bs = put16(bs, 512 + 6, 1);
    bs = put32(bs, 512 + 8, 0); bs = put32(bs, 512 + 16, 4);
    return bs;
};

fn buildFullManifest(
    targetVal: &Str<'static>,
    objSha: &String,
    objLenStr: &String,
    defCount: &Str<'static>,
    defLines: &Str<'static>,
    undefCount: &Str<'static>,
    undefLines: &Str<'static>,
    extraTail: &Str<'static>,
    includePayload: Bool,
    trailingNl: Bool
) -> String ~ {
    out = String::fromStr("tersus-native-lib-manifest-v1\ntarget=").concatStr(*targetVal)
        .concatStr("\npackage=tpkg\ncompiler_sha256=0000000000000000000000000000000000000000000000000000000000000001")
        .concatStr("\nvalidator_hash=0123456789abcdef\nverdict_ns=verdicts-v2-test")
        .concatStr("\nruntime_sha256=0000000000000000000000000000000000000000000000000000000000000002")
        .concatStr("\nclang_path=/usr/bin/clang\nclang_sha256=0000000000000000000000000000000000000000000000000000000000000009")
        .concatStr("\ncompile_flags=-O2 -fno-lto\nobject_sha256=").concat(objSha)
        .concatStr("\nobject_bytes=").concat(objLenStr)
        .concatStr("\nresolver_digest=0000000000000000000000000000000000000000000000000000000000000003")
        .concatStr("\ncomposition_digest=0000000000000000000000000000000000000000000000000000000000000004")
        .concatStr("\nobligation_ledger_digest=0000000000000000000000000000000000000000000000000000000000000005")
        .concatStr("\nobligation_exports=1\nobligation_bodies=1\nobligation_covered=0\nobligation_generics=0")
        .concatStr("\nobligation_rules=0\nobligation_witnesses=0\nobligation_bridges=0\nobligation_checked_frames=1")
        .concatStr("\ndefined_globals_count=").concatStr(*defCount).concatStr("\n").concatStr(*defLines)
        .concatStr("undefined_symbols_count=").concatStr(*undefCount).concatStr("\n").concatStr(*undefLines)
        .concatStr("exports_count=0\nlang_items_count=0\ntypes_count=0\nimpls_count=0\nownership_count=0")
        .concatStr("\ninstances_count=0\nconversions_count=0\nspecializations_count=0\ndep_generations_count=0\nassumptions_count=0\n");
    if includePayload {
        out = out.concatStr("resolver_payload=24:tersus-resolver-facts-v11:0\n");
    };
    out = out.concatStr(*extraTail);
    if !trailingNl && size(&out.bytes) > 0 {
        out = out.sub(0, size(&out.bytes) - 1).toString();
    };
    return out;
};

fn writeAndVerifyManifest(storeDir: &String, objStr: &String, man: &String, exp: &HashSet<String>) -> Bool ~ {
    recsDir = joinPathStr(storeDir, "records");
    key = sha256String(man);
    dir = joinPath(&recsDir, &key);
    dMk = ensureDir(&dir);
    mp = joinPathStr(&dir, "manifest.rec");
    op = joinPathStr(&dir, "object.o");
    dW1 = writeFileMode(&mp, man, 420);
    dW2 = writeFileMode(&op, objStr, 420);
    res = verifyPublishedArtifact(storeDir, &key, exp);
    return res is Result::Ok;
};

fn main() -> Int ~ {
    // 1. ET_EXEC soundness
    b1 = execZeroSymtab();
    if auditExecBytes(&b1).ok { return fail("accepted zero-entry ET_EXEC symtab"); };
    b2 = execWithExtra(19, 18, 1, 0, 0);
    if auditExecBytes(&b2).ok { return fail("accepted ET_EXEC SHT_RELR"); };
    b3 = execWithExtra(1, 26, 1, 0, 0);
    if auditExecBytes(&b3).ok { return fail("accepted ET_EXEC STT_GNU_IFUNC"); };
    b4 = execWithExtra(1, 18, 65522, 0, 0);
    if auditExecBytes(&b4).ok { return fail("accepted ET_EXEC SHN_COMMON"); };
    b4b = execWithExtra(1, 18, 10, 0, 0);
    if auditExecBytes(&b4b).ok { return fail("accepted ET_EXEC out-of-range st_shndx"); };
    b4c = execWithExtra(1, 18, 1, 1, 0);
    if auditExecBytes(&b4c).ok { return fail("accepted ET_EXEC non-null STN_UNDEF st_other"); };
    b4d = execWithExtra(1, 18, 1, 0, 1);
    if auditExecBytes(&b4d).ok { return fail("accepted ET_EXEC non-null STN_UNDEF st_value"); };
    b4ok = execWithExtra(1, 18, 1, 0, 0);
    if !auditExecBytes(&b4ok).ok { return fail("rejected valid ET_EXEC"); };

    // 2. ET_REL soundness (including SHT_RELA relSym == 0 and stOther != 0)
    let exp: HashSet<String> = HashSet::new();
    exp.insert(String::fromStr("foo"));

    b5 = makeReloc(0, 6, 400, 0, 0, 4, 0);
    if auditRelocBytes(&b5, &exp).ok { return fail("accepted ET_REL unnamed executable section"); };
    b6 = makeReloc(7, 6, 400, 0, 0, 4, 0);
    if auditRelocBytes(&b6, &exp).ok { return fail("accepted ET_REL executable .rodata"); };
    b7 = makeReloc(7, 2, 400, 99999, 0, 4, 0);
    if auditRelocBytes(&b7, &exp).ok { return fail("accepted ET_REL STB_LOCAL OOB st_name"); };
    b7b = makeReloc(7, 2, 400, 0, 99999, 4, 0);
    if auditRelocBytes(&b7b, &exp).ok { return fail("accepted ET_REL STB_LOCAL OOB st_value"); };
    b8 = makeReloc(7, 2, 0, 0, 0, 4, 0);
    if auditRelocBytes(&b8, &exp).ok { return fail("accepted ET_REL section overlapping ELF header"); };
    b9 = makeReloc(7, 2, 400, 0, 0, 4, 2);
    if auditRelocBytes(&b9, &exp).ok { return fail("accepted ET_REL STV_HIDDEN global export"); };
    b9b = makeReloc(7, 2, 400, 0, 0, 4, 4);
    if auditRelocBytes(&b9b, &exp).ok { return fail("accepted ET_REL non-zero st_other upper bits"); };
    bRelaBad = makeRelocWithRela(1, 0);
    if auditRelocBytes(&bRelaBad, &exp).ok { return fail("accepted ET_REL active R_X86_64_64 relocation targeting STN_UNDEF (relSym=0)"); };
    bRelaOk = makeRelocWithRela(1, 1);
    if !auditRelocBytes(&bRelaOk, &exp).ok { return fail("rejected valid ET_REL R_X86_64_64 relocation"); };
    bRelaNone = makeRelocWithRela(0, 0);
    if !auditRelocBytes(&bRelaNone, &exp).ok { return fail("rejected valid ET_REL R_X86_64_NONE relocation"); };
    bOk = makeReloc(7, 2, 400, 0, 0, 4, 0);
    if !auditRelocBytes(&bOk, &exp).ok { return fail("rejected valid ET_REL"); };

    // 3. obligations soundness (astNodeHasAssume, parseExpectedObligationsFromE0, reconcileAndFilterObligations, unitGenerationDigest)
    let arena: List<AstNode> = [
        AstNode::Proof { value: AstProof::CTerm { v: 0 } },
        AstNode::Validation { value: AstValidation::Assume { p: 0 } },
        AstNode::Validations { value: AstValidations::End },
        AstNode::Validations { value: AstValidations::Cons { head: 1, tail: 2 } },
        AstNode::Validation { value: AstValidation::ProofBy { p: 0, body: 3 } },
        AstNode::Validation { value: AstValidation::ProofIf { cond: 0, yes: 3, no: 2 } }
    ];
    if !astNodeHasAssume(&arena, 4) { return fail("astNodeHasAssume missed Assume in ProofBy"); };
    if !astNodeHasAssume(&arena, 5) { return fail("astNodeHasAssume missed Assume in ProofIf"); };

    badObStr = String::fromStr("X bogus_obligation\n");
    if parseExpectedObligationsFromE0(&badObStr) is Result::Ok { return fail("parseExpectedObligationsFromE0 accepted unknown tag"); };
    badObStr2 = String::fromStr("CORRUPT_LINE\n");
    if parseExpectedObligationsFromE0(&badObStr2) is Result::Ok { return fail("parseExpectedObligationsFromE0 accepted malformed line"); };
    goodObStr = String::fromStr("E foo$bar\nB foo$bar\n");
    if parseExpectedObligationsFromE0(&goodObStr) is Result::Err { return fail("parseExpectedObligationsFromE0 rejected valid lines"); };

    let vb: HashMap<String, VerifiedBridgeEntry> = HashMap::new();
    vb.insert(String::fromStr("evil$fn"), VerifiedBridgeEntry {
        canonicalName: String::fromStr("evil$fn"),
        modelTag: String::fromStr("physicalBridge"),
        specDigest: String::fromStr("bogus"),
        verifiedFrameNames: []
    });
    expOb = ExpectedObligations {
        exports: [],
        bodiesAndSupport: [String::fromStr("evil$fn")],
        coveredCopies: [],
        generics: [],
        rules: [],
        conversionWitnesses: [],
        conversionCount: 0
    };
    nf = noFull();
    if reconcileAndFilterObligations(&nf, &expOb, [], &vb, false).ok {
        return fail("reconcileAndFilterObligations bypassed unverified physical bridge on body");
    };
    expObCov = ExpectedObligations {
        exports: [],
        bodiesAndSupport: [],
        coveredCopies: [String::fromStr("evil$fn<Int>")],
        generics: [],
        rules: [],
        conversionWitnesses: [],
        conversionCount: 0
    };
    if reconcileAndFilterObligations(&nf, &expObCov, [], &vb, false).ok {
        return fail("reconcileAndFilterObligations bypassed unverified physical bridge on coveredCopy");
    };

    // unitGenerationDigest MUST distinguish checked flag & arena changes!
    u1 = ElaboratedUnit { pkg: String::fromStr("p"), hasSub: false, sub: String::new(), program: noFull(), loweringStd: [], ifaceLines: [] };
    p2 = noFull();
    p2.checked = true;
    u2 = ElaboratedUnit { pkg: String::fromStr("p"), hasSub: false, sub: String::new(), program: p2, loweringStd: [], ifaceLines: [] };
    p3 = noFull();
    p3.arena = [AstNode::Statements { value: AstStatements::End }];
    u3 = ElaboratedUnit { pkg: String::fromStr("p"), hasSub: false, sub: String::new(), program: p3, loweringStd: [], ifaceLines: [] };
    d1 = unitGenerationDigest(&u1);
    d2 = unitGenerationDigest(&u2);
    d3 = unitGenerationDigest(&u3);
    if d1 = d2 || d1 = d3 || d2 = d3 {
        return fail("unitGenerationDigest failed to distinguish checked flag or arena changes");
    };

    // 4. handoff soundness
    let badNodes: List<AstNode> = [AstNode::Statements { value: AstStatements::End }];
    if extractTransportRowsChecked(&badNodes, 0) is Result::Ok {
        return fail("extractTransportRowsChecked accepted corrupt non-Entries node");
    };
    badLibReply = String::fromStr("tersus-elaborated 1\nresolver 1\npkg \"good\" \"/tmp\" false 0 0 0\nmod \"evil\" none false none 0\nend-resolver\nend\n");
    if parseLibraryReplyText(&badLibReply).ok {
        return fail("parseLibraryReplyText accepted mod with mismatched pkg");
    };
    dupPkgReply = String::fromStr("tersus-elaborated 1\nresolver 2\npkg \"p\" \"/tmp\" false 0 0 0\npkg \"p\" \"/tmp\" false 0 0 0\nend-resolver\nend\n");
    if parseLibraryReplyText(&dupPkgReply).ok {
        return fail("parseLibraryReplyText accepted duplicate pkg");
    };
    badColReply = String::fromStr("tersus-elaborated 1\nresolver 1\npkg \"p\" \"/tmp\" false 0 0 0\nmod \"p\" none true none 0\nend-resolver\nend\n");
    if parseLibraryReplyText(&badColReply).ok {
        return fail("parseLibraryReplyText accepted collapsed=true with none stem");
    };
    badColReply2 = String::fromStr("tersus-elaborated 1\nresolver 1\npkg \"p\" \"/tmp\" false 0 0 0\nmod \"p\" none false \"\" 0\nend-resolver\nend\n");
    if parseLibraryReplyText(&badColReply2).ok {
        return fail("parseLibraryReplyText accepted collapsed=false with quoted empty string instead of none");
    };
    dummy = String::fromStr("end\n");
    if parsePackageUnitsFromPos(&dummy, 0 - 1, false).ok {
        return fail("parsePackageUnitsFromPos accepted negative startPos");
    };
    if parseResolverFile(0 - 1, &dummy).ok {
        return fail("parseResolverFile accepted negative startPos");
    };

    // 5. store soundness (path traversal + full strict manifest mutation matrix)
    storeDir = String::fromStr("__STORE_DIR__");
    if isHexSha256(String::fromStr("../../etc/passwd")) {
        return fail("isHexSha256 accepted traversal key");
    };
    travKey = String::fromStr("../../etc/passwd");
    if verifyPublishedArtifact(&storeDir, &travKey, &exp) is Result::Ok {
        return fail("verifyPublishedArtifact accepted traversal key");
    };

    validRelStr = String::fromBytes(bOk);
    objSha = sha256String(&validRelStr);
    objLenStr = String::fromInt(size(&validRelStr.bytes));

    // 5a. Valid full manifest MUST pass!
    goodMan = buildFullManifest("linux-x86_64-elf", &objSha, &objLenStr, "1", "defined_global=foo\n", "0", "", "", true, true);
    if !writeAndVerifyManifest(&storeDir, &validRelStr, &goodMan, &exp) {
        return fail("verifyPublishedArtifact rejected genuine full matching manifest");
    };

    // 5b. Wrong target MUST fail!
    mBadTarget = buildFullManifest("evil-arch", &objSha, &objLenStr, "1", "defined_global=foo\n", "0", "", "", true, true);
    if writeAndVerifyManifest(&storeDir, &validRelStr, &mBadTarget, &exp) {
        return fail("verifyPublishedArtifact accepted wrong target");
    };

    // 5c. Wrong defined_global (matching count 1, wrong symbol) MUST fail!
    mBadDef = buildFullManifest("linux-x86_64-elf", &objSha, &objLenStr, "1", "defined_global=bar\n", "0", "", "", true, true);
    if writeAndVerifyManifest(&storeDir, &validRelStr, &mBadDef, &exp) {
        return fail("verifyPublishedArtifact accepted wrong defined_global");
    };

    // 5d. Duplicate defined_global MUST fail!
    mDupDef = buildFullManifest("linux-x86_64-elf", &objSha, &objLenStr, "1", "defined_global=foo\ndefined_global=foo\n", "0", "", "", true, true);
    if writeAndVerifyManifest(&storeDir, &validRelStr, &mDupDef, &exp) {
        return fail("verifyPublishedArtifact accepted duplicate defined_global");
    };

    // 5e. Bad undefined_symbol MUST fail!
    mBadUndef = buildFullManifest("linux-x86_64-elf", &objSha, &objLenStr, "1", "defined_global=foo\n", "1", "undefined_symbol=tersus_overflow\n", "", true, true);
    if writeAndVerifyManifest(&storeDir, &validRelStr, &mBadUndef, &exp) {
        return fail("verifyPublishedArtifact accepted mismatched undefined_symbol");
    };

    // 5f. Unknown key MUST fail!
    mUnknownKey = buildFullManifest("linux-x86_64-elf", &objSha, &objLenStr, "1", "defined_global=foo\n", "0", "", "evil_unknown_key=1\n", true, true);
    if writeAndVerifyManifest(&storeDir, &validRelStr, &mUnknownKey, &exp) {
        return fail("verifyPublishedArtifact accepted unknown manifest key");
    };

    // 5g. Line without '=' MUST fail!
    mNoEq = buildFullManifest("linux-x86_64-elf", &objSha, &objLenStr, "1", "defined_global=foo\n", "0", "", "GARBAGE_LINE_WITHOUT_EQ\n", true, true);
    if writeAndVerifyManifest(&storeDir, &validRelStr, &mNoEq, &exp) {
        return fail("verifyPublishedArtifact accepted line without '='");
    };

    // 5h. Duplicate singleton key MUST fail!
    mDupSingle = buildFullManifest("linux-x86_64-elf", &objSha, &objLenStr, "1", "defined_global=foo\n", "0", "", "package=tpkg\n", true, true);
    if writeAndVerifyManifest(&storeDir, &validRelStr, &mDupSingle, &exp) {
        return fail("verifyPublishedArtifact accepted duplicate singleton key");
    };

    // 5i. Missing required singleton key (resolver_payload) MUST fail!
    mMissingReq = buildFullManifest("linux-x86_64-elf", &objSha, &objLenStr, "1", "defined_global=foo\n", "0", "", "", false, true);
    if writeAndVerifyManifest(&storeDir, &validRelStr, &mMissingReq, &exp) {
        return fail("verifyPublishedArtifact accepted manifest missing required singleton key");
    };

    // 5j. Missing trailing newline MUST fail!
    mNoNl = buildFullManifest("linux-x86_64-elf", &objSha, &objLenStr, "1", "defined_global=foo\n", "0", "", "", true, false);
    if writeAndVerifyManifest(&storeDir, &validRelStr, &mNoNl, &exp) {
        return fail("verifyPublishedArtifact accepted manifest missing trailing newline");
    };

    "DIRECT_TCB_SOUNDNESS_OK\n".print();
    return 0;
};
return main();
'''


def test_direct_tcb_modules(tmp: Path, base_env: dict):
    store_dir = tmp / "store"
    src = tmp / "direct_tcb.tersus"
    src.write_text(DIRECT_HARNESS.replace("__STORE_DIR__", str(store_dir)), encoding="utf-8")
    proc = run_cmd(
        [
            "--package-root", f"compiler={REPO / 'compiler'}",
            "--package-root", f"data={REPO / 'lib/data'}",
            "--package-root", f"mir={REPO / 'lib/mir'}",
            "run", str(src),
        ],
        base_env,
        timeout=360,
    )
    assert proc.returncode == 0 and "DIRECT_TCB_SOUNDNESS_OK" in proc.stdout, (proc.returncode, proc.stdout, proc.stderr)
    print("PASS test_direct_tcb_modules", flush=True)


def main():
    base_env = dict(os.environ, TERSUS_ROOT=str(REPO))
    with tempfile.TemporaryDirectory(prefix="tersus-c1-soundness-") as td:
        tmp = Path(td)
        test_selected_check_fail_closed(tmp, base_env)
        test_direct_tcb_modules(tmp, base_env)
        test_validate_cache_and_cert_soundness(tmp, base_env)
    print("COMPILER_VALIDATE_ABI_SOUNDNESS_OK")


if __name__ == "__main__":
    main()
