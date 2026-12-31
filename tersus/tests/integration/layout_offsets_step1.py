#!/usr/bin/env python3
"""Verify Step 1 single-source layout offsets and Step 2 shared enum tag helpers:
1. Mutation pairs proving perturbing offsets or enum tag position/width (1/2/4 bytes) in
   `FrameLayouts` moves every emitter consumer consistently (MakeData, writeConstant,
   ReadField/TakeField/Borrow, IsVariant + switch-chain, drop helpers, print helpers,
   static records, List/Slice ops).
2. Hardening checks: static record `pos > total` and overlapping offsets fail closed,
   unsupported tag widths (e.g. 3 bytes, or 0 bytes for load) fail closed across every
   consumer and helper, `tag.bytes == 0` skips tag switches cleanly while preserving
   `Enum::Variant` print labels from `TypeDecl::DEnum`, and malformed sequence structs
   early-return on `!so.ok` in print helpers.
3. End-to-end runtime checks (and optional byte-identical LLVM IR comparison against a
   Step 1 base compiler via `--base-compiler`) on the full Step 1 program set.
"""

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]

MUTATION_DRIVER = r'''
import std::core::types { Option, Result };
import data::codec::codec { Lifetime, Size, Type };
import data::defs::defs { DefEntry };
import data::intrinsics::intrinsics { MirIntrinsic };
import data::meta::meta { FnKind, FnMeta, LocalKind, defaultFnMeta };
import mir::abi::layout { DeclLayout, TagLayout, explicitTag, nicheTag, noTag };
import mir::emit::functions { emitFunction };
import mir::emit::helpers { dropOnlyFunctions, printFunctions };
import mir::emit::tags {
    emitTagEq,
    emitTagLoad,
    emitTagStore,
    emitTagSwitch,
    emitTagSwitchLines,
    staticTagPiece
};
import mir::emit::types { Ctx, contextOf, newGen };
import mir::emit::values { constantStaticRecord, emptyConstPool };
import mir::reader::reader {
    Constant,
    Field,
    Function,
    LocalDecl,
    MirBlock,
    Operand,
    Owned,
    Program,
    ProgramMeta,
    RefStep,
    Rvalue,
    Statement,
    Terminator,
    TypeDecl,
    Variant,
    noMeta
};
import mir::support::support { Layout };

fn indexProgramTypes(meta: &mut ProgramMeta, types: &List<TypeDecl>) -> Int ~ {
    for i in 0..size(types) {
        td = &get(*types, i);
        nm = match *td {
            TypeDecl::DStruct { name, .. } => clone(name),
            TypeDecl::DEnum { name, .. } => clone(name),
        };
        (*meta).typeIndex.insertIfAbsent(nm, i);
    };
    return 0;
};

fn ownedMeta() -> ProgramMeta ~ {
    m = noMeta();
    m.checked = true;
    m.owned.push(Owned {
        owner: String::fromStr("Owned"),
        facts: [
            String::new(),
            String::fromStr("Owned"),
            String::fromStr("Owned::drop"),
            String::new(),
            String::new(),
            String::new(),
            String::new()
        ]
    });
    m.ownedIndex.insert(String::fromStr("Owned"), 0);
    m.dropNames.insert(String::fromStr("Owned::drop"));
    return m;
};

fn namedTy(defId: Int, name: Str<'static>) -> Type ~ {
    return Type::TNamed { defId: defId, base: String::fromStr(name), args: [] };
};

fn fieldDecl(name: Str<'static>, ty: Type) -> Field ~ {
    return Field { name: String::fromStr(name), ty: ty };
};

fn mkLocal(id: Int, ty: Type) -> LocalDecl ~ {
    k = if id = 0 { LocalKind::Return } else { LocalKind::Temp };
    return LocalDecl { id: id, kind: k, named: false, name: String::new(), ty: ty };
};

fn mkFn(name: Str<'static>, kind: FnKind, params: List<Int>, returns: Type, locals: List<LocalDecl>, blocks: List<MirBlock>) -> Function ~ {
    return Function {
        defId: -1,
        name: String::fromStr(name),
        meta: defaultFnMeta(kind),
        params: params,
        hasReturn: true,
        returns: returns,
        sizeParams: [],
        typeParams: [],
        borrowed: [],
        mutBorrowed: [],
        from: [],
        fromThrough: [],
        locals: locals,
        blocks: blocks
    };
};

fn joinLines(xs: &List<String>) -> String ~ {
    out = String::new();
    for i in 0..size(xs) {
        if i > 0 { d0 = out.pushByte(toByte(10)); };
        d1 = out.pushStr(get(*xs, i));
    };
    return out;
};

fn setLayoutAt(cx: &mut Ctx, idx: Int, lay: Layout, dl: DeclLayout) -> Int ~ {
    if idx >= 0 && idx < size(&(*cx).layouts.shapes) && idx < size(&(*cx).layouts.decls) {
        (*cx).layouts.shapes.set(idx, lay);
        (*cx).layouts.decls.set(idx, dl);
    };
    return 0;
};

fn setDeclLayoutAt(cx: &mut Ctx, idx: Int, dl: DeclLayout) -> Int ~ {
    if idx >= 0 && idx < size(&(*cx).layouts.decls) {
        (*cx).layouts.decls.set(idx, dl);
    };
    return 0;
};

fn failMsg(msg: Str<'static>) -> Int ~ {
    msg.printError();
    "\n".printError();
    return 1;
};

fn dummyMain() -> Function ~ {
    return mkFn(
        "main",
        FnKind::Entry,
        [],
        Type::TInt,
        [mkLocal(0, Type::TInt)],
        [MirBlock {
            id: 0,
            stmts: [Statement::Assign { local: 0, rv: Rvalue::Use { o: Operand::Const { value: Constant::CInt { n: 0 } } } }],
            term: Terminator::Return
        }]
    );
};

fn dropImplFn(name: Str<'static>, ownerTy: Type) -> Function ~ {
    return mkFn(
        name,
        FnKind::Fn,
        [1],
        Type::TInt,
        [mkLocal(0, Type::TInt), mkLocal(1, ownerTy)],
        [MirBlock {
            id: 0,
            stmts: [Statement::Assign { local: 0, rv: Rvalue::Use { o: Operand::Const { value: Constant::CInt { n: 0 } } } }],
            term: Terminator::Return
        }]
    );
};

fn testStructAndStaticMutation() -> Int ~ {
    ownedTy = namedTy(0, "Owned");
    recTy = namedTy(1, "Rec");
    srecTy = namedTy(2, "SRec");

    meta = ownedMeta();

    // Function constructing Rec, reading fields a and b, borrowing b.
    fRec = mkFn(
        "use_rec",
        FnKind::Fn,
        [1, 2, 3],
        Type::TInt,
        [
            mkLocal(0, Type::TInt),
            mkLocal(1, Type::TByte),
            mkLocal(2, Type::TInt),
            mkLocal(3, clone(ownedTy)),
            mkLocal(4, clone(recTy)),
            mkLocal(5, Type::TByte),
            mkLocal(6, Type::TInt),
            mkLocal(7, Type::TRef { inner: Box::new(Type::TInt), lt: Lifetime::LScoped })
        ],
        [MirBlock {
            id: 0,
            stmts: [
                Statement::Assign {
                    local: 4,
                    rv: Rvalue::MakeData {
                        defId: 1,
                        name: String::fromStr("Rec"),
                        fields: [String::fromStr("a"), String::fromStr("b"), String::fromStr("c")],
                        values: [Operand::Copy { local: 1 }, Operand::Copy { local: 2 }, Operand::Move { local: 3 }]
                    }
                },
                Statement::Assign {
                    local: 5,
                    rv: Rvalue::ReadField { defId: 1, o: Operand::Copy { local: 4 }, name: String::fromStr("Rec"), field: String::fromStr("a") }
                },
                Statement::Assign {
                    local: 6,
                    rv: Rvalue::ReadField { defId: 1, o: Operand::Copy { local: 4 }, name: String::fromStr("Rec"), field: String::fromStr("b") }
                },
                Statement::Assign {
                    local: 7,
                    rv: Rvalue::Borrow {
                        root: 4,
                        steps: [RefStep::Field { defId: 1, ctor: String::fromStr("Rec"), field: String::fromStr("b") }],
                        mutable: false
                    }
                },
                Statement::Assign { local: 0, rv: Rvalue::Use { o: Operand::Copy { local: 6 } } }
            ],
            term: Terminator::Return
        }]
    );

    recTypes = [
        TypeDecl::DStruct { defId: 0, name: String::fromStr("Owned"), fields: [fieldDecl("x", Type::TInt)] },
        TypeDecl::DStruct { defId: 1, name: String::fromStr("Rec"), fields: [fieldDecl("a", Type::TByte), fieldDecl("b", Type::TInt), fieldDecl("c", clone(ownedTy))] },
        TypeDecl::DStruct { defId: 2, name: String::fromStr("SRec"), fields: [fieldDecl("a", Type::TByte), fieldDecl("b", Type::TInt)] }
    ];
    dIdx = indexProgramTypes(&mut meta, &recTypes);
    prog = Program {
        defs: [],
        types: recTypes,
        functions: [dropImplFn("Owned::drop", clone(ownedTy)), clone(fRec)],
        entry: dummyMain(),
        meta: meta
    };

    cx = contextOf(&prog);
    pool0 = emptyConstPool();
    fn0 = emitFunction(&cx, false, String::fromStr("@fn.use_rec"), &fRec, &mut pool0, false);
    if !fn0.ok { return failMsg("baseline emitFunction(use_rec) failed"); };
    ir0 = joinLines(&fn0.lines);
    // Baseline: a@0 (no GEP), b@8 (GEP 8), c@16 (GEP 16).
    if !ir0.contains("getelementptr i8, ptr %l.4, i64 8") || !ir0.contains("getelementptr i8, ptr %l.4, i64 16") {
        return failMsg("baseline use_rec missing expected offsets 8 and 16");
    };
    gD0 = newGen(String::fromStr("drop"));
    dr0 = joinLines(dropOnlyFunctions(&mut gD0, &cx, &prog, [clone(recTy)]));
    if !dr0.contains("%df0.2 = getelementptr i8, ptr %slot, i64 16") {
        return failMsg("baseline drop(Rec) expected c at offset 16");
    };
    gP0 = newGen(String::fromStr("print"));
    pr0 = joinLines(printFunctions(&mut gP0, &cx, [clone(recTy)]));
    if !pr0.contains("%x0.0p = getelementptr i8, ptr %slot, i64 0")
        || !pr0.contains("%x0.1p = getelementptr i8, ptr %slot, i64 8")
        || !pr0.contains("%x0.2p = getelementptr i8, ptr %slot, i64 16") {
        return failMsg("baseline print(Rec) expected offsets 0, 8, 16");
    };

    // Baseline static record SRec { a: 7, b: 42 }: declaration order matches memory order [0, 8].
    srecConst = Constant::CData {
        defId: 2,
        name: String::fromStr("SRec"),
        fields: [String::fromStr("a"), String::fromStr("b")],
        values: [Constant::CInt { n: 7 }, Constant::CInt { n: 42 }]
    };
    gS0 = newGen(String::fromStr("srec0"));
    poolS0 = emptyConstPool();
    symS0 = constantStaticRecord(&mut gS0, &mut poolS0, &cx, &srecTy, &srecConst);
    if size(&gS0.error.bytes) > 0 || size(&poolS0.statics) != 1 {
        return failMsg("baseline static record emission failed");
    };
    lineS0 = clone(get(&poolS0.statics, 0).line);
    if !lineS0.contains("<{ i8, [7 x i8], i64 }> <{ i8 7, [7 x i8] zeroinitializer, i64 42 }>") {
        return failMsg("baseline static record layout mismatch");
    };

    // MUTATION PAIR: perturb offsets in `cx.layouts` to non-declaration memory order!
    // Rec: a@24, b@16, c@0 (size 32); SRec: a@8, b@0 (size 16).
    dM1 = setLayoutAt(&mut cx, 1, Layout { size: 32, align: 8 }, DeclLayout {
        tag: noTag(),
        variantOffsets: [[24, 16, 0]]
    });
    dM2 = setLayoutAt(&mut cx, 2, Layout { size: 16, align: 8 }, DeclLayout {
        tag: noTag(),
        variantOffsets: [[8, 0]]
    });

    pool1 = emptyConstPool();
    fn1 = emitFunction(&cx, false, String::fromStr("@fn.use_rec"), &fRec, &mut pool1, false);
    if !fn1.ok { return failMsg("mutated emitFunction(use_rec) failed"); };
    ir1 = joinLines(&fn1.lines);
    if !ir1.contains("getelementptr i8, ptr %l.4, i64 24") || !ir1.contains("getelementptr i8, ptr %l.4, i64 16") || ir1.contains("getelementptr i8, ptr %l.4, i64 8") {
        return failMsg("mutated use_rec did not follow perturbed offsets [24, 16, 0]");
    };
    gD1 = newGen(String::fromStr("drop1"));
    dr1 = joinLines(dropOnlyFunctions(&mut gD1, &cx, &prog, [clone(recTy)]));
    if dr1.contains("%df0.2") || !dr1.contains("(ptr %slot)") {
        return failMsg("mutated drop(Rec) did not drop c at offset 0 (%slot)");
    };
    gP1 = newGen(String::fromStr("print1"));
    pr1 = joinLines(printFunctions(&mut gP1, &cx, [clone(recTy)]));
    if !pr1.contains("%x0.0p = getelementptr i8, ptr %slot, i64 24")
        || !pr1.contains("%x0.1p = getelementptr i8, ptr %slot, i64 16")
        || !pr1.contains("%x0.2p = getelementptr i8, ptr %slot, i64 0") {
        return failMsg("mutated print(Rec) did not follow perturbed offsets [24, 16, 0]");
    };

    // Synthetic non-declaration static record: b@0 (i64 42), a@8 (i8 7), tail pad [7 x i8]!
    gS1 = newGen(String::fromStr("srec1"));
    poolS1 = emptyConstPool();
    symS1 = constantStaticRecord(&mut gS1, &mut poolS1, &cx, &srecTy, &srecConst);
    if size(&gS1.error.bytes) > 0 || size(&poolS1.statics) != 1 {
        return failMsg("mutated static record emission failed");
    };
    lineS1 = clone(get(&poolS1.statics, 0).line);
    if !lineS1.contains("<{ i64, i8, [7 x i8] }> <{ i64 42, i8 7, [7 x i8] zeroinitializer }>") {
        return failMsg("mutated static record did not sort fields in ascending memory offset order");
    };

    // Overlapping synthetic offsets must fail closed.
    dOv = setDeclLayoutAt(&mut cx, 2, DeclLayout {
        tag: noTag(),
        variantOffsets: [[4, 0]]
    });
    gS2 = newGen(String::fromStr("srec2"));
    poolS2 = emptyConstPool();
    symS2 = constantStaticRecord(&mut gS2, &mut poolS2, &cx, &srecTy, &srecConst);
    if !gS2.error.contains("Overlapping static record field layout") {
        return failMsg("overlapping static record offsets must fail closed");
    };

    // Piece extending past type size (`pos > total`) must fail closed.
    dPast = setLayoutAt(&mut cx, 2, Layout { size: 8, align: 8 }, DeclLayout {
        tag: noTag(),
        variantOffsets: [[0, 8]]
    });
    gS3 = newGen(String::fromStr("srec3"));
    poolS3 = emptyConstPool();
    symS3 = constantStaticRecord(&mut gS3, &mut poolS3, &cx, &srecTy, &srecConst);
    if !gS3.error.contains("Static record layout exceeds type size") {
        return failMsg("static record piece extending past type size must fail closed");
    };
    return 0;
};

fn testEnumTagAndVariantMutation() -> Int ~ {
    ownedTy = namedTy(0, "Owned");
    eTy = namedTy(1, "TagE");
    seTy = namedTy(2, "StaticE");

    meta = ownedMeta();

    // Function with MakeData(V1), writeConstant(CData V2), IsVariant(V1), and a 3-arm IsVariant switch chain.
    fEnum = mkFn(
        "use_enum",
        FnKind::Fn,
        [1, 2, 3],
        Type::TInt,
        [
            mkLocal(0, Type::TInt),
            mkLocal(1, Type::TByte),
            mkLocal(2, Type::TInt),
            mkLocal(3, clone(ownedTy)),
            mkLocal(4, clone(eTy)),
            mkLocal(5, Type::TBool),
            mkLocal(6, Type::TBool),
            mkLocal(7, Type::TBool),
            mkLocal(8, Type::TBool),
            mkLocal(9, Type::TByte),
            mkLocal(10, clone(eTy))
        ],
        [
            MirBlock {
                id: 0,
                stmts: [
                    Statement::Assign {
                        local: 4,
                        rv: Rvalue::MakeData {
                            defId: 1,
                            name: String::fromStr("V1"),
                            fields: [String::fromStr("a"), String::fromStr("b"), String::fromStr("c")],
                            values: [Operand::Copy { local: 1 }, Operand::Copy { local: 2 }, Operand::Move { local: 3 }]
                        }
                    },
                    Statement::Assign {
                        local: 10,
                        rv: Rvalue::Use {
                            o: Operand::Const {
                                value: Constant::CData {
                                    defId: 1,
                                    name: String::fromStr("V2"),
                                    fields: [String::fromStr("x")],
                                    values: [Constant::CInt { n: 77 }]
                                }
                            }
                        }
                    },
                    Statement::Assign {
                        local: 5,
                        rv: Rvalue::IsVariant { defId: 1, o: Operand::Copy { local: 4 }, name: String::fromStr("V1") }
                    },
                    Statement::Assign {
                        local: 6,
                        rv: Rvalue::IsVariant { defId: 1, o: Operand::Copy { local: 4 }, name: String::fromStr("V0") }
                    }
                ],
                term: Terminator::Switch { cond: Operand::Copy { local: 6 }, yes: 3, no: 1 }
            },
            MirBlock {
                id: 1,
                stmts: [Statement::Assign {
                    local: 7,
                    rv: Rvalue::IsVariant { defId: 1, o: Operand::Copy { local: 4 }, name: String::fromStr("V1") }
                }],
                term: Terminator::Switch { cond: Operand::Copy { local: 7 }, yes: 4, no: 2 }
            },
            MirBlock {
                id: 2,
                stmts: [Statement::Assign {
                    local: 8,
                    rv: Rvalue::IsVariant { defId: 1, o: Operand::Copy { local: 4 }, name: String::fromStr("V2") }
                }],
                term: Terminator::Switch { cond: Operand::Copy { local: 8 }, yes: 5, no: 3 }
            },
            MirBlock {
                id: 3,
                stmts: [Statement::Assign { local: 0, rv: Rvalue::Use { o: Operand::Const { value: Constant::CInt { n: 0 } } } }],
                term: Terminator::Return
            },
            MirBlock {
                id: 4,
                stmts: [
                    Statement::Assign { local: 9, rv: Rvalue::ReadField { defId: 1, o: Operand::Copy { local: 4 }, name: String::fromStr("V1"), field: String::fromStr("a") } },
                    Statement::Assign { local: 0, rv: Rvalue::Use { o: Operand::Const { value: Constant::CInt { n: 1 } } } }
                ],
                term: Terminator::Return
            },
            MirBlock {
                id: 5,
                stmts: [Statement::Assign { local: 0, rv: Rvalue::Use { o: Operand::Const { value: Constant::CInt { n: 2 } } } }],
                term: Terminator::Return
            }
        ]
    );

    enumTypes = [
        TypeDecl::DStruct { defId: 0, name: String::fromStr("Owned"), fields: [fieldDecl("x", Type::TInt)] },
        TypeDecl::DEnum { defId: 1, name: String::fromStr("TagE"), variants: [
            Variant { name: String::fromStr("V0"), fields: [] },
            Variant { name: String::fromStr("V1"), fields: [fieldDecl("a", Type::TByte), fieldDecl("b", Type::TInt), fieldDecl("c", clone(ownedTy))] },
            Variant { name: String::fromStr("V2"), fields: [fieldDecl("x", Type::TInt)] },
            Variant { name: String::fromStr("V3"), fields: [fieldDecl("y", Type::TByte)] }
        ] },
        TypeDecl::DEnum { defId: 2, name: String::fromStr("StaticE"), variants: [
            Variant { name: String::fromStr("S0"), fields: [] },
            Variant { name: String::fromStr("S1"), fields: [fieldDecl("a", Type::TByte), fieldDecl("b", Type::TInt)] }
        ] }
    ];
    dIdxE = indexProgramTypes(&mut meta, &enumTypes);
    prog = Program {
        defs: [],
        types: enumTypes,
        functions: [dropImplFn("Owned::drop", clone(ownedTy)), clone(fEnum)],
        entry: dummyMain(),
        meta: meta
    };

    cx = contextOf(&prog);
    // Mutate TagE: 1-byte tag at offset 24, V1 fields swapped to [16, 8, 0] (size 32).
    // Mutate StaticE: 1-byte tag at offset 16, S1 fields swapped to [8, 0] (size 24).
    dE1 = setLayoutAt(&mut cx, 1, Layout { size: 32, align: 8 }, DeclLayout {
        tag: explicitTag(24, 1),
        variantOffsets: [[], [16, 8, 0], [0], [0]]
    });
    dE2 = setLayoutAt(&mut cx, 2, Layout { size: 24, align: 8 }, DeclLayout {
        tag: explicitTag(16, 1),
        variantOffsets: [[], [8, 0]]
    });

    pool1 = emptyConstPool();
    fn1 = emitFunction(&cx, false, String::fromStr("@fn.use_enum"), &fEnum, &mut pool1, false);
    if !fn1.ok { return failMsg("mutated emitFunction(use_enum) failed"); };
    ir1 = joinLines(&fn1.lines);
    if !ir1.contains("getelementptr i8, ptr %l.4, i64 24")
        || !ir1.contains("store i8 1, ptr %tp")
        || !ir1.contains("load i8, ptr %tp")
        || !ir1.contains("icmp eq i8 ")
        || !ir1.contains("switch i8 ")
        || !ir1.contains("getelementptr i8, ptr %l.4, i64 16")
        || !ir1.contains("getelementptr i8, ptr %l.4, i64 8") {
        return failMsg("mutated use_enum did not follow perturbed tag/variant layout");
    };
    gD1 = newGen(String::fromStr("drop_e"));
    dr1 = joinLines(dropOnlyFunctions(&mut gD1, &cx, &prog, [clone(eTy)]));
    if !dr1.contains("%tagp = getelementptr i8, ptr %slot, i64 24")
        || !dr1.contains("%tag = load i8, ptr %tagp")
        || !dr1.contains("switch i8 %tag, label %done [ i8 0, label %v0 i8 1, label %v1")
        || dr1.contains("%df1.2") {
        return failMsg("mutated drop(TagE) did not follow perturbed tag/field offsets");
    };
    gP1 = newGen(String::fromStr("print_e"));
    pr1 = joinLines(printFunctions(&mut gP1, &cx, [clone(eTy)]));
    if !pr1.contains("%tagp = getelementptr i8, ptr %slot, i64 24")
        || !pr1.contains("%tag = load i8, ptr %tagp")
        || !pr1.contains("switch i8 %tag, label %done [ i8 0, label %v0 i8 1, label %v1")
        || !pr1.contains("%x1.0p = getelementptr i8, ptr %slot, i64 16")
        || !pr1.contains("%x1.1p = getelementptr i8, ptr %slot, i64 8")
        || !pr1.contains("%x1.2p = getelementptr i8, ptr %slot, i64 0") {
        return failMsg("mutated print(TagE) did not follow perturbed tag/field offsets");
    };
    seConst = Constant::CData {
        defId: 2,
        name: String::fromStr("S1"),
        fields: [String::fromStr("a"), String::fromStr("b")],
        values: [Constant::CInt { n: 5 }, Constant::CInt { n: 99 }]
    };
    gS1 = newGen(String::fromStr("se1"));
    poolS1 = emptyConstPool();
    symS1 = constantStaticRecord(&mut gS1, &mut poolS1, &cx, &seTy, &seConst);
    if size(&gS1.error.bytes) > 0 || size(&poolS1.statics) != 1 {
        return failMsg("mutated static enum emission failed");
    };
    lineS1 = clone(get(&poolS1.statics, 0).line);
    if !lineS1.contains("<{ i64, i8, [7 x i8], i8, [7 x i8] }> <{ i64 99, i8 5, [7 x i8] zeroinitializer, i8 1, [7 x i8] zeroinitializer }>") {
        return failMsg("mutated static enum did not sort fields + tag by ascending memory offset");
    };
    if !ir1.contains("store i8 2, ptr %tp") {
        return failMsg("mutated writeConstant(V2) did not use 1-byte tag helper");
    };

    // Verify 2-byte (`i16`) and 4-byte (`i32`) tag widths consistently across all 7 tag consumers.
    widths = [2, 4];
    for wi in 0..size(&widths) {
        w = get(&widths, wi);
        wty = if w = 2 { "i16" } else { "i32" };
        tailPad = if w = 2 { "[6 x i8]" } else { "[4 x i8]" };
        dEw1 = setLayoutAt(&mut cx, 1, Layout { size: 32, align: 8 }, DeclLayout {
            tag: explicitTag(24, w),
            variantOffsets: [[], [16, 8, 0], [0], [0]]
        });
        dEw2 = setLayoutAt(&mut cx, 2, Layout { size: 24, align: 8 }, DeclLayout {
            tag: explicitTag(16, w),
            variantOffsets: [[], [8, 0]]
        });
        poolW = emptyConstPool();
        fnW = emitFunction(&cx, false, String::fromStr("@fn.use_enum"), &fEnum, &mut poolW, false);
        if !fnW.ok { return failMsg("emitFunction failed for 2/4-byte tag mutation"); };
        irW = joinLines(&fnW.lines);
        if !irW.contains("store ".concat(wty).concatStr(" 1, ptr %tp").asStr())
            || !irW.contains("store ".concat(wty).concatStr(" 2, ptr %tp").asStr())
            || !irW.contains("load ".concat(wty).concatStr(", ptr %tp").asStr())
            || !irW.contains("icmp eq ".concat(wty).concatStr(" ").asStr())
            || !irW.contains("switch ".concat(wty).concatStr(" ").asStr()) {
            return failMsg("use_enum did not emit consistent i16/i32 tag ops across MakeData/writeConstant/IsVariant/switch");
        };
        gDw = newGen(String::fromStr("drop_w"));
        drW = joinLines(dropOnlyFunctions(&mut gDw, &cx, &prog, [clone(eTy)]));
        if size(&gDw.error.bytes) > 0
            || !drW.contains("%tag = load ".concat(wty).concatStr(", ptr %tagp").asStr())
            || !drW.contains("switch ".concat(wty).concatStr(" %tag, label %done [ ").concatStr(wty).concatStr(" 0, label %v0 ").concatStr(wty).concatStr(" 1, label %v1").asStr()) {
            return failMsg("drop helper did not emit consistent i16/i32 tag switch");
        };
        gPw = newGen(String::fromStr("print_w"));
        prW = joinLines(printFunctions(&mut gPw, &cx, [clone(eTy)]));
        if size(&gPw.error.bytes) > 0
            || !prW.contains("%tag = load ".concat(wty).concatStr(", ptr %tagp").asStr())
            || !prW.contains("switch ".concat(wty).concatStr(" %tag, label %done [ ").concatStr(wty).concatStr(" 0, label %v0 ").concatStr(wty).concatStr(" 1, label %v1").asStr()) {
            return failMsg("print helper did not emit consistent i16/i32 tag switch");
        };
        gSw = newGen(String::fromStr("se_w"));
        poolSw = emptyConstPool();
        symSw = constantStaticRecord(&mut gSw, &mut poolSw, &cx, &seTy, &seConst);
        if size(&gSw.error.bytes) > 0 || size(&poolSw.statics) != 1 {
            return failMsg("static enum failed for 2/4-byte tag mutation");
        };
        lineSw = clone(get(&poolSw.statics, 0).line);
        wantStatic = "<{ i64, i8, [7 x i8], ".concat(wty).concatStr(", ").concatStr(tailPad).concatStr(" }> <{ i64 99, i8 5, [7 x i8] zeroinitializer, ").concatStr(wty).concatStr(" 1, ").concatStr(tailPad).concatStr(" zeroinitializer }>");
        if !lineSw.contains(wantStatic.asStr()) {
            return failMsg("static enum did not emit consistent i16/i32 tag piece");
        };
    };

    // Hardening: unsupported tag width (3 bytes) must fail closed across every consumer and helper.
    dBad1 = setLayoutAt(&mut cx, 1, Layout { size: 32, align: 8 }, DeclLayout {
        tag: explicitTag(24, 3),
        variantOffsets: [[], [16, 8, 0], [0], [0]]
    });
    dBad2 = setLayoutAt(&mut cx, 2, Layout { size: 24, align: 8 }, DeclLayout {
        tag: explicitTag(16, 3),
        variantOffsets: [[], [8, 0]]
    });
    poolBad = emptyConstPool();
    fnBad = emitFunction(&cx, false, String::fromStr("@fn.use_enum"), &fEnum, &mut poolBad, false);
    if fnBad.ok || !fnBad.error.contains("Unsupported enum tag width") {
        return failMsg("unsupported tag width 3 must fail closed in emitFunction");
    };
    gBadDrop = newGen(String::fromStr("drop_bad"));
    drBad = dropOnlyFunctions(&mut gBadDrop, &cx, &prog, [clone(eTy)]);
    if !gBadDrop.error.contains("Unsupported enum tag width") {
        return failMsg("unsupported tag width 3 must fail closed in drop helper");
    };
    gBadPrint = newGen(String::fromStr("print_bad"));
    prBad = printFunctions(&mut gBadPrint, &cx, [clone(eTy)]);
    if !gBadPrint.error.contains("Unsupported enum tag width") {
        return failMsg("unsupported tag width 3 must fail closed in print helper");
    };
    gBadStatic = newGen(String::fromStr("se_bad"));
    poolBadS = emptyConstPool();
    symBadS = constantStaticRecord(&mut gBadStatic, &mut poolBadS, &cx, &seTy, &seConst);
    if !gBadStatic.error.contains("Unsupported enum tag width") {
        return failMsg("unsupported tag width 3 must fail closed in static record");
    };
    // Direct tag-helper unit checks on unsupported widths (3 and 0 for load).
    badTag3 = explicitTag(0, 3);
    zeroTag = explicitTag(0, 0);
    baseReg = String::fromStr("%obj");
    gH1 = newGen(String::fromStr("h_load3"));
    rH1 = emitTagLoad(&mut gH1, &badTag3, &baseReg);
    if !gH1.error.contains("Unsupported enum tag width") || size(&gH1.lines) != 0 {
        return failMsg("emitTagLoad(bytes=3) must fail closed without emitting IR");
    };
    gH2 = newGen(String::fromStr("h_load0"));
    rH2 = emitTagLoad(&mut gH2, &zeroTag, &baseReg);
    if !gH2.error.contains("Unsupported enum tag width") || size(&gH2.lines) != 0 {
        return failMsg("emitTagLoad(bytes=0) must fail closed without emitting IR");
    };
    gH3 = newGen(String::fromStr("h_eq3"));
    rH3 = emitTagEq(&mut gH3, &badTag3, &baseReg, 1);
    if !gH3.error.contains("Unsupported enum tag width") || size(&gH3.lines) != 0 {
        return failMsg("emitTagEq(bytes=3) must fail closed");
    };
    gH4 = newGen(String::fromStr("h_store3"));
    rH4 = emitTagStore(&mut gH4, &badTag3, &baseReg, 1, 8);
    if !gH4.error.contains("Unsupported enum tag width") || size(&gH4.lines) != 0 {
        return failMsg("emitTagStore(bytes=3) must fail closed");
    };
    gH5 = newGen(String::fromStr("h_sw3"));
    rH5 = emitTagSwitch(&mut gH5, &badTag3, &baseReg, [0, 1, 2], [3, 4, 5], 6);
    if !gH5.error.contains("Unsupported enum tag width") || size(&gH5.lines) != 0 {
        return failMsg("emitTagSwitch(bytes=3) must fail closed");
    };
    gH6 = newGen(String::fromStr("h_swl3"));
    let swlOut: List<String> = [];
    rH6 = emitTagSwitchLines(&mut gH6, &mut swlOut, &badTag3, "%slot", 2, "done");
    if !gH6.error.contains("Unsupported enum tag width") || size(&swlOut) != 0 {
        return failMsg("emitTagSwitchLines(bytes=3) must fail closed");
    };
    gH7 = newGen(String::fromStr("h_sp3"));
    rH7 = staticTagPiece(&mut gH7, &badTag3, 1);
    if !gH7.error.contains("Unsupported enum tag width") || !(rH7 is Option::None) {
        return failMsg("staticTagPiece(bytes=3) must fail closed");
    };
    // Direct niche emitTagSwitch checks: valid 2-arm switch + fail-closed on unknown variant tag.
    nTag = nicheTag(8, 0, 1);
    gN1 = newGen(String::fromStr("n_sw_ok"));
    rN1 = emitTagSwitch(&mut gN1, &nTag, &baseReg, [0, 1], [10, 20], 30);
    nSwIr = joinLines(&gN1.lines);
    if size(&gN1.error.bytes) > 0 || !nSwIr.contains("load ptr, ptr ") || !nSwIr.contains("icmp eq ptr ") || !nSwIr.contains("label %bb10, label %bb20") {
        return failMsg("emitTagSwitch on valid niche tag must emit ptr null check branch");
    };
    gN2 = newGen(String::fromStr("n_sw_bad"));
    rN2 = emitTagSwitch(&mut gN2, &nTag, &baseReg, [0, 2], [10, 20], 30);
    if !gN2.error.contains("Invalid niche variant tag") || size(&gN2.lines) != 0 {
        return failMsg("emitTagSwitch on niche tag must fail closed on unknown variant tag");
    };

    // Hardening: tag.bytes == 0 skips tag switch cleanly across emitFunction, drop, print, and static records,
    // and print still derives `enumKind` from TypeDecl::DEnum even when `tag.tagged == false`.
    dZero1 = setLayoutAt(&mut cx, 1, Layout { size: 24, align: 8 }, DeclLayout {
        tag: explicitTag(0, 0),
        variantOffsets: [[], [16, 8, 0], [0], [0]]
    });
    dZero2 = setLayoutAt(&mut cx, 2, Layout { size: 16, align: 8 }, DeclLayout {
        tag: noTag(),
        variantOffsets: [[], [8, 0]]
    });
    poolZ = emptyConstPool();
    fnZ = emitFunction(&cx, false, String::fromStr("@fn.use_enum"), &fEnum, &mut poolZ, false);
    if !fnZ.ok { return failMsg("tag.bytes == 0 must emit cleanly in emitFunction"); };
    irZ = joinLines(&fnZ.lines);
    if irZ.contains("switch ") || irZ.contains("icmp eq ") {
        return failMsg("tag.bytes == 0 must skip tag switch and tag icmp cleanly");
    };
    gDz = newGen(String::fromStr("drop_z"));
    drZ = joinLines(dropOnlyFunctions(&mut gDz, &cx, &prog, [clone(eTy)]));
    if size(&gDz.error.bytes) > 0 || drZ.contains("switch ") || drZ.contains("%tag") {
        return failMsg("tag.bytes == 0 must skip tag switch cleanly in drop helper");
    };
    gPz = newGen(String::fromStr("print_z"));
    prZ = joinLines(printFunctions(&mut gPz, &cx, [clone(eTy)]));
    if size(&gPz.error.bytes) > 0 || prZ.contains("switch ") || prZ.contains("%tag") {
        return failMsg("tag.bytes == 0 must skip tag switch cleanly in print helper");
    };
    gSz = newGen(String::fromStr("se_z"));
    poolSz = emptyConstPool();
    symSz = constantStaticRecord(&mut gSz, &mut poolSz, &cx, &seTy, &seConst);
    if size(&gSz.error.bytes) > 0 || size(&poolSz.statics) != 1 {
        return failMsg("tag.bytes == 0 must emit static record cleanly without tag piece");
    };
    lineSz = clone(get(&poolSz.statics, 0).line);
    if !lineSz.contains("<{ i64, i8, [7 x i8] }> <{ i64 99, i8 5, [7 x i8] zeroinitializer }>") {
        return failMsg("tag.bytes == 0 static enum must omit tag piece");
    };

    // Static enum tag piece extending past type size (`pos > total`) must fail closed.
    dPastE = setLayoutAt(&mut cx, 2, Layout { size: 16, align: 8 }, DeclLayout {
        tag: explicitTag(16, 4),
        variantOffsets: [[], [8, 0]]
    });
    gPastE = newGen(String::fromStr("se_past"));
    poolPastE = emptyConstPool();
    symPastE = constantStaticRecord(&mut gPastE, &mut poolPastE, &cx, &seTy, &seConst);
    if !gPastE.error.contains("Static record layout exceeds type size") {
        return failMsg("static enum tag extending past type size must fail closed");
    };
    return 0;
};

fn testTaglessEnumPrintLabelAndBadSeqPrint() -> Int ~ {
    // Verify `printFunctionBodyLines` derives `enumKind` from `TypeDecl::DEnum` (not `tag.tagged`)
    // so a tagless generic enum still prints `Base::Variant` instead of `Base`, and early-returns on `!so.ok`.
    singleTy = namedTy(0, "OnlyE<Int>");
    badSeqTy = namedTy(1, "BadSeq");
    types = [
        TypeDecl::DEnum { defId: 0, name: String::fromStr("OnlyE<Int>"), variants: [
            Variant { name: String::fromStr("OnlyE<Int>::One"), fields: [fieldDecl("v", Type::TInt)] }
        ] },
        TypeDecl::DStruct { defId: 1, name: String::fromStr("BadSeq"), fields: [
            fieldDecl("addr", Type::TAddr { inner: Box::new(Type::TInt) })
        ] }
    ];
    meta = noMeta();
    dIdx = indexProgramTypes(&mut meta, &types);
    prog = Program {
        defs: [],
        types: types,
        functions: [],
        entry: dummyMain(),
        meta: meta
    };
    cx = contextOf(&prog);
    cx.storage.printBases.insert(String::fromStr("OnlyE<Int>"), String::fromStr("OnlyE"));
    dTagless = setLayoutAt(&mut cx, 0, Layout { size: 8, align: 8 }, DeclLayout {
        tag: noTag(),
        variantOffsets: [[0]]
    });
    gP = newGen(String::fromStr("print_tagless_enum"));
    pr = joinLines(printFunctions(&mut gP, &cx, [clone(singleTy)]));
    // Byte 58 is ':', written twice for "OnlyE::One"; a struct (`enumKind == false`) would print only "OnlyE".
    if size(&gP.error.bytes) > 0 || pr.contains("switch ") || pr.contains("%tag")
        || !pr.contains("call i64 @tersus_writeByte(i64 58)") {
        return failMsg("tagless DEnum print must skip switch and keep Enum::Variant label");
    };

    cx.storage.seqTypes.insert(String::fromStr("BadSeq"));
    gBadSeq = newGen(String::fromStr("print_bad_seq"));
    prBadSeq = joinLines(printFunctions(&mut gBadSeq, &cx, [clone(badSeqTy)]));
    if !gBadSeq.error.contains("Sequence struct does not match")
        || prBadSeq.contains("%addrp") || prBadSeq.contains("%lenp") {
        return failMsg("printFunctionBodyLines must early-return on !so.ok");
    };
    return 0;
};

fn testSeqAndSliceMutation() -> Int ~ {
    listTy = namedTy(0, "MyList");
    sliceTy = namedTy(1, "MySlice");
    arrTy = Type::TArray { elem: Box::new(Type::TInt), size: Size::SConst { n: 2 } };

    fSeq = mkFn(
        "use_seq",
        FnKind::Fn,
        [],
        Type::TInt,
        [
            mkLocal(0, Type::TInt),
            mkLocal(1, clone(listTy)),
            mkLocal(2, clone(arrTy)),
            mkLocal(3, clone(sliceTy))
        ],
        [MirBlock {
            id: 0,
            stmts: [
                Statement::Assign {
                    local: 1,
                    rv: Rvalue::ListOp {
                        op: MirIntrinsic::StaticList,
                        args: [Operand::Const { value: Constant::CArray { items: [Constant::CInt { n: 10 }, Constant::CInt { n: 20 }] } }]
                    }
                },
                Statement::Assign {
                    local: 2,
                    rv: Rvalue::ListOp {
                        op: MirIntrinsic::FromList,
                        args: [Operand::Move { local: 1 }]
                    }
                },
                Statement::Assign {
                    local: 3,
                    rv: Rvalue::ListOp {
                        op: MirIntrinsic::StaticBytes,
                        args: [Operand::Const { value: Constant::CArray { items: [Constant::CInt { n: 65 }, Constant::CInt { n: 66 }] } }]
                    }
                },
                Statement::Assign { local: 0, rv: Rvalue::Use { o: Operand::Const { value: Constant::CInt { n: 0 } } } }
            ],
            term: Terminator::Return
        }]
    );

    seqTypes = [
        TypeDecl::DStruct { defId: 0, name: String::fromStr("MyList"), fields: [
            fieldDecl("addr", Type::TAddr { inner: Box::new(Type::TInt) }),
            fieldDecl("len", Type::TInt),
            fieldDecl("cap", Type::TInt)
        ] },
        TypeDecl::DStruct { defId: 1, name: String::fromStr("MySlice"), fields: [
            fieldDecl("addr", Type::TAddr { inner: Box::new(Type::TByte) }),
            fieldDecl("len", Type::TInt)
        ] }
    ];
    seqMeta = noMeta();
    dIdxS = indexProgramTypes(&mut seqMeta, &seqTypes);
    prog = Program {
        defs: [],
        types: seqTypes,
        functions: [clone(fSeq)],
        entry: dummyMain(),
        meta: seqMeta
    };

    cx = contextOf(&prog);
    cx.storage.seqTypes.insert(String::fromStr("MyList"));
    // Mutate MyList offsets from [0, 8, 16] -> [16, 0, 8] and MySlice from [0, 8] -> [8, 0].
    dL1 = setDeclLayoutAt(&mut cx, 0, DeclLayout {
        tag: noTag(),
        variantOffsets: [[16, 0, 8]]
    });
    dL2 = setDeclLayoutAt(&mut cx, 1, DeclLayout {
        tag: noTag(),
        variantOffsets: [[8, 0]]
    });

    pool1 = emptyConstPool();
    fn1 = emitFunction(&cx, false, String::fromStr("@fn.use_seq"), &fSeq, &mut pool1, false);
    if !fn1.ok { return failMsg("mutated emitFunction(use_seq) failed"); };
    ir1 = joinLines(&fn1.lines);
    // StaticList + FromList: addr at 16, len at 0 (no GEP), cap at 8.
    // StaticBytes: addr at 8, len at 0 (no GEP).
    if !ir1.contains("getelementptr i8, ptr %l.1, i64 16")
        || !ir1.contains("store i64 2, ptr %l.1")
        || !ir1.contains("getelementptr i8, ptr %l.1, i64 8")
        || !ir1.contains("load i64, ptr %l.1")
        || !ir1.contains("getelementptr i8, ptr %l.3, i64 8")
        || !ir1.contains("store i64 2, ptr %l.3") {
        return failMsg("mutated List/Slice intrinsics did not follow perturbed offsets");
    };
    gP1 = newGen(String::fromStr("print_seq"));
    pr1 = joinLines(printFunctions(&mut gP1, &cx, [clone(listTy)]));
    if !pr1.contains("%addrp = getelementptr i8, ptr %slot, i64 16")
        || !pr1.contains("%lenp = getelementptr i8, ptr %slot, i64 0") {
        return failMsg("mutated print(MyList) did not follow perturbed offsets [16, 0, 8]");
    };
    return 0;
};

rc1 = testStructAndStaticMutation();
if rc1 != 0 { return rc1; };
rc2 = testEnumTagAndVariantMutation();
if rc2 != 0 { return rc2; };
rc3 = testSeqAndSliceMutation();
if rc3 != 0 { return rc3; };
rc4 = testTaglessEnumPrintLabelAndBadSeqPrint();
if rc4 != 0 { return rc4; };
"LAYOUT_OFFSETS_STEP1_MUTATION_OK\n".print();
return 0;
'''

RUNTIME_PROGRAMS = [
    (
        "structs_mixed_nested_i128",
        """
struct Empty { };
struct Single { pub v: Int };
struct Mixed { pub a: Byte, pub b: Int, pub c: Bool, pub d: I16, pub e: U32 };
struct Aligned128 { pub tag: Byte, pub wide: I128, pub tail: Byte };
struct Nested { pub e: Empty, pub s: Single, pub m: Mixed, pub w: Aligned128 };
fn readNested(n: &Nested) -> Int {
    return n.s.v +% toInt(n.m.a) +% n.m.b +% (if n.m.c { 1 } else { 0 }) +% toInt(n.w.tag) +% toInt(n.w.tail);
};
n = Nested {
    e: Empty { },
    s: Single { v: 10 },
    m: Mixed { a: toByte(3), b: 20, c: true, d: 4i16, e: 5u32 },
    w: Aligned128 { tag: toByte(1), wide: 100i128, tail: toByte(2) }
};
return readNested(&n);
""",
        "37\n",
    ),
    (
        "tuples_nested_mixed",
        """
fn sumTuple(t: (Byte, (Bool, Int, I128), U16)) -> Int {
    (a, inner, c) = t;
    (flag, x, w) = inner;
    return toInt(a) +% (if flag { x } else { 0 });
};
t = (toByte(7), (true, 41, 9i128), 2u16);
return sumTuple(t);
""",
        "48\n",
    ),
    (
        "enums_single_multi_mixed_switch",
        """
enum SingleVar { Only { a: Byte, b: Int } };
enum Multi {
    EmptyA,
    Small { x: Byte, y: Bool },
    Mid { a: Byte, b: Int },
    Wide { p: Byte, q: I128 },
    EmptyB
};
fn classify(m: &Multi) -> Int {
    match m {
        Multi::EmptyA => { return 1; },
        Multi::Small { x, y } => { return toInt(x) +% (if y { 10 } else { 0 }); },
        Multi::Mid { a, b } => { return toInt(a) +% b; },
        Multi::Wide { p, q: _ } => { return toInt(p) +% 100; },
        Multi::EmptyB => { return 2; },
    };
};
s = SingleVar::Only { a: toByte(1), b: 2 };
m1 = Multi::EmptyA;
m2 = Multi::Small { x: toByte(3), y: true };
m3 = Multi::Mid { a: toByte(4), b: 5 };
m4 = Multi::Wide { p: toByte(6), q: 7i128 };
m5 = Multi::EmptyB;
sv = match s { SingleVar::Only { a, b } => toInt(a) +% b };
return classify(&m1) +% classify(&m2) +% classify(&m3) +% classify(&m4) +% classify(&m5) +% sv;
""",
        "134\n",
    ),
    (
        "static_records",
        """
struct Inner { pub a: U8, pub b: Int, pub w: I128 };
struct Outer { pub flag: Bool, pub inner: Inner, pub tail: I16 };
enum StaticEnum {
    None,
    Some { tagByte: U8, payload: Int }
};
cOuter = intrinsic::staticRef(Outer {
    flag: true,
    inner: Inner { a: 9u8, b: 42, w: 100i128 },
    tail: 3i16
});
cEnum = intrinsic::staticRef(StaticEnum::Some { tagByte: 5u8, payload: 99 });
cEmpty = intrinsic::staticRef(StaticEnum::None);
x = if (*cOuter).flag { (*cOuter).inner.b } else { 0 };
y = match *cEnum { StaticEnum::None => 0, StaticEnum::Some { tagByte: _, payload } => payload };
z = match *cEmpty { StaticEnum::None => 1, StaticEnum::Some { .. } => 0 };
return x +% y +% z;
""",
        "142\n",
    ),
    (
        "drops_nested_order",
        """
struct Leaf { pub id: Int };
impl Drop for Leaf {
    fn drop(self: Self) -> Int {
        return self.id;
    };
};
struct Holder { pub a: Byte, pub first: Leaf, pub second: (Byte, Leaf), pub third: List<Int> };
enum DropEnum {
    Empty,
    Carry { pad: Byte, h: Holder }
};
fn touch() -> Int {
    h = Holder { a: toByte(1), first: Leaf { id: 10 }, second: (toByte(2), Leaf { id: 20 }), third: [1, 2, 3] };
    e = DropEnum::Carry { pad: toByte(3), h: h };
    match &e {
        DropEnum::Empty => { return 0; },
        DropEnum::Carry { pad, h: hr } => { return toInt(pad) +% size(&hr.third); },
    };
};
return touch();
""",
        "6\n",
    ),
    (
        "printing_aggregates",
        """
struct MixedP { pub b: Byte, pub n: Int, pub w: I128 };
enum EnumP { A, B { c: Byte, m: MixedP } };
struct AllP { pub t: (Byte, Int), pub e: EnumP, pub xs: List<Int>, pub bx: Box<Int> };
return AllP {
    t: (toByte(5), 12),
    e: EnumP::B { c: toByte(6), m: MixedP { b: toByte(7), n: 8, w: 9i128 } },
    xs: [10, 20, 30],
    bx: Box::new(99)
};
""",
        "AllP { t: (5, 12), e: EnumP::B { c: 6, m: MixedP { b: 7, n: 8, w: 9 } }, xs: [10, 20, 30], bx: 99 }\n",
    ),
    (
        "closures_and_capture",
        """
struct Cap { pub b: Byte, pub n: Int, pub w: I128 };
fn apply(f: &Closure<fn(Int) -> Int>, x: Int) -> Int {
    return f(x);
};
c = Cap { b: toByte(3), n: 7, w: 11i128 };
let f: Closure<fn(Int) -> Int> = move fn(&self, x: Int) -> Int => x +% c.n +% toInt(c.b);
return apply(&f, 5);
""",
        "15\n",
    ),
    (
        "threads_spawn_join",
        """
struct Job { pub tag: Byte, pub x: Int, pub y: I128 };
j = Job { tag: toByte(4), x: 38, y: 1i128 };
t = Thread::spawn(move fn() -> Int => j.x +% toInt(j.tag));
return t.join();
""",
        "42\n",
    ),
    (
        "list_slice_box_ops",
        """
xs = [10, 20, 30];
let arr: Array<Int, 3> = Array::fromList(xs);
s = "hello";
b = Box::new((toByte(1), 22));
return get(arr, 0) +% get(arr, 2) +% s.bytes.len +% (*b).1;
""",
        "67\n",
    ),
    (
        "tuple_clone_and_mut_borrow",
        """
t = (toByte(3), [10, 20], 7);
t2 = clone(t);
r = &mut t2.2;
*r = *r +% 5;
return toInt(t.0) +% size(&t.1) +% size(&t2.1) +% t2.2;
""",
        "19\n",
    ),
    (
        "enums_arity_1_2_3_4_and_zst",
        """
struct Zst { };
enum One { A { z: Zst, x: Int } };
enum Two { L { a: Byte }, R { b: Int } };
enum Three { X, Y { n: Int }, Z { p: Byte, q: Bool } };
fn evalThree(v: &Three) -> Int {
    match v {
        Three::X => { return 1; },
        Three::Y { n } => { return n; },
        Three::Z { p, q } => { return toInt(p) +% (if q { 10 } else { 0 }); },
    };
};
o = One::A { z: Zst { }, x: 5 };
t1 = Two::L { a: toByte(2) };
t2 = Two::R { b: 8 };
h1 = Three::X;
h2 = Three::Y { n: 20 };
h3 = Three::Z { p: toByte(4), q: true };
vOne = match o { One::A { z: _, x } => x };
vT1 = match t1 { Two::L { a } => toInt(a), Two::R { b } => b };
vT2 = match t2 { Two::L { a } => toInt(a), Two::R { b } => b };
return vOne +% vT1 +% vT2 +% evalThree(&h1) +% evalThree(&h2) +% evalThree(&h3);
""",
        "50\n",
    ),
]


def run_mutation_pairs(compiler: str) -> None:
    with tempfile.TemporaryDirectory(prefix="tersus-layout-step1-") as td:
        tmp = Path(td)
        mir_copy = tmp / "mir"
        shutil.copytree(REPO / "lib" / "mir", mir_copy)
        for entry_only in ("emit.tersus", "fused.tersus"):
            p = mir_copy / "emit" / entry_only
            if p.exists():
                p.unlink()
        driver = tmp / "mutation_driver.tersus"
        driver.write_text(MUTATION_DRIVER, encoding="utf-8")
        cmd = [
            compiler,
            "-O1",
            "--package-root",
            f"data={REPO / 'lib' / 'data'}",
            "--package-root",
            f"mir={mir_copy}",
            "--freestanding-checked",
            "run",
            str(driver),
        ]
        res = subprocess.run(cmd, cwd=REPO, capture_output=True, text=True, timeout=300)
        if res.returncode != 0 or "LAYOUT_OFFSETS_STEP1_MUTATION_OK" not in res.stdout:
            raise AssertionError(
                f"mutation driver failed (rc={res.returncode}):\nstdout:\n{res.stdout}\nstderr:\n{res.stderr}"
            )


def run_runtime_programs(compiler: str) -> None:
    for name, src, expected in RUNTIME_PROGRAMS:
        res = subprocess.run(
            [compiler, "run", "-"],
            cwd=REPO,
            input=src,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if res.returncode != 0:
            raise AssertionError(f"{name} failed (rc={res.returncode}):\n{res.stderr}")
        if res.stdout != expected:
            raise AssertionError(f"{name}: expected {expected!r}, got {res.stdout!r}")


def run_ir_byte_identical_check(base_compiler: str, head_compiler: str) -> None:
    for name, src, _expected in RUNTIME_PROGRAMS:
        r_base = subprocess.run(
            [base_compiler, "llvm", "-"],
            cwd=REPO,
            input=src,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if r_base.returncode != 0:
            raise AssertionError(f"base llvm {name} failed (rc={r_base.returncode}):\n{r_base.stderr}")
        r_head = subprocess.run(
            [head_compiler, "llvm", "-"],
            cwd=REPO,
            input=src,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if r_head.returncode != 0:
            raise AssertionError(f"head llvm {name} failed (rc={r_head.returncode}):\n{r_head.stderr}")
        if r_base.stdout != r_head.stdout:
            raise AssertionError(
                f"{name}: LLVM IR differs between base ({len(r_base.stdout)} B) and head ({len(r_head.stdout)} B)"
            )
        print(f"IR_IDENTICAL {name} {len(r_head.stdout)}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", nargs="?", default="./tersus")
    parser.add_argument("--base-compiler", default=None, help="optional Step 1 compiler to assert byte-identical LLVM IR")
    args = parser.parse_args()
    run_mutation_pairs(args.compiler)
    run_runtime_programs(args.compiler)
    if args.base_compiler:
        run_ir_byte_identical_check(args.base_compiler, args.compiler)
    print("LAYOUT_OFFSETS_STEP1_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
