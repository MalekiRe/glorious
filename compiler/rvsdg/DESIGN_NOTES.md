# `rvsdg-glorious` — Alien-Architecture Compiler Design Notes (Waves 3 & 4)

> Pure, idiomatic, full-named Glorious (zero code-golf, strict `glorious-fmt`, zero C, zero hardcoded stdlib names), targeting **~8,500–10,000 Code LOC** (~10–12× smaller than upstream's 98,202 LOC) across **all 7 production backends** (LLVM-22 `.bc`, CUDA/Blackwell PTX, Vulkan SPIR-V 1.5, Direct x86-64 ELF64, Strict C99, Binary WASM 1.0, WGSL) plus live Official Nexus Desktop GL, Covey ECS, and bit-identical self-hosting.

---

## High-Level Picture: Two Tagless-Final Interfaces Across the Entire Compiler

```text
Source Bytes
  └─▶ Flat TokenTree (8-byte Atoms + balanced Groups; lazy unparsed function bodies)
        └─▶ Unified Mixfix / Pratt Parser (builtin + user `fixity` in ONE table)
              └─▶ [trait Syntax { type Output; }]   <── Interface #1 (Zero AST!)
                    ├─▶ ExprLower    -> ValTy
                    ├─▶ TypeLower    -> TyId
                    ├─▶ PatternLower -> PatternInfo
                    └─▶ ComptimeEval -> ComptimeVal
                          │
                          ▼
              Typechecker + SLG Goal Solver (`effect Fail`, `effect Solver`, `=~=`, `|=`, `~>`)
              + QTT Semiring Ownership (`+`, `\/`, `ω·`, `comptime` 4×5 law table)
                          │
                          ▼
              [effect Emit]                         <── Interface #2 (Zero-Cost via Wave 3A!)
                └─▶ Composable Optimization Middleware (PartialVal Domains + Mini E-Graph + #[rewrite])
                      ├─▶ EvalVM         (comptime & `--eval` — Backend #8!)
                      ├─▶ TextDump       (`--dump-ir` via `variants_of` — Backend #9!)
                      ├─▶ BuildRVSDG     (RVSDG for `solve_rvsdg<L: Lattice>` + Perceus/FBIP/EffSpec)
                      ├─▶ C99 / WASM 1.0 / WGSL         (structured backends handle `Emit` directly)
                      └─▶ linearize_cfg middleware ──▶ [effect BlockEmit]
                            └─▶ LLVM-22 `.bc` / Direct x86-64 ELF64 / CUDA-Blackwell PTX / SPIR-V 1.5
```

---

## Wave 3A (MERGED & LIVE): Zero-Cost Tail-Resumptive Effect Specialization (`ir_opt.glorious`)
- **Language insight:** In Glorious (§10.4), `op(args) => expr` (omitting `, k`) already syntactically forbids fibers and `setjmp` — no extra `tail` keyword needed!
- **Mechanism:**
  1. Transitive `rv_perform` bitmask summary (`eff_analyze`).
  2. Intra-procedural devirtualization: rewrites `rv_perform(eid, oid, a0..a3)` → direct inlinable call `handler(env, a0..a3, tag)` whenever `handler` cannot transitively re-perform `eid` (preserving nested re-performing handler soundness!).
  3. Inter-procedural evidence-passing specialization: clones non-inlined / recursive callees with `env` threaded directly (`eff_spec`, deduplicated by `(orig, eid, hfn)`).
  4. Dead `rv_eff_push` / `rv_frame_unwind` elimination + `henv` stack promotion (`alloca`).
- **Measured result:** **4.00× speedup** (`60.6 ms → 14.3 ms` on 10M-iter `#[inline(never)]` benchmark, **0 `rv_perform`** in LLVM IR), **1.41×** on upstream `tests/bench/effects.glorious`.

---

## Wave 3B: Deforested Zero-AST Frontend (`front.glorious` + `check.glorious`)
*Target: `front.glorious` `1,251 → ~350–500 Code LOC` (`−900 to −1,200 Code LOC` total).*

- **Why Glorious fits this uniquely:** Glorious control flow (`if(c) { a } else { b }`, `while({ c }) { b }`, `for(0..n) { i => b }`, `match(x) { ... }`, `return(v, @lbl)`) is *already* syntactically function application with trailing closure blocks.
- **4 Layers:**
  1. **Flat `TokenTree` Skeleton (~70 LOC):** `Atom(TokKind, start: u32, len: u16)` (exact Ariadne spans!) + balanced `Group(Delim, child_start, child_end)` (`()`, `[]`, `{}`, `<>`). Top-level scan registers headers into `ModScope`; function bodies stay as lazy `TokenRange` slices so ~60% of unused stdlib bodies are **never even parsed**!
  2. **`comptime` Unified Mixfix Table + Trailing-Closure Cursor Helpers:** Builtin syntax and user `fixity` live in the exact same table. `comma_separated(cursor) { ... }` and `in_group(cursor, Delim::Paren) { ... }` eliminate repetitive delimiter loops.
  3. **6-Method `trait Syntax { type Output; }` (Why `trait`, not `effect`):** Because the 4 consumers return 4 distinct static types (`ValTy`, `TyId`, `PatternInfo`, `ComptimeVal`), `trait Syntax` keeps zero boxing and 0 ns monomorphized dispatch, while errors flow ambiently through `/ CheckDiag`.
     - Methods (full readable names!): `atom`, `apply`, `lambda` (passes lazy `params_range` + `body_range` so `if`/`match`/closures infer types & open RVSDG regions *before* parsing bodies!), `binding`, `group`, `attribute`.
  4. **Deletes completely:** `SNode`, 60-variant `NodeKind`, `NkPool`, `Ast` node arena, `parse_expr`, `parse_ty`, `parse_pat`, and all separate `parse_if`/`parse_while`/`parse_for`/`parse_match`/`parse_handle` functions.

---

## Wave 3D: Layered Algebraic-Effect 7-Backend Unification (`emit_native` + `emit_targets`)
*Target: `3,596 → ~2,300–2,550 Code LOC` (`−1,050 to −1,300 Code LOC`) across ALL 7 production backends.*

1. **Key Insight:** Every backend already indexes its own value map by `nid: u32` (RVSDG node ID), so `effect Emit` needs zero value-type boxing!
2. **Layered Zero-Cost Effects (powered by Wave 3A):**
   - **Layer 1 — ONE `emit_region(module, region) / Emit` (~95 LOC):** Replaces all 6 duplicated `emit_reg` functions and expands `construct_plan`, unit-enum globals, `MEM_CLONE`, `MEM_REUSE`, and indirect closure unpacking **once**. Structured backends (**C99, WASM 1.0, WGSL**) handle `Emit` directly.
   - **Layer 2 — ONE `linearize_cfg` Middleware (~65 LOC):** Intercepts structured `gamma`/`theta` from `Emit` and re-performs flat basic-block **`effect BlockEmit`** (`new_block`, `set_block`, `branch`, `cond_branch`, `phi`). All 4 CFG backends (**LLVM `.bc`, SPIR-V 1.5, Direct x86-64 ELF64, CUDA/Blackwell PTX**) share ONE CFG + Phi linearizer!
   - **Layer 3 — Optional `trace_emit` Middleware (~10 LOC):** Composable debug tracing with zero `if debug` clutter inside backends.
3. **Scoped Binary/Text DSL + Linear `Use<[1, 1]>` `PatchSlot` (~80 LOC):**
   - Custom `fixity` `<<` stream operator (`stream << opcode << reg << imm`).
   - Trailing-closure container blocks (`bit_block`, `wasm_section`, `elf_section`, `c_brace`) mirroring wire specs visually.
   - **Linear `Use<[1, 1]>` `PatchSlot`:** Glorious's own typechecker statically proves no jump offset or bitstream length can ever be left unpatched!
4. **Unified `enum GpuOperation` + `comptime` Opcode Tables:** One GPU intrinsic decoder for PTX/SPIR-V/WGSL + `comptime`-generated `(PrimOp, Width) -> encoding` tables and LLVM/SPIR-V constant schemas.

---

## Wave 3F: Memoized SLG Goal Solver + Glorious Superpowers (`check.glorious`)
*Target: `check.glorious` `10,355 → ~7,100–8,000 Code LOC` (`−2,300 to −3,200 Code LOC`).*

1. **SLG-Tabled Horn / NbE `solve(Goal)` (~350–450 LOC):**
   - `enum Goal { Unify(TyId, TyId), Implements(TyId, TraitRef), Normalize(TyId, TraitRef, StrId, TyId) }`
   - Cycle-safe tabling (`InProgress` / `Solved` / `Failed`) eliminates depth-limit hacks (`d > 10`/`16`), handles Covey HLists / variadic tuples `(H, ..R)` / blanket `&`/`&mut` impls / `<T as Tr>::Assoc` uniformly, and powers `ct_q` directly.
2. **Glorious Superpowers Stacked On Top:**
   - **`effect Fail` + `defer` Rollback (`probe`):** Straight-line unification & proof search with automatic transactional Union-Find rollback on failure — kills 15 layers of `if !ok { restore; return false }`.
   - **Zero-cost tail-resumptive `effect Solver`:** Ambient `unify`, `prove`, `normalize`, `fresh_type_var`.
   - **Custom `fixity` Inference-Rule DSL:** `return_ty =~= expected_ty`, `receiver |= lang_deref`, `assoc_ty ~> elem_ty`.
   - **Trailing Closures + Linear `Use<[1, 1]>` Compiler Guards (`ScopeGuard`, `RegionGuard`, `UnifierMark`):** `with_region`, `with_scope`, `probe` delete ~80 manual save/restore pairs while statically proving no scope/region/snapshot can ever leak!
3. **Unified `ResolvedCall` Pipeline:** Collapses `check_call` (447) + `emit_call` (275) + `lower_bin_expr` (138) + `lower_assign_stmt` (149) + `lower_rt_intr` (126) + `specialize_fn` (87) into one `resolve_callable` → `ResolvedCall` → `lower_call` pipeline.

---

## Wave 4A: QTT Semiring Ownership + Unified `solve_rvsdg<L: Lattice>` + Live FBIP (`check` + `ir_opt`)
*Target: `~2,200 → ~450–550 Code LOC` (`−1,650 to −1,750 Code LOC`) + activates live FBIP in-place reuse (`fbip > 0`)!*

1. **Quantitative Type Theory (QTT) Semiring (~120 LOC replacing ~1,140 LOC of bitflags/prov/safety):**
   - Arbitrary-depth field paths (`ctx.buf.bytes` = `[0, 2]`) mapped to `Grade { min_used, max_used, moved_at, borrow }`.
   - One `comptime` 4×5 compatibility matrix `borrow_compatible(existing, incoming)`.
   - The **entire** Glorious borrow/move/aliasing/linear checker is 4 Semiring equations:
     - Sequence & call-arg aliasing: `grade_add` (`+`) — replaces 259-LOC `check_call_safety`!
     - `if`/`match` branches: `grade_join` (`\/`) via trailing-closure `in_branches`!
     - `while`/`for` loops: `grade_repeat` (`ω·`, scaling any consumption `≥ 1` to `∞`) via `in_loop` — replaces `check_loop_moves`!
     - Scope exit: `min_used >= min_req && max_used <= max_req` — handles `Use<[1,1]>`, `Use<[0,1]>`, and `Copy` in 4 lines!
   - `Access::Write` clears `moved_at` under `path` (re-initializing moved fields automatically, killing `PL_MOVED` & `moved_sub`).
   - 3-variant `enum Origin { Local(u32, FieldPath), Param(u8), Static }` replaces `clo_cap_prov` / `propagate_call_prov`.
2. **One 40-LOC `solve_rvsdg<L: Lattice>` Unifying All 7 IR Fixpoints:**
   - Forward/Backward structured-RVSDG solver (`Gamma`/`Theta`) powering Reachability, Escape, Optimistic GFP Freshness, `sret` Eligibility, Effect Summary, Liveness, and DCE via tiny `impl Lattice` structs.
3. **One Backward Perceus / Drop / `sret` / Live FBIP Rewriter:**
   - Drops at **exact last use** instead of block end, immediately pairing dead heap values with downstream same-size `NK_CONSTRUCT` → `ResourceAction::ReuseToken` (`MEM_REUSE`, turning `fbip=0` into real live zero-alloc reuse!).

---

## Wave 4B: Unified Online `effect Emit` Partial Evaluator + Mini E-Graph + Generic `#[rewrite]` + Clean CLI (`ir_opt` + `check` + `main`)
*Target: `~1,850 → ~650–800 Code LOC` (`−1,050 to −1,200 Code LOC`) + strictly stronger, phase-order-free, user-extensible optimizations!*

1. **Online & Offline Unified `effect Emit` Evaluator (~110 LOC):**
   - `check.glorious` emits through `effect Emit`: `comptime` literally runs `handle { lower_expr(...) } with EvalVM` (killing `try_eval_ct_expr` + `lower_comptime_iter`!), normal lowering runs `handle { partial_eval { lower_expr(...) } } with BuildRVSDG` (redundant nodes never even allocated!), `--eval` runs `eval_region` under `EvalVM` (killing 320-LOC `eval_fn_full`!), and `--dump-ir` runs under a 25-LOC `TextDump` using `comptime` `variants_of` reflection!
2. **Composable Zero-Cost Optimization Domains (`PartialVal` Middleware):**
   - `ConstantAndHeapDomain` (`Known(i64)` + `Cell(u32)`): constant fold, `comptime ALGEBRA_LAWS`, store-to-load forwarding / Mem2Reg, small constant-trip loop unrolling (`k <= 8`).
   - `RangeDomain` (`Range { lo, hi, node }`): interval arithmetic (`x & 255 -> [0, 255]`, loop `i -> [0, n-1]`) → general bounds-check elimination (deletes `iv_unchk`!).
   - `AggregateDomain` (`Aggregate { tag, fields, node }`): **SROA** (`match Some(x)` dissolves completely!) + **indirect closure devirtualization** (`[Known(fn_id), env]` → direct/inlined call!).
   - `effect Residualize`: hash-consed GVN/CSE (10 lines) + automatic outer-region LICM hoisting (8 lines) in optimizer mode; aborts via `effect Fail` in comptime mode (zero `if is_comptime` clutter!).
3. **1-Line `View` Pattern Rules + Mini E-Graph Equality Saturation (~150 LOC):**
   - Clean 1-line `match(view(op, left, right))` + `fixity ===>` rules (strength reduction, reassociation, comparison inversion, FMA fusion, Range BCE, SROA).
   - ~90-LOC per-region E-Graph (Union-Find + Hash-Cons e-classes + `rebuild` + 15-line cost-based extractor) — eliminates phase-ordering forever (`(a * 2) / 2` saturates both `a << 1` and `a`, extracting `a` at cost 0; standalone `a * 2` extracts `a << 1` at cost 1!), with hard saturation caps (max 4–5 iters / 2× nodes) + purity guard.
4. **Zero-Hardcoding Generic `#[rewrite]` Library/User Rules (~70 LOC):**
   - Standard Glorious attribute on any pure function with body `lhs == rhs` (including generic rules like `#[rewrite] fn clone_len<T>(v: &Vec<T>) -> Bool { v.clone().len() == v.len() }` and `#[rewrite] fn map_fusion<A, B, C>(...)`!).
   - Type-checked + **effect-purity checked** (empty effect row `/` + preserves linear/affine parameter multiplicities!), lowered to RVSDG `(lhs_pat ===> rhs_pat)` (preserving base generic `sym_id` so generic rules match specialized calls too!), registered in `module.rewrites`, matched directly by the E-Graph `ematch` loop, and stripped from runtime codegen!
5. **Clean `main.glorious` (`558 → ~280–320 Code LOC`):**
   - `enum Target` + `comptime` CLI flag table + `variants_of<Target>` auto-generated `--help` + `defer` temp-file cleanup.

---

## Intentional Design Trade-Off Recorded
- **Monomorphization stays lazy on `TokenTree` + `Goal` (Wave 3B + 3F)** rather than symbolic `NK_TY` ports in RVSDG, because Glorious allows `fields_of<T>()` and trait-method resolution depending on `T` before lowering — while `PartialVal` handles all **value-level** partial evaluation (constant args, `Some(x)` SROA, closure devirt, loop unrolling, comptime).
