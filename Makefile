# Glorious Compiler & Test Suite Makefile
# All default targets are CPU-safe (no GPU execution).

GLORIOUS ?= $(shell command -v glorious2-base 2>/dev/null || echo ./build/bootstrap/glorious2)
LIB      ?= library
RT       ?= compiler/runtime/libglorious_rt.a
OUT      ?= /tmp/glorious-make

.PHONY: help hooks bootstrap bootstrap-c99 proofs check sweep lint-all test ci test-core test-tools test-wasm test-browser test-iroh test-book test-gpu-cpu test-fmt test-conformance clean

help:
	@echo "Glorious Makefile targets (CPU-safe):"
	@echo "  make hooks            - Install versioned git pre-push hook (repo-wide lint/fmt + compile sweep + shellcheck)"
	@echo "  make bootstrap        - Gen1 -> Gen2 -> Gen3 self-hosting fixed-point bootstrap"
	@echo "  make bootstrap-c99    - Zero-Lean C99 bootstrap from pinned seed"
	@echo "  make proofs           - Verify Lean 4 Core soundness proofs (compiler/proofs)"
	@echo "  make check            - Typecheck the compiler itself (glorious2 + gloriousc)"
	@echo "  make sweep            - Repo-wide CPU-only compile sweep across all 289 demos, book, site, packages & tools"
	@echo "  make lint-all         - Repo-wide glorious-lint (--deny-warnings) + glorious-fmt --check on all .glorious files"
	@echo "  make test-core        - Bootstrap + Gates 1-6 (formal, C99, LLVM, x86, build, LSP, doc, doccheck)"
	@echo "  make test-tools       - Diagnostics, hotpatch, comptime, async, intrinsics, SIMD, SoA, bindgen, debug, prelude, audits"
	@echo "  make test-wasm        - WebAssembly 1.0 + WASI + cross-compilation + Windows cross suites"
	@echo "  make test-browser     - Browser std & WebGPU WGSL host suite"
	@echo "  make test-iroh        - Glorious Iroh & QUIC v1 RFC + live UDP + linear-safety suite"
	@echo "  make test-book        - Build & verify all Glorious Book examples"
	@echo "  make test-gpu-cpu     - CPU-only GPU suites (std::gpu, gpu-diag, gpu-os, gpu-inspect; SKIP_GPU=1)"
	@echo "  make test-fmt         - Formatter idempotence & semantic-preservation check (fmtcheck.sh)"
	@echo "  make test-conformance - Spec conformance suite (876 cases in tests/conformance/)"
	@echo "  make test / make ci   - Run full CPU-only CI suite"
	@echo "  make clean            - Remove temporary build outputs in $(OUT)"

hooks:
	git config core.hooksPath tests/ci/hooks
	@echo "Installed git pre-push hook -> tests/ci/hooks/pre-push (bypass with: git push --no-verify)"

bootstrap:
	@mkdir -p $(OUT)
	ulimit -c 0; GLORIOUS_RT=$(RT) nice -n 19 ionice -c 3 $(GLORIOUS) native --library $(LIB) compiler/glorious2.glorious -o $(OUT)/g1 --stats
	ulimit -c 0; GLORIOUS_RT=$(RT) nice -n 19 ionice -c 3 $(OUT)/g1 native --library $(LIB) compiler/glorious2.glorious -o $(OUT)/g2 --stats
	ulimit -c 0; GLORIOUS_RT=$(RT) nice -n 19 ionice -c 3 $(OUT)/g2 native --library $(LIB) compiler/glorious2.glorious -o $(OUT)/g3 --stats
	$(OUT)/g1 core --library $(LIB) compiler/glorious2.glorious > $(OUT)/g1.core
	$(OUT)/g2 core --library $(LIB) compiler/glorious2.glorious > $(OUT)/g2.core
	cmp $(OUT)/g1.core $(OUT)/g2.core && echo "CORE_IDENTICAL_OK"
	$(OUT)/g2 ir --library $(LIB) compiler/glorious2.glorious -o $(OUT)/g2.bc
	$(OUT)/g3 ir --library $(LIB) compiler/glorious2.glorious -o $(OUT)/g3.bc
	cmp $(OUT)/g2.bc $(OUT)/g3.bc && echo "BC_IDENTICAL_OK"

bootstrap-c99:
	ulimit -c 0; nice -n 19 ionice -c 3 sh compiler/bootstrap/bootstrap.sh build/bootstrap

proofs:
	cd compiler/proofs && lake build -R

check:
	$(GLORIOUS) check --library $(LIB) compiler/gloriousc.glorious
	$(GLORIOUS) check --library $(LIB) compiler/glorious2.glorious

sweep:
	GLORIOUS=$(GLORIOUS) GLORIOUS_LIBRARY=$(LIB) GLORIOUS_RT=$(RT) bash tests/ci/test-repo-sweep.sh

lint-all:
	GLORIOUS=$(GLORIOUS) GLORIOUS_LIBRARY=$(LIB) GLORIOUS_RT=$(RT) bash tests/ci/pr-lint-fmt.sh --all

test-core:
	SEED=$(GLORIOUS) GLORIOUS_RT=$(RT) SKIP_GPU=1 sh tests/ci/stage2-ci.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh packages/tools/doc/test/run.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/doccheck.sh

test-tools:
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-diag.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-hotpatch.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-comptime.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-async.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-intrinsics.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-simd.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-soa.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-bindgen.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-debug.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-prelude-polish.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-audit-stdlib.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-audit-compiler.sh

test-wasm:
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-wasm.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-cross.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-win-cross.sh

test-browser:
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh tests/ci/test-browser.sh

test-iroh:
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) sh packages/iroh/test/run.sh

test-book:
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) SKIP_GPU=1 sh tests/ci/test-book.sh

test-gpu-cpu:
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) SKIP_GPU=1 sh tests/ci/test-gpu-std.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) SKIP_GPU=1 sh tests/ci/test-gpu-diag.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) SKIP_GPU=1 sh tests/ci/test-gpu-os.sh
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) SKIP_GPU=1 sh tests/ci/test-gpu-inspect.sh

test-fmt:
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) SAMPLE=10 TESTS=/nonexistent sh packages/tools/fmt/fmtcheck.sh

test-conformance:
	GLORIOUS=$(GLORIOUS) GLORIOUS_RT=$(RT) bash tests/conformance/run.sh

test: sweep lint-all test-core test-tools test-wasm test-browser test-iroh test-book test-gpu-cpu

ci: test

clean:
	rm -rf $(OUT)
