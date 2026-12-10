# Glorious Compiler & Test Suite Makefile
# All default targets are CPU-safe (no GPU execution).

GLORIOUS ?= $(shell command -v glorious2-base 2>/dev/null || echo ./build/bootstrap/glorious2)
LIB      ?= library
OUT      ?= /tmp/glorious-make

.PHONY: help bootstrap check test test-core test-tools test-wasm test-browser test-iroh test-book test-gpu-cpu clean

help:
	@echo "Glorious Makefile targets (CPU-safe):"
	@echo "  make bootstrap     - Gen1 -> Gen2 -> Gen3 self-hosting fixed-point bootstrap"
	@echo "  make check         - Typecheck the compiler itself (glorious2 + gloriousc)"
	@echo "  make test-core     - Bootstrap + Gates 1-6 (formal, C99, LLVM, x86, build, LSP, doc)"
	@echo "  make test-tools    - Diagnostics, hotpatch, comptime, async, intrinsics, SIMD, SoA, bindgen, gpu-inspect"
	@echo "  make test-wasm     - WebAssembly 1.0 + WASI + cross-compilation suites"
	@echo "  make test-browser  - Browser std & WebGPU WGSL host suite"
	@echo "  make test-iroh     - Glorious Iroh & QUIC v1 RFC + live UDP + linear-safety suite"
	@echo "  make test-book     - Build & verify all Glorious Book examples"
	@echo "  make test-gpu-cpu  - CPU-only GPU suites (std::gpu, gpu-diag, gpu-os, gpu-inspect)"
	@echo "  make test          - Run full CPU-only CI suite"
	@echo "  make clean         - Remove temporary build outputs in $(OUT)"

bootstrap:
	@mkdir -p $(OUT)
	ulimit -c 0; nice -n 19 ionice -c 3 $(GLORIOUS) native --library $(LIB) compiler/glorious2.glorious -o $(OUT)/g1 --stats
	ulimit -c 0; nice -n 19 ionice -c 3 $(OUT)/g1 native --library $(LIB) compiler/glorious2.glorious -o $(OUT)/g2 --stats
	ulimit -c 0; nice -n 19 ionice -c 3 $(OUT)/g2 native --library $(LIB) compiler/glorious2.glorious -o $(OUT)/g3 --stats
	$(OUT)/g1 core --library $(LIB) compiler/glorious2.glorious > $(OUT)/g1.core
	$(OUT)/g2 core --library $(LIB) compiler/glorious2.glorious > $(OUT)/g2.core
	cmp $(OUT)/g1.core $(OUT)/g2.core && echo "CORE_IDENTICAL_OK"
	$(OUT)/g2 ir --library $(LIB) compiler/glorious2.glorious -o $(OUT)/g2.bc
	$(OUT)/g3 ir --library $(LIB) compiler/glorious2.glorious -o $(OUT)/g3.bc
	cmp $(OUT)/g2.bc $(OUT)/g3.bc && echo "BC_IDENTICAL_OK"

check:
	$(GLORIOUS) check --library $(LIB) compiler/gloriousc.glorious
	$(GLORIOUS) check --library $(LIB) compiler/glorious2.glorious

test-core:
	SEED=$(GLORIOUS) SKIP_GPU=1 sh ci/stage2-ci.sh
	GLORIOUS=$(GLORIOUS) sh tools/doc/test/run.sh

test-tools:
	GLORIOUS=$(GLORIOUS) sh ci/test-diag.sh
	GLORIOUS=$(GLORIOUS) sh ci/test-hotpatch.sh
	GLORIOUS=$(GLORIOUS) sh ci/test-comptime.sh
	GLORIOUS=$(GLORIOUS) sh ci/test-async.sh
	GLORIOUS=$(GLORIOUS) sh ci/test-intrinsics.sh
	GLORIOUS=$(GLORIOUS) sh ci/test-simd.sh
	GLORIOUS=$(GLORIOUS) sh ci/test-soa.sh
	GLORIOUS=$(GLORIOUS) sh ci/test-bindgen.sh
	GLORIOUS=$(GLORIOUS) sh ci/test-gpu-inspect.sh

test-wasm:
	GLORIOUS=$(GLORIOUS) sh ci/test-wasm.sh
	GLORIOUS=$(GLORIOUS) sh ci/test-cross.sh

test-browser:
	GLORIOUS=$(GLORIOUS) sh ci/test-browser.sh

test-iroh:
	GLORIOUS=$(GLORIOUS) sh packages/iroh/test/run.sh

test-book:
	GLORIOUS=$(GLORIOUS) sh ci/test-book.sh

test-gpu-cpu:
	GLORIOUS=$(GLORIOUS) sh ci/test-gpu-std.sh
	GLORIOUS=$(GLORIOUS) sh ci/test-gpu-diag.sh
	GLORIOUS=$(GLORIOUS) sh ci/test-gpu-os.sh
	GLORIOUS=$(GLORIOUS) sh ci/test-gpu-inspect.sh

test: test-core test-tools test-wasm test-browser test-iroh test-book test-gpu-cpu

clean:
	rm -rf $(OUT)
