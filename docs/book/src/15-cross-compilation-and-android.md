# Chapter 15: Cross-Compilation and Android APKs

Cross-compiling a systems language usually means hunting down sysroots, hand-tuning linker flags, and debugging opaque `crt1.o` errors. Building an Android app usually means writing JNI C wrappers and wrestling Gradle.

Glorious ships **zero-config `--target` cross-compilation** (powered by `clang` + `zig` sysroots/linkers, or Android NDK for Android) and **pure-Glorious multi-ABI fat Android APK builds** (`glorious-build android`), including linear-type-safe Android windowing and asset APIs in `std::android`.

---

## Zero-Config Cross-Compilation (`--target`)

Check which toolchains and targets are ready on your machine at any time:

```bash
glorious-build targets
```

`glorious-build targets` inspects your system for `clang`, `ld.lld`, `zig`, the Android SDK/NDK/build-tools, and `adb`, and lists all 11 supported target triples:

| Target Triple | Format | Linker / Sysroot | Typical Use |
|---|---|---|---|
| `x86_64-linux-gnu` | ELF64 dynamic | `clang` | Standard Linux x86-64 desktop/server |
| `x86_64-linux-musl` | ELF64 **static** | `clang + zig` | Zero-dependency container/scratch binaries |
| `aarch64-linux-gnu` | ELF64 ARM64 dynamic | `clang + zig` | ARM64 Linux servers, Raspberry Pi |
| `aarch64-linux-musl` | ELF64 ARM64 **static** | `clang + zig` | Static AWS Graviton / embedded ARM64 |
| `x86_64-windows-gnu` | PE32+ `.exe` / `.dll` | `clang + zig` | Windows x86-64 from Linux/macOS |
| `aarch64-windows-gnu` | PE32+ ARM64 | `clang + zig` | Windows on ARM64 |
| `aarch64-macos` | Mach-O 64-bit | `clang + zig` | Apple Silicon macOS |
| `x86_64-macos` | Mach-O 64-bit | `clang + zig` | Intel macOS |
| `aarch64-linux-android[API]` | Android ELF64 `.so` | `clang + Android NDK` | Modern ARM64 Android phones/tablets |
| `x86_64-linux-android[API]` | Android ELF64 `.so` | `clang + Android NDK` | Android x86-64 emulators |
| `wasm32-wasi` / `wasm32-unknown-unknown` | WebAssembly 1.0 `.wasm` | Built-in pure-Glorious backend | WASI runtimes, browsers, edge workers |

*(Note: 32-bit `armv7a-linux-androideabi` is explicitly rejected because Stage-2 IR targets 64-bit native architectures.)*

### Building for Any Target in One Command

With `glorious2` directly:

```bash
# Static zero-dependency Linux musl binary (runs inside `FROM scratch` Docker!):
glorious2 native app.glorious --target x86_64-linux-musl -o app-musl

# ARM64 static Linux binary:
glorious2 native app.glorious --target aarch64-linux-musl -o app-arm64

# Windows PE32+ executable right from Linux:
glorious2 native app.glorious --target x86_64-windows-gnu -o app.exe

# Apple Silicon Mach-O binary:
glorious2 native app.glorious --target aarch64-macos -o app-macos
```

Or with `glorious-build` inside a package/workspace:

```bash
glorious-build build --release --target aarch64-linux-musl
# Output: target/aarch64-linux-musl/release/<pkg>
```

Cross-target copies of `libglorious_rt.a` are compiled automatically on first use and cached per target under `GLORIOUS_CACHE_DIR` (`.glorious-cache`), so subsequent cross-builds link in fractions of a second.

---

## Pure-Glorious Android Apps (`std::android` + `glorious-build android`)

Glorious compiles directly to native Android `NativeActivity` shared libraries (`android:hasCode="false"` — **zero Java/Kotlin glue, zero Gradle required**) and packages signed multi-ABI fat APKs (`arm64-v8a` + `x86_64`).

### 1. Initialize and Configure `[android]` in `Glorious.toml`

```bash
glorious-build android init my_game
glorious-build android check
```

Your `Glorious.toml` carries a declarative `[android]` manifest section:

```toml
[package]
name = "my_game"
version = "0.1.0"
entry = "src/main.glorious"

[android]
package = "com.example.mygame"
label = "My Glorious Game"
lib_name = "glorious_app"
min_sdk = 26
target_sdk = 34
version_code = 1
version_name = "0.1.0"
abis = ["arm64-v8a", "x86_64"]
orientation = "landscape"
fullscreen = true
permissions = ["android.permission.INTERNET"]
```

### 2. Linear-Type-Safe Android Programming with `std::android`

When compiling with `--target *-linux-android`, `glorious2` automatically links `-ldl -llog -landroid`. `library/std/android.glorious` brings Glorious's linear types and algebraic effects straight to Android NDK:

- **Effectful Android Logcat (`AndroidLog`):**
  ```glorious
  use std::android::{with_android_log, log_info, log_warn, log_err};

  fn boot_log() {
      with_android_log("MyGame") {
          log_info(String::from("NativeActivity initialized!"))
      }
  }
  ```
- **Linear Framebuffer Locking (`LockedBuffer` is `Use<[1, 1]>`):**
  Calling `window_lock(win)` returns `Result<LockedBuffer, i32>`. Because `LockedBuffer` is **strictly linear**, forgetting to call `window_unlock_and_post(buf)` on an early return is a **compile-time error** — you can never leave a surface permanently deadlocked!
  ```glorious
  use std::android::{
      NativeWindow, LockedBuffer, window_lock, window_unlock_and_post,
      pack_rgba, clear_buffer, fill_rect
  };

  fn render_frame(win: NativeWindow) -> i32 {
      match(window_lock(win)) {
          Ok(mut buf) => {
              clear_buffer(&mut buf, pack_rgba(16u8, 24u8, 36u8, 255u8));
              fill_rect(&mut buf, 40i32, 40i32, 200i32, 120i32, pack_rgba(255u8, 196u8, 0u8, 255u8));
              // MUST consume `buf` linearly:
              window_unlock_and_post(buf)
          },
          Err(code) => code,
      }
  }
  ```
- **Linear Asset Handles (`Asset` is `Use<[1, 1]>`):**
  Opening a bundled file via `AssetManager::open` returns `Option<Asset>`, which *must* be consumed by `asset_close(a)` (or use the safe helper `read_asset_bytes(mgr, filename) -> Result<Vec<u8>, i32>`).
- **SELinux/W^X-Safe Callbacks & Input:**
  `NativeActivity` provides 16 typed callback setters (`set_on_start`, `set_on_resume`, `set_on_window_created`, `set_on_input_queue_created`, ...) backed by `resolve_sym` (`dlopen(RTLD_NOW|RTLD_NOLOAD)` + `dlsym`), plus `Looper`, `InputQueue`, `decode_input_event` (`TouchKind`, `TouchEvent`, `KeyEventData`), and `get_display_config` (DPI, screen dp, orientation).

### 3. Build, Sign, Install, and Run a Fat APK

```bash
# Build & sign multi-ABI APK (arm64-v8a + x86_64):
glorious-build android build --release
# Output: target/android/release/com.example.mygame.apk

# Install & launch on a connected device/emulator via adb:
glorious-build android install --release
glorious-build android run --release
```

Under the hood, `packages/tools/android/build-apk.sh` runs the complete production packaging pipeline:
1. Compiles each ABI in `abis` via `glorious2 native ENTRY --target <arch>-linux-android<target_sdk> --shared -o lib/<abi>/lib<lib_name>.so`.
2. Generates `AndroidManifest.xml` (`android.app.NativeActivity`, `android:hasCode="false"`).
3. Runs `aapt2 compile` and `aapt2 link`.
4. Stores uncompressed `.so` payloads with `zip -0` and page-aligns them with `zipalign -f -p 4` (required by modern Android for direct `mmap` loading).
5. Signs with `apksigner sign` (auto-creating `~/.android/debug.keystore` for debug builds or using your `[android] keystore` / `--keystore` for release) and verifies with `apksigner verify`.

---

## Common Pitfalls

1. **Missing `zig` for non-native Linux/Windows/macOS cross targets.** Install `zig` on your `PATH` (or set `GLORIOUS_ZIG=/path/to/zig`) so `glorious2` can cross-link musl, Windows PE, and macOS Mach-O binaries without manually downloading sysroots.
2. **Forgetting `min_sdk >= 21`.** `glorious-build` validates that `[android] min_sdk` is at least `21` (default `26`), the first Android API level with 64-bit ABI support.
3. **Leaving a `LockedBuffer` or `Asset` unconsumed.** Both are `Use<[1, 1]>`; always finish them with `window_unlock_and_post` and `asset_close`.

Next, Chapter 16 explores one of Glorious's most radical systems features: **zero-overhead live binary hotpatching on normal running binaries**.
