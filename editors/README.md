# Editor Support for Glorious

`glorious-lsp` provides fast, in-process language intelligence for `.glorious` files:

- **Instant in-process diagnostics** with error codes (`E0101`, `E0201`, `E0202`, `E0301`, ...), help hints, and related spans — zero scratch files written to your project.
- **Multi-package `Glorious.toml` + `Glorious.lock` support** across local path dependencies, cached git dependencies (including monorepo `subdir`), and registry dependencies.
- **Glorious-native hover cards** showing full type signatures, effect rows (`/ {Console}`, `/ {}` pure, `/ E`), ownership/linearity multiplicity (`Use<[1, 1]>` linear, `Use<[0, 1]>` affine/`Drop`, `Use<[0, *]>` copy), and doc comments.
- **Inlay hints** for inferred `let` bindings, closure parameters, and effect rows.
- **Navigation, refactoring, formatting, and quick fixes** (go-to-definition, type-definition, cross-package references, rename, completion with auto-import, signature help, semantic tokens, and `glorious-fmt` formatting).

---

## Building `glorious-lsp`

If you installed Glorious via `install.sh` / `install.ps1`, `glorious-lsp` is already in `~/.glorious/bin/` (or `%USERPROFILE%\.glorious\bin\`).

To build from source in this repository:

```sh
sh packages/tools/build/tool.sh packages/tools/lsp lsp build/bootstrap/glorious-lsp
```

---

## VS Code (`editors/vscode/`)

### One-command install (prebuilt `.vsix`)

```sh
gloriousup install-vscode
```

Or download `glorious-vscode.vsix` from GitHub Releases and run:

```sh
code --install-extension glorious-vscode.vsix
```

### Package `.vsix` from source (zero npm dependencies)

```sh
sh editors/vscode/package-vsix.sh -o glorious-vscode.vsix
code --install-extension glorious-vscode.vsix
```

### Settings

| Setting | Default | Description |
| --- | --- | --- |
| `glorious.lsp.path` | `""` | Path to `glorious-lsp`. Auto-discovers from `PATH`, `$GLORIOUS_HOME/bin`, `~/.glorious/bin`, or `<workspace>/build/bootstrap/glorious-lsp`. |
| `glorious.libraryPath` | `""` | Optional override for `GLORIOUS_LIBRARY`. |
| `glorious.inlayHints.enable` | `true` | Toggle inferred type and effect row inlay hints. |

Use **Command Palette → `Glorious: Restart Language Server`** after updating `Glorious.toml` or rebuilding `glorious-lsp`.

---

## Neovim

### Neovim 0.11+ (`vim.lsp.config`)

Add to your `init.lua`:

```lua
vim.filetype.add({
  extension = {
    glorious = "glorious",
  },
})

vim.lsp.config("glorious", {
  cmd = { "glorious-lsp" },
  filetypes = { "glorious" },
  root_markers = { "Glorious.toml", ".git" },
  -- Optional: set GLORIOUS_LIBRARY if not auto-detected
  -- cmd_env = { GLORIOUS_LIBRARY = vim.fn.expand("~/.glorious/library") },
})

vim.lsp.enable("glorious")
```

### Legacy `nvim-lspconfig` (Neovim 0.9 / 0.10)

```lua
vim.filetype.add({
  extension = {
    glorious = "glorious",
  },
})

local lspconfig = require("lspconfig")
local configs = require("lspconfig.configs")

if not configs.glorious then
  configs.glorious = {
    default_config = {
      cmd = { "glorious-lsp" },
      filetypes = { "glorious" },
      root_dir = lspconfig.util.root_pattern("Glorious.toml", ".git"),
      single_file_support = true,
    },
  }
end

lspconfig.glorious.setup({})
```

---

## Zed

Add a custom language server entry in your Zed `settings.json` (`~/.config/zed/settings.json`):

```json
{
  "lsp": {
    "glorious-lsp": {
      "binary": {
        "path": "glorious-lsp",
        "arguments": []
      }
    }
  },
  "languages": {
    "Glorious": {
      "language_servers": ["glorious-lsp"],
      "tab_size": 4,
      "format_on_save": "on"
    }
  }
}
```

---

## Advanced Environment Variables

- `GLORIOUS_LIBRARY`: Path to Glorious's standard library directory (`library/`). Auto-detected relative to `glorious-lsp` or installed share directories if unset.
- `GLORIOUS_HOME`: Cache root for git and registry dependencies (defaults to `~/.glorious`).
- `GLORIOUS_LSP_STAGE1=1`: Opt-in legacy external-compiler diagnostic pass (off by default; the in-process `front` engine is used directly).
