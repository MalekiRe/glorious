"use strict";

const cp = require("child_process");
const fs = require("fs");
const os = require("os");
const path = require("path");
const vscode = require("vscode");

const DOCUMENT_SELECTOR = [
  { scheme: "file", language: "glorious" },
  { scheme: "untitled", language: "glorious" },
];

const SEMANTIC_TOKEN_TYPES = [
  "keyword",
  "comment",
  "string",
  "number",
  "operator",
  "variable",
  "function",
  "type",
  "namespace",
  "typeParameter",
  "parameter",
  "enumMember",
  "property",
  "method",
  "decorator",
];

let client = null;
let outputChannel = null;
let diagnostics = null;
let providerDisposables = [];

function expandHome(raw) {
  if (!raw) {
    return raw;
  }
  if (raw === "~") {
    return os.homedir();
  }
  if (raw.startsWith("~/") || raw.startsWith("~\\")) {
    return path.join(os.homedir(), raw.slice(2));
  }
  return raw;
}

function isExecutableFile(candidate) {
  try {
    const stat = fs.statSync(candidate);
    if (!stat.isFile()) {
      return false;
    }
    if (process.platform === "win32") {
      return true;
    }
    fs.accessSync(candidate, fs.constants.X_OK);
    return true;
  } catch {
    return false;
  }
}

function findOnPath(exeName) {
  const pathEnv = process.env.PATH || "";
  const sep = process.platform === "win32" ? ";" : ":";
  for (const dir of pathEnv.split(sep)) {
    if (!dir) {
      continue;
    }
    const candidate = path.join(dir, exeName);
    if (isExecutableFile(candidate)) {
      return candidate;
    }
  }
  return undefined;
}

function resolveServerPath(config) {
  const exeName = process.platform === "win32" ? "glorious-lsp.exe" : "glorious-lsp";

  const configured = expandHome((config.get("lsp.path") || "").trim());
  if (configured.length > 0) {
    return configured;
  }

  const onPath = findOnPath(exeName);
  if (onPath) {
    return onPath;
  }

  const gloriousHome = process.env.GLORIOUS_HOME
    ? expandHome(process.env.GLORIOUS_HOME)
    : path.join(os.homedir(), ".glorious");
  const homeCandidate = path.join(gloriousHome, "bin", exeName);
  if (isExecutableFile(homeCandidate)) {
    return homeCandidate;
  }

  const folders = vscode.workspace.workspaceFolders || [];
  for (const folder of folders) {
    const wsCandidate = path.join(folder.uri.fsPath, "build", "bootstrap", exeName);
    if (isExecutableFile(wsCandidate)) {
      return wsCandidate;
    }
  }

  return undefined;
}

function toLspPos(pos) {
  return { line: pos.line, character: pos.character };
}

function toLspRange(range) {
  return { start: toLspPos(range.start), end: toLspPos(range.end) };
}

function fromLspPos(pos) {
  return new vscode.Position(pos.line || 0, pos.character || 0);
}

function fromLspRange(range) {
  if (!range || !range.start || !range.end) {
    return new vscode.Range(0, 0, 0, 0);
  }
  return new vscode.Range(fromLspPos(range.start), fromLspPos(range.end));
}

function fromLspLocation(loc) {
  if (!loc) {
    return null;
  }
  if (loc.targetUri) {
    const range = fromLspRange(loc.targetSelectionRange || loc.targetRange);
    return new vscode.Location(vscode.Uri.parse(loc.targetUri), range);
  }
  if (loc.uri && loc.range) {
    return new vscode.Location(vscode.Uri.parse(loc.uri), fromLspRange(loc.range));
  }
  return null;
}

function fromLspLocations(res) {
  if (!res) {
    return [];
  }
  const arr = Array.isArray(res) ? res : [res];
  return arr.map(fromLspLocation).filter(Boolean);
}

function fromLspSeverity(sev) {
  switch (sev) {
    case 1:
      return vscode.DiagnosticSeverity.Error;
    case 2:
      return vscode.DiagnosticSeverity.Warning;
    case 3:
      return vscode.DiagnosticSeverity.Information;
    case 4:
      return vscode.DiagnosticSeverity.Hint;
    default:
      return vscode.DiagnosticSeverity.Error;
  }
}

function fromLspTextEdit(edit) {
  return new vscode.TextEdit(fromLspRange(edit.range), edit.newText || "");
}

function fromLspWorkspaceEdit(we) {
  const out = new vscode.WorkspaceEdit();
  if (!we) {
    return out;
  }
  if (we.changes) {
    for (const [uriStr, edits] of Object.entries(we.changes)) {
      const uri = vscode.Uri.parse(uriStr);
      for (const e of edits || []) {
        out.replace(uri, fromLspRange(e.range), e.newText || "");
      }
    }
  }
  if (Array.isArray(we.documentChanges)) {
    for (const dc of we.documentChanges) {
      if (dc && dc.textDocument && Array.isArray(dc.edits)) {
        const uri = vscode.Uri.parse(dc.textDocument.uri);
        for (const e of dc.edits) {
          out.replace(uri, fromLspRange(e.range), e.newText || "");
        }
      }
    }
  }
  return out;
}

function fromLspMarkup(val) {
  if (!val) {
    return "";
  }
  if (typeof val === "string") {
    const md = new vscode.MarkdownString(val);
    md.isTrusted = false;
    return md;
  }
  if (val.kind === "markdown" || typeof val.value === "string") {
    const md = new vscode.MarkdownString(val.value || "");
    md.isTrusted = false;
    return md;
  }
  return "";
}

function fromLspSymbolKind(kind) {
  const idx = (typeof kind === "number" ? kind : 13) - 1;
  return idx >= 0 ? idx : vscode.SymbolKind.Variable;
}

function fromLspDocumentSymbol(sym) {
  const ds = new vscode.DocumentSymbol(
    sym.name || "",
    sym.detail || "",
    fromLspSymbolKind(sym.kind),
    fromLspRange(sym.range),
    fromLspRange(sym.selectionRange || sym.range)
  );
  if (Array.isArray(sym.children)) {
    ds.children = sym.children.map(fromLspDocumentSymbol);
  }
  return ds;
}

function fromLspCompletionKind(kind) {
  if (typeof kind === "number" && kind >= 1) {
    return kind - 1;
  }
  return vscode.CompletionItemKind.Text;
}

class StdioLspClient {
  constructor(command, env, outChannel, diagCollection) {
    this.command = command;
    this.env = env;
    this.outChannel = outChannel;
    this.diagCollection = diagCollection;
    this.proc = null;
    this.nextId = 1;
    this.pending = new Map();
    this.buffer = Buffer.alloc(0);
    this.ready = false;
    this.disposed = false;
    this.capabilities = {};
  }

  async start() {
    const folders = vscode.workspace.workspaceFolders || [];
    const cwd = folders.length > 0 ? folders[0].uri.fsPath : undefined;
    this.proc = cp.spawn(this.command, [], {
      cwd,
      env: this.env,
      stdio: ["pipe", "pipe", "pipe"],
    });

    this.proc.stdout.on("data", (chunk) => this._onData(chunk));
    this.proc.stderr.on("data", (chunk) => {
      this.outChannel.append(chunk.toString("utf8"));
    });
    this.proc.on("error", (err) => {
      this.outChannel.appendLine(`[glorious-lsp] process error: ${err.message}`);
      this._rejectAll(err);
    });
    this.proc.on("exit", (code, signal) => {
      this.ready = false;
      this.outChannel.appendLine(`[glorious-lsp] exited (code=${code}, signal=${signal})`);
      this._rejectAll(new Error(`glorious-lsp exited (${code || signal})`));
    });

    const rootUri = folders.length > 0 ? folders[0].uri.toString() : null;
    const initParams = {
      processId: process.pid,
      rootUri,
      workspaceFolders: folders.map((f) => ({ uri: f.uri.toString(), name: f.name })),
      capabilities: {
        textDocument: {
          synchronization: { didSave: true },
          hover: { contentFormat: ["markdown", "plaintext"] },
          completion: { completionItem: { snippetSupport: false } },
          publishDiagnostics: { relatedInformation: true },
        },
      },
    };

    const res = await this.request("initialize", initParams);
    this.capabilities = (res && res.capabilities) || {};
    this.notify("initialized", {});
    this.ready = true;

    for (const doc of vscode.workspace.textDocuments) {
      if (doc.languageId === "glorious") {
        this.didOpen(doc);
      }
    }
  }

  _rejectAll(err) {
    for (const [, entry] of this.pending) {
      entry.reject(err);
    }
    this.pending.clear();
  }

  _sendMessage(obj) {
    if (!this.proc || !this.proc.stdin || this.proc.stdin.destroyed) {
      return;
    }
    const body = Buffer.from(JSON.stringify(obj), "utf8");
    const header = Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, "ascii");
    this.proc.stdin.write(Buffer.concat([header, body]));
  }

  request(method, params) {
    return new Promise((resolve, reject) => {
      if (!this.proc || this.disposed) {
        reject(new Error("glorious-lsp is not running"));
        return;
      }
      const id = this.nextId++;
      this.pending.set(id, { resolve, reject, method });
      this._sendMessage({ jsonrpc: "2.0", id, method, params });
    });
  }

  notify(method, params) {
    if (!this.proc || this.disposed) {
      return;
    }
    this._sendMessage({ jsonrpc: "2.0", method, params });
  }

  didOpen(doc) {
    this.notify("textDocument/didOpen", {
      textDocument: {
        uri: doc.uri.toString(),
        languageId: doc.languageId,
        version: doc.version,
        text: doc.getText(),
      },
    });
  }

  didChange(doc) {
    this.notify("textDocument/didChange", {
      textDocument: {
        uri: doc.uri.toString(),
        version: doc.version,
      },
      contentChanges: [{ text: doc.getText() }],
    });
  }

  didSave(doc) {
    this.notify("textDocument/didSave", {
      textDocument: { uri: doc.uri.toString() },
      text: doc.getText(),
    });
  }

  didClose(doc) {
    this.notify("textDocument/didClose", {
      textDocument: { uri: doc.uri.toString() },
    });
    this.diagCollection.delete(doc.uri);
  }

  _onData(chunk) {
    this.buffer = Buffer.concat([this.buffer, chunk]);
    while (true) {
      const headerEnd = this.buffer.indexOf("\r\n\r\n");
      if (headerEnd === -1) {
        break;
      }
      const headerText = this.buffer.slice(0, headerEnd).toString("ascii");
      const match = /Content-Length:\s*(\d+)/i.exec(headerText);
      if (!match) {
        this.buffer = this.buffer.slice(headerEnd + 4);
        continue;
      }
      const contentLength = parseInt(match[1], 10);
      const bodyStart = headerEnd + 4;
      if (this.buffer.length < bodyStart + contentLength) {
        break;
      }
      const bodyBuf = this.buffer.slice(bodyStart, bodyStart + contentLength);
      this.buffer = this.buffer.slice(bodyStart + contentLength);
      try {
        const msg = JSON.parse(bodyBuf.toString("utf8"));
        this._handleMessage(msg);
      } catch (err) {
        this.outChannel.appendLine(`[glorious-lsp] JSON parse error: ${err.message}`);
      }
    }
  }

  _handleMessage(msg) {
    if (typeof msg.id !== "undefined" && !msg.method) {
      const entry = this.pending.get(msg.id);
      if (entry) {
        this.pending.delete(msg.id);
        if (msg.error) {
          entry.reject(new Error(msg.error.message || `LSP error ${msg.error.code}`));
        } else {
          entry.resolve(msg.result);
        }
      }
      return;
    }

    if (msg.method === "textDocument/publishDiagnostics" && msg.params) {
      const uri = vscode.Uri.parse(msg.params.uri);
      const list = (msg.params.diagnostics || []).map((d) => {
        const diag = new vscode.Diagnostic(
          fromLspRange(d.range),
          d.message || "",
          fromLspSeverity(d.severity)
        );
        if (d.code !== undefined) {
          diag.code = d.code;
        }
        if (d.source) {
          diag.source = d.source;
        }
        if (Array.isArray(d.relatedInformation)) {
          diag.relatedInformation = d.relatedInformation
            .map((ri) => {
              const loc = fromLspLocation(ri.location);
              return loc ? new vscode.DiagnosticRelatedInformation(loc, ri.message || "") : null;
            })
            .filter(Boolean);
        }
        return diag;
      });
      this.diagCollection.set(uri, list);
    } else if (msg.method === "window/logMessage" && msg.params) {
      this.outChannel.appendLine(`[glorious-lsp] ${msg.params.message || ""}`);
    }
  }

  async stop() {
    this.disposed = true;
    this.ready = false;
    if (this.proc) {
      try {
        await Promise.race([
          this.request("shutdown", null),
          new Promise((resolve) => setTimeout(resolve, 1000)),
        ]);
      } catch {
        // Ignore shutdown timeout/error.
      }
      try {
        this.notify("exit", null);
      } catch {
        // Ignore exit write error.
      }
      try {
        this.proc.kill();
      } catch {
        // Ignore kill error.
      }
      this.proc = null;
    }
    this._rejectAll(new Error("glorious-lsp stopped"));
  }
}

function safeRequest(method, params) {
  if (!client || !client.ready) {
    return Promise.resolve(null);
  }
  return client.request(method, params).catch((err) => {
    outputChannel?.appendLine(`[glorious-lsp] ${method} failed: ${err.message}`);
    return null;
  });
}

function registerLanguageFeatures(context) {
  for (const d of providerDisposables) {
    d.dispose();
  }
  providerDisposables = [];

  const track = (d) => {
    providerDisposables.push(d);
    context.subscriptions.push(d);
  };

  track(
    vscode.workspace.onDidOpenTextDocument((doc) => {
      if (doc.languageId === "glorious" && client && client.ready) {
        client.didOpen(doc);
      }
    })
  );

  track(
    vscode.workspace.onDidChangeTextDocument((e) => {
      if (e.document.languageId === "glorious" && client && client.ready) {
        client.didChange(e.document);
      }
    })
  );

  track(
    vscode.workspace.onDidSaveTextDocument((doc) => {
      if (doc.languageId === "glorious" && client && client.ready) {
        client.didSave(doc);
      }
    })
  );

  track(
    vscode.workspace.onDidCloseTextDocument((doc) => {
      if (doc.languageId === "glorious" && client && client.ready) {
        client.didClose(doc);
      }
    })
  );

  track(
    vscode.languages.registerHoverProvider(DOCUMENT_SELECTOR, {
      async provideHover(doc, pos) {
        const res = await safeRequest("textDocument/hover", {
          textDocument: { uri: doc.uri.toString() },
          position: toLspPos(pos),
        });
        if (!res || !res.contents) {
          return null;
        }
        const contents = Array.isArray(res.contents)
          ? res.contents.map(fromLspMarkup)
          : [fromLspMarkup(res.contents)];
        return new vscode.Hover(contents, res.range ? fromLspRange(res.range) : undefined);
      },
    })
  );

  track(
    vscode.languages.registerDefinitionProvider(DOCUMENT_SELECTOR, {
      async provideDefinition(doc, pos) {
        const res = await safeRequest("textDocument/definition", {
          textDocument: { uri: doc.uri.toString() },
          position: toLspPos(pos),
        });
        return fromLspLocations(res);
      },
    })
  );

  track(
    vscode.languages.registerTypeDefinitionProvider(DOCUMENT_SELECTOR, {
      async provideTypeDefinition(doc, pos) {
        const res = await safeRequest("textDocument/typeDefinition", {
          textDocument: { uri: doc.uri.toString() },
          position: toLspPos(pos),
        });
        return fromLspLocations(res);
      },
    })
  );

  track(
    vscode.languages.registerReferenceProvider(DOCUMENT_SELECTOR, {
      async provideReferences(doc, pos, ctx) {
        const res = await safeRequest("textDocument/references", {
          textDocument: { uri: doc.uri.toString() },
          position: toLspPos(pos),
          context: { includeDeclaration: Boolean(ctx.includeDeclaration) },
        });
        return fromLspLocations(res);
      },
    })
  );

  track(
    vscode.languages.registerCompletionItemProvider(
      DOCUMENT_SELECTOR,
      {
        async provideCompletionItems(doc, pos) {
          const res = await safeRequest("textDocument/completion", {
            textDocument: { uri: doc.uri.toString() },
            position: toLspPos(pos),
          });
          const rawItems = Array.isArray(res) ? res : (res && res.items) || [];
          return rawItems.map((it) => {
            const item = new vscode.CompletionItem(it.label, fromLspCompletionKind(it.kind));
            if (it.detail) {
              item.detail = it.detail;
            }
            if (it.documentation) {
              item.documentation = fromLspMarkup(it.documentation);
            }
            if (it.insertText) {
              item.insertText = it.insertText;
            }
            if (Array.isArray(it.additionalTextEdits)) {
              item.additionalTextEdits = it.additionalTextEdits.map(fromLspTextEdit);
            }
            return item;
          });
        },
      },
      ".",
      ":",
      "[",
      "("
    )
  );

  track(
    vscode.languages.registerSignatureHelpProvider(
      DOCUMENT_SELECTOR,
      {
        async provideSignatureHelp(doc, pos) {
          const res = await safeRequest("textDocument/signatureHelp", {
            textDocument: { uri: doc.uri.toString() },
            position: toLspPos(pos),
          });
          if (!res || !Array.isArray(res.signatures) || res.signatures.length === 0) {
            return null;
          }
          const help = new vscode.SignatureHelp();
          help.activeSignature = res.activeSignature || 0;
          help.activeParameter = res.activeParameter || 0;
          help.signatures = res.signatures.map((s) => {
            const info = new vscode.SignatureInformation(s.label, fromLspMarkup(s.documentation));
            info.parameters = (s.parameters || []).map(
              (p) => new vscode.ParameterInformation(p.label, fromLspMarkup(p.documentation))
            );
            return info;
          });
          return help;
        },
      },
      "(",
      ","
    )
  );

  track(
    vscode.languages.registerInlayHintsProvider(DOCUMENT_SELECTOR, {
      async provideInlayHints(doc, range) {
        const enabled = vscode.workspace
          .getConfiguration("glorious", doc.uri)
          .get("inlayHints.enable", true);
        if (!enabled) {
          return [];
        }
        const res = await safeRequest("textDocument/inlayHint", {
          textDocument: { uri: doc.uri.toString() },
          range: toLspRange(range),
        });
        if (!Array.isArray(res)) {
          return [];
        }
        return res.map((h) => {
          const label =
            typeof h.label === "string"
              ? h.label
              : Array.isArray(h.label)
                ? h.label.map((p) => p.value || "").join("")
                : "";
          const kind =
            h.kind === 1
              ? vscode.InlayHintKind.Type
              : h.kind === 2
                ? vscode.InlayHintKind.Parameter
                : undefined;
          const hint = new vscode.InlayHint(fromLspPos(h.position), label, kind);
          hint.paddingLeft = Boolean(h.paddingLeft);
          hint.paddingRight = Boolean(h.paddingRight);
          return hint;
        });
      },
    })
  );

  track(
    vscode.languages.registerDocumentFormattingEditProvider(DOCUMENT_SELECTOR, {
      async provideDocumentFormattingEdits(doc, options) {
        const res = await safeRequest("textDocument/formatting", {
          textDocument: { uri: doc.uri.toString() },
          options: { tabSize: options.tabSize, insertSpaces: options.insertSpaces },
        });
        return Array.isArray(res) ? res.map(fromLspTextEdit) : [];
      },
    })
  );

  track(
    vscode.languages.registerDocumentRangeFormattingEditProvider(DOCUMENT_SELECTOR, {
      async provideDocumentRangeFormattingEdits(doc, range, options) {
        const res = await safeRequest("textDocument/rangeFormatting", {
          textDocument: { uri: doc.uri.toString() },
          range: toLspRange(range),
          options: { tabSize: options.tabSize, insertSpaces: options.insertSpaces },
        });
        return Array.isArray(res) ? res.map(fromLspTextEdit) : [];
      },
    })
  );

  track(
    vscode.languages.registerCodeActionsProvider(DOCUMENT_SELECTOR, {
      async provideCodeActions(doc, range, ctx) {
        const res = await safeRequest("textDocument/codeAction", {
          textDocument: { uri: doc.uri.toString() },
          range: toLspRange(range),
          context: {
            diagnostics: (ctx.diagnostics || []).map((d) => ({
              range: toLspRange(d.range),
              message: d.message,
              code: d.code,
              source: d.source,
            })),
          },
        });
        if (!Array.isArray(res)) {
          return [];
        }
        return res.map((a) => {
          const action = new vscode.CodeAction(
            a.title || "Apply fix",
            vscode.CodeActionKind.QuickFix
          );
          if (a.edit) {
            action.edit = fromLspWorkspaceEdit(a.edit);
          }
          action.isPreferred = Boolean(a.isPreferred);
          return action;
        });
      },
    })
  );

  track(
    vscode.languages.registerDocumentSymbolProvider(DOCUMENT_SELECTOR, {
      async provideDocumentSymbols(doc) {
        const res = await safeRequest("textDocument/documentSymbol", {
          textDocument: { uri: doc.uri.toString() },
        });
        if (!Array.isArray(res)) {
          return [];
        }
        return res.map((s) =>
          s.location
            ? new vscode.SymbolInformation(
                s.name || "",
                fromLspSymbolKind(s.kind),
                s.containerName || "",
                fromLspLocation(s.location)
              )
            : fromLspDocumentSymbol(s)
        );
      },
    })
  );

  track(
    vscode.languages.registerWorkspaceSymbolProvider({
      async provideWorkspaceSymbols(query) {
        const res = await safeRequest("workspace/symbol", { query: query || "" });
        if (!Array.isArray(res)) {
          return [];
        }
        return res
          .map((s) => {
            const loc = fromLspLocation(s.location);
            return loc
              ? new vscode.SymbolInformation(
                  s.name || "",
                  fromLspSymbolKind(s.kind),
                  s.containerName || "",
                  loc
                )
              : null;
          })
          .filter(Boolean);
      },
    })
  );

  track(
    vscode.languages.registerRenameProvider(DOCUMENT_SELECTOR, {
      async prepareRename(doc, pos) {
        const res = await safeRequest("textDocument/prepareRename", {
          textDocument: { uri: doc.uri.toString() },
          position: toLspPos(pos),
        });
        if (!res) {
          return undefined;
        }
        if (res.range) {
          return { range: fromLspRange(res.range), placeholder: res.placeholder || "" };
        }
        return fromLspRange(res);
      },
      async provideRenameEdits(doc, pos, newName) {
        const res = await safeRequest("textDocument/rename", {
          textDocument: { uri: doc.uri.toString() },
          position: toLspPos(pos),
          newName,
        });
        return fromLspWorkspaceEdit(res);
      },
    })
  );

  track(
    vscode.languages.registerFoldingRangeProvider(DOCUMENT_SELECTOR, {
      async provideFoldingRanges(doc) {
        const res = await safeRequest("textDocument/foldingRange", {
          textDocument: { uri: doc.uri.toString() },
        });
        if (!Array.isArray(res)) {
          return [];
        }
        return res.map((r) => new vscode.FoldingRange(r.startLine, r.endLine));
      },
    })
  );

  track(
    vscode.languages.registerDocumentHighlightProvider(DOCUMENT_SELECTOR, {
      async provideDocumentHighlights(doc, pos) {
        const res = await safeRequest("textDocument/documentHighlight", {
          textDocument: { uri: doc.uri.toString() },
          position: toLspPos(pos),
        });
        if (!Array.isArray(res)) {
          return [];
        }
        return res.map((h) => new vscode.DocumentHighlight(fromLspRange(h.range)));
      },
    })
  );

  const legend = new vscode.SemanticTokensLegend(SEMANTIC_TOKEN_TYPES, []);
  track(
    vscode.languages.registerDocumentSemanticTokensProvider(
      DOCUMENT_SELECTOR,
      {
        async provideDocumentSemanticTokens(doc) {
          const res = await safeRequest("textDocument/semanticTokens/full", {
            textDocument: { uri: doc.uri.toString() },
          });
          if (!res || !Array.isArray(res.data)) {
            return new vscode.SemanticTokens(new Uint32Array(0));
          }
          return new vscode.SemanticTokens(new Uint32Array(res.data));
        },
      },
      legend
    )
  );
}

async function startClient(context) {
  const config = vscode.workspace.getConfiguration("glorious");
  const serverPath = resolveServerPath(config);

  if (!serverPath) {
    const msg =
      "Could not find `glorious-lsp`. Install Glorious or set `glorious.lsp.path` in VS Code settings.";
    outputChannel?.appendLine(msg);
    void vscode.window.showWarningMessage(msg);
    return;
  }

  const env = { ...process.env };
  const libraryPath = expandHome((config.get("libraryPath") || "").trim());
  if (libraryPath.length > 0) {
    env.GLORIOUS_LIBRARY = libraryPath;
  }

  outputChannel?.appendLine(`Starting glorious-lsp: ${serverPath}`);
  client = new StdioLspClient(serverPath, env, outputChannel, diagnostics);
  try {
    await client.start();
  } catch (err) {
    outputChannel?.appendLine(`Failed to start glorious-lsp: ${err.message}`);
    void vscode.window.showErrorMessage(`Failed to start glorious-lsp: ${err.message}`);
    client = null;
  }
}

async function restartClient(context) {
  if (client) {
    outputChannel?.appendLine("Restarting glorious-lsp...");
    const prev = client;
    client = null;
    await prev.stop();
  }
  diagnostics?.clear();
  await startClient(context);
}

async function activate(context) {
  outputChannel = vscode.window.createOutputChannel("Glorious Language Server");
  diagnostics = vscode.languages.createDiagnosticCollection("glorious");
  context.subscriptions.push(outputChannel, diagnostics);

  registerLanguageFeatures(context);

  context.subscriptions.push(
    vscode.commands.registerCommand("glorious.restartServer", async () => {
      await restartClient(context);
      void vscode.window.showInformationMessage("Glorious language server restarted.");
    })
  );

  context.subscriptions.push(
    vscode.workspace.onDidChangeConfiguration(async (e) => {
      if (
        e.affectsConfiguration("glorious.lsp.path") ||
        e.affectsConfiguration("glorious.libraryPath")
      ) {
        await restartClient(context);
      }
    })
  );

  const tomlWatcher = vscode.workspace.createFileSystemWatcher("**/Glorious.{toml,lock}");
  const onManifestChange = () => {
    void restartClient(context);
  };
  tomlWatcher.onDidChange(onManifestChange);
  tomlWatcher.onDidCreate(onManifestChange);
  tomlWatcher.onDidDelete(onManifestChange);
  context.subscriptions.push(tomlWatcher);

  await startClient(context);
}

async function deactivate() {
  if (client) {
    const prev = client;
    client = null;
    await prev.stop();
  }
}

module.exports = { activate, deactivate };
