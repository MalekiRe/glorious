import * as fs from "fs";
import * as os from "os";
import * as path from "path";
import * as vscode from "vscode";
import {
  LanguageClient,
  LanguageClientOptions,
  ServerOptions,
} from "vscode-languageclient/node";

let client: LanguageClient | undefined;
let outputChannel: vscode.OutputChannel | undefined;

function expandHome(raw: string): string {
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

function isExecutableFile(candidate: string): boolean {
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

function findOnPath(exeName: string): string | undefined {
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

function resolveServerPath(config: vscode.WorkspaceConfiguration): string | undefined {
  const exeName = process.platform === "win32" ? "glorious-lsp.exe" : "glorious-lsp";

  // 1. Explicit user setting (`glorious.lsp.path`).
  const configured = expandHome((config.get<string>("lsp.path") || "").trim());
  if (configured.length > 0) {
    return configured;
  }

  // 2. Executable on `PATH`.
  const onPath = findOnPath(exeName);
  if (onPath) {
    return onPath;
  }

  // 3. `$GLORIOUS_HOME/bin/glorious-lsp` or `~/.glorious/bin/glorious-lsp` (`%USERPROFILE%\.glorious\bin\glorious-lsp.exe`).
  const gloriousHome = process.env.GLORIOUS_HOME
    ? expandHome(process.env.GLORIOUS_HOME)
    : path.join(os.homedir(), ".glorious");
  const homeCandidate = path.join(gloriousHome, "bin", exeName);
  if (isExecutableFile(homeCandidate)) {
    return homeCandidate;
  }

  // 4. Workspace-local bootstrap build (convenient when working inside the Glorious repo).
  const folders = vscode.workspace.workspaceFolders || [];
  for (const folder of folders) {
    const wsCandidate = path.join(folder.uri.fsPath, "build", "bootstrap", exeName);
    if (isExecutableFile(wsCandidate)) {
      return wsCandidate;
    }
  }

  return undefined;
}

async function startClient(context: vscode.ExtensionContext): Promise<void> {
  const config = vscode.workspace.getConfiguration("glorious");
  const serverPath = resolveServerPath(config);

  if (!serverPath) {
    const msg =
      "Could not find `glorious-lsp`. Install Glorious or set `glorious.lsp.path` in VS Code settings.";
    outputChannel?.appendLine(msg);
    void vscode.window.showWarningMessage(msg);
    return;
  }

  const env: NodeJS.ProcessEnv = { ...process.env };
  const libraryPath = expandHome((config.get<string>("libraryPath") || "").trim());
  if (libraryPath.length > 0) {
    env.GLORIOUS_LIBRARY = libraryPath;
  }

  const serverOptions: ServerOptions = {
    command: serverPath,
    args: [],
    options: { env },
  };

  const clientOptions: LanguageClientOptions = {
    documentSelector: [
      { scheme: "file", language: "glorious" },
      { scheme: "untitled", language: "glorious" },
    ],
    outputChannel,
    synchronize: {
      fileEvents: [
        vscode.workspace.createFileSystemWatcher("**/Glorious.toml"),
        vscode.workspace.createFileSystemWatcher("**/Glorious.lock"),
      ],
    },
    middleware: {
      provideInlayHints: (document, range, token, next) => {
        const enabled = vscode.workspace
          .getConfiguration("glorious", document.uri)
          .get<boolean>("inlayHints.enable", true);
        if (!enabled) {
          return [];
        }
        return next(document, range, token);
      },
    },
  };

  client = new LanguageClient(
    "glorious",
    "Glorious Language Server",
    serverOptions,
    clientOptions
  );

  outputChannel?.appendLine(`Starting glorious-lsp: ${serverPath}`);
  await client.start();
  context.subscriptions.push({
    dispose: () => {
      if (client) {
        void client.stop();
      }
    },
  });
}

async function restartClient(context: vscode.ExtensionContext): Promise<void> {
  if (client) {
    outputChannel?.appendLine("Restarting glorious-lsp...");
    const prev = client;
    client = undefined;
    try {
      await prev.stop();
    } catch {
      // Ignore shutdown error from already-exited server.
    }
  }
  await startClient(context);
}

export async function activate(context: vscode.ExtensionContext): Promise<void> {
  outputChannel = vscode.window.createOutputChannel("Glorious Language Server");
  context.subscriptions.push(outputChannel);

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

  await startClient(context);
}

export async function deactivate(): Promise<void> {
  if (client) {
    const prev = client;
    client = undefined;
    await prev.stop();
  }
}
