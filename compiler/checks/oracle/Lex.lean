import Glorious
open Glorious Glorious.Syntax
def cls : Tok → String
  | .ident _ => "ident" | .int _ | .typed _ _ => "int" | .float _ _ _ => "float" | .char _ => "char"
  | .str _ => "str" | .bytes _ => "bytes" | .op _ => "op" | .punct _ => "punct" | .eof => "eof"
def main (args : List String) : IO Unit := do
  for path in args do
    IO.println s!"== {path}"
    let src ← IO.FS.readFile path
    match lex src with
    | .ok toks =>
      let mut out := ""
      for t in toks do
        if t.tok != .eof then out := out ++ s!"{t.line}:{t.col} {cls t.tok}\n"
      IO.print (out ++ "whole\n")
    | .error e => IO.println s!"error {e}"
