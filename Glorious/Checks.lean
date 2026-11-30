module

public import Glorious.Driver
public import Glorious.Cases
public import Glorious.Syntax.Flat

/-!
# What is asked of the front end besides what programs give

The front end is not proved. `glorious selftest` runs every test program, and
then asks each of these: how deep the stack gets, what is said when a program
goes wrong, which cells are still live at the end, how many cleanups ran, and
what the typing of a program's Core shows. Each is numbered, to be named when
it does not hold; most are cases of `tests/checks.cases`.
-/

public section

namespace Glorious.Checks

def counting (n : Nat) : String :=
  "fn count(i: Int, n: Int) -> Int { tail match(i == n) { Ok(_) => i, Err(_) => tail count(i + 1, n) } }
   fn main() -> Int { count(0, " ++ toString n ++ ") }"

def echoLoop : String :=
  "fn main() -> Int { loop { match(read()) { Some(x) => print(x), None => break(0) } } }"

def notTail (n : Nat) : String :=
  "fn count(i: Int, n: Int) -> Int { match(i == n) { Ok(_) => i, Err(_) => count(i + 1, n) } }
   fn main() -> Int { count(0, " ++ toString n ++ ") }"

/-- Whether a program compiled with what the checker and every stage kept of
another (`Stages`), which differs from it in the body of a function, gives
what it gives compiled afresh, lowered as that is. -/
def keptAfterEdit (before after : String) : Bool :=
  match compileSource before true [] (few := true) (stages := some {}) with
  | .error _ => false
  | .ok c =>
    match compileSource after true [] (few := true) (checkKept := c.checkKept) (stages := some c.made),
        compileSource after true [] (few := true) with
    | .ok c', .ok fresh => !c.checkKept.isEmpty && c'.lowered == fresh.lowered
        && evalCompiled c' [] 200000 == evalSource after
    | _, _ => false

def keptProgram (body : String) : String :=
  "mod m {
    pub trait D { fn d(&Self) -> Int }
    impl D for () { fn d(x: &()) -> Int { " ++ body ++ " } }
    impl<T> D for (Int, T) where T: D { fn d(p: &(Int, T)) -> Int { <T as D>::d(&p.1) + p.0 } }
    pub fn go() -> Int { d(&(2, (3, ()))) }
  }
  fn main() -> Int { m::go() }"

/-- A program whose `main` makes a closure: what its types are found from
(`Hints`) is the nodes elaborating it made, kept with it. -/
def closureProgram : String :=
  "fn apply(f: fn(Int) -> Int, x: Int) -> Int { f(x) }
  fn main() -> Int { let k = 3; apply(fn(y: Int) { y + k }, 4) }"

/-- What a check of `tests/checks.cases` finds of its program, written as its
`#### expect` is: what is said when it goes wrong, the cells live and the
cleanups run at its end. -/
def found (kind src : String) : String :=
  match kind with
  | "diagnose" => diagnose src
  | "liveCells" => reprStr (liveCells src)
  | "cleanups" => reprStr (cleanups src)
  | _ => s!"no check is called `{kind}`"

/-- Each thing asked, with its number: those of `tests/checks.cases`, each
`#### case N kind`, and these. -/
def all : List (Nat × (Unit → Bool)) :=
  checkCases.map (fun c => match c.kind.splitOn " " with
    | [n, kind] => (n.toNat!, fun _ => found kind c.src == c.expect)
    | _ => (0, fun _ => false)) ++ [
  -- Stack depth. An explicit tail call keeps no frame, and a library loop runs
  -- in constant stack because its handler is re-installed by a tail call and keeps
  -- no caller frame. Peak depth must not depend on the number of iterations.
  (1, fun _ => evalSource (counting 50) == "50"),
  (2, fun _ => (peakStack (counting 10)).isSome),
  (3, fun _ => peakStack (counting 10) == peakStack (counting 300)),
  (4, fun _ => evalSource echoLoop [4, 5] == "4\n5\n0"),
  (5, fun _ => (peakStack echoLoop [1, 2, 3]).isSome),
  (6, fun _ => peakStack echoLoop (List.replicate 5 1) == peakStack echoLoop (List.replicate 300 1)),
  -- Without `tail`, a recursive call keeps its frame: the discipline is explicit.
  (7, fun _ => peakStack (notTail 10) != peakStack (notTail 300)),
  -- What the checker kept of a program is taken for the next only as that
  -- program has it: an implementation's function written longer before
  -- another implementation's moves where the other's calls are.
  (95, fun _ => keptAfterEdit (keptProgram "1") (keptProgram "let z = 0; 1 + z")),
  (96, fun _ => keptAfterEdit (keptProgram "let z = 0; 1 + z") (keptProgram "1")),
  (98, fun _ => keptAfterEdit closureProgram (closureProgram ++ "\nfn added(x: Int) -> Int { x + 1 }"))
]

end Glorious.Checks
