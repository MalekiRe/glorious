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
  "fn count(i: i64, n: i64) -> i64 { tail match(i == n) { Ok(_) => i, Err(_) => tail count(i + 1, n) } }
   fn main() -> i64 { count(0, " ++ toString n ++ ") }"

def echoLoop : String :=
  "fn main() -> i64 { loop { match(read()) { Some(x) => print(x), None => break(0) } } }"

def notTail (n : Nat) : String :=
  "fn count(i: i64, n: i64) -> i64 { match(i == n) { Ok(_) => i, Err(_) => count(i + 1, n) } }
   fn main() -> i64 { count(0, " ++ toString n ++ ") }"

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
    pub trait D { fn d(&Self) -> i64 }
    impl D for () { fn d(x: &()) -> i64 { " ++ body ++ " } }
    impl<T> D for (i64, T) where T: D { fn d(p: &(i64, T)) -> i64 { <T as D>::d(&p.1) + p.0 } }
    pub fn go() -> i64 { d(&(2, (3, ()))) }
  }
  fn main() -> i64 { m::go() }"

/-- A program whose `main` makes a closure: what its types are found from
(`Hints`) is the nodes elaborating it made, kept with it. -/
def closureProgram : String :=
  "fn apply(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }
  fn main() -> i64 { let k = 3; apply(fn(y: i64) { y + k }, 4) }"

/-- Whether the prelude, with `extra` written at its end, is checked: what
the check asks of the library's functions (checked once for every program,
with no variable of their own to destroy what one path lets go of) is asked
of `extra`'s. Reuses the already-checked prelude (`checkedPrelude`) so only
`extra` is checked. -/
def preludeWith (extra : String) : Bool :=
  let res : Except String Check.St := do
    let (prelude, fix) ← readPrelude.get
    let (count, firstSt) ← checkedPrelude.get
    let (extraItems, _) ← Syntax.parse fix extra (base := 1000000) (records := preludeRecords.get) (reflect := false)
    let resolved ← Syntax.Modules.resolve prelude extraItems
    let all := withoutUnitMarksFlat (Syntax.Flat.fillDefaults (← Syntax.Flat.expandAliases resolved.items).1).1
    let all := all.map Syntax.Item.compact
    let homes := resolved.info.homes.map fun (n, h) => (n, if h.isEmpty then "%prelude" else h)
    let info := { resolved.info with homes }
    let fromFirst := { firstSt.modules.names with nodes := firstSt.tyIds.map }
    let names := namesOf all info fromFirst.rebase
    let all := all.map (Syntax.Flat.Item.numbered names)
    Check.checkFirstFrom firstSt (all.drop count) { info with names }
  res.toBool

/-- Two functions in different modules with bindings at the exact same
`line:col`: an unconditionally moved `let mut` in module `a` must not receive
a spurious `%moved:` drop flag when another function's binding at that same
`line:col` is conditionally used or conditionally moved (`St.givenSites`). -/
def givenSitesNoCollision : Bool :=
  let modA := "\n".intercalate [
    "pub struct Must(pub i64)",
    "impl Use<[1, 1]> for Must {}",
    "pub struct Token(pub i64)",
    "impl Drop for Token {",
    "    fn drop(self: &mut Token) { std::host::console(fn() { print(self.0) }); }",
    "}",
    "pub fn eat(t: Token) -> i64 { let Token(n) = t; n }",
    "",
    "pub fn build_always_moved() -> Token {",
    "    let mut k = Token(10);",
    "    let mut n = 0;",
    "    while({ n < 1 }) { n = n + 1; };",
    "    k",
    "}",
    "",
    "pub fn build_also_moved() -> Token {",
    "    let mut j = Token(20);",
    "    let mut n = 0;",
    "    while({ n < 1 }) { n = n + 1; };",
    "    j",
    "}"
  ]
  let mainSrc := "\n".intercalate [
    "mod a;",
    "// 2",
    "// 3",
    "// 4",
    "// 5",
    "// 6",
    "// 7",
    "// 8",
    "pub fn cond_use(cond: Bool) -> i64 {",
    "    let y = 42;",
    "    if(cond) { y } else { 0 }",
    "}",
    "",
    "// 14",
    "// 15",
    "pub fn cond_move(cond: Bool, tag: i64) -> i64 {",
    "    let mut m = a::Token(tag);",
    "    if(cond) { a::eat(m) } else { 0 }",
    "}",
    "",
    "fn main() -> i64 {",
    "    let t1 = a::build_always_moved();",
    "    let t2 = a::build_also_moved();",
    "    let r1 = cond_use(true);",
    "    let r2 = cond_move(true, 30);",
    "    let r3 = cond_move(false, 40);",
    "    r1 + r2 + r3",
    "}"
  ]
  match compileSource mainSrc true [(["a"], modA)] (few := true) with
  | .error _ => false
  | .ok c =>
    let core := Core.showCore c.fnNames c.core
    let has := fun (needle : String) => (core.splitOn needle).length > 1
    !has "%moved:k" && !has "%moved:j" && has "%moved:m"
      && evalCompiled c [] 200000 == "40\n20\n10\n72"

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
  (98, fun _ => keptAfterEdit closureProgram (closureProgram ++ "\nfn added(x: i64) -> i64 { x + 1 }")),
  -- The whole library checked, what no program calls too: a program
  -- compiled as one is, rather than with only what it reaches of it.
  (99, fun _ => (compileSource "use std::vec::{Vec};\nfn main() -> i64 { 0 }" true [] (few := false)).toBool),
  -- A function of the library that lets go of a value of a type it is
  -- generic in, unused, on one path that comes back is refused; with
  -- `discard` there it is not.
  (100, fun _ => !preludeWith "fn gone_on_a_path<T>(x: T, c: Bool) -> Option<T> { if(c) { Some(x) } else { None } }"),
  (101, fun _ => preludeWith "fn gone_on_a_path<T>(x: T, c: Bool) -> Option<T> { if(c) { Some(x) } else { discard(x); None } }"),
  -- Only the paths that come back: not one through a call that may not.
  (102, fun _ => preludeWith "fn after_call<T, e: EffectRow>(x: T, f: fn() -> () / {| e}) -> T / {| e} { f(); x }"),
  -- (Nor one through an argument that may not come back, computed before
  -- a call that does, as `map::update`'s `insert(m, key, f(old))`.)
  (103, fun _ => preludeWith "fn both_of<T>(a: T, b: T) -> (T, T) { (a, b) }
    fn with_made<T, e: EffectRow>(x: T, f: fn() -> T / {| e}) -> (T, T) / {| e} { both_of(x, f()) }"),
  -- Through recursion, and a value of a raw pointer, which has nothing to
  -- destroy, let go.
  (104, fun _ => preludeWith "fn down<T>(x: T, n: i64) -> T { if(n == 0) { x } else { down(x, n - 1) } }"),
  (105, fun _ => preludeWith "fn pick<T>(c: Bool, x: *mut T, y: *mut T) -> *mut T { if(c) { x } else { y } }"),
  -- Cross-module `givenSites` keying: same `line:col` across functions must not
  -- attach a spurious `%moved:` drop flag to an unconditionally moved `let mut`.
  (106, fun _ => givenSitesNoCollision)
]

end Glorious.Checks
