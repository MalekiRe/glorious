# The style of Glorious sources

What `glorious-fmt` (`tools/fmt`) writes. It is the style the library and the
tools are written in, with lines of at most 100 characters: what fits on a
line stays on it, and the line breaks the source has where a line may break
are kept.

## Lines

- Lines are at most 100 characters where they can be: a longer one is a
  text, a comment, or a type with nowhere to break.
- Indentation is four spaces a level; no tabs, no spaces at the ends of lines.
- A blank line between items, statements, clauses or fields is kept, one at
  most; none at the start or end of a block. The file ends with one newline.
- Comments stay where they are: a comment after code on its line stays on
  that line, a comment on a line of its own stays on one, indented as what
  follows it (as what is inside a block, before its `}`). Their text is not
  touched.

## Spaces

As in Rust: `a + b`, `a: T`, `f(a, b)`, `x.f()`, `&mut x`, `-x`, `Vec<T>`,
`[0, *]`, `#[repr(C)]`, `@label`, `fn ==(a: T, b: T)`. Calls and the
functions of the prelude are written against their brackets: `if(c)`,
`while({ c })`, `match(x)`, `not(x)`. A block or a list in braces has spaces
inside on one line, `{ a; b }`, `Point { x: 1, y }`; but effects and the
names of a `use` do not: `/ {Console, FileRead}`, `use std::host::{args, exit};`.
An empty block is `{}`.

## Breaking lines

Where something does not fit on its line, the first of these that applies
breaks, outside in:

- A block, `{ .. }`: each statement (or clause, field, member) on a line of
  its own, indented. Statements the source writes on one line stay on one
  line where they fit: `i = i + 1; j = j + 1`.
- A list in brackets, `(a, b)`, `[a, b]`: each item on a line of its own,
  indented, the closing bracket on a line of its own; no comma is added or
  taken away. A call's only argument, or its last when the ones before it
  are short and it is a block, a callable, or a call or list on lines of
  its own already, is written against the brackets and breaks inside:
  `run_host({`, `k(unsafe {`, `Vec::push(&mut out, Json::Object(Vec::from_array([`.
  So is a block of one statement on lines of its own written so:
  `or { a and {`.
- The names of a `use`, the effects of a function, what `where` asks: as
  many on a line as fit, the next lines indented four.
- A function's head: `where` and what it asks on a line of their own, at the
  function's indentation, then its parameters (type arguments, `<..>`, never
  break):

      fn put<T, U>(n: Node<T, U>, key: T, value: U) -> Node<T, U>
      where T: Ord, T: Use<[0, *]>, U: Use<[0, *]> {

- A clause, `pattern => statements`: its statements on the next lines,
  indented four. One statement on lines of its own stays after `=>`:
  `Ok(x) => match(x) {`.
- Operators: broken before, as many operands on a line as fit, the next
  lines indented four. An operand on lines of its own stays after its
  operator: `a and {`.
- Two calls or more one after another, `a.f().g()`: each `.f()` on a line
  of its own, indented four; but where only the arguments of the last are
  on lines of their own and what is before them is short, those break.
- `if(c) { a } else { b }`: blocks first, `} else {`; then `else` on a line of
  its own, lined up with the `if`. An `if` alone in the block after `else`,
  `else { if(d) { b } else { e } }`, is written `else if(d) { b } else { e }`.
  A chain, `if(c) { a } else if(d) { b } else { e }`, is written as one: on a
  line, or each `else` on a line of its own lined up with the first (`} else
  if(d) {` where the block before it is broken), the rest of the chain after
  it on that line where it fits:

      if(b < 128) { 1 }
      else if(b < 224) { 2 } else if(b < 240) { 3 } else { 4 }

## What the source decides

A newline the source has where a line may break (between statements, after
`{` or an opening bracket, before `else`, after `=>`, before `where`, `->`
or `.f()`, after an attribute) is kept: a block written on lines of its own
stays so even where it would fit on one. Lines are not joined there. They
are joined where the source breaks an expression before its operators, and
in the lists laid out as many on a line as fit: those are laid out again.

## Errors

An item with a syntax error in it is written as it is, byte for byte; the
rest of the file is formatted. (The language server formats a file as it is
being written: refusing all of it for one unfinished item would leave the
rest unformatted.)
