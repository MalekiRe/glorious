[Index](index.md) · [All items](all.md)

# Module `shapes`

Shapes, and what can be said of them: the program `glorious-doc`'s
tests document.

Its parts:

- `geometry`, the shapes and their areas;
- `report`, how they are shown.

Made so:

    glorious-doc tools/doc/test/files/shapes.glorious OUT


- [Modules](#modules): [`geometry`](#mod.geometry), [`report`](#mod.report)
- [Functions](#functions): [`largest`](#fn.largest), [`main`](#fn.main)

<a id="modules"></a>

## Modules

<a id="mod.geometry"></a>

### mod [`geometry`](crate.geometry.md)

The shapes, and their areas.

<a id="mod.report"></a>

### mod [`report`](crate.report.md)

How shapes are shown.

<a id="reexports"></a>

## Re-exports

<a id="use.2"></a>

<pre class="sig"><code>pub use <a href="crate.geometry.md">geometry</a>::{<a href="crate.geometry.md#enum.Shape">Shape</a>, <a href="crate.geometry.md#trait.Area">Area</a>, <a href="crate.geometry.md#fn.unit_square">unit_square</a>};</code></pre>

<a id="functions"></a>

## Functions

<a id="fn.largest"></a>

### fn [`largest`](#fn.largest)

<pre class="sig"><code>fn largest(shapes: &amp;Vec&lt;<a href="crate.geometry.md#enum.Shape">Shape</a>&gt;) -&gt; i64</code></pre>

The largest area of some shapes.

<a id="fn.main"></a>

### fn [`main`](#fn.main)

<pre class="sig"><code>fn main() -&gt; i64</code></pre>

