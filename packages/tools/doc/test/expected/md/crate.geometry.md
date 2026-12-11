[Index](index.md) · [All items](all.md)

# Module `geometry`

The shapes, and their areas.

- [Types](#types): [`Point`](#struct.Point), [`Shape`](#enum.Shape), [`Shapes`](#type.Shapes)
- [Traits](#traits): [`Area`](#trait.Area)
- [Effects](#effects): [`Canvas`](#effect.Canvas)
- [Functions](#functions): [`unit_square`](#fn.unit_square)
- [Constants and values](#values): [`UNIT`](#const.UNIT)

<a id="types"></a>

## Types

<a id="struct.Point"></a>

### struct [`Point`](#struct.Point)

<pre class="sig"><code>pub struct Point { pub x: i64, pub y: i64 }</code></pre>

A point of the plane.

#### Implementations

<a id="impl-1"></a>

<pre class="sig"><code>impl Use&lt;[0, *]&gt; for <a href="crate.geometry.md#struct.Point">Point</a></code></pre>

<a id="enum.Shape"></a>

### enum [`Shape`](#enum.Shape)

<pre class="sig"><code>pub enum Shape</code></pre>

A shape.

#### Constructors

<a id="variant.Shape.Circle"></a>

<pre class="sig"><code>Circle(<a href="crate.geometry.md#struct.Point">Point</a>, i64)</code></pre>

A circle: its centre and radius.

<a id="variant.Shape.Rect"></a>

<pre class="sig"><code>Rect(<a href="crate.geometry.md#struct.Point">Point</a>, <a href="crate.geometry.md#struct.Point">Point</a>)</code></pre>

A rectangle, by two opposite corners.

<a id="variant.Shape.Empty"></a>

<pre class="sig"><code>Empty</code></pre>

#### Implementations

<a id="impl-2"></a>

<pre class="sig"><code>impl <a href="crate.geometry.md#trait.Area">Area</a> for <a href="crate.geometry.md#enum.Shape">Shape</a></code></pre>

<a id="impl-3"></a>

<pre class="sig"><code>impl <a href="crate.geometry.md#enum.Shape">Shape</a></code></pre>

<a id="fn.Shape.name"></a>

<pre class="sig"><code>pub fn name(s: &amp;<a href="crate.geometry.md#enum.Shape">Shape</a>) -&gt; &amp;&#39;static str</code></pre>

What the shape is called.

<a id="type.Shapes"></a>

### type [`Shapes`](#type.Shapes)

<pre class="sig"><code>pub type Shapes = Vec&lt;<a href="crate.geometry.md#enum.Shape">Shape</a>&gt;;</code></pre>

Some shapes.

<a id="traits"></a>

## Traits

<a id="trait.Area"></a>

### trait [`Area`](#trait.Area)

<pre class="sig"><code>pub trait Area</code></pre>

What has an area.

#### Members

<a id="method.Area.area"></a>

<pre class="sig"><code>fn area(&amp;Self) -&gt; i64</code></pre>

The area, rounded down.

#### Implementations of it

- [`impl Area for Shape`](crate.geometry.md#impl-2)

<a id="effects"></a>

## Effects

<a id="effect.Canvas"></a>

### effect [`Canvas`](#effect.Canvas)

<pre class="sig"><code>pub effect Canvas</code></pre>

Where shapes are drawn.

#### Operations

<a id="op.Canvas.draw"></a>

<pre class="sig"><code>draw(s: <a href="crate.geometry.md#enum.Shape">Shape</a>) -&gt; Bool</code></pre>

A shape drawn, and whether it fits.

<a id="functions"></a>

## Functions

<a id="fn.unit_square"></a>

### fn [`unit_square`](#fn.unit_square)

<pre class="sig"><code>pub fn unit_square() -&gt; <a href="crate.geometry.md#enum.Shape">Shape</a></code></pre>

The square of side `UNIT` at the origin, with
`Point`s for corners.

<a id="values"></a>

## Constants and values

<a id="const.UNIT"></a>

### const [`UNIT`](#const.UNIT)

<pre class="sig"><code>pub const UNIT: i64 = 1;</code></pre>

The side of the unit square.

