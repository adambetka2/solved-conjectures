# Rank-one forms

## Question

[Periods and grids](period_grids.md) asks whether grids account for every period. A grid $S$ contributes the matrix $\psi\psi^t$ for its indicator $\psi$. The question here is which other rank-one matrices are equal on the two diagonals of every square.

## Statement

Let $G$ satisfy Mathlib's `G.IsSRGWith 99 14 1 2`. Let $f:V\to\mathbb Q$ satisfy $Af=3f+c\mathbf1$ for a constant $c$, and $f_xf_y=f_uf_v$ around every circuit $x,u,y,v$. By `product_positive` in [ProductSigns](../../lean/Conway99/ProductSigns.lean), $f$ is constant or a multiple of the indicator of one grid. No assumption is made on automorphisms, prisms or grids.

## Proof

**Triangles.** Let $xu$ be an edge with third vertex $z$. Sum $f_xf_y=f_uf_v$ over the twelve squares on $xu$ and use $Af=3f+c$. This gives $(f_x-f_u)(f_x+f_u+f_z-c)=0$. Hence on every triangle $f$ is constant or its values sum to $c$ (`product_triangle`).

**Values.** Suppose $x$ lies on $n$ triangles where $f$ is constant. Adding over the seven triangles gives $(3n-10)f_x=(n-6)c$. For $c=0$ this forces $f=0$. Scale to $c=1$. The possible values are $\tfrac35,\tfrac57,1,3,-1,-\tfrac15,0,\tfrac1{11}$ for $n=0,\dots,7$. The triangle sums and the square through two nonconstant triangles at $x$ remove all but three cases: $f=\tfrac1{11}$ everywhere, $`f\in\{0,1\}`$, or $`f\in\{1,-1\}`$.

**Zero and one.** The total of $f$ is $9$ and a vertex with $f=1$ has four neighbors with $f=1$. This is a grid.

**Signs.** This case would split the vertices into 54 with $f=1$ and 45 with $f=-1$. All local counts are consistent. Let $Q$ be the adjacency matrix induced on the 45 vertices. For $f_x=1$ and $f_y=-1$ the number of common neighbors with $f=-1$ is one if $x,y$ are nonadjacent and zero if they are adjacent. It follows that
```math
Q^3=-2Q^2+11Q+12I+12J .
```
So $\tfrac1{21}(Q^2-2Q-3I-J)$ is idempotent with trace $180/21=60/7$. The trace of an idempotent is an integer, a contradiction (`sign_split_false`).

## Why the sign case matters

On paper, a sign split would give a class outside the known tests: a matrix annihilating all tests pairs with $ff^t$ to $2880/11$. It would therefore be a period that comes from no grid and no automorphism. Its exclusion uses the numbers 99, 45 and 21. The rules shared with the graph on 243 vertices do not suffice for this argument.

## What this does not show

A period need not be a combination of rank-one forms equal on squares. The statement does not bound $\dim\mathrm{periodSpace}$ and does not prove the target of [period_grids](period_grids.md). The case $Af=-4f+c\mathbf1$ is not in Lean.

## Verification

Run `lake build +Conway99.ProductSigns`. The axiom lists of `product_triangle`, `sign_split_false` and `product_positive` contain only `propext`, `Classical.choice` and `Quot.sound`. Their joint export passed `leanchecker-paranoid --from-export`. Priority is unchecked.
