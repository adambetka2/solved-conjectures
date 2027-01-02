# Recovering the triangle incidence matrix

For [Conway's existence problem](../lean/Conway99/MathlibStatement.lean#L95)
keep all graphs, including those with trivial automorphism group.
[Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html)
marks the parameters undecided. The [76-vertex reconstruction](modular_columns.md)
starts with a single induced graph. Here the inputs are two smaller
induced graphs and selected sets of six contacts. The aim is to construct
all 360 edges between the two graphs at once. This is a paper reduction
and a [diagnostic](../experiments/residual_gram.py), outside Lean.
There is no successful input of order 99 here.

## Two induced graphs

Use the [triangle decomposition](exterior_squares.md#setting).
Take a triangle, its three wings of twelve vertices and the sixty
exterior vertices. Specify a cubic graph $B$ on the wings with one
perfect matching within each wing and one between each two wings.
Specify an 8-regular simple graph $C$ on the exterior. Write $Y$ for
the unknown $36\times60$ incidence matrix. An exterior vertex has
two neighbours per wing, and a wing vertex has ten exterior neighbours.
Put $Z=Y-J/6$, $D=-I-C$. The [block equations](projector_squares.md#exact-rank-before-squaring)
give
```math
 BZ=ZD,\qquad R=Z^tZ=12I+J-C^2-C .
```
Thus the residual Gram matrix $R$ is available from $C$ alone. The
centering subtracts $36/36=1$ from every entry of $Y^tY$.

Let $c$ count the components of $B$. On the space $V$ of vectors
summing to zero on each wing, $ZZ^t=(3I-B)(4I+B)$, and it kills
the wing means. In fact the triangle contacts contribute the three
diagonal all-ones blocks to the wing equation, and centering removes
the remaining constant term on the wing means. Each component has
equal numbers in all wings by the cross matchings. Thus the
3-eigenspace in $V$ has dimension $c-1$. Since $B$ has no eigenvalue
below $-3$, we get $r=\mathop{\mathrm{rank}}R=34-c$. In particular
$r\le33$. Write $H=V\cap\ker(3I-B)^\perp$.

There is a test before choosing any contacts. The characteristic
polynomial of $C$ must be
```math
 (t-8)(t-3)^{18}(t+4)^{7+c}
 \det((t+1)I+B|_H).
```
Indeed $Z$ identifies $\mathop{\mathrm{im}} R$ with $H$ and carries
$D$ to $B$ there. On the centered kernel of $R$, $C^2+C=12I$.
The trace of $B$ on $H$ is $-3c$ after removing the wing means
and component contrasts. The trace and dimension of $C$ now give
the two multiplicities. This recovers the [exterior modes](archive/outer_modes.md)
and specifies the entire remaining factor.

## Selecting the contacts from C

In exterior vertex order, retain successive independent columns
$RD^j e_i$ starting at $j=0$ for each $i$. Stop at the first
dependence for that vertex. The retained span after each vertex is
$D$-invariant since $R$ commutes with $D$ and the next power lies in
the span. The final columns span $\mathop{\mathrm{im}}R$ because every
$Re_i$ is included or dependent. Let $P$ contain the corresponding
$D^j e_i$. Supply the two contacts in each wing only for vertices
$i$ whose zeroth power was retained.

**Recovery.** Solve $RPQ=R$ over the rationals. The columns of
$RP$ form a basis, so $Q$ exists uniquely. Then
```math
 Z=(ZP)Q,\qquad (ZP)_{*,(i,j)}=B^j(Y_{*,i}-\mathbf1/6).
```
Indeed $R(PQ-I)=0$ and $\ker R=\ker Z$ by the Gram identity.
This determines all 2,160 entries from the supplied contacts.
As a preliminary test the columns so obtained for $ZP$ must have
Gram matrix $P^tRP$. Check the recovered contacts, binarity and the
assembled adjacency equation $A^2+A=12I+2J$ with zero diagonal and
degree 14. These checks suffice by definition. Every solution gives
passing inputs at every triangle. No assumption on automorphisms or
multiplicities is used.

**One exterior vertex.** If the first $r$ powers of $D$ applied
to $Re_i$ are independent, order $i$ first. Its six contacts suffice.
In particular if $`B|_H`$ has irreducible characteristic polynomial
over the rationals, every exterior vertex works. Indeed $`R_{ii}=5`$,
so the cyclic subspace is nonzero and irreducibility forces the
whole image. This condition is not established for a Conway graph.

In the irreducible case there is at most one incidence matrix even
before the six contacts are given. For two completions the maps
$Z,Z'$ from $\mathop{\mathrm{im}} R$ onto $H$ have identical Gram
matrix. Hence $Z'Z^{-1}$ on these restricted spaces is a rational
orthogonal operator on $H$ commuting with $B$. It is a polynomial
in $B|_H$ since the image of one cyclic vector determines it.
It is therefore symmetric and squares to the identity. Its two
rational eigenspaces are invariant, forcing a single sign.
The negative sign would give $Y'=J/3-Y$, impossible for binary
matrices. This uniqueness argument supplies no existence assertion.

### Recovering the six contacts in the irreducible case

There is a direct construction over a number field in this case.
Let $f$ be the common characteristic polynomial of $D$ on
$\mathop{\mathrm{im}}R$ and $B$ on $H$. Work over $K=\mathbb Q[t]/(f)$.
Form any rational intertwining isomorphism $U$ by mapping successive
powers of $D$ on a nonzero cyclic vector to the corresponding powers
of $B$ on a nonzero vector in $H$. The relation at the last power
holds by $f$. Extend $U$ by zero on $\ker R$. Now $U^tU$ and $R$
commute with $D$ on the image and are invertible there. Express
```math
 (U^tU)^{-1} R = h(D)
```
on the image by reading its value on the cyclic vector. A completion
requires $h$ to be a square in $K$. Indeed any possible $Z$ is
$U g(D)$ on that image, by the same cyclic vector argument, and its
Gram equation gives $g^2=h$ in $K$. Conversely a square root gives
the entire centered rational matrix by this formula, extended by
zero on the kernel. Of the two signs only one can give binary
entries after restoring the mean. Check the full equations as above.
This removes the contact input under irreducibility. The field
construction has not been tested on an order-99 pair.

## Using binarity before the span is full

Take just a prefix of the selected exterior vertices. Reduce modulo
a prime preserving the rank of the integral multiple of $R$ and
invertible on the denominators. The row space of $Z$ equals that
of $R$ over the rationals. This inclusion persists modulo the prime
because the augmented minors vanish and the rank of $R$ is preserved.
For each wing vertex impose the known walk evaluations on this row
space and restore the mean. Write the resulting affine family as
$y=a+w$ with $w\in W$. Write $W^{(2)}$ for the span of all
entrywise products of two elements of $W$. Every binary row obeys
```math
 (2a-\mathbf1)\circ w = a-a\circ a\pmod {W^{(2)}} .
```
Thus if the displayed linear map on $W$ into the quotient is
injective, that row is forced. The residues zero and one lift
uniquely to binary entries. Known centered rows also give all their
walks by $BZ=ZD$. A rank failure here is inconclusive. The code
always checks the full integer equations after reconstruction.

## Reproduction on known graphs

Run from the repository root with
`uv run --with numpy --with scipy --with python-flint python -B conway-99/experiments/residual_gram.py`.
The [existing graph builders](../experiments/sister_graphs.py) give eight
graphs with parameters $(243,22,1,2)$. At degree $k$ put $m=k-2$,
use $3m$ wing vertices, center by $2J/m$, and use
$mR=m(mI+2J-C^2-C)-12J$. The program selects the first neighbour
of vertex zero and its unique triangle. It supplies both induced
graphs and only the listed exterior contacts to the decoder.
The last column counts free parameters per row before the binary test.

| Graph | Triangle | Rational walk inputs | Inputs with binary test modulo 1009 | Free parameters |
|---|---|---:|---:|---:|
| 1 | 0,1,2 | 26 | 19 | 10 |
| 2 | 0,1,2 | 26 | 19 | 10 |
| 3 | 0,1,2 | 27 | 15 | 16 |
| 4 | 0,1,2 | 25 | 15 | 16 |
| 5 | 0,1,2 | 19 | 10 | 10 |
| 6 | 0,1,2 | 18 | 10 | 10 |
| 7 | 0,40,80 | 10 | 7 | 3 |
| 8 | 0,27,54 | 10 | 7 | 3 |

Both procedures reproduced all $60\times180$ entries for each
graph. The Gram rank was 57 throughout. These counts depend on the
order and triangle. They give no numerical prediction for 99.

The missing construction is a cubic wing graph and an 8-regular
exterior graph passing the spectral test with contacts whose
recovered matrix passes the integer tests. The recovery uses all
240 exterior edges as input. It does not construct them.
