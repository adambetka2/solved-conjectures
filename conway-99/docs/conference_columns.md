# Conference columns

These are paper arguments outside the Lean verification record. Here
$M$ is the [maximum size of a sign family](outer_triangles.md#equiangular-sign-vectors).
Write $t$ for the least integer such that every family of **at least**
$t$ lines extends to 99 lines, allowing the assertion to hold vacuously.
The construction below gives
```math
 M\ge51,\qquad 52\le t\le87 .
```
The upper bound on $t$ is the [87-column argument](extension_87.md).
The lower bound still holds if one restricts the assertion to families
whose column span modulo seven has minimum distance at least 14.
The [sharper distance calculation](conference_distance.md) gives
at least 17 and rank 18 for this example. The function
`conference_columns()` in the
[fixed-example diagnostic](../experiments/outer_triangles.py)
returns the integer matrix below with affine points ordered
lexicographically by $(x,y)$.

## Fifty columns and one more

Use the 49 points of the affine plane over $\mathbb F_7$ and one
additional index $\infty$. Give the directions of slopes $0,1,2,3$
sign $+1$ and the remaining four directions sign $-1$. For each
direction $U$ let $L_U$ have entry one when two points belong to
the same line of that direction, including equal points, and zero
otherwise. With $\epsilon_U$ the direction signs put
```math
 Q=\sum_U\epsilon_U L_U,\qquad
 C_0=\begin{pmatrix}0&\mathbf1^t\\\mathbf1&Q\end{pmatrix}.
```
The diagonal of $Q$ is zero and all other entries are signs.
As $L_U^2=7L_U$, $L_U L_V=J$ for distinct directions, and
$\sum_U L_U=7I+J$, we have
```math
 Q\mathbf1=0,\qquad Q^2=49I-J,\qquad C_0^2=49I.
```
Define $f_\infty=1$, and $f_{(x,y)}=1$ for $y=0,1,2,3$ and $-1$
otherwise. Its sum on the plane is seven. Every nonhorizontal line
has sum one. The horizontal direction has positive sign, so
$C_0 f=7f$. The symmetric conference matrix
$C=\mathop{\mathrm{diag}}(f) C_0\mathop{\mathrm{diag}}(f)$ has row sums seven.

Take a second set of 49 rows numbered $1,\ldots,49$. Set
$v=(0,-1,-1,-1,1,\ldots,1)^t$ on them. The 51 columns are
```math
 X=\begin{pmatrix} C & \mathbf1_{50}\\ J_{49,50} & v\end{pmatrix}.
```
Each has one zero and squared length 98. Two of the first 50 have
dot product $0+49$, and the last has dot product $7+42$ with each
of them.

## Maximality

Orient all additional columns to have dot product 49 with these
columns by the [three-vector argument](outer_triangles.md#recovering-a-graph-at-equality).
Holes must be distinct. For any column extending the first 50, its
first 50 entries form a sign vector $u$, and its last 49 have sum
$s\le48$. Thus $Cu=(49-s)\mathbf1$, forcing
$u=(49-s)\mathbf1/7$. Necessarily $u=\mathbf1$ and $s=42$.
The tail has three negative entries. Any two such columns with
distinct holes have dot product at least $50+47-2\cdot6=85$.
At most one can be added. In particular the 51 columns form an
inclusion-maximal family, and the first 50 cannot extend to 99.

## How many columns could survive in a graph

At most **four of the first 50** could occur together in a full
extension. To see this, suppose five survive. Apply
[row recovery](outer_triangles.md#recovering-a-graph-at-equality)
to a full family oriented to agree with the five. On the last 49
rows all five signs are identical within each row. Let $h$ count
the vertices there adjacent to all five. Every other vertex there
is adjacent to none of the five.

Let $W$ be the five vertices and $e$ the number of edges within
$W$. Write $r_x=|N[x]\cap W|$ for the closed-neighbourhood counts
and $d_i$ for the degree of $i$ inside $W$. We have $\sum_x r_x=75$.
Two closed neighbourhoods meet in three vertices for
an edge and two otherwise. Hence $\sum_x\binom{r_x}2=20+e$.
The size of their union is exactly
```math
 55-e+\sum_{x:r_x>0}\binom{r_x-1}2
 \ \ge\ 55-e+6h+\sum_{i\in W}\binom{d_i}2
 \ \ge\ 53+6h .
```
Indeed $\sum_i\binom{d_i}2\ge\max(0,2e-5)$, and $e$ is integral.
But the union has size at most $50+h$, a contradiction.
Thus reaching 99 requires replacing at least 46 of these 51
lines. The obstruction uses only the 49 common rows of the five.

## Minimum distance

The columns are mutually orthogonal and isotropic modulo seven.
Every word in their span has tail $a\mathbf1+bv$. Unless $a=b=0$,
this tail can have weight as small as four. In that case the first
50 entries belong to $\mathop{\mathrm{im}} C+b\mathbf1$.

Write the coefficients of the first 50 columns as
$\mathop{\mathrm{diag}}(f)h$, so $a=f^th$. After switching the first
50 coordinates back by $f$, the head of the word is $C_0h+bf$.
Put $s=\sum_{p\ne\infty}h_p$. At infinity the entry is $s+b$.
On the plane the word is a polynomial function
```math
 g(x,y)=h_\infty+\sum_{p\ne\infty} h_p P(x-p_x,y-p_y)+b f(y),
 \qquad P(x,y)=-2\sum_{m=0}^3(y-mx)^6 .
```
Indeed, the indicator of the line of slope $m$ through the origin
is $1-(y-mx)^6$. The sum of all eight line indicators is the
constant one modulo seven. Consequently $P$ represents the signed
direction function, vanishes at zero and takes only signs elsewhere.
Use the degree at most six representative of the horizontal sign
function $f(y)$. Its top coefficient is $-\sum_y f(y)=-1$.

For $b=0$, a nonzero $a$ already suffices. If $s\ne0$, every affine
line carries a nonzero value of $g$ since the leading coefficient
along its direction $u$ is $sP(u)\ne0$. By
[Brouwer and Schrijver, Theorem, p. 251](https://ir.cwi.nl/pub/9858/9858D.pdf)
the support in the plane has at least $2\cdot7-1=13$ points.
The infinity coordinate contributes one more. If $s=0$, any nonzero
$g$ has degree at most five and hence support at least 14. Indeed,
factoring off $d$ parallel lines of zeros leaves at least $2+d$
nonzero values on each of $7-d$ lines, and $(7-d)(2+d)\ge14$
for $0\le d\le5$.

For $b\ne0$ the tail has weight at least four. The degree-six part
$sP(x,y)-by^6$ cannot vanish, by evaluating first at $(1,0)$ and
then at $(0,1)$. If the support meets every line, the same blocking
theorem applies. Otherwise factor off all $d\ge1$ parallel lines
of zeros in a direction with a missing line. On the other lines the
number of nonzeros is at least $(7-d)(1+d)$ in total, at least
twelve unless $d=6$. The factorizations here use that a univariate
polynomial of degree at most six vanishing at all seven points is
zero.

If $d=6$, the polynomial is a nonzero constant times the indicator
of a single line. Its degree-six part vanishes in exactly one
direction. If $s\ne0$, that part is nonzero horizontally and on
nonhorizontal directions it equals $s\epsilon_U-b$ after normalizing
the vertical coordinate to one. Thus it vanishes in zero, three or
four directions. Hence $s=0$, and the line is horizontal, say $y=t$.

The leading coefficient then gives $g=b(1-(y-t)^6)$. For $r=4,5$
the degree-$`r`$ part of $g-b f(y)$ is a nonzero scalar multiple of
```math
 \sum_{m=0}^3 (y-mx)^r \sum_p h_p(p_y-mp_x)^{6-r},
```
where $p$ runs over the plane. The four powers are independent by
the Vandermonde determinant on their first four coefficients.
Since the expression only depends on $y$, the inner sum vanishes at
$m=1,2,3$. Its degree in $m$ is at most two, so it also vanishes at
zero. Comparing coefficients of $y^5,y^4$ now gives
```math
 t=\sum_y y f(y)=5,\qquad t^2=\sum_y y^2 f(y)=0
 \quad\text{in }\mathbb F_7 .
```
Here $f(y)=\sum_j f(j)(1-(y-j)^6)$. The two equations contradict
one another. This proves minimum distance at least 14 for the
whole 51-column span.

## The interpolation test

One can simultaneously impose centering over $\mathbb F_7$ and
symmetry on the 51 prescribed positions. Multiply the tail rows
by signs $q_i$, choosing $q_1=q_2=-1$, $q_3=q_4=1$ and 26 of
the remaining 45 signs positive. Then $\sum q_i=7$ and $q^tv=6$.
The first 50 columns now sum to 14 each and the last sums to 56. Negate the last
column to make the prescribed square block symmetric. These operations
preserve absolute inner products and the minimum distance.

Over $\mathbb F_7$ the new prescribed block is
```math
 B=\begin{pmatrix} C & -\mathbf1\\ -\mathbf1^t & 0\end{pmatrix}.
```
Here $C\mathbf1=0$ and $\mathbf1^t\mathbf1=50=1$ in the field.
Thus $B$ has rank $\mathop{\mathrm{rank}} C+2\le27$, since $C^2=0$.
Every remaining row $(q_i\mathbf1^t,-q_iv_i)$ equals the row
combination of $B$ with coefficient vector
$(q_i v_i\mathbf1,-q_i)$. Thus the full rectangular matrix has the
same rank as $B$.

In any symmetric completion of this rank each new row must continue
to be that combination. Indeed restriction to the prescribed positions
is injective on the row span, by equality of ranks. Hence the forced
block on missing positions has entries
```math
 T_{ij}=q_i q_j(v_i+v_j), \qquad 2\le i,j\le49.
```
Every diagonal entry is $\pm2$. In particular the
[interpolation criterion](seidel_completion.md#interpolation) fails
even though the column span is centered and self-orthogonal, has
distance at least 14, and retains its dimension on the prescribed
positions. This rank calculation concerns the forced interpolation.
The ordinary inner-product obstruction excludes extensions of any rank.
