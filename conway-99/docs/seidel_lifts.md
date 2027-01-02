# Seidel lifts

## Question

Astra, 2 January 2027. Claim in the detached worktree for this note and
the Seidel lift modules. The target is [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf),
locked as [`Conway99Problem`](../lean/Conway99/Statement.lean)
with [the Mathlib equivalence](../lean/Conway99/MathlibStatement.lean).
Does there exist a simple graph on `Fin 99` with decidable adjacency,
degree 14 at every vertex, one common neighbour on every adjacent pair
and two on every distinct nonadjacent pair? There is no assumption
about automorphisms. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html)
still lists the case as open. Either a witness or an exclusion of all
such graphs would decide the entry.

For each hypothetical graph write $S=I+2A-J$ and
$W=\mathop{\mathrm{im}}(S\bmod 7)\subset\mathbb F_7^{99}$. The
[rank bound](../lean/Conway99/ResidueLattice.lean) is 42.
Test whether integral lifts of the words in $W$ and the centered part of
$W^\perp$ force a larger rank or preclude the prescribed sign columns.
The earlier lattice splitting applies to the entire centered kernel. A short-word restriction alone
would still need a forced occurrence or a rank argument.

## A zero at one vertex

Fix $i$ and any integral vector $x$ with $x_i=0$ and all other entries
in $`\{1,-1\}`$. By [`seidel_signs_kernel_iff`](../lean/Conway99/SeidelSigns.lean),
its residue belongs to $\ker S$ precisely when $x$ equals the signed
row at $i$ or its negative. There is no sum condition. The same
equivalence holds for $W$ by `seidel_signs_range_iff`.

[`seidel_minimal_sum`](../lean/Conway99/SeidelSigns.lean) gives, for
every $`D\subseteq V\setminus\{i\}`$,
```math
  \sum_{j\in D} S_{ij}S_{\bullet j}=0
  \quad\Longleftrightarrow\quad D=\varnothing\ \text{or}\ D=V\setminus\{i\}.
```
For two such graphs on the same vertex set, `seidel_range_ker_iff`
gives $\mathop{\mathrm{im}} S_H\subseteq\ker S_G$ exactly when $H=G$.
A contradiction would follow from a forced proper nonempty zero sum at
even one vertex. This remains open.

## Integer conditions

For any integers $a,b$ with $\sum x_i=9a-11b$, the
[split](../lean/Conway99/SeidelSplit.lean) exists precisely when
$\bar x\in\ker S$. It is unique with those parameters and satisfies
```math
 x=u-v,\quad Au=3u+a\mathbf1,\quad Av=-4v+2b\mathbf1,\quad
 \sum u_i=9a,\quad\sum v_i=11b,\quad u^tv=ab.
```
For $\sum x_i=7k$, membership in $W$ is equivalent to
$x=(A+4I)c-(A-3I)d$ with integral $c,d$ of sum $k$ each.

For $\bar x\in\ker S$ and $|x_i|\le1$ one has $ab\ge0$. At zero sum
the split at $(0,0)$ has disjoint supports. For $0\le x_i\le2$
there are natural $a<11$ and $b$ with mass $9a+11b$ and
$`ab\le\#\{i:x_i=2\}`$. Equality holds precisely for a split at
$(a,-b)$ with $u,-v$ binary. See [SeidelMass](../lean/Conway99/SeidelMass.lean).

Every integral lift of $W$ with nonzero sum has squared length at least
42, and at least 49 for sum seven. At length 42 and positive sum
the two fields at $(4,2)$ are binary by
[SeidelLength](../lean/Conway99/SeidelLength.lean).
These lengths count squares of integer entries.
Hamming distance counts nonzero residues.

## Verification

On 2 January 2027 the five modules through `Conway99.SeidelSigns`
built with Lean 4.38.0-nightly-2026-12-13. The
[hole parity and charge bounds](../lean/Conway99/SeidelHole.lean) are
included. All 50 lemmas and theorems used at most `propext`,
`Classical.choice` and `Quot.sound`. A joint kernel replay passed.
A fresh reader compared 15 compiled statements to the locks without
seeing the proofs and found no discrepancy. The reader also checked
`SeidelSplit.unique` as a separate auxiliary statement. It holds for
any finite graph and fixed $x,a,b$. The root import and audit list
include this work. The separate whole-library build was interrupted
because the root also imports historical search modules.
The following checks use only the selected dependency chain.

```sh
(
  set -e
  lake build +Conway99.SeidelSigns
  set -- $(sed -n '/^#print axioms Conway99.Correspondence.seidel_cast$/,/^#print axioms Conway99.Correspondence.seidel_range_ker_iff$/s/^#print axioms //p' conway-99/lean/Conway99/Audit.lean)
  test "$#" -eq 50
  {
    printf '%s\n' 'import Conway99.SeidelSigns'
    printf '#print axioms %s\n' "$@"
  } | lake env lean --stdin
  mkdir -p .scratch
  lake env leanexport Conway99.SeidelSigns -- "$@" > .scratch/seidel.export
  lake env leanchecker-paranoid --from-export .scratch/seidel.export
)
```

## Changing the lattice at a point

Write $P=(3I-A+J/9)/7$, $p_i=\sqrt7 P e_i$. Adjoin a perpendicular
vector $h$ of square $-9$ and put $q_i=p_i+h/9$. Their Gram matrix is
$3I-A$ and $\sum q_i=11h$. The $q_i$ generate an integral lattice
containing $h$ since $(A+4I)(3I-A)=-2J$. The equality
$q_i^2=3\equiv h\cdot q_i\bmod 2$ makes $h$ characteristic.
Every $w_i=h+2q_i$ is characteristic of square $-1$.
In its positive definite perpendicular space the 84 vectors
$q_j-w_i$ for nonneighbours $j\ne i$ have Gram matrix $3I-C+J$,
with $C$ their induced adjacency. The sum is $15(-5h-11q_i)$.
The vector in parentheses has norm squared 28.

For a dual vector $r$ perpendicular to $w_i$, set $m=-r\cdot h$
and $a_j=r\cdot q_j$. Then $m=2a_i$,
$\sum a_j=-11m$, $\sum a_j^2=7r^2+2m^2$, and the neighbours of
$i$ have sum $-4m$. For $r^2\le2$, take $m\ge0$ by negation.
Cauchy with $-5h-11q_i$ gives $m\le14$. The sum of squares on
the 84 nonneighbours lies between
```math
  \max(15m/2,45m/2-168)
  \quad\text{and}\quad 14+17m^2/28.
```
The lower bounds use $t^2\ge-t,-3t-2$ on integers. The first
lower bound exceeds the upper bound on $[4,10]$ and the second on
$[12,14]$, by concavity of the differences. For $m=2$,
$\sum a_j^2\ge11m+a_i(a_i+1)=24>22$. Thus $m=0$ and $a$ is an
integral $-4$ eigenvector vanishing at $i$. This controls short
vectors in each new perpendicular lattice. An obstruction would
need to exclude the simultaneous frames there. The change of
lattice alone gives no such exclusion.

## A lattice on the second neighbourhood

Paper argument, unchecked in Lean. Can the marked vectors below be
incompatible with the short shells in rank 32? The first test is
whether one can at least exclude unit vectors, for every graph.

Use the root notation and projection formulas of the local note
`outer_triangles.md`, sections “The completion conditions” and
“Two integral projections”.
Let $N=\ker D\cap\ker(C+4I)$ in $\mathbb R^{84}$, $Z=\sqrt7\pi_N$,
$r_x=Ze_x$ and $R=Z\mathbb Z^{84}$. Write $s=\sum z_x$, and $d_i,b_i$
for the sum and signed sum of the $z_x$ incident with axis $i$.
The parent incidence has image all vectors of even total, so the only
restrictions are $\sum d_i=2s$ and $b_i\equiv d_i\bmod2$. Then
```math
 \|Zz\|^2=3z^tz-z^tCz+s^2/4-d^td/4-b^tb/8,\qquad
 \det R=2^{-21}7^{44-r}
```
where $r$ is the Seidel rank at seven. The dual $`R^*`$ consists of
$y\in N$ with $\sqrt7 y$ integral. It satisfies $`7R^*\subset R`$.

Label the axes by the nonzero binary triples, let $L$ be the code
of evaluations of linear forms and $L^\perp=L+\langle\mathbf1\rangle$.
Take $M\subset R$ with $s,d,b$ even and $b/2\bmod2\in L$.
In fact $Zz\in R^*$ implies $4\mid b_i$ by changing one sign in
$Z^tZz$, hence $d_i$ is even and $s$ is even by the entry formula.
Thus the restrictions defining $M$ have index $2^{6+1+4}$ in $R$.
The norm formula makes $M$ integral with norm parity $s/2$ and
determinant $2\cdot7^{44-r}$. It contains the 42 sums of opposite
labels $r_x+r_{-x}$ of square $5-2C_{x,-x}$.

For its even part the 2-primary discriminant group has orthogonal
generators of orders two and four, norms $1/2,1/4\bmod 2$.
Take respectively $d=0$ and $b/2$ a Fano line, then $b=0$ and
$d$ twice a unit vector. The norm formula and its polarization
verify these claims and the orders account for the full 2-part.
The normalized Gauss sum is $i$ at two. By
[Milgram's formula](../lean/Conway99/LatticeGauss.lean) it is
$-1$ at seven since the rank is 30. The 7-part is elementary.
Removing hyperbolic planes preserves its normalized sum, and a
one-dimensional form at seven has imaginary sum. A maximal isotropic
extension $M'$ of $M$ at seven therefore leaves an anisotropic plane.
Glue it to the opposite discriminant form of perpendicular vectors
$\beta,\gamma$ of squares 14 and 7. Both planes are anisotropic, and
at two the bilinear pairing is unique. This gives an odd unimodular
lattice in dimension 32.

Here is why one can choose the gluing to avoid units. For a vector
$w$ with projection $y$ on $N$, put $\rho=\sqrt7 y$, $B=w\cdot\beta$,
$H=w\cdot\gamma$. Then
```math
 7w^2=\rho^2+B^2/2+H^2,\qquad
 \rho_{i\sigma,j\tau}\equiv
 (e-c_i-c_j)/2-(\sigma\epsilon_i+\tau\epsilon_j)/4\pmod1.
```
Indeed $`y\in M^*`$ is represented modulo $`R^*`$ by $Zz$ with
$s,d,b$ even and $b/2\bmod2\in L^\perp$, by the index and the
order-two generator above. In $Z^tZz$ take $e=s/2\bmod2$, absorb
$d_i/2$ into the sign $\epsilon_i=\pm1$ on the support $T$ of
$b/2\bmod2$, and use a bit $c_i$ off $T$. Unused entries are zero.
The weight $h=|T|$ has parity $B$. Thus
$\rho^2\ge 3h/2+k$, with $k$ counting pairs off $T$ having
$e-c_i-c_j$ odd. Each pair inside $T$ costs at least $1/2$, and
each crossing pair at least $1/4$.

For a unit, $y\ne0$ by the gluing and $h<7$. For $h=0$ an integral
$\rho$ needs at least four of each sign counted with multiplicity
by $C\rho=-4\rho$. A nontrivial cut or its complement with $k\le7$
is a star of six pairs. At most one integral entry outside the star
is nonzero, impossible as an outside point has only four neighbours
in it. Inside the star the induced degree is two, again impossible.

For $h=3,4$ and $e=1$ the minimum $k$ is respectively two or one,
forcing the most even split off $T$ and equality in all costs. The
half entries within $T$ join opposite signed ends for the signs
$\epsilon_i$. Their total at positive ends equals that at negative
ends, so the two totals at crossings must agree by $D\rho=0$. They
are opposite and nonzero for $h=4$. For $h=3$ each total vanishes.
The internal halves alternate on a six-cycle and each of the two
equal-bit pairs off $T$ has checkerboard signs.

For $e=0$ the bits off $T$ are constant by the cost bound. Each
signed end of $T$ has minimal crossing sum of magnitude $(7-h)/2$
and at most $(h-1)/2$ available from internal halves. For $h=3$
the six deficits of one cost at least three extra in total, since
a unit correction at a quarter costs at least $1/2$ and an integral
change at two ends costs at least one. For $h=4$ the minimal crossing
sums require all internal halves to oppose them. A single integral
change cannot help, since an internal integer connects opposite
ends, and an external change leaves an unbalanced external row.
With at most one extra in the norm, changed quarters must occur
in an opposite pair at one external end. They leave one row of
each sign requiring correction and flipping a half changes two
rows of the same sign. Hence all costs are minimal.

The surviving profiles have $\rho^2=6$ for $h=4$ and $13/2$ for
$h=3$. Their lines in the 7-plane, with form $7y^2\bmod7$, have
nonsquare norm. There are four such lines in two orthogonal pairs.
For vectors of the same norm in this plane the dot product divided
by that norm belongs to $`\{0,\pm1,\pm2\}`$, by $a^2+b^2=1$.

* For $h=4$ the entries of $4\rho$ are
  $\sigma t_i a_{ij}+\tau t_j a_{ji}$ for signs $t_i$ supported
  on $T$ and $a_{ij}=1-2[j\in T]$. Distinct supports meet in two,
  and their dot products for $\rho$ are $0,\pm1$. Equal supports
  give $0,\pm3,\pm6$. The ratio test leaves only parallel or
  orthogonal lines, so these occupy at most one orthogonal pair.
* For $h=3$ the same expression describes the part odd in the
  signs. Each active row has $a_{ij}$ a common balanced sign
  pattern off $T$ and a cyclic skew sign matrix times $\delta=\pm1$
  on $T$. The even part of $4\rho$ is $\pm2\sigma\tau$ on the
  two equal-bit pairs. Distinct supports meet in one and give a
  half-integral dot product of magnitude at most $5/2$, using
  the balanced rows of length six and at most one shared checkerboard.
  Distinct splits on the same support give a half-integral dot
  product of magnitude at most $3/2$. For the same split, fix the
  common sign pattern and negate one vector if necessary to have
  $t\cdot t'=3$ or $1$. The dot product is
  $(1+\delta\delta'/2)t\cdot t'+q$ with $q=0,\pm2$.
  Orthogonality modulo seven forces $q=2$ and either equal $t$
  with opposite $\delta$, or $t\cdot t'=1$ with equal $\delta$.
  The difference is then an integral eigenvector of square six
  or is supported on a star of induced degree two. Both are
  impossible. Thus these lines contain no orthogonal pair.

Choose the image of the $\beta$ line outside the $h=3$ lines in
an orthogonal pair free of $h=4$ lines. Its perpendicular is then
free of $h=4$ lines. Such a choice gives an anti-isometry, since
both basis norms must become nonsquares. A unit at $h=3$ would
require $B=\pm1,H=0$ and at $h=4$ would require $B=0,H=\pm1$.
This excludes both. No incompatibility of the remaining short
vectors with the markings has yet been shown.

## A count on the positive eigenspace

This is a paper calculation. Write $F=\ker(A-3I)$ over the reals and
$P$ for its projector. Use the
[positive lattice and binary auxiliary form](https://github.com/1337isnot1337/conway-99/blob/main/research/eigenlattices/positive_lattice.md).
For an integral field $b$ satisfying
```math
 A b=3b+a\mathbf1,\qquad \sum b_i=9a,\qquad b^tb=k,
```
put $x=(b-a\mathbf1/11)/\sqrt7$. Record its residue $[x]$ as the
class of $b-a\mathbf1/11$ in the reduction modulo seven of $F\cap
\mathbb Z^{99}$ modulo $W$. This quotient $D$ is a split orthogonal
space of dimension $2h=54-r$. The form is the ordinary dot product.
In particular $h\ge6$.

Here is a necessary count with no chosen automorphisms. Use all the
fields in the following table, including both signs at $a=0$.

| $a$ | $k$ | $n=11x^2/2$ | weight |
|---|---|---|---|
|0|14|11|$-57$|
|3|29|17|$-3$|
|4|36|18|$-5$|
|1|25|19|$1$|
|2|30|21|$3$|
|0|28|22|$-1$|
|5|51|24|$1$|

Every maximal totally isotropic subspace of $D$ contains fields of
**total weight 1693**, counting by residue. In particular let $u$ be
the weight at zero, $m=1693-u$ and $f(R)$ the weight on a singular
projective point $R$ excluding the zero residue. Then
```math
 \sum_R f(R)=m(7^{h-1}+1),\qquad
 \sum_{R\subset Q^\perp} f(R)=m(7^{h-2}+1)-7^{h-2}f(Q)
```
for every singular point $Q$. Indeed, average the condition over all
maximal subspaces and then over those through $Q$, using the quotient
$Q^\perp/Q$ in the second count. A split space of dimension $2h$ has
$(7^{h-1}+1)(7^h-1)/6$ singular points by counting pairs of orthogonal
$h$-tuples in hyperbolic coordinates. Transitivity follows by extending
a singular vector to a hyperbolic basis.

The 99 fields $b=(A+4I)e_i$ contribute 297 at zero. For instance, if
only these occur at zero and the only nonzero residues in the table
come from $(5,51)$, there must be at least
$1396(7^5+1)=23463968$ such fields. Neither restriction is imposed by
the count. A contradiction would follow by forcing the left sides to
disagree with the formulas. In particular a bound just on weight-one
fields requires simultaneous control of the other terms.

### Calculation

Let $B=\sqrt7 P\mathbb Z^{99}_0$ on the sum-zero inputs. As
$7P=4I+A-2J/11$, the lattice is even. Its dual consists exactly of
the $x$ above, since $\sqrt7 x$ has integral coordinate differences
and belongs to $F$, forcing the common residue into
$\frac1{11}\mathbb Z$. The vectors $p_i=\sqrt7 P e_i$ have common
class of order eleven. Indeed the kernel contains $(A-3I)e_i$ of
sum eleven and $p_i^2=42/11$. The lattice generated by the $p_i$
is $`\sqrt7(F\cap\mathbb Z^{99})^*`$ by primitivity. At every prime
other than seven and eleven there is no discriminant, and at eleven
the class of $p_i$ gives the whole discriminant since the projector
has denominator eleven there with numerator of rank one. At seven
the image of $7P$ contains seven times the integral part of $F$
locally, and reduces to $W$ since $7P=S/2\bmod7$. Consequently the
7-part of $`B^*/B`$ is precisely $D$, the pairing after multiplying by
seven. The 11-part has normalized Gauss sum $-i$ from $42/11$.
[Milgram's formula](../lean/Conway99/LatticeGauss.lean) gives $-i$
also for the full group. Thus $D$ is split, by removal of hyperbolic
planes and the elementary Gauss sums in dimensions one and two.

Extend $B$ at seven by the chosen maximal space, obtaining $M$ of
determinant eleven. A dual vector $x$ belongs to $M^*$ just when
$[x]$ is in that space. Glue to the even binary form with Gram matrix
$`\left(\begin{smallmatrix}2&1\\1&6\end{smallmatrix}\right)`$. In the
dual of the binary form take coordinates $(t,\sqrt{11}v)/\sqrt{22}$
with $t,v$ integers of equal parity. Glue by $t\equiv-a\bmod11$.
Indeed $x\cdot p_i=b_i-a/11$, and the two discriminant pairings
cancel on the generator with $a=2,t=-2$. The resulting rank-56
lattice is even unimodular.

Set $l=(t^2+11v^2)/4$ and $Z=t+i\sqrt{11}v$. The theta exponent
is $(n+l)/11$. Up to negation one can take $0\le a\le5$. Through
$n=33$ the possible indices are
$0,11,17,18,19,21,22,24,28,29,30,32,33$. Use $14n=11k-9a^2$,
$k\ge9a$, the [support bound](../lean/Conway99/SquareSyzygyPositiveDistance.lean)
of twelve at $a=0$ for nonzero vectors, and exclude $(1,11)$.
The latter has a single negative entry or a single double. A negative
entry would require negative neighbour sum. A double must see all
seven singles, each of which can see only one more single by local
matching, too few for the required sum four.

For reproducibility use the six harmonic polynomials
```math
 1,\quad \Re Z^2,\quad 27l-n,\quad
 \Re Z^4,\quad (27l-3n)\Re Z^2,\quad\Re Z^6.
```
Write $c_j$ for the sum of a polynomial on exponent $j$.
By the [weighted theta transformation and modular form dimensions](https://arxiv.org/pdf/0706.3082#page=3),
for degrees $0,2,4,6$ respectively the following row times
$(c_0,c_1,c_2,c_3)^t$ vanishes. The rows follow by expanding
$E_4^i E_6^j$ with $4i+6j=28+\deg$ through exponent three.
```math
 \begin{pmatrix}
 -15590400&-151740&-192&1\\
 6874560&99180&552&1\\
 -2611200&-50220&-432&1\\
 880320&22140&312&1
 \end{pmatrix}.
```
Multiply the six relations in polynomial order by
$5/1792,79/126720,5/59136,-1/101376,1/63360,-1/184320$ and add.
For each index $n$ use the sum over $t,v$ of the indicated binary
form coefficient with $l=11j-n$, $t\equiv-a\bmod11$. Double it at
$a>0$ for the opposite charge. The coefficients in index order are
$-1693,-57,-3,-5,1,3,-1,1,0,0,0,0,0$, giving the count.

## A signed count at an edge

Paper argument, unchecked in Lean. In the [Lorentzian space](#changing-the-lattice-at-a-point)
let $L$ be generated by the $q_i$. Then $7L^*\subset L$ since
$\sum_i(q_i\cdot u)q_i=7u+2(h\cdot u)h$, by the Gram identity.
There is an odd unimodular extension $K$ of $L$ plus two copies of
the binary form $`\left(\begin{smallmatrix}2&1\\1&4\end{smallmatrix}\right)`$.
Indeed one can split off any characteristic unit $h+2q_i$ first.
The remaining even lattice has rank 48 and elementary discriminant
at seven. Its normalized Gauss sum is one by
[Milgram's formula](../lean/Conway99/LatticeGauss.lean), so this
space is split. Glue a maximal totally isotropic subspace. The
extension has odd index, so $h$ stays characteristic.

Take a triangle $xyz$. The two wings at $x,y$ have twelve vertices
each, with mate matchings within and a perfect matching between.
Together the matchings form cycles of length divisible by four,
by alternating the two kinds of edge. Take every other vertex on
each cycle to obtain an independent set $I$ of twelve. Put
```math
 r=q_x+q_y,\quad H=h+2r+\sum_{i\in I}q_i,\quad
 w_\epsilon=H+\sum_{i\in I}\epsilon_i q_i,\qquad \epsilon_i=\pm1.
```
Here $r^2=4$, $r\cdot H=-6$, $H$ is perpendicular to the twelve
$q_i$, $H^2=-37$ and $w_\epsilon$ is characteristic of norm $-1$.
For any $b\in K$ put $a_i=b\cdot q_i$ and $c=-b\cdot H$. Define
```math
 D(b)=[X^c]\prod_{i\in I}(X^{a_i}-X^{-a_i}).
```
Then, with $\lambda_2=48$ and $\lambda_4=1$,
```math
 \sum_{j=2,4}\lambda_j
 \sum_{\substack{b\in K,\ b^2=j\\D(b)\ne0,\ 3\nmid a_i\ (\forall i)}}
 D(b)\big(4c^2-111j\big)=0 .
```
Each summation is finite since $D(b)\ne0$ requires $b\perp w_\epsilon$
for some $\epsilon$. In particular $\pm r$ contribute $132000$ in total.

For the proof use the even unimodular lattice $K\cap w_\epsilon^\perp$
and the vector $p=H-37w_\epsilon$ of square $1332$ in it.
The theta series weighted by the harmonic polynomial
$4(p\cdot b)^2-111 b^2$ is a [cusp form of weight 26](https://arxiv.org/pdf/0706.3082#page=3).
It is a multiple of $\Delta E_4^2 E_6=q-48q^2+\cdots$.
Sum the resulting relation with weights $\prod_i\epsilon_i$.
Whenever $3\mid a_i$, reflecting $b$ by subtracting $2a_iq_i/3$
and flipping $\epsilon_i$ pairs the terms with opposite signs.
Use the first such $i$ in a fixed order. Regrouping gives the formula.

The open issue is cancellation against the known contribution.
Projecting onto the twelve $q_i$ costs $\sum a_i^2/3$, but this
is **not** a lower bound on $b^2$ in the Lorentzian space. The
bound is $b^2\ge\sum a_i^2/3-c^2/37$. Norm two and readings of
absolute value larger than one cannot simply be dropped.

## Two adjacent neighbourhoods

For every edge $xy$ the elements of $\ker(A\bmod3)$ supported on
$N(x)\cup N(y)$ are precisely the multiples of $(A+I)(e_x-e_y)$, by
[`Wing.kernel_iff`](../lean/Conway99/WingKernel.lean). With $z$ the
common neighbour, write $`X=N(x)\setminus\{y,z\}`$ and
$`Y=N(y)\setminus\{x,z\}`$. The generator is $1_X-1_Y$.
[`Wing.independent`](../lean/Conway99/WingKernel.lean) gives independence
after removing one vertex of $X$. Interchanging $x,y$ handles $Y$.
[`Wing.balance`](../lean/Conway99/WingMatching.lean) compares the two multisets
of values before the [integer moment bound](../lean/Conway99/WingMoments.lean).

In the signed count this rules out $(\sum_{i\in I}a_iq_i)/3\in K$
when some $a_i$ is nonzero modulo three, by pairing with every $q_j$.
It does not force any such relation. The cancellation problem remains.

On 2 January 2027 the three modules built on the Lean version above.
All 35 lemmas and theorems use only the three standard axioms.
The joint kernel replay passed. A fresh reader checked the three compiled
statements against the pre-proof locks. The locks printed local notation
for the wings and the field. Lean separately accepted the compiled theorems
at the locked types with those bindings. No mismatch was found.

```sh
(
  set -e
  lake build +Conway99.WingKernel
  set -- $(sed -n '/^#print axioms Conway99.Ternary.Wing.mem_side$/,/^#print axioms Conway99.Ternary.Wing.independent$/s/^#print axioms //p' conway-99/lean/Conway99/Audit.lean)
  test "$#" -eq 35
  {
    printf '%s\n' 'import Conway99.WingKernel'
    printf '#print axioms %s\n' "$@"
  } | lake env lean --stdin
  mkdir -p .scratch
  lake env leanexport Conway99.WingKernel -- "$@" > .scratch/wing.export
  lake env leanchecker-paranoid --from-export .scratch/wing.export
)
```
