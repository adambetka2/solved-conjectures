# Commuting pairs

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](root_compression.md) · [Next](binary_tests.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Comparing the two spaces on the same columns

Fix any vertex $x$, and use $N,O,R,P,C,H$ as in [(7)](triangle_vanishing.md#completing-the-mixed-matrix). In particular $C$ denotes adjacency on $O$, and $R$ denotes label-to-site incidence. Compare the mixed space $M$ with the [centered commuting space](restricted_periods.md#removing-columns-of-periods) $C_0$. We have
```math
 \dim C_0=m+66
```
by [dual_square_identity](../../lean/Conway99/BalancedMargins.lean). Indeed each commuting matrix sends the constant vector into its span by the simplicity of the top eigenvalue, and $J-I-A$ realizes a nonzero constant output.

For any far symmetric matrix (zero diagonal and edges), let $\sigma$ exchange the diagonals on each square. Write $D_*=I+2A$ and put
```math
 \mathcal W_x=\{W=W^t\text{ far and centered, supported on }O\times O:
      D_* W D_*=49\sigma W\},\qquad w_x=\dim\mathcal W_x .
```
**[Theorem W1 in Lean](../../lean/Conway99/CommutingPairs.lean).** At every root,
```math
 \boxed{2m\le1011+w_x.} \tag{W1}
```
In particular $w_x\le90$ at one root suffices to prove $m\le550$. If $m\ge551$, then $w_x\ge91$ at every root. Even requiring a further zero column at any one site leaves at least 21 dimensions. The number 91 counts pairs of matrices, allowing one member of a pair to vanish.

**Proof.** Consider pairs $(X,B)\in M\oplus C_0$ with $Xe_x=B e_x=0$. This costs at most $2\cdot83$. Their principal blocks on $N[x]$ vanish by the two square rules. Also $X A e_x=B A e_x=0$. Thus the difference of the $O,N$ blocks belongs to the space
```math
 D_{p,a}=0\quad(a\in p),\qquad D\mathbf1=0,\qquad D^t\mathbf1=0.
```
Its dimension is $14\cdot72-84-14+1=911$. The 1008 positions are the edges of a connected bipartite graph, since any two labels have a common incident site in this graph and every site has twelve incident labels. Thus the vanishing sums have just the one dependence.

Require the two blocks to agree. On centered matrices conjugation $W\mapsto D_* W D_*/49$ acts by $+1$ on the two pure blocks and $-1$ on the mixed block. This follows from the values $7,-7$ on $E,F$. The map
```math
 (X,B)\longmapsto W=B-X,\qquad
 X=(\sigma W-W)/2,\quad B=(\sigma W+W)/2
```
identifies the resulting space with $\mathcal W_x$. For the reverse inclusion, $\sigma W$ is centered by the reflection equation, and both $W$ and $\sigma W$ have zero column at $x$. Moreover $\sigma W$ vanishes on the block on $N[x]$. The two block decompositions and the square signs now give the inverse. This proves $w_x\ge 2m+66-166-911$. A site has twelve neighbors among the 83 other sites. Its column in $W$ costs at most $71-1=70$ more. $\square$

The common $O,N$ block $Y$ has more zeros than the difference space used to count it. It vanishes on $K_{\bar a}$ in column $a$ because the two square rules have opposite signs across the matching. Also $RY=0$ since one equation makes it symmetric and the other makes it skew. Thus
```math
 Y\mathbf1=0,\qquad RY=0,\qquad
 Y_a\text{ supported on }O_a .
```
These local conditions leave $14\cdot48-70=602$ dimensions before testing the site entries, by the [three-axis sum argument](triangle_vanishing.md#the-local-data). They do not say that the common block determines the pair.

### Lean verification

On 30 December 2026 an independent statement review checked W1, the identification of the pair space and the reading result against this argument. The following declarations in `Conway99.Correspondence` built with only `propext`, `Classical.choice` and `Quot.sound`.

- [`boundary_budget`](../../lean/Conway99/ChannelBoundary.lean) gives dimension 911 for the ambient space of allowed blocks. The actual differences need only lie in that space.
- [`commuting_bound`, `commuting_site`, `commuting_threshold` and `commuting_survivors`](../../lean/Conway99/CommutingPairs.lean) give W1, the one-site inequality $`2m\le1081+\dim\{W\in\mathcal W_x:We_p=0\}`$ and the numerical implications.
- [`pair_reflection` and `pair_recovery`](../../lean/Conway99/ExteriorReading.lean) identify the fixed space with the displayed reflection equation on supported matrices and characterize membership by unique recovery of the ordered pair.
- [`channel_reading` and `exterior_reading`](../../lean/Conway99/ExteriorReading.lean) prove that a zero on either diagonal of each square forces the fixed matrix to vanish. The first applies globally. The second requires this only on exterior squares. Apply it to a difference for injectivity.

The [locked target](../../lean/Conway99/CommutingLimit.lean) asks for at least one root with $w_x\le90$ in every graph with the stated parameters. The choice of root may depend on the graph. The proofs below use no hypothesis about automorphisms.

### A binary test on 1071 squares

The whole pair **is** determined by one arbitrarily chosen entry of $W$ on each square wholly within $O$. No compatibility between the choices of diagonals is needed. Moreover a binary test on these same squares gives a sufficient criterion for the upper target.

Let $Z$ be the symmetric binary matrix given by a value on both diagonals of each such square and zeros elsewhere. There are [1071 variables](triangle_vanishing.md#remaining-equations). Put $D(Z)=AZ+ZA$ over $\mathbb F_2$. Impose the following linear conditions.
1. $Z\mathbf1=0$, and $D(Z)$ takes equal values on opposite diagonals of **all** squares.
2. $R Z_{OO} R^t=0$ and $`D(Z)_{a,p}=0`$ for $`p\in K_{\bar a}`$.
3. For each label $a$, $`\sum_{p\in K_a} D(Z)_{a,p}=0`$ and $`\sum_{p\in O_a} D(Z)_{a,p}=0`$.

Write $b_x$ for the dimension of this binary space. Then
```math
 w_x\le b_x,\qquad
 \mathop{\mathrm{rank}}\nolimits_{\mathbb F_2}(\text{listed conditions})\ge981
 \quad\Longrightarrow\quad m\le550 . \tag{W2}
```
One may omit redundant sums, which are displayed to describe the common block.

**Proof.** Use the saturated lattice of integral $W\in\mathcal W_x$. Reduction modulo two preserves its dimension since if $W$ is even then $W/2$ lies in the same lattice. This is the [integral reduction argument](../../lean/Conway99/PrimeReduction.lean). The reflection equation gives $W\equiv\sigma W\bmod2$. Thus the reduction $Z$ has precisely the allowed support, even though $W$ may be nonzero on pairs of sites sharing a parent. In particular vanishing on a choice of one entry per exterior square makes $W$ even. A nonzero rational solution with those zeros could be scaled to a primitive integral one, a contradiction.

Both $X,B$ from the inverse are integral. Expanding the reflection shows
```math
 49 X=-24W+AW+WA+2AWA,\qquad X\equiv D(Z)\pmod2 .
```
This gives the first condition and the vanishing on the opposite strip. The $N,N$ block of the reflection gives $4R W_{OO} R^t=0$ over the integers. Reduction **after division** gives the other condition. The last sums follow from the support and centering of $Y$. This proves (W2).

**W2 in Lean.** [`commuting_integral`](../../lean/Conway99/CommutingStrips.lean) uses $-X,B$ as its signed and equal members. Their sum is $W$. [`commuting_initial`](../../lean/Conway99/CommutingTests.lean) identifies the first residue space with the kernel of items 1 and 2 on exterior variables. [`commuting_strip_sums`](../../lean/Conway99/StripSums.lean) derives item 3 from these conditions. [`commuting_squares`, `commuting_exterior_dimension` and `commuting_rank_bound`](../../lean/Conway99/CommutingSquares.lean) give the square count, the dimension 1071 before testing and $w_x+\rho_x\le1071$, where $\rho_x$ is the rank of items 1 and 2.

### Deleting columns over the binary field

Deleting one site $p$ removes 51 variables. Its 71 nonneighbors among the sites include ten sharing each parent. On the other 51 entries the total sum and the sums over the two opposite strips are independent. Thus the column costs at most 48 dimensions on solutions. [`commuting_short_rank` and `commuting_short_target`](../../lean/Conway99/CommutingShortening.lean) show that rank **978** on the remaining 1020 variables suffices. This improves the earlier sufficient rank of 1000 from W1. The rank estimate itself remains open.

Suppose $p,q$ are adjacent sites with a common parent. Once the binary column at $p$ vanishes, each neighbor of $p$ gives a zero in column $q$ by the opposite diagonal rule. [`commuting_shared`](../../lean/Conway99/CommutingSites.lean) leaves at most 41 entries. [`commuting_sum_rank` and `commuting_column_cost`](../../lean/Conway99/CommutingColumns.lean) still give three independent sums. The two columns therefore cost at most $48+38=86$. If $w_x\ge91$, at least 43 binary dimensions survive the first deletion and at least five survive both, at every lifting level. These are zeros in the binary reduction. See [`commuting_link_survivors`](../../lean/Conway99/CommutingShortening.lean).

### Exact lifting criterion

Let $L$ be the [integer system](../../lean/Conway99/CommutingEquations.lean) on pairs $z=(-X,B)$ imposing both square rules, their matrix equations, support and centering of the sum, the incidence equations and the opposite strip zeros. For $k\ge0$ let $d_k$ be the binary dimension of the reductions of sums admitting a solution modulo $2^{k+1}$. In Lean the submodule is [`rootResidues G x (2^k)`](../../lean/Conway99/CommutingResidues.lean). In particular $d_0=b_x$.

Define $D_k$ to consist of the vectors $v\bmod2$ for which $Lz=2^k v$ over the integers for some $z$. The spaces increase since the pair can be doubled. For a solution modulo $2^{k+1}$ compute $u=Lz/2^{k+1}\bmod2$. [`commuting_correction`](../../lean/Conway99/CommutingDefects.lean) says that the binary sum lifts one level further exactly when $u\in D_k$. The choice of lift at the intermediate levels can change. For the first correction $D_0$ is the binary image of $L$.

[`commuting_defect_rank`](../../lean/Conway99/CommutingDefects.lean) gives
```math
 \rho_x+(\dim D_k-\dim D_0)+d_k=1071. \tag{W3}
```
[`commuting_stable`](../../lean/Conway99/CommutingSaturation.lean) proves $d_k=w_x$ for all sufficiently large $k$. The [integer correction lemma](../../lean/Conway99/BinarySaturation.lean) uses stabilization of the increasing submodules $`\{v:2^k v\in\mathop{\mathrm{im}} L\}`$. After stabilization, $Lz=2^{k+1}v$ implies $Ly=2^kv$ for some integral $y$. Then $z-2y$ is exact and has the same parity. No numerical stabilization depth follows here.

Thus [`commuting_defect_iff`](../../lean/Conway99/CommutingDefects.lean) gives
```math
 w_x\le90\quad\Longleftrightarrow\quad
 \exists k\ge0,\quad \rho_x+\dim D_k-\dim D_0\ge981.
```
The missing estimate is a lower bound on this combined rank for one root. Counting the equations before removing dependencies does not give such a bound.

### A trace test modulo four

[`commuting_pulse_test`](../../lean/Conway99/CommutingTrace.lean) gives binary equations for a sum $Z$ to lift modulo four. Work over $\mathbb Z/4$ to find the test matrices. For $s=1,-1$, take any $T$ and let $S$ vary in the span of $E_{ji}+sE_{ba}$ for squares $i,a,j,b$ in cyclic order. Use $C$ whenever
```math
 H=AT+sTA+\mathbf1_{s=1}T+S-2C,\qquad H+H^t=0.
```
This condition allows a diagonal entry of order two. Reducing $C$ modulo two gives the respective tests
```math
 \mathop{\mathrm{tr}}(D(Z)C)=0\quad(s=1),\qquad
 \mathop{\mathrm{tr}}((Z+D(Z))C)=0\quad(s=-1).
```
Indeed the corresponding lifted member of the pair is symmetric with zero diagonal, so its trace pairing with $H$ vanishes. The two matrix equations and the square signs cancel the terms other than $-2C$. Division by two leaves the binary test.

Let $\tau_x$ be the joint rank of these readings on the W2 kernel. [`commuting_pulse_rank` and `commuting_pulse_target`](../../lean/Conway99/CommutingTrace.lean) give $\tau_x\le\dim D_1-\dim D_0$. Thus $\rho_x+\tau_x\ge981$ suffices. No lower bound of this size or converse for the trace tests has been established.

### Two rational columns

Write $Z=\sigma W$ over $\mathbb Q$ in this section and let $P_F$ project onto the $-4$ eigenspace. For **any** two sites $p,q$, define
```math
 H_{x,p,q}=\{W\in\mathcal W_x: Ze_p=0,\ P_FZe_q=0\}.
```
[`commuting_mirror_rank`](../../lean/Conway99/MirrorColumns.lean) bounds the first cost by 48. [`mirror_free` and `mirror_rank`](../../lean/Conway99/MirrorRestriction.lean) bound the second by 38. The projected column vanishes at $x,q$, the two parents of $q$ and their two mates. Evaluations on any six vertices of the 44-dimensional negative eigenspace are independent.

[`mirror_pair_bound`, `mirror_survivors` and `mirror_target`](../../lean/Conway99/MirrorPairs.lean) give
```math
 w_x\le86+\dim_{\mathbb Q} H_{x,p,q}.
```
If $w_x\ge91$ or $m\ge551$, at least five independent rational **matrices** survive at every such pair. A bound of four at one choice would suffice. The second column $Ze_q$ satisfies $A Ze_q=3Ze_q$ and is supported on the 51 exterior partners of $q$. It may be zero. [`mirror_far_dimension`](../../lean/Conway99/MirrorSupport.lean) proves that the ambient space of eigenvectors with this support has dimension **at least ten**. The support restriction alone cannot give the required ceiling of four. One still needs to control which columns extend to whole matrices and the kernel of this column reading.

### Remaining comparisons on paper

The following approaches are unverified. They do not enter the Lean bounds.

* **Keep the actual two ranks.** Let $a$ be the rank of $Ze_p$ on $\mathcal W_x$ and $b$ the rank of $P_FZe_q$ after $Ze_p=0$. Rank-nullity gives $w_x=a+b+\dim H_{x,p,q}$. Let $e$ be the dimension of the realized $Ze_q$ on $H_{x,p,q}$ and $k$ the dimension left when both full columns vanish. It suffices to show $e+k\le4+(48-a)+(38-b)$ for one choice. This allows for a loss in either reading. Neither the ten-dimensional lower bound on the ambient column space nor a bound on $e$ alone controls this sum.
* **Couple the roots.** Fix $x$ and take $t$ of its neighbors $i$. For a tuple $W_i\in\mathcal W_i$, put $W=\sum_i W_i$. Each summand already kills $e_x$. Kill $(\sigma W)e_x$ at cost at most 83. The remaining boundary reading of $W$ costs at most 911 by W1. If all $w_i\ge91$, this leaves at least $91t-994$ dimensions of tuples with $W\in\mathcal W_x$. At $t=11$ this requires at least seven independent relations between root spaces. A bound on such relations is missing.
* **Check the scope of local turning.** A proposed obstruction starts with the 1071 variables and imposes W2 except turning. The proposed costs are 83 for centering, 161 for the opposite strips and 70 for the remaining double incidence. In the last count the unordered total of $RZR^t$ vanishes because an exterior pair has four distinct parent labels. For a linked pair of sites, the remaining question is whether one can impose turning on twelve suitably chosen labels and the two sites at cost at most $12\cdot48+70$. If so, at least 111 dimensions would survive that subset of tests, including at least 25 after deleting both columns. This would rule out a proof using only that subset. Turning at the other squares and lifting are independent issues.

* **Compare global lifts.** For $s\ge1$ let $h_s$ count the binary dimensions of global signed solutions lifting modulo $2^s$, without the root requirements. The proposed lower bound is $d_{s-1}\ge 2h_s-1011+\mathbf1_{s\le2}$. Two steps need verification. First compare the centered commuting solutions with the signed solutions over $\mathbb Z/2^s$ using the transpose of the map from centered skew matrices $J$ to the opposite-diagonal sums of $AJ-JA$. The predicted difference of residue dimensions is $66+\mathbf1_{s\le2}$. Then justify a loss of at most 1077 residue dimensions for imposing the root conditions. The proposed costs are 166 for the two root columns, $78+77$ for the incidence blocks, $77+77$ for the opposite strips and 602 for the remaining boundary. The argument must control reduction images of kernels through successive powers of two. Ordinary rational rank-nullity does not settle that step.

### Verification of W2 and its extensions

On 30 December 2026 both the targeted build and `lake build +Conway99 +Conway99.Audit` succeeded. A joint `leanexport` replay through `leanchecker-paranoid --from-export` accepted the 97 lemmas and theorems selected below. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. A reader who had not seen the proofs translated the principal compiled statements and checked the definitions against W2, the lifting criterion, the trace test and the rational column conditions. The [audit](../../lean/Conway99/Audit.lean) includes the main declarations. Run from the repository root in Zsh.

```zsh
set -o pipefail
dir=conway-99/lean/Conway99
files=(
  "$dir"/Commuting{Limit,Strips,Residues,Tests,Squares,Sites,Columns,Shortening}.lean
  "$dir"/Commuting{Equations,Saturation,Defects,Trace}.lean
  "$dir"/{BinarySaturation,StripSums}.lean
  "$dir"/Mirror{Columns,Restriction,Pairs,Support}.lean
)
roots=($(awk '/^(lemma|theorem) / {print "Conway99.Correspondence." $2}' "${files[@]}"))
lake build +Conway99.CommutingTrace +Conway99.StripSums +Conway99.MirrorSupport
(
  printf 'import Conway99.%s\n' CommutingTrace StripSums MirrorSupport
  printf '#print axioms %s\n' "${roots[@]}"
) | lake env lean --stdin
lake env leanexport Conway99.CommutingTrace Conway99.StripSums Conway99.MirrorSupport \
  -- "${roots[@]}" | lake env leanchecker-paranoid --from-export /dev/stdin
```
