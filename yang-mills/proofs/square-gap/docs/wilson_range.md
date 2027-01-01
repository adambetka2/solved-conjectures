# Coupling range for the physical Wilson operator

## Target fixed 26 December 2026

Use the isotropic four-dimensional Wilson weight on a periodic lattice with group SU(2), product Haar probability on the links and exponent $`\beta\sum_p \mathrm{Re}\,\mathrm{Tr}(U_p)/2`$, counting each plaquette once. For each $0\le \beta\le 11/5$ and each time unit $a>0$, find $n_0\ge 3$ and $m>0$ such that for every integer $n\ge n_0$ the physical transfer operator on the spatial $n^3$ torus satisfies
```math
\left\|(T_\beta/\lambda_0)|_{\Omega^\perp}\right\|\le \exp(-a m).
```
Include every momentum and centre sector. The threshold and the mass may depend on $\beta,a$ and must be independent of $n$. The intermediate objective is the same statement on $[0,3/2]$. These endpoints are Adam's requested targets. The quantity being extended is the range of the inverse coupling.

[The Lean statement](../lean/SquareGap/Range/Statement.lean) uses the operator, vacuum, eigenvalue and [gap predicate](../../../lean/MassGap/VolumeGap/Statement.lean) of [the existing theorem](../lean/SquareGap.lean), without changing boundary conditions or selecting a sector. The [operator construction](../../../lean/MassGap/VolumeGap/TransferOperator.lean) uses the real gauge-invariant Hilbert space.

## Starting point and question

The repository has a proof through $3/5$ and an openness argument with no explicit next endpoint. A bound for one fixed box does not give a common $m$. Theorem 1 of [Rajabu, periodic Wilson pressure, v1.3](https://zenodo.org/records/25503120) gives a computer-assisted bound through $0.8123$ for even periods at least 1012. [Shen, Zhu and Zhu](https://arxiv.org/abs/2204.12737) use a different normalisation and prove infinite-volume correlation decay at small coupling. [Francescato](https://hexagonmath.org/2612.00919v2) treats three dimensions. I found no proof of either target for the four-dimensional isotropic periodic operator. The search does not establish priority. A proof would put the indicated interval within a rigorous volume-uniform lattice regime. The continuum limit requires additional estimates as the cutoff is removed.

The [0.841 preprint](https://github.com/SYLforge/yang-mills-spectral-tests/blob/main/papers/wires.tex) concerns an area law, which leaves open the neutral sector. The [12 December archive](https://github.com/saigyujikingyo-png/yang-mills-math-tools/releases/tag/spatial-perimeter67-2026-12-12) states a bound on the full physical gap for all integer spatial sides at least four, through $0.870$. In the archive, `math_tools/handoffs/2026-12-12/variance67/README.md` starts with $Z(4^3,4)/Z(4^3,2)^2>0.94406$. Its enumeration and estimates have not been independently checked here. Neither claim is used as a premise.

## Checked range

[Results.YMSquareBound.Range.Direction.range_bound](../lean/SquareGap/Range/PhysicalGap.lean) gives $0\le\beta\le631/1000=0.631$ with the quantifiers above. This is a partial result. The requested endpoints remain open here. A fresh statement audit checked the physical space, vacuum, time unit and volume quantifiers. Lean reports only propext, Classical.choice and Quot.sound.

### Estimate for integrating a link

Write $Z(r)$ for the Haar integral of $\exp(r\tau)$ with $\tau$ the normalized trace, $m(r)=(\log Z)'(r)$, and $\psi(s)=\log Z(\sqrt s)$. The [Riccati comparison](../lean/SquareGap/Range/MeanBounds.lean) for $m'=1-m^2-3m/r$ gives
```math
L(s)=\frac{16(s+30)}{s^2+144s+1920}\ \le\ m(\sqrt{s})/\sqrt{s}\ \le\
U(s)=\frac{s^2+240s+5760}{24(s^2+80s+960)}
```
for $s>0$. Substituting these into $(s f^2+4 f-1)/(4s)$ gives [lower and upper estimates](../lean/SquareGap/Range/Curvature.lean) on $-\psi''(s)$. For a link with external field of length $r$ and plaquette coefficient $b$, its log integral is $\psi(r^2+b^2+2br\tau)$. [Taylor bounds](../lean/SquareGap/Range/TangentBounds.lean) price the deficit from the tangent at $\tau=0$ on both sides by multiples of $\tau^2$.

For the next integration let the first deficit lie between $2l\tau^2$ and $2u\tau^2$. If the new field is bounded by $R$, the [second moment](../lean/SquareGap/Range/LinkSpread.lean) is between $q=L(R^2)$ and $1-3q$. The [cost after the second integration](../lean/SquareGap/Range/LinkBounds.lean) includes $u(1-3q)-l(1-2l)q$ and the new tangent error. Keeping the lower bound on the deficit is important for the subtraction.

### Finite checks

The [calculation](../lean/SquareGap/Range/FieldIntervals.lean) specifies sixteen intervals. Lean derives all the coefficients from their endpoints. The square root iteration only proposes values, with [rational inequalities](../lean/SquareGap/Range/RationalBounds.lean) checking them independently. The kernel checks all 3,876 sorted assignments of four intervals. The [range criterion](../lean/SquareGap/Range/RangeCriterion.lean) supplies the symmetry argument and applies the [existing loss and thermal estimates](../PROOF.md). The [projection estimate](projection_overlap.md) separates the part that survives projection onto a pair of links. The [change of weight estimate](projection_overlap.md#change-of-weight) bounds the correlation error directly by the log error. The [conditional fourth-character estimate](angular_error.md) reduces the Taylor error charged at each integration and improves the earlier endpoint $5/8$.

The spatial and temporal prices are $(162918+2298|h|^2)/10^6$ and $(160427-3216|h|^2)/10^6$. At $\beta=631/1000$ their total at full field is $999999109/10^9$.

### Reproducing the screen

From the repository root, run

```sh
uv run --no-project --with numpy --with scipy python yang-mills/proofs/square-gap/experiments/field_search.py --bench 1000
LEAN_NUM_THREADS=3 lake build +SquareGap.Range.PhysicalGap
```

The [search](../experiments/field_search.py) compiles [a vectorized loop](../experiments/field_range.c) with Clang into a temporary directory. Add `--steps 40` to vary the intervals or `--no-quartic` to screen the earlier error estimate. The slack uses floating point and continuous prices before directed rounding. Its value has no role in the proof. Only Lean checks the interval choices.

## A test at a vertex

Group the terms in the square of the sum of heat bath projections. The sum over all pairs of parallel links in one transverse slice, including diagonal terms, is a squared norm. Different nonparallel links sharing a plaquette meet at a vertex. There are also pairs of opposite incident links at a vertex. They belong to different transverse slices. This suggests bounding the remaining terms using a gap greater than one on gauge-invariant functions at a vertex.

Label the eight outward links by $i=0,\ldots,7$, with $2j,2j+1$ opposite. At fixed exterior the density of these links is proportional to

$$
\exp \sum_{i>j,\ \lfloor i/2\rfloor\ne\lfloor j/2\rfloor}
   \langle x_i,x_j R_{ij}\rangle.
$$

Here $R_{ij}$ is a quaternion including the coupling. The observables $\overline{x_i}x_j$ are invariant under simultaneous left multiplication. For a real linear combination $F$ of their components, the [sampler](../experiments/star_gap.cpp) evaluates $HF$ for $H=\sum_i Q_i$ using the conditional mean of a single quaternion. The [script](../experiments/star_gap.py) estimates the minima of $\langle F,HF\rangle/\mathrm{Var}(F)$ and $`\|HF\|^2/\langle F,HF\rangle`$ on this span and evaluates both at the fixed action.

```sh
uv run --no-project --with numpy --with scipy python yang-mills/proofs/square-gap/experiments/star_gap.py --sweeps 200000 --beta .8 1.5 --twist flat random center
```

At $\beta=0.8$ with all twists equal to the identity, the fixed action gave about $0.857$ and $0.921$. At $\beta=1.5$ the pair span with random twists gave about $0.581$ and $0.593$. These are Monte Carlo diagnostics. They give a reason to look for other arguments and cannot certify a counterexample. In particular a bound on a sum of squares that simply discards the parallel squares appears to lose too much.

## Further estimates

The [pinned square](pinned_square.md) gives a proved obstruction to the specified prices at $0.87$. It concerns the local inequality.

The [thermal ratio](thermal_ratio.md), [adjacent times](adjacent_times.md) and [cubic moment](cubic_moment.md) reduce a common physical gap to finite-volume tests. The [comparison of normalized weights](normalized_weights.md) gives a [lower bound for the magnetic trial state](magnetic_trial.md). The required starting upper bounds remain open here. The [slice experiments](slice_experiments.md) measure terms in these estimates.

For the surface approach, see [two time cuts](time_cuts.md), [plaquette cumulants](plaquette_cumulants.md), [integrated weights](surface_weights.md), [cycle counts](cycle_count.md) and [the parity estimate](parity_tail.md). The tail estimate applies to a specified subclass of supports through $0.9$. A gap at that endpoint would also need control of small supports and intersections beyond the subclass.
