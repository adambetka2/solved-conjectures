# Reversal energy

## Statement on 29 December 2026

For every finite type and every simple graph $G$ satisfying
$G.\mathrm{IsSRGWith}\ 99\ 14\ 1\ 2$, bound
$b=\dim_{\mathbb Q}\mathrm{balancedSpace}(G)$ using the
[original equations](../../lean/Conway99/SquareBoundary.lean). The goals
remain $100\le b$ and $b\le99$. Together they would rule out every graph
in [the source problem](https://oeis.org/A248380/a248380.pdf#page=1).
The [existing proof](../../lean/Conway99/CubicRank.lean) gives $43\le b\le893$.
The [status comparison](../literature_status.md) leaves existence open.

The [two-lift decomposition of Bilu and Linial, §3.1](https://www.wisdom.weizmann.ac.il/~dinuri/courses/20-expanders/projects/bilu-linial.pdf#page=4)
splits functions on two sheets into even and odd functions. Apply it
to the two orders of each edge. Use both parity classes in a single
estimate for the two-step operator. The immediate test is whether this
rules out simultaneous equality in the two kernel estimates and
therefore lowers the bound on $b$ itself.
