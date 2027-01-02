# A contact filter after removing edge directions

## Statement on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For every finite graph with Mathlib parameters $99,14,1,2$ seek
```math
450\le m\le550,\qquad m=\dim_{\mathbb Q}\mathrm{squareSpace}(G).
```
For the prior work and the open case see the [literature record](../literature_status.md#before-starting-work). The current [ring bound](ring_patterns.md) uses up to two double moves. The [obstacle with higher moments](moment_limits.md) is a ring of at least three squares with moves at both endpoints. Keep at most two double moves and allow longer words in the single moves, on a smaller space. The [signed form](../derivations/period_signs.md#two-projections-and-their-signs) motivates eliminating the edge directions before estimating the rank.

Let $D$ be the space of opposed signs, $O$ the image of the skew edge boundary, $O_0$ its centered part, $L X=AX+XA+X$ and $\pi_H$ orthogonal projection onto $H$ for the entrywise rational inner product. Set
```math
 P=\pi_D-\pi_O,\qquad U=\mathrm{range}(P),\qquad
 T=\tfrac17 PLP,\qquad G=\tfrac1{49} PL(I-\pi_{L(O_0)})LP .
```
Here $G$ denotes an operator when it occurs with $P,T$. The square dimension should be calculated by
```math
 N=\{X\in U: GX=0\}=P(\mathrm{squareSpace}),\qquad
 \dim N=m-231-k+s
```
where $k$ is the edge kernel dimension and $s$ the dimension of the silent skew edges. Both $T$ and $G$ should vanish on $N$. The intended proof uses the minimum of $`\|L(X+Y)\|^2`$ over $Y\in O_0$ and the [known intersection dimension](../../lean/Conway99/EdgeSection.lean).

Try an operator $B$ of the form
```math
 B=P+\sum_{a>0} c_a T^a+\sum_{a,b\ge0}d_{ab}T^a G T^b.
```
All coefficients are rational and only finitely many are used. The required upper estimate is $`\|B\|_{\rm HS}^2 < 320-k+s`$, for which a value below 311 suffices. The squares of these expressions never use three $G$ factors. The existence of such coefficients with the indicated bound is a target.
