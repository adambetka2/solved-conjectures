# Simultaneous crossings

Let $G$ have parameters $(99,14,1,2)$ and let $Q$ have columns forming a basis of its rational $3$-eigenspace. Use the paired differences $B_L$ of any ordering of each triangle $L$ as in [crossing kernels](crossing_span.md). With $U_L=Q^TB_L$, put
```math
 C(t)=\sum_L t_L U_L\begin{pmatrix}0&1\\-1&0\end{pmatrix}U_L^T,
 \qquad p(t)=\mathop{\mathrm{Pf}}C(t).
```
A sign vector $\varepsilon$ assigns $-1$ on a set $s$ and $1$ elsewhere. Write $\varepsilon^L$ for the flip of coordinate $L$ and
```math
 S(\varepsilon)=\{L:p(\varepsilon)p(\varepsilon^L)<0\}.
```
[`compressedPfaffian_weighted_crossings`](../../lean/Conway99/SimultaneousCrossings.lean) gives
```math
 \sum_\varepsilon |p(\varepsilon)|\,|S(\varepsilon)|
   =27\sum_\varepsilon |p(\varepsilon)|.
```
Thus for every ordering and every $Q$ there exists **one** orientation with at least $27$ such triangles. For each of them, changing just that coefficient to a rational number in $(-1,1)$ makes the compression singular. [`simultaneous_interior_singular_crossings`](../../lean/Conway99/SimultaneousCrossings.lean) gives real roots for the determinant. [`Corners.simultaneous_interior_crossings`](../../lean/Conway99/SimultaneousCrossings.lean) gives rational roots in the basis-free formulation, with a nonzero rational $3$-eigenvector annihilated by $(11A+44I-2J)W(t)$ for each flip of the ambient skew matrix $W$. The two crossing sets coincide by `pivotal_iff_det_ratio`. The exceptional coefficient and kernel can depend on the triangle. The theorem gives neither independence of the $27$ pairs nor one common singular matrix.

## Proof

[`SkewPfaffian`](../../lean/Conway99/SkewPfaffian.lean) proves the Pfaffian square and congruence identities and the multiaffinity of the Pfaffian of a sum of rank-two forms. Here the dimension is $54$, so $p$ is homogeneous of degree $27$. [`Corners.sheet_regular`](../../lean/Conway99/CrossingSpan.lean) gives nonvanishing at every sign vector.

For any real multiaffine homogeneous polynomial of degree $d$ with no zeros on the sign cube, Euler's identity gives
```math
 2d\,p(\varepsilon)=\sum_L (p(\varepsilon)-p(\varepsilon^L)).
```
Multiply by the sign of $p(\varepsilon)$ and sum over $\varepsilon$. The contributions at the ends of each edge cancel when the signs agree. When they differ the contribution is twice the sum of the two absolute values. This proves [`multiaffine_weighted_crossings`](../../lean/Conway99/MultiaffineCrossings.lean) with mean $d$.

## Integral criterion

Let $D_s$ and $u_{sL}$ be the integral `volume` and `turn` from [plane transfer](plane_transfer.md). Both are odd. [`compressedPfaffian_update_eq`](../../lean/Conway99/SimultaneousCrossings.lean) gives
```math
 p(\varepsilon[L\gets t])=p(\varepsilon)
 \left(1+(t-\varepsilon_L)\frac{u_{sL}}{D_s}\right).
```
Hence $L$ is pivotal exactly when $D_s(D_s-2\varepsilon_L u_{sL})<0$. The root is $\varepsilon_L-D_s/u_{sL}$. This description is independent of the chosen basis. [`Corners.sum_signed_turn`](../../lean/Conway99/SimultaneousCrossings.lean) gives the pointwise identity $\sum_L\varepsilon_L u_{sL}=27D_s$.

## Verification

```sh
lake build +Conway99.SimultaneousCrossings
lake env lean --stdin <<'LEAN'
import Conway99.SimultaneousCrossings
#print axioms Conway99.Transport.euler_identity
#print axioms Conway99.Transport.eval_euler_identity
#print axioms Conway99.Transport.multiaffine_flip_diff
#print axioms Conway99.Transport.multiaffine_weighted_crossings
#print axioms Conway99.Transport.exists_of_weighted_average_eq
#print axioms Conway99.Transport.exists_multiaffine_crossings
#print axioms Conway99.Transport.pfaffian_congruence
#print axioms Conway99.Transport.pfaffian_sq_eq_det
#print axioms Conway99.Transport.pfaffian_rankTwo_sum_isHomogeneous
#print axioms Conway99.Transport.pfaffian_rankTwo_sum_isMultiaffine
#print axioms Conway99.Transport.pfaffian_rankTwo_update
#print axioms Conway99.Transport.threeSpace_finrank
#print axioms Conway99.Transport.exists_threeBasis
#print axioms Conway99.Transport.compressedMatrix_det_ne_zero
#print axioms Conway99.Transport.compressedPfaffian_ne_zero
#print axioms Conway99.Transport.compressedPfaffian_weighted_crossings
#print axioms Conway99.Transport.simultaneous_pivotal_crossings
#print axioms Conway99.Transport.simultaneous_pivotal_crossings_of_srg
#print axioms Conway99.Transport.compressedPfaffian_update_eq
#print axioms Conway99.Transport.compressedPfaffian_flip_ratio
#print axioms Conway99.Transport.pivotal_iff_det_ratio
#print axioms Conway99.Transport.pivotal_iff_interior_singular_matrix
#print axioms Conway99.Transport.simultaneous_interior_singular_crossings
#print axioms Conway99.Transport.crossing_iff_interior_singular_compression
#print axioms Conway99.Transport.Corners.sum_signed_turn
#print axioms Conway99.Transport.Corners.simultaneous_interior_crossings
LEAN
```
