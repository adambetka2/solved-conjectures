# Simultaneous pivotal crossings on the 3-eigenspace

This continues [the reversal calculation](plane_transfer.md) for [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf), without any hypothesis on automorphisms and without orientation enumeration. Where [plane transfer](plane_transfer.md) finds a single sign-changing flip, the argument below proves that one whole orientation simultaneously witnesses at least 27 distinct sign-changing triangle flips, equivalently 27 distinct triangle coordinates admitting an interior singular crossing.

## Statement

Let $G$ be any strongly regular graph with parameters $(99,14,1,2)$ and adjacency matrix $A$. Let $E = \ker(A - 3I) \subset \mathbb{Q}^V$ be the rational $3$-eigenspace of $A$. Its dimension is $54$ ([threeEigenspace_finrank](../lean/Conway99/SimultaneousCrossings.lean)), and a rational basis matrix $Q \in \mathbb{Q}^{V \times 54}$ exists ([exists_threeBasis](../lean/Conway99/SimultaneousCrossings.lean)).

Choose any ordering $c$ of the vertices $(x,y,z)$ of each of the $231$ triangles $L \in \mathrm{Face}(G)$ (as in [TriangleFrame](../lean/Conway99/TriangleFrame.lean)). Define
$$
  B_L = [e_x - e_z,\ e_y - e_z], \qquad
  J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}, \qquad
  w_L = Q^T B_L J_2 B_L^T Q \in \mathbb{Q}^{54 \times 54}.
$$
For $t : \mathrm{Face}(G) \to \mathbb{R}$, define the compressed skew matrix and its Pfaffian
$$
  C(t) = \sum_{L \in \mathrm{Face}(G)} t_L w_L, \qquad p(t) = \operatorname{Pf}(C(t)).
$$
For an orientation $\varepsilon \in \{-1, 1\}^{\mathrm{Face}(G)}$, let $\operatorname{flip}_L \varepsilon$ negate coordinate $L$ while keeping all other coordinates fixed, and set
$$
  S(\varepsilon) = \{ L \in \mathrm{Face}(G) \mid p(\varepsilon)\, p(\operatorname{flip}_L \varepsilon) < 0 \}.
$$

The Lean formalization proves:

* **Weighted Pfaffian crossing identity** ([compressedPfaffian_weighted_crossings](../lean/Conway99/SimultaneousCrossings.lean)):
  $$
    \sum_{\varepsilon \in \{-1,1\}^{\mathrm{Face}(G)}} |p(\varepsilon)|\, |S(\varepsilon)|
      = 27 \sum_{\varepsilon \in \{-1,1\}^{\mathrm{Face}(G)}} |p(\varepsilon)|.
  $$
* **Simultaneous pivotal crossings** ([simultaneous_pivotal_crossings](../lean/Conway99/SimultaneousCrossings.lean), [simultaneous_pivotal_crossings_of_srg](../lean/Conway99/SimultaneousCrossings.lean)): for every $\operatorname{srg}(99,14,1,2)$, every rational basis matrix $Q$ of $E$, and every triangle ordering $c$, there exists a single sign vector $\varepsilon \in \{-1,1\}^{\mathrm{Face}(G)}$ with $|S(\varepsilon)| \ge 27$.
* **Simultaneous interior singular crossings** ([simultaneous_interior_singular_crossings](../lean/Conway99/SimultaneousCrossings.lean), [Corners.simultaneous_interior_crossings](../lean/Conway99/SimultaneousCrossings.lean)): there exists one whole orientation $\varepsilon$ and a set $S \subseteq \mathrm{Face}(G)$ of at least $27$ distinct triangles such that, for every $L \in S$, both $p(\varepsilon) p(\operatorname{flip}_L \varepsilon) < 0$ and there is an interior coefficient $t \in (-1, 1)$ (in fact $t \in \mathbb{Q}$ with $|t| < 1$) for which replacing $\varepsilon_L$ by $t$ makes the compressed skew form singular.

## General multiaffine crossing theorem

In [MultiaffineCrossings](../lean/Conway99/MultiaffineCrossings.lean), let $p \in \mathbb{R}[X_i : i \in \iota]$ be a homogeneous polynomial of degree $d$ that is multiaffine (every variable has degree at most $1$ in every monomial of $p$) and nonzero at every sign vector $\varepsilon \in \{-1,1\}^\iota$. Write $s(\varepsilon) = |\{ i \in \iota \mid p(\varepsilon) p(\operatorname{flip}_i \varepsilon) < 0 \}|$.

By Euler's homogeneous polynomial identity ([euler_identity](../lean/Conway99/MultiaffineCrossings.lean), [eval_euler_identity](../lean/Conway99/MultiaffineCrossings.lean)),
$$
  \sum_{i \in \iota} \varepsilon_i\, \partial_i p(\varepsilon) = d\, p(\varepsilon).
$$
Because $p$ is multiaffine, its partial derivative $\partial_i p$ is independent of coordinate $i$, so moving from $\varepsilon$ to $\operatorname{flip}_i \varepsilon$ changes $X_i$ by $-2\varepsilon_i$ and yields the exact difference formula ([multiaffine_flip_diff](../lean/Conway99/MultiaffineCrossings.lean)):
$$
  p(\varepsilon) - p(\operatorname{flip}_i \varepsilon) = 2 \varepsilon_i\, \partial_i p(\varepsilon).
$$
Summing over $i$ and multiplying by $\operatorname{sgn}(p(\varepsilon)) \in \{-1, 1\}$ gives
$$
  2 d |p(\varepsilon)| = \sum_{i \in \iota} \bigl(|p(\varepsilon)| - \operatorname{sgn}(p(\varepsilon))\, p(\operatorname{flip}_i \varepsilon)\bigr).
$$
Now sum symbolically over all $\varepsilon \in \{-1, 1\}^\iota$ and exchange the sums over $\varepsilon$ and $i$. For a fixed coordinate $i$, pair each sign vector $\varepsilon$ with its neighbor $\varepsilon' = \operatorname{flip}_i \varepsilon$ via the involution `flipSetEquiv i`. The paired sum for $\{\varepsilon, \varepsilon'\}$ is
$$
  \bigl(|p(\varepsilon)| - \operatorname{sgn}(p(\varepsilon)) p(\varepsilon')\bigr)
  + \bigl(|p(\varepsilon')| - \operatorname{sgn}(p(\varepsilon')) p(\varepsilon)\bigr)
  = \begin{cases}
      0 & \text{if } p(\varepsilon) p(\varepsilon') > 0,\\
      2\bigl(|p(\varepsilon)| + |p(\varepsilon')|\bigr) & \text{if } p(\varepsilon) p(\varepsilon') < 0.
    \end{cases}
$$
Summing over all ordered $\varepsilon$ counts each unordered edge twice, so for every coordinate $i$,
$$
  \sum_{\varepsilon} \bigl(|p(\varepsilon)| - \operatorname{sgn}(p(\varepsilon)) p(\operatorname{flip}_i \varepsilon)\bigr)
    = 2 \sum_{\varepsilon :\, p(\varepsilon) p(\operatorname{flip}_i \varepsilon) < 0} |p(\varepsilon)|.
$$
Dividing by $2$ and exchanging the sums back yields ([multiaffine_weighted_crossings](../lean/Conway99/MultiaffineCrossings.lean)):
$$
  \sum_{\varepsilon} |p(\varepsilon)|\, s(\varepsilon) = d \sum_{\varepsilon} |p(\varepsilon)|.
$$
Since every weight $|p(\varepsilon)|$ is strictly positive, the weighted average of $s(\varepsilon)$ equals $d$, so some $\varepsilon \in \{-1,1\}^\iota$ satisfies $s(\varepsilon) \ge d$ ([exists_of_weighted_average_eq](../lean/Conway99/MultiaffineCrossings.lean), [exists_multiaffine_crossings](../lean/Conway99/MultiaffineCrossings.lean)).

## Specialization to the compressed Pfaffian

In [SkewPfaffian](../lean/Conway99/SkewPfaffian.lean), for any $2m \times 2m$ matrix $M$ over a commutative $\mathbb{Q}$-algebra, the Pfaffian is defined by
$$
  \operatorname{Pf}(M) = \frac{1}{2^m m!} \sum_{\sigma \in S_{2m}} \operatorname{sgn}(\sigma) \prod_{k=0}^{m-1} M_{\sigma(2k), \sigma(2k+1)}.
$$
The module verifies:

* Congruence $\operatorname{Pf}(B^T M B) = \det(B) \operatorname{Pf}(M)$ ([pfaffian_congruence](../lean/Conway99/SkewPfaffian.lean)), via alternating multilinear forms on the $2m$ columns of $B$.
* Block-diagonal normalization $\operatorname{Pf}(\operatorname{diag}(J_2, \dots, J_2)) = 1$ ([pfaffian_blockDiag_quarter](../lean/Conway99/SkewPfaffian.lean)) and Cayley's identity $\operatorname{Pf}(M)^2 = \det(M)$ for every skew-symmetric matrix $M$ over a characteristic-zero field ([pfaffian_sq_eq_det](../lean/Conway99/SkewPfaffian.lean)).
* For any family of rank-two skew summands $w_i = u_i J_2 u_i^T$ with $u_i \in \mathbb{R}^{2m \times 2}$, expanding $\operatorname{Pf}(\sum_i X_i w_i)$ over maps $f : \operatorname{Fin} m \to \iota$ produces a vanishing coefficient whenever $f$ is not injective: if $f(k_1) = f(k_2)$ for $k_1 \neq k_2$, the 3-cycle Plücker cancellation on the four indices $\sigma(2k_1), \sigma(2k_1+1), \sigma(2k_2), \sigma(2k_2+1)$ kills the permutation sum (`plucker_vanish`). Consequently $\operatorname{Pf}(\sum_i X_i w_i)$ is homogeneous of degree $m$ and multiaffine ([pfaffian_rankTwo_sum_isHomogeneous](../lean/Conway99/SkewPfaffian.lean), [pfaffian_rankTwo_sum_isMultiaffine](../lean/Conway99/SkewPfaffian.lean)).

For Conway 99, $R = 11A + 44I - 2J$ satisfies $R^2 = 77R$, $(3I-A)R = 0$, and $R_{ii} = 42$, so $P = \frac{1}{77} R$ is an idempotent projection onto $E$ with $\dim_{\mathbb{Q}} E = \operatorname{tr}(P) = \frac{99 \cdot 42}{77} = \frac{4158}{77} = 54 = 2 \cdot 27$. Hence $p(X) = \operatorname{Pf}(C(X))$ is homogeneous of degree $27$ and multiaffine ([compressedPfaffianPoly_isHomogeneous](../lean/Conway99/SimultaneousCrossings.lean), [compressedPfaffianPoly_isMultiaffine](../lean/Conway99/SimultaneousCrossings.lean)).

Whole-orientation invertibility ([Corners.whole_injective](../lean/Conway99/PlaneTransfer.lean)) implies that $C(\varepsilon) = Q^T W(\varepsilon) Q$ is injective on $\mathbb{Q}^{54}$ for every sign vector $\varepsilon$, hence $\det C(\varepsilon) \neq 0$ ([compressedMatrix_det_ne_zero](../lean/Conway99/SimultaneousCrossings.lean)) and $p(\varepsilon) \neq 0$ by $\operatorname{Pf}(C(\varepsilon))^2 = \det C(\varepsilon)$ ([compressedPfaffian_ne_zero](../lean/Conway99/SimultaneousCrossings.lean)). Applying [exists_multiaffine_crossings](../lean/Conway99/MultiaffineCrossings.lean) with $d = 27$ proves [compressedPfaffian_weighted_crossings](../lean/Conway99/SimultaneousCrossings.lean) and [simultaneous_pivotal_crossings](../lean/Conway99/SimultaneousCrossings.lean).

## Exact normalizations and the Pfaffian-free determinant-ratio proof

The prompt asks to check whether the existing signed determinant ratios yield a shorter proof avoiding a full Pfaffian construction, and to verify every normalization and factor of two. Both are formalized in [SimultaneousCrossings](../lean/Conway99/SimultaneousCrossings.lean): the determinant-ratio apparatus does yield a direct Pfaffian-free proof of the weighted average identity and simultaneous interior crossings, and the two frameworks match identically without any discrepancy in signs or factors of two.

Recall from [plane transfer](plane_transfer.md) that for a sign set $s \subseteq \mathrm{Face}(G)$ (with $\sigma_L = -1$ if $L \in s$ and $+1$ otherwise),
$$
  M = (3I - A) + R W R, \qquad D = \det M, \qquad U_L = R B_L, \qquad X_L = \operatorname{adj}(M) U_L,
$$
and $a_L = \operatorname{turn}(s, L)$ is defined by $U_L^T X_L = -a_L J_2$ (equivalently $a_L = (U_L^T X_L)_{1,0}$, since $(J_2)_{1,0} = -1$). Both $D$ and $a_L$ are odd integers, hence nonzero. On $\mathbb{Q}^V = \mathbb{Q}\mathbf{1} \oplus E_{-4} \oplus E_3$, $M$ acts as $-11$ on $\mathbb{Q}\mathbf{1}$ and $+7$ on $E_{-4}$ (dimension $44$), while the skew compression on $E_3$ has nonnegative determinant, so $D < 0$ for every $s$; weighting by $\sqrt{|D(s)|}$ keeps the radicand positive.

1. **Exact cancellation of $77$ and $Q$ in the rank-two pivot.** Setting $u_L = Q^T B_L$ and writing $X_L = Q Y$ (valid since $A X_L = 3 X_L$), the identities $R Q = 77 Q$, $R X_L = 77 X_L$, and $R W R X_L = D U_L$ reduce to $77 C Y = D u_L$, so $D C^{-1} u_L = 77 Y$. Combining this with $77 B_L^T X_L = -a_L J_2$ ([Corners.source_pair](../lean/Conway99/PlaneKernel.lean)) gives
   $$
     D\, u_L^T C^{-1} u_L = -a_L J_2, \qquad (u_L^T C^{-1} u_L)_{1,0} = \frac{a_L}{D}.
   $$
   Every factor of $77$ and any choice of basis $Q$ cancels identically (`compressed_pivot_eq_turn_div_volume`).

2. **Rank-two Pfaffian update and interior crossing equivalence.** For any invertible skew-symmetric $C \in \mathbb{R}^{2m \times 2m}$ and $u \in \mathbb{R}^{2m \times 2}$,
   $$
     \operatorname{Pf}(C + t\, u J_2 u^T) = \operatorname{Pf}(C)\bigl(1 + t\, (u^T C^{-1} u)_{1,0}\bigr)
   $$
   ([pfaffian_rankTwo_update](../lean/Conway99/SkewPfaffian.lean)). Specializing to $C(\varepsilon_s)$ and replacing $\varepsilon_L$ by $t$ yields ([compressedPfaffian_update_eq](../lean/Conway99/SimultaneousCrossings.lean))
   $$
     p(\operatorname{update}(\varepsilon_s, L, t)) = p(\varepsilon_s)\left(1 + (t - \sigma_L)\frac{a_L}{D}\right).
   $$
   At the flipped endpoint $t = -\sigma_L$, we have $t - \sigma_L = -2\sigma_L$, giving the exact ratio ([compressedPfaffian_flip_ratio](../lean/Conway99/SimultaneousCrossings.lean))
   $$
     \frac{p(\operatorname{flip}_L \varepsilon_s)}{p(\varepsilon_s)} = \frac{D - 2\sigma_L a_L}{D}.
   $$
   The unique singular point along coordinate $L$ is $t_0 = \sigma_L - D/a_L \in \mathbb{Q}$, which satisfies
   $$
     1 - t_0^2 = -\frac{D(D - 2\sigma_L a_L)}{a_L^2}.
   $$
   Hence $L \in S(\varepsilon_s) \iff D(D - 2\sigma_L a_L) < 0 \iff |t_0| < 1$, matching both the matrix singularity $\det C(\operatorname{update}(\varepsilon_s, L, t)) = 0$ and the basis-free compression singularity $R\,\mathrm{spinAt}(s,L,t)\,v = 0$ for nonzero $v \in E$ ([pivotal_iff_det_ratio](../lean/Conway99/SimultaneousCrossings.lean), [pivotal_iff_interior_singular_matrix](../lean/Conway99/SimultaneousCrossings.lean), [crossing_iff_interior_singular_compression](../lean/Conway99/SimultaneousCrossings.lean)).

3. **Direct Pfaffian-free proof via trace and determinant ratios.** Without constructing a Pfaffian at all, note that $R M = 77 R W R$, so
   $$
     77 \operatorname{tr}(\operatorname{adj}(M) R W R) = \operatorname{tr}(\operatorname{adj}(M) R M) = \operatorname{tr}(M \operatorname{adj}(M) R) = D \operatorname{tr}(R) = 4158 D = 77 \cdot 54 D.
   $$
   On the other hand, $R W R = \sum_L \sigma_L U_L J_2 U_L^T$, and cyclicity of trace together with $U_L^T \operatorname{adj}(M) U_L = -a_L J_2$ and $J_2^2 = -I_2$ gives
   $$
     \operatorname{tr}(\operatorname{adj}(M) U_L J_2 U_L^T) = \operatorname{tr}\bigl((-a_L J_2) J_2\bigr) = a_L \operatorname{tr}(I_2) = 2 a_L.
   $$
   Hence $77 \cdot 2 \sum_L \sigma_L a_L = 77 \cdot 54 D$, so dividing by $154$ produces the exact Euler-trace identity ([Corners.sum_signed_turn](../lean/Conway99/SimultaneousCrossings.lean)):
   $$
     \sum_{L \in \mathrm{Face}(G)} \sigma_L\, \operatorname{turn}(s, L) = 27\, \operatorname{volume}(s).
   $$
   For $s' = s \triangle \{L\}$, the determinant-ratio identity $D(s') D(s) = r(s, L)^2$ holds for both $L \notin s$ and $L \in s$ (`Corners.volume_flip_any`), where $r(s, L) = D(s) - 2\sigma_L a_L(s)$ is odd and invariant across the flip: $r(s', L) = r(s, L)$ (`Corners.flip_numerator_eq`). With $w(s) = \sqrt{|D(s)|} > 0$, we have $|r(s,L)/D(s)| = w(s')/w(s)$, and separating by the sign of $r(s,L)/D(s)$ gives the exact pointwise identity
   $$
     w(s) \frac{\sigma_L a_L(s)}{D(s)} = \frac{w(s) - w(s')}{2} + \mathbf{1}_{L \in S(s)}\, w(s'),
   $$
   while invariance of $r(s, L)$ and $D(s') D(s) > 0$ give the edge symmetry $L \in S(s') \iff L \in S(s)$. Summing over $s$ and $L$ cancels $\sum_s (w(s) - w(s'))/2 = 0$ and swaps $w(s')$ to $w(s)$ on $S(s)$, directly yielding ([Corners.weighted_crossings_sqrt_det](../lean/Conway99/SimultaneousCrossings.lean)):
   $$
     \sum_{s \subseteq \mathrm{Face}(G)} \sqrt{|D(s)|}\, |S(s)| = 27 \sum_{s \subseteq \mathrm{Face}(G)} \sqrt{|D(s)|},
   $$
   and hence a single orientation $s$ with $|S(s)| \ge 27$ ([Corners.simultaneous_interior_crossings](../lean/Conway99/SimultaneousCrossings.lean)).

## Scope

This establishes the existence of one orientation simultaneously witnessing at least 27 sign-changing triangle flips (and 27 interior singular crossings). It does not claim linear independence or spanning of the 27 pivotal triangle generators, and it does not resolve Conway's 99-graph problem.

## Verification

A fresh reviewer audited all definitions and theorem statements in [MultiaffineCrossings](../lean/Conway99/MultiaffineCrossings.lean), [SkewPfaffian](../lean/Conway99/SkewPfaffian.lean), and [SimultaneousCrossings](../lean/Conway99/SimultaneousCrossings.lean) without reading the proof bodies (AGENTS.md Rule 5.2). All three modules compile under `-DwarningAsError=true` with zero warnings. All 27 principal theorems listed below depend only on `propext`, `Classical.choice`, and `Quot.sound`. The joint export (26,064 declarations) was accepted independently by `leanchecker-paranoid`, `con-leche --verified`, and `con-ron --verified`.

```sh
lake build +Conway99.MultiaffineCrossings +Conway99.SkewPfaffian +Conway99.SimultaneousCrossings
lake env lean --root=conjectures/partial/conway-99-graph/lean -DwarningAsError=true \
  conjectures/partial/conway-99-graph/lean/Conway99/MultiaffineCrossings.lean
lake env lean --root=conjectures/partial/conway-99-graph/lean -DwarningAsError=true \
  conjectures/partial/conway-99-graph/lean/Conway99/SkewPfaffian.lean
lake env lean --root=conjectures/partial/conway-99-graph/lean -DwarningAsError=true \
  conjectures/partial/conway-99-graph/lean/Conway99/SimultaneousCrossings.lean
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
#print axioms Conway99.Transport.threeEigenspace_finrank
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
#print axioms Conway99.Transport.Corners.weighted_crossings_sqrt_det
#print axioms Conway99.Transport.Corners.simultaneous_interior_crossings
LEAN
lake env "$(lean --print-prefix)/bin/leanexport" Conway99.SimultaneousCrossings -- \
  Conway99.Transport.euler_identity \
  Conway99.Transport.eval_euler_identity \
  Conway99.Transport.multiaffine_flip_diff \
  Conway99.Transport.multiaffine_weighted_crossings \
  Conway99.Transport.exists_of_weighted_average_eq \
  Conway99.Transport.exists_multiaffine_crossings \
  Conway99.Transport.pfaffian_congruence \
  Conway99.Transport.pfaffian_sq_eq_det \
  Conway99.Transport.pfaffian_rankTwo_sum_isHomogeneous \
  Conway99.Transport.pfaffian_rankTwo_sum_isMultiaffine \
  Conway99.Transport.pfaffian_rankTwo_update \
  Conway99.Transport.threeEigenspace_finrank \
  Conway99.Transport.exists_threeBasis \
  Conway99.Transport.compressedMatrix_det_ne_zero \
  Conway99.Transport.compressedPfaffian_ne_zero \
  Conway99.Transport.compressedPfaffian_weighted_crossings \
  Conway99.Transport.simultaneous_pivotal_crossings \
  Conway99.Transport.simultaneous_pivotal_crossings_of_srg \
  Conway99.Transport.compressedPfaffian_update_eq \
  Conway99.Transport.compressedPfaffian_flip_ratio \
  Conway99.Transport.pivotal_iff_det_ratio \
  Conway99.Transport.pivotal_iff_interior_singular_matrix \
  Conway99.Transport.simultaneous_interior_singular_crossings \
  Conway99.Transport.crossing_iff_interior_singular_compression \
  Conway99.Transport.Corners.sum_signed_turn \
  Conway99.Transport.Corners.weighted_crossings_sqrt_det \
  Conway99.Transport.Corners.simultaneous_interior_crossings > /tmp/simultaneous_crossings.export
lake env leanchecker-paranoid --from-export /tmp/simultaneous_crossings.export
lake env con-leche --verified /tmp/simultaneous_crossings.export
lake env con-ron --verified /tmp/simultaneous_crossings.export
```
