# Two normal choices

This argument studies [Gromov 78, page 69](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) in the positive definite interpretation. The interval under study is $n< q<2n$. Gromov specifically asks about pairs at $q=n+1$. The existing map construction permits zero tangent directions. The [finite pieces diagnostic](rigid_pieces.md) assumes finitely many motions. The fixed target here uses arbitrary immersions.

## Target

For every $n\ge3$ let $i(x)=(x,0)$ and $o(x)=0$ on $\mathbb R^n$ with values in $\mathbb R^{n+1}$. On the closed unit ball of the maximum norm, some positive uniform tolerance excludes every pair of globally $C^2$ immersions $F,G$ with equal pullbacks approximating $i,o$ respectively. Ask the same question with the repository's smooth pair predicate, where immersion is required only for the combined map. A negative density result for this pair would also exclude all larger tuples by projection onto two entries.

Gromov describes the case as unknown for high regularity. Searches for simultaneous approximation with identical pullbacks and for codimension-one rigidity, including the titles of [58 OpenAlex citations of the survey](https://api.openalex.org/works?filter=cites:W2552786965&per_page=200&select=title), did not turn up this obstruction. [Local rigidity](https://www.math.snu.ac.kr/~ckhan/paperpdf/localrigid.pdf) deals with rigidity for a fixed source metric. [Stability of isometric immersions](https://arxiv.org/abs/2306.06654) controls perturbations of fundamental forms. Here the common metric can vary freely and the approximation controls values alone. Some search services, including Semantic Scholar, were rate limited. No priority claim is intended.

## Approach

Use the two possible orthogonal extensions of the tangent identification at each point. Transport the small output into the first frame and subtract it from the first output. Take two coordinates from one choice and all remaining coordinates from the other. The mixed Gauss identity should force the derivative of this map to be singular. Compare with the existing antipodal argument in BallImage.

## Checked scope

The [proof](../PROOF.md#codimension-one) applies to $n\ge3$. The choice of two rows with one sign and a third with the other is essential. For $n=2$ the algebraic Gauss identity alone permits $A=\mathop{\mathrm{diag}}(2,1/2)$ and $B=I$. Their determinants agree, while the first row of $A-B$ and the second row of $A+B$ span the plane. This is a pointwise test only.

The independent statement review compared [NormalTarget](../lean/Gromov/EqualMetrics/NormalTarget.lean) and [TupleTarget](../lean/Gromov/EqualMetrics/TupleTarget.lean) with item 78. A witness on one Euclidean source refutes the universal assertion. The Lean norm is the maximum norm, so its closed unit ball is a cube. The tuple statement quantifies over each integer regularity from two through infinity, excluding the analytic index. The combined differential has the same kernel as either derivative when the metric tensors agree.

The three proof roots in `Gromov.EqualMetrics.Normal` are `hypersurface`, `smooth_obstruction` and `tuple_obstruction`. The build `lake build +Gromov.EqualMetrics` passed. The three-root export used only `propext`, `Classical.choice` and `Quot.sound`. The default Lean kernel, Lean paranoid kernel, con-leche and con-ron accepted the export.

## Higher codimension

The extension using the radical of a maximal slice now has a [Lean proof and a separate account](normal_planes.md). It proves non-density for smooth immersions when $n>p(p+2)$, with $p=q-n$. It uses the ambient paired derivatives and a bounded projection, so it avoids choosing smooth normal frames or constructing a bundle of planes.
