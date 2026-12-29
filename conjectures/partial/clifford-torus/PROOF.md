# Perturbations of the flat three-torus in seven dimensions

**Status.** A partial result on the [question following item 4 on page 5 of Gromov's survey](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=5). Item 4 itself is about a different dimension. The fixed cone has a global solver and smooth local openness. The requested analytic embeddings near the standard inclusion remain open here.

## Theorem

[CliffordTorus.Ordered.Cone.regular_cone](lean/CliffordTorus/RegularCone.lean) proves [CliffordTorus.RegularCone](lean/CliffordTorus/Statement.lean) with no hypotheses. Take the particular [coneTorus37](../gromov-local-embeddings/lean/Gromov/LocalDecomp/TorusThreeSeven.lean) from the local embedding project. Then

1. [RegularFlatTorusImmersion 3 7](../gromov-local-embeddings/lean/Gromov/LocalDecomp/Statement.lean#L115) holds at this map. It induces the flat product metric. One differential right-inverse rule of some finite order covers the jets at **every point** in every angular chart.
2. [TorusPerturbationProperty 3 7](../gromov-local-embeddings/lean/Gromov/LocalDecomp/Statement.lean#L129) holds there. For each smooth neighborhood of the cone there is a smooth neighborhood of the flat metric such that every compatible smooth tensor in it is the induced metric of a smooth immersion in the given map neighborhood.

The [previous dense-open theorem](../gromov-local-embeddings/lean/Gromov/LocalDecomp/TorusThreeSeven.lean#L712) left possible exceptional points for a particular universal denominator. The new proof uses the full multiplier ideal. It makes no claim that the earlier denominator works everywhere or that the new solver has that prescribed order.

## Proof

Use the phase-rotated circle coordinates of the cone. Let $a_i+ib_i$ denote those unit complex numbers multiplied by the respective weights $6/7,3/7,2/7$. Write $u=\sum_i a_i$, $v=\sum_i b_i$, $\rho^2=u^2+v^2$. The radius is at least $1/7$. The first three output coordinates are $( (u^2-v^2)/(2\rho), uv/\rho, \sqrt3\,\rho/2 )$. The other four coordinates complete the orthogonal change of variables before the cone map.

* The [order-eight certificate](../gromov-local-embeddings/lean/Gromov/LocalDecomp/FlatGermThree.lean#L1692) gives a nonzero multiplier at the origin. [Analytic continuation](lean/CliffordTorus/AnalyticJet.lean) ensures that its derivatives cannot all vanish at any other point. [JetPrime](lean/CliffordTorus/JetPrime.lean) uses the Gromov 42 conormal and Taylor arguments. Failure of every multiplier at one point would give an involutive prime containing the required minors with a nonzero symbol $\xi$. [Extra jet variables](lean/CliffordTorus/AuxiliaryJets.lean) allow analytic identities to be used in that prime. Retraction and [row normalization](lean/CliffordTorus/OrderedRows.lean) return multipliers of the original equations.
* [FlatKernel](lean/CliffordTorus/FlatKernel.lean) applies the Gram adjugate before specialization. Differentiating flatness makes the Hessians normal. There is a nonzero symmetric matrix $E$ in the fraction field satisfying $E\xi=0$ and $Lf_k=0$ for every coordinate, where $Lg=\sum E_{ij}\partial_i\partial_j g$.
* [ConeTrace](lean/CliffordTorus/ConeTrace.lean) applies the second derivative product rule to the equations for $\rho^2,2\rho f_0,\rho f_1$. It gives $Lu=Lv=0$ and $h^TEh=0$ for $h_i=u a_i+v b_i$. [Inverting the rotation](lean/CliffordTorus/ConeDiagonal.lean) gives $La_i=Lb_i=0$. Since $a_i^2+b_i^2$ is a nonzero constant, $E_{ii}=0$.
* The off-diagonal equations force a zero symbol component $\xi_k$. Differentiation along $k$ now descends to the field and fixes all symbol components. [ConeSeparation](lean/CliffordTorus/ConeSeparation.lean) gives $h_k\ne0$. For distinct $i,j,k$ with $\xi_i\ne0$, a relation $\xi_i h_j=\xi_j h_i$ would imply both $\xi_i a_j=\xi_j a_i$ and $\xi_i b_j=\xi_j b_i$ by differentiating twice along $k$. Their [Poisson bracket](lean/CliffordTorus/ConeBracket.lean) forces $(\xi_i+\xi_j)(a_i a_j+b_i b_j)=0$. Proportionality and the unequal squared lengths exclude this. [The remaining matrix equations](lean/CliffordTorus/NormalRows.lean) then force $E=0$.
* Thus [a local multiplier exists at each point](lean/CliffordTorus/RegularCone.lean). [Compactness](lean/CliffordTorus/CompactSolver.lean) gives finitely many of them. Their sum of squares is positive on the real torus. The [existing perturbation theorem](../gromov-local-embeddings/lean/Gromov/LocalDecomp/TorusPerturb.lean#L289) gives smooth openness.

A separate [CliffordTorus.Ordered.perturbation_of_frame](lean/CliffordTorus/AnalyticFrame.lean) proves the same conclusions for any analytic angular lift with the specified analytic normal frame, implicit derivative identities, six rational polynomials of distinct degrees, nonvanishing factors, flatness, and a nonzero order-eight test. The fixed-cone proof above uses the unequal weights directly and requires no such input frame.

## What remains

The [locked analytic predicates](lean/CliffordTorus/Statement.lean) distinguish strip control from smooth neighborhoods on analytic data. The survey does not specify a norm for the seven-dimensional question. Both predicates require the real restriction to descend to an embedding with injective derivative, and the holomorphic metric uses the bilinear transpose. Strip control allows any prescribed loss from width $R$ to $0<r<R$. The second predicate allows a data-dependent output width.

The fixed cone is a different base map from $X_0=((\cos x_i,\sin x_i)_{i=1}^3,0)$. The smooth immersion result gives neither injectivity nor holomorphic solutions. One still needs regular flat maps converging to the padded standard embedding and an analytic inversion theorem controlling the loss of strip width. The [translated cone calculation](../../../docs/torus_perturbation.md#translating-the-cone) proposes a family and explains the double point of the unshifted map. Those calculations are unchecked. See the [prior-work screen](../../../docs/torus_perturbation.md#review-status). The statement-only review checked the two formulations against the survey and the unconditional cone theorem against the local definitions. Priority is unassessed.

## Verification

Run from the repository root with its pinned Lean toolchain.

```sh
lake build CliffordTorus
lake env lean --stdin <<'LEAN'
import CliffordTorus
#print CliffordTorus.RegularCone
#print CliffordTorus.StripPerturbation
#print CliffordTorus.AnalyticPerturbation
#print axioms CliffordTorus.Ordered.Cone.regular_cone
#print axioms CliffordTorus.Ordered.Cone.local_multiplier
#print axioms CliffordTorus.Ordered.perturbation_of_frame
LEAN
```

The axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
