# Arsie–Lorenzoni–Moro conjectures on integrable conservation laws

**Partial result.** The [locked statements](lean/ConservationLaws/Statement.lean) formulate the dispersive Arsie–Lorenzoni–Moro conjecture ([Buryak–Rossi, *IMRN* 2025, Conjecture 4.1](https://doi.org/10.1093/imrn/rnaf315)) and the viscous Arsie–Lorenzoni–Moro conjectures ([Arsie–Lorenzoni–Moro, *Proc. R. Soc. A* 2015, Conjectures 3.2 & 3.3](https://doi.org/10.1098/rspa.2014.0124)) for conservation-law deformations $\partial_{t_d} u = \partial_x P_d$ of the Riemann hierarchy over formal jet differential series $\widehat{\mathcal{A}}_u = \mathbb{K}[[u]][u_1, u_2, \ldots][[\varepsilon]]$. See the [statement and source](docs/statement.md), [literature audit](docs/literature.md), and [source alignment audit](docs/source_audit.md).

None of the final conjecture predicates (`ArsieLorenzoniMoroConjecture`, `ViscousArsieLorenzoniMoroConjecture`) is proved yet. This package contains 6 Lean modules (6,550 lines, 297 verified theorem/lemma roots, 0 `sorry`, 0 extra axioms, 0 warnings under `--wfail`) establishing the formal jet differential algebra, the Arsie–Lorenzoni–Moro bracket and centralizer uniqueness theorem, the formal Taylor-shift localization and square-root-free rescaling reduction, the formal conservation-law Miura group, tensorial invariance of quasilinear coefficients (ALM Theorem 2.1), and reduction of every conservation-law deformation of the Riemann hierarchy to the ALM normal form (ALM Theorem 3.2).

---

## Verified modules and theorems

### 1. Locked target specification and partition normal-form audit
- [`ConservationLaws/Statement.lean`](lean/ConservationLaws/Statement.lean): defines `CoeffSeries`, `JetPoly`, `FormalJetSeries`, `diffWeight`, `derivLength`, `IsHomogeneousWeight`, `IsHomogeneousDeg`, `uDeriv`, `totalDeriv`, `evolDerivJet`, `totalDerivSeries`, `evolDeriv`, `FlowsCommute`, `riemannCurrent`, `riemannFlow`, `IsRiemannDeformation`, `IsRiemannConservationDeformation`, `IsCommutingCubicPair`, `IsInNormalForm`, `viscousCoeff`, `quasilinearCoeff`, `evenQuasilinearCoeff`, `jetSubst`, `MiuraTransformsFlow`, `ConservationMiuraEquivalent`, `HierarchyConservationMiuraEquivalent`, `ArsieLorenzoniMoroPart1Over`, `ArsieLorenzoniMoroPart2Over`, `ArsieLorenzoniMoroConjectureOver`, `ArsieLorenzoniMoroConjecture`, `ViscousQuasilinearConjectureOver`, `ViscousMiuraConjectureOver`, and `ViscousArsieLorenzoniMoroConjecture`.
- [`ConservationLaws/StatementAudit.lean`](lean/ConservationLaws/StatementAudit.lean):
  - `ConservationLaws.isRiemannDeformation_of_conservation`: every `IsRiemannConservationDeformation P` induces an `IsRiemannDeformation (fun d => totalDerivSeries (P d))`.
  - `ConservationLaws.isInNormalForm_iff_support`: `IsInNormalForm P₁` holds if and only if $P_1 \in \widehat{\mathcal{A}}_{u;0}$, $[\varepsilon^0] P_1 = \frac{1}{2} u^2$, $[\varepsilon^1] P_1 = a(u) u_1$, and for every $k \ge 2$ every monomial $s \in \mathrm{supp}([\varepsilon^k] P_1)$ has weight $k$ and $s(1) = 0$ (partitions with all parts $\lambda_i \ge 2$).
  - `ConservationLaws.evenQuasilinearCoeff_eq_iff`: equality of `evenQuasilinearCoeff P₁ g` for all $g \in \mathbb{N}_+$ is equivalent to equality of `quasilinearCoeff P₁ k` for all even $k \in \mathbb{N}_+$.

### 2. Formal jet calculus, Arsie–Lorenzoni–Moro bracket, and centralizer uniqueness
- [`ConservationLaws/JetAlgebra.lean`](lean/ConservationLaws/JetAlgebra.lean):
  - `ConservationLaws.ker_totalDeriv_iff`: over an integral domain of characteristic zero, $\partial_x P = 0 \iff \exists c \in K,\; P = C(\text{PowerSeries.C } c)$.
  - `ConservationLaws.evolDeriv_commutator`: for all $Q_1, Q_2, R \in \widehat{\mathcal{A}}_u$,
    $$D_{Q_1}(D_{Q_2} R) - D_{Q_2}(D_{Q_1} R) = D_{D_{Q_1} Q_2 - D_{Q_2} Q_1}(R).$$
  - `ConservationLaws.flowsCommute_totalDerivSeries_iff_almBracketSeries_eq_zero` (ALM Proposition 2.1): over a field of characteristic zero,
    $$\mathrm{FlowsCommute}(\partial_x P_1, \partial_x P_2) \iff \{P_1, P_2\}_{\mathrm{ALM}} = 0,$$
    where $\{A, B\}_{\mathrm{ALM}} = D_{\partial_x A}(B) - D_{\partial_x B}(A)$ (`almBracket`, `almBracketSeries`).
  - `ConservationLaws.almBracket_riemannCurrent_one` and `ConservationLaws.coeff_hopfDelta_top_u1`: identifies $\{\frac{1}{2} u^2, P\}_{\mathrm{ALM}} = \Delta(P)$ (`hopfDelta`) and computes its top-$u_1$-degree diagonal action $(s + e_1)$-coefficient as $\mathrm{hopfDiagonalMult}(s) \cdot P_s$ with $\mathrm{hopfDiagonalMult}(s) > 0$ for $s \ne 0$.
  - `ConservationLaws.pderiv_one_hopfDelta_ne_zero` and `ConservationLaws.hopfDelta_eq_zero_of_constantCoeff`: for any $P \in \mathcal{A}_u$ with zero constant-in-derivatives term, $\Delta(P) = 0 \implies P = 0$, and $P \ne 0 \implies \frac{\partial}{\partial u_1} \Delta(P) \ne 0$.
  - `ConservationLaws.centralizer_unique`: if $[\varepsilon^0] P_1 = \frac{1}{2} u^2$ and $H_1, H_2 \in \widehat{\mathcal{A}}_{u;0}$ satisfy $[\varepsilon^0] H_1 = [\varepsilon^0] H_2$ and $\{P_1, H_1\}_{\mathrm{ALM}} = \{P_1, H_2\}_{\mathrm{ALM}} = 0$, then $H_1 = H_2$. In particular, $P_1$ uniquely determines every flow $P_d$ ($d \ge 0$) of any conservation-law deformation of the Riemann hierarchy (`ConservationLaws.riemannConservation_zero_eq_baseField` gives $P_0 = u$).

### 3. Formal Taylor-shift localization and square-root-free rescaling
- [`ConservationLaws/TaylorShift.lean`](lean/ConservationLaws/TaylorShift.lean):
  - Constructs the generic-point base-field extension `ShiftField K := FractionRing (CoeffSeries K)` ($L = \mathrm{Frac}(K[[t]])$) and the Taylor-shift ring homomorphisms `taylorShift`, `taylorShiftJet`, and `taylorShiftSeries` sending $f(u) \mapsto f(t + w)$. For any nonzero $g \in K[[u]]$ (including when $g(0) = 0$, as in Camassa–Holm and Degasperis–Procesi), `(taylorShift K g).constantCoeff = algebraMap (CoeffSeries K) (ShiftField K) g ≠ 0` (`constantCoeff_taylorShift_ne_zero`).
  - `ConservationLaws.isCommutingCubicPair_shiftedPair`, `ConservationLaws.isInNormalForm_shiftedPair₁`, `ConservationLaws.shiftedPair_injective`: shifting a commuting cubic pair $(P_1, P_2)$ to
    $$\widetilde{P}_1 = \mathcal{T}(P_1) - t w - \tfrac{1}{2} t^2, \qquad \widetilde{P}_2 = \mathcal{T}(P_2) - t\,\mathcal{T}(P_1) + \tfrac{1}{2} t^2 w + \tfrac{1}{3} t^3$$
    preserves `IsCommutingCubicPair`, `IsInNormalForm`, and all quasilinear invariants $c_k(t + w)$, and is injective on pairs $(P_1, P_2)$.
  - `ConservationLaws.isCommutingCubicPair_rescaleCurrent`, `ConservationLaws.isInNormalForm_rescaleCurrent`, `ConservationLaws.constantCoeff_quasilinearCoeff_rescaleCurrent_self`, `ConservationLaws.constantCoeff_viscousCoeff_rescaleCurrent_self`: the rescaling $w_j \mapsto c w_j$ on currents $P_d \mapsto c^{-(d+1)} \mathcal{S}_c(P_d)$ preserves `IsCommutingCubicPair` and `IsInNormalForm` over any characteristic-zero field without field extensions or square roots, normalizing $c_2(0) = 1$ (dispersive) or $a(0) = 1$ (viscous).

### 4. Formal conservation-law Miura group, ALM Theorem 2.1, and ALM Theorem 3.2
- [`ConservationLaws/MiuraNormalForm.lean`](lean/ConservationLaws/MiuraNormalForm.lean):
  - `ConservationLaws.jetSubst_injective`, `ConservationLaws.isHomogeneousDeg_jetSubst`, `ConservationLaws.totalDerivSeries_jetSubst`: injectivity, $\mathbb{Z}$-grading preservation, and total-derivative chain rule $\partial_x(\mathcal{M}_\delta(R)) = (1 + \partial_x \delta)\,\mathcal{M}_\delta(\partial_x R)$ for formal jet substitutions $u \mapsto u + \delta$ with $[\varepsilon^0]\delta = 0$.
  - `ConservationLaws.miuraTransformsFlow_intertwines` and `ConservationLaws.miuraTransformsFlow_commute_iff`: Miura-related evolutionary derivations intertwine ($D_Q(\mathcal{M}_\delta(R)) = \mathcal{M}_\delta(D_{Q'}(R))$) and preserve `FlowsCommute`.
  - `ConservationLaws.jetSubst_jetSubst` and `ConservationLaws.exists_conservation_miura_inverse`: associativity $\mathcal{M}_{\delta_1} \circ \mathcal{M}_{\delta_2} = \mathcal{M}_{\delta_1 + \mathcal{M}_{\delta_1}(\delta_2)}$ and formal group invertibility on $\{f \in \widehat{\mathcal{A}}_{u;-1}\}$ (`conservationMiuraEquivalent_refl`, `conservationMiuraEquivalent_symm`, `conservationMiuraEquivalent_trans`, and hierarchy counterparts).
  - `ConservationLaws.miuraTransformsFlow_totalDerivSeries_iff`: for $P, Q \in \widehat{\mathcal{A}}_{u;0}$ with $[\varepsilon^0] P = [\varepsilon^0] Q$ and $f \in \widehat{\mathcal{A}}_{u;-1}$,
    $$\mathrm{MiuraTransformsFlow}(\partial_x f, \partial_x P, \partial_x Q) \iff \mathcal{M}_{\partial_x f}(Q) = P + D_{\partial_x P}(f).$$
  - `ConservationLaws.quasilinearCoeff_eq_of_conservationMiuraEquivalent`, `ConservationLaws.viscousCoeff_eq_of_conservationMiuraEquivalent`, `ConservationLaws.viscousCoeff_eq_of_hierarchyConservationMiuraEquivalent` (**ALM Theorem 2.1**): every quasilinear coefficient $c_k(u) = [u_k][\varepsilon^k] P_1$ ($k \ge 1$) is invariant under conservation-law Miura transformations preserving the dispersionless limit.
  - `ConservationLaws.exists_hopfDelta_normalForm` and `ConservationLaws.exists_normalForm_conservationDeformation` (**ALM Theorem 3.2**): for every conservation-law deformation $P$ of the Riemann hierarchy over a characteristic-zero field, there exists a conservation-law deformation $Q$ of the Riemann hierarchy such that `IsInNormalForm (Q 1)` and `HierarchyConservationMiuraEquivalent P Q`.

---

## Verification

Build the library with warnings treated as errors:

```bash
lake build --wfail +ConservationLaws
```

Run the axiom audit, `leanexport`, and paranoid kernel replay across all 297 theorem and lemma roots:

```bash
mkdir -p .scratch
work=$(mktemp -d .scratch/conservation-laws-audit.XXXXXX)
trap 'rm -rf "$work"' EXIT
roots=$(
  for f in StatementAudit JetAlgebra TaylorShift MiuraNormalForm; do
    uv run python -B scripts/audit.py roots "conjectures/partial/arsie-lorenzoni-moro-conservation-laws/lean/ConservationLaws/$f.lean"
  done
)
{
  echo "import ConservationLaws"
  for r in $roots; do
    echo "#print axioms $r"
  done
} > "$work/Audit.lean"
lake env lean --root="$work" -DwarningAsError=true "$work/Audit.lean" > "$work/axioms"
uv run python -B scripts/audit.py axioms "$work/Audit.lean" "$work/axioms"
lake env "$(lean --print-prefix)/bin/leanexport" ConservationLaws -- $roots > "$work/export"
uv run python -B scripts/audit.py export "$work/export" $roots
lake env "$(lean --print-prefix)/bin/leanchecker-paranoid" --from-export "$work/export"
```

Verified output: `Checked 297 theorem roots` (only `propext`, `Classical.choice`, `Quot.sound`), `Confirmed 297 exported theorem roots.`, and `Lean default kernel accepts the solution`.

---

## Remaining work for handoff

Because `centralizer_unique`, `TaylorShift`, and `MiuraNormalForm` are complete, proving all target conjectures in [`Statement.lean`](lean/ConservationLaws/Statement.lean) reduces to 1-symmetry rigidity for normalized constant-leading-term commuting cubic pairs $(P_1, P_2)$ over an arbitrary characteristic-zero field $L$:

1. **`MomentumSymbols.lean`**:
   - Identify derivative-only polynomials `DerivPoly L := MvPolynomial PNat L` with $\{P \in \mathrm{JetPoly}\;L \mid \mathrm{uDeriv}\;L\;P = 0\}$.
   - Define the symmetric multilinear momentum symbol `symSymbol (l : ℕ) : DerivPoly L →ₗ[L] MvPolynomial (Fin l) L` via exponential-mode coefficient extraction at $\sum_{a : \mathrm{Fin}\;l} e_a$, together with its inverse on length-$l$ homogeneous differential polynomials divided by $l!\, \prod_a X_a$.
   - Prove the symbol formulas for $\{u_m, P\}_{\mathrm{ALM}}$ (multiplier $-(e_1^{m+1} - p_{m+1})$), $\Delta(P) = \{\frac{1}{2} u^2, P\}_{\mathrm{ALM}}$, $\{P, u u_1\}_{\mathrm{ALM}}$, $\{P, u u_2 + \frac{1}{2} u_1^2\}_{\mathrm{ALM}}$, and $[u_1]$-projection $\partial_{X_{l}} S_{l+1}|_{X_l = 0} = \mathrm{symSymbol}_l(\partial_{u_1} P)$.
   - Using precompiled `Mathlib.Algebra.MvPolynomial.Equiv` (`finSuccEquiv`) and `Mathlib.RingTheory.Polynomial.UniqueFactorization` (`MvPolynomial.uniqueFactorizationMonoid`), prove UFD irreducibility and coprimality of $e_2$ with $e_1 e_2 - e_3$ for $l \ge 3$, and of $A_{3,l} = \frac{1}{3}(e_1^3 - p_3)$ with $e_1^5 - p_5$ for $l \ge 4$ (specializing $\xi \mapsto (t, 1, 1, 1, 0, \ldots, 0) \in L[t]^l$, where $((t+3)^5 - t^5 - 3) - (\frac{5}{3} t^2 + 5 t + \frac{95}{9})((t+3)^3 - t^3 - 3) = -\frac{40}{3}$).
2. **`ViscousKernel.lean` & `DispersiveKernel.lean`**:
   - Construct the normalized Burgers cubic pair $(\frac{1}{2} u^2 + \varepsilon u_1, \frac{1}{6} u^3 + \varepsilon u u_1 + \frac{2}{3} \varepsilon^2 u_2)$ and KdV cubic pair $(\frac{1}{2} u^2 + \varepsilon^2 u_2, \frac{1}{6} u^3 + \varepsilon^2 (u u_2 + \frac{1}{2} u_1^2) + \frac{3}{5} \varepsilon^4 u_4)$.
   - Prove $\partial_u$-descent on the linearized pair equation $\{P_1^{(0)}, B\}_{\mathrm{ALM}} + \{A, P_2^{(0)}\}_{\mathrm{ALM}} = 0$ and deduce $(A, B) = (0, 0)$ under normal-form boundary conditions ($\partial_{u_1} A = 0$ and normalized quasilinear constant term).
3. **`Classification.lean`**:
   - Combine `TaylorShift` (`shiftedPair` + `rescaleCurrent`), excess-weight induction ($\mu = k + m + r - (p + 1)$ for Burgers; $\mu = k + 2m + 2r - 2(p + 1)$ for KdV), `ViscousKernel`, `DispersiveKernel`, $\varepsilon \mapsto -\varepsilon$ conjugation (for Part 1 evenness), `centralizer_unique`, and `MiuraNormalForm` (`exists_normalForm_conservationDeformation` + `viscousCoeff_eq_of_hierarchyConservationMiuraEquivalent`) to deduce `ArsieLorenzoniMoroConjectureOver K`, `ArsieLorenzoniMoroConjecture`, `ViscousQuasilinearConjectureOver K`, `ViscousMiuraConjectureOver K`, and `ViscousArsieLorenzoniMoroConjecture`.
   - Note on elaboration performance: on `FormalJetSeries K`, avoid `RingHom` coercion (`map_sum (jetSubstHom hδ)`); use the direct lemmas `jetSubst_sum`, `jetSubst_pow`, and `jetSubst_X_eps_pow` from `MiuraNormalForm.lean`.
