module

public import Gromov.CurvedNonlinear.Tools.CoefficientGap

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

open Gromov.CurvedNonlinear.Characteristic.Frame Relations Module

variable {n q : ℕ} {K : Type} [Field K] (p : Pol n q →+* K)
    (D : ℕ) (T : Finset (Pow n))

theorem full_of_multiplier (hi : ¬I n q ≤ RingHom.ker p) :
    shiftedSpace p D T (Graded.leading n q) = cells n K D T := by
  obtain ⟨c,hc,h⟩ := Set.not_subset.mp hi
  apply le_antisymm (shifted_le p D T _)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨s,a⟩,⟨t,ht,m,hm,he⟩,rfl⟩
  change a = t + m at he
  subst a
  have hh : monomial m c ∈ ann n q := by
    have := (ann n q).mul_mem_right (monomial m 1) (constant_symbol hc)
    rwa [C_mul_monomial,mul_one] at this
  have hg : homogeneousComponent D (monomial m c) = monomial m c :=
    (homogeneousComponent_of_mem (isHomogeneous_monomial c hm)).trans (ite_eq_left rfl)
  have he := projected_mem p D T ht (show monomial m c • basic q s ∈ Graded.leading n q from hh _)
  rw [monomial_entry p D hg] at he
  exact (Submodule.smul_mem_iff _ (show p c ≠ 0 from h)).mp he

variable (i : Fin n) (S : Finset (Probe n q))

lemma no_cost (hi : ¬I n q ≤ RingHom.ker p) : horizontalCost p D T i S = 0 := by
  dsimp only [horizontalCost]
  rw [full_of_multiplier _ _ _ hi,inf_eq_left.mpr (shifted_le _ _ _ _),Nat.sub_self]

theorem cost_lower (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p)
    (hf : FullDegree (table i S) (RingHom.ker p) D) {d : ℕ} (hT : fullThrough T d) :
    d + 1 ≤ horizontalCost p D T i S := by
  obtain ⟨L,hL,j,η,hη,ha⟩ := lifted_direction hn hq ht hi
  obtain ⟨s,hs⟩ := missing_slot p j η ha
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hη
  have h := gap_count p D T s r d hT (absent p D T j η hs hr)
  have hh := cost_formula p D T i S hf
  omega

theorem horizontal_dichotomy (hn : 0 < n) (hq : slots n < q) :
    ∃ (S : Finset (Probe n q)) (b : ℕ), ∀ (K : Type) [Field K] [CharZero K]
      (p : Pol n q →+* K), ¬Ambient.Tests (RingHom.ker p) →
      ∀ D > b, ∀ i : Fin n, ∀ d : ℕ, ∀ T : Finset (Pow n), fullThrough T d →
        (¬I n q ≤ RingHom.ker p ∧ horizontalCost p D T i S = 0) ∨
          (I n q ≤ RingHom.ker p ∧ d + 1 ≤ horizontalCost p D T i S) := by
  obtain ⟨S,b,h⟩ := uniform_degree hn hq
  refine ⟨S,b,fun K _ _ p ht D hD i d T hT => ?_⟩
  by_cases hi : I n q ≤ RingHom.ker p
  · exact .inr ⟨hi,cost_lower p D T i S hn hq ht hi (h i _ (RingHom.ker_isPrime p) ht D hD) hT⟩
  · exact .inl ⟨hi,no_cost p D T i S hi⟩

end Gromov.CurvedNonlinear.Characteristic.Flow
end
