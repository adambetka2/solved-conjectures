module

public import Digitization.Capacity.CoherentStates
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace
open Module Finset
namespace Digitization.Capacity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R ι I : Type} [Fintype R] [Fintype ι] [Fintype I]

def Transmitted (K : ι → H →ₗ[ℂ] H) (m : ℕ) : Prop :=
  ∃ (C : ι → H →ₗ[ℂ] EuclideanSpace ℂ (Fin m))
    (V : ι → EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H),
    (∀ x, ∑ i, ‖C i x‖ ^ 2 = ‖x‖ ^ 2) ∧ ∀ i x, V i (C i x) = K i x

def EnsembleAccurate (A : H →ₗ[ℂ] H) (K : ι → H →ₗ[ℂ] H) (E ε : ℝ) : Prop :=
  ∀ (R I : Type) [Fintype R] [Fintype I] (v : I → Joint H R),
    ∑ j, ‖v j‖ ^ 2 = 1 → ∑ j, meanEnergy A (v j) ≤ E →
    ∀ F : Joint H R →ₗ[ℂ] Joint H R, IsEffect F →
      |(∑ j, expect F (v j)) - ∑ i, ∑ j, expect F (act (K i) (v j))| ≤ ε

def RegisterProtocol : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {ι : Type} [Fintype ι] (K : ι → H →ₗ[ℂ] H) (m : ℕ), m ≤ finrank ℂ H →
    (Register K m ↔ Transmitted K m)

def EnsembleTests : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type} [Fintype ι] (A : H →ₗ[ℂ] H) (K : ι → H →ₗ[ℂ] H) (E ε : ℝ),
    Accurate A K E ε ↔ EnsembleAccurate A K E ε

private lemma extend_range [FiniteDimensional ℂ H] (L : Submodule ℂ H) (m : ℕ)
    (hL : finrank ℂ L ≤ m) (hm : m ≤ finrank ℂ H) :
    ∃ W : Submodule ℂ H, L ≤ W ∧ finrank ℂ W = m := by
  induction m, hL using Nat.le_induction with
  | base => exact ⟨L, le_rfl, rfl⟩
  | succ n _ ih =>
    obtain ⟨W, hw, hd⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨x, hx⟩ := W.exists_of_finrank_lt (by omega)
    have h : x ∉ W := by simpa using hx 1 one_ne_zero
    exact ⟨W ⊔ Submodule.span ℂ {x}, hw.trans le_sup_left,
      (Submodule.finrank_sup_span_singleton h).trans (congrArg (· + 1) hd)⟩

private lemma factor_branch [FiniteDimensional ℂ H] (K : H →ₗ[ℂ] H)
    (m : ℕ) (hk : finrank ℂ K.range ≤ m) (hm : m ≤ finrank ℂ H) :
    ∃ (C : H →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) (V : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H),
      ∀ x, V (C x) = K x := by
  obtain ⟨W, hw, hd⟩ := extend_range K.range m hk hm
  subst m
  let k := LinearMap.codRestrict W K fun x => hw ⟨x, rfl⟩
  let b := (stdOrthonormalBasis ℂ W).repr
  refine ⟨b.toLinearEquiv.toLinearMap.comp k, W.subtypeₗᵢ.comp b.symm.toLinearIsometry, ?_⟩
  intro x
  change (b.symm (b (k x)) : H) = K x
  rw [b.symm_apply_apply]
  rfl

theorem register_protocol : RegisterProtocol := by
  intro H _ _ _ ι _ K m hm
  constructor
  · rintro ⟨ht, hr⟩
    choose C V h using fun i => factor_branch (K i) m (hr i) hm
    refine ⟨C, V, ?_, h⟩
    intro x
    rw [← ht x]
    exact sum_congr rfl fun i _ => by rw [← h, (V i).norm_map]
  · rintro ⟨C, V, ht, h⟩
    constructor
    · intro x
      rw [← ht x]
      exact sum_congr rfl fun i _ => by rw [← h, (V i).norm_map]
    · intro i
      have hsub : (K i).range ≤ (V i).toLinearMap.range := by
        rintro _ ⟨x, rfl⟩
        exact ⟨C i x, h i x⟩
      exact (Submodule.finrank_mono hsub).trans
        ((V i).toLinearMap.finrank_range_le.trans (by simp))

private def row (x : Joint H (I × R)) (i : I) : Joint H R :=
  WithLp.toLp 2 fun r => x (i, r)

private def blocks (I : Type) [Fintype I] (F : Joint H R →ₗ[ℂ] Joint H R) :
    Joint H (I × R) →ₗ[ℂ] Joint H (I × R) where
  toFun x := WithLp.toLp 2 fun t => F (row x t.1) t.2
  map_add' x y := by
    ext t
    change F (row x t.1 + row y t.1) t.2 = (F (row x t.1) + F (row y t.1)) t.2
    rw [map_add]
  map_smul' c x := by
    ext t
    change F (c • row x t.1) t.2 = (c • F (row x t.1)) t.2
    rw [map_smul]

private lemma blocks_expect (F : Joint H R →ₗ[ℂ] Joint H R) (x : Joint H (I × R)) :
    expect (blocks I F) x = ∑ i, expect F (row x i) := by
  simp only [expect, PiLp.inner_apply, Fintype.sum_prod_type, Complex.re_sum]
  rfl

omit [InnerProductSpace ℂ H] in
private lemma row_norm (x : Joint H (I × R)) :
    ‖x‖ ^ 2 = ∑ i, ‖row x i‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

private lemma blocks_effect (I : Type) [Fintype I]
    (F : Joint H R →ₗ[ℂ] Joint H R) (hF : IsEffect F) : IsEffect (blocks I F) := by
  intro x
  rw [blocks_expect, row_norm]
  exact ⟨sum_nonneg fun i _ => (hF _).1, sum_le_sum fun i _ => (hF _).2⟩

theorem ensemble_tests : EnsembleTests := by
  intro H _ _ ι _ A K E ε
  constructor
  · intro h R I _ _ v hv hE F hF
    let x : Joint H (I × R) := WithLp.toLp 2 fun t => v t.1 t.2
    have hx : ‖x‖ ^ 2 = 1 := (row_norm x).trans hv
    have he : meanEnergy A x ≤ E := by
      rw [meanEnergy, Fintype.sum_prod_type]
      exact hE
    have herr := h (I × R) x hx he (blocks I F) (blocks_effect I F hF)
    simp_rw [blocks_expect] at herr
    exact herr
  · intro h R _ x hx he F hF
    simpa using h R Unit (fun _ => x) (by simpa using hx) (by simpa using he) F hF

end Digitization.Capacity
