module

public import Conway99.BalancedPositive
public import Conway99.BalancedMargins
public import Conway99.DiagonalCeiling
public import Conway99.TipCeiling
public import Conway99.ContactWindow

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "P" => signProjection G
local notation "T" => contact G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

private lemma contact_offset (h : G.IsSRGWith 99 14 1 2) :
    let R := (3 : ℚ) • T + (4 : ℚ) • P
    tr (R ∘ₗ R) ≤ 363825 := by
  have a : T ∘ₗ P = T := by
    ext X i j
    rw [LinearMap.comp_apply, contact_apply, (sign_proj h).map_id _ ((sign_proj h).map_mem X)]
    rfl
  have b : P ∘ₗ T = T := LinearMap.ext fun X => (sign_proj h).map_id _ (contact_signs h X)
  have c : P ∘ₗ P = P := LinearMap.ext fun X => (sign_proj h).map_id _ ((sign_proj h).map_mem X)
  dsimp only
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    a,b,c,map_add,map_smul,smul_eq_mul,contact_first h,sign_trace h]
  linarith only [(removed_moments h).1, contact_moment_limit h]

theorem sign_fixed_bound (h : G.IsSRGWith 99 14 1 2)
    (W : Submodule ℚ (Matrix V V ℚ)) (i : W ≤ farMode G 3)
    (p : ∀ X ∈ W, signProjection G X = X) :
    Module.finrank ℚ W ≤ 582 := by
  let B : LinearMap.BilinForm ℚ (Matrix V V ℚ) := LinearMap.mk₂ ℚ entryPair
    (fun _ _ _ => entry_add _ _ _) (fun _ _ _ => entry_smul _ _ _)
    (fun _ _ _ => entry_add_right _ _ _) (fun _ _ _ => entry_smul_right _ _ _)
  have s : LinearMap.IsSymm B := ⟨fun X Y => entry_comm X Y⟩
  have q (X : Matrix V V ℚ) (e : X ≠ 0) : 0 < B X X :=
    lt_of_le_of_ne (entry_nonneg X) fun o => e (entry_zero o.symm)
  let R := (3 : ℚ) • T + (4 : ℚ) • P
  have t (X Y : Matrix V V ℚ) : B X (R Y) = B (R X) Y := by
    have m (Z : Matrix V V ℚ) : (R Z).IsSymm :=
      ((contact_signs h Z).symm.smul (3 : ℚ)).add
        (((sign_proj h).map_mem Z).symm.smul (4 : ℚ))
    change entryPair X (R Y) = entryPair (R X) Y
    rw [entry_comm, entry_trace (m Y), entry_trace (m X), trace_mul_comm (R Y)]
    simp only [R, LinearMap.add_apply, LinearMap.smul_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul, contact_adjoint h, sign_adjoint h]
  have e (X : Matrix V V ℚ) (x : X ∈ W) : R X = (25 : ℚ) • X := by
    have a : T X = (7 : ℚ) • X := by
      rw [contact_apply, p X x, (far_mode_shift (i x)).1, map_smul, p X x]
      norm_num
    change (3 : ℚ) • T X + (4 : ℚ) • P X = _
    rw [a,p X x]
    module
  have r := known_trace B s q R t W 25 e 0
  have u : tr (R ∘ₗ R) ≤ 363825 := contact_offset h
  have d : (Module.finrank ℚ W : ℚ) < 583 := by linarith only [r,u]
  exact Nat.le_of_lt_succ (by exact_mod_cast d : Module.finrank ℚ W < 583)

theorem sign_scalar_bound (h : G.IsSRGWith 99 14 1 2)
    (W : Submodule ℚ (Matrix V V ℚ)) (i : W ≤ farMode G 3)
    {c : ℚ} (p : ∀ X ∈ W, signProjection G X = c • X) :
    Module.finrank ℚ W ≤ 783 := by
  by_cases a : c = 0
  · have j : W ≤ squareDual G := by
      intro X x
      obtain ⟨s,d,b,_⟩ := far_mode_iff.mp (i x)
      have t : P X = 0 := by rw [p X x, a, zero_smul]
      exact (dual_iff h).mpr ⟨s,d,b,fun _ _ _ _ => zero_projection_equal h s t,
        sub_eq_zero.mp (far_mode_shift (i x)).2⟩
    have u := Submodule.finrank_mono j
    rw [dual_square_identity h] at u
    have r := tip_ceiling h
    omega
  refine (sign_fixed_bound h W i ?_).trans (by decide)
  intro X x
  have t := (sign_proj h).map_id _ ((sign_proj h).map_mem X)
  rw [p X x, map_smul] at t
  exact smul_right_injective _ a t

theorem sign_not_scalar (h : G.IsSRGWith 99 14 1 2) :
    ¬ ∃ c : ℚ, ∀ X ∈ farMode G 3, signProjection G X = c • X := by
  rintro ⟨c,p⟩
  have a := sign_scalar_bound h _ le_rfl p
  rw [positive_far_rank h] at a
  omega

end Conway99.Correspondence
