module

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace WeakMitter

open LieAlgebra

variable {G : Type*} [LieRing G] [LieAlgebra ℝ G] {e h y : G}

theorem raising_power (hey : ⁅e, y⁆ = h) (hhe : ⁅h, e⁆ = (2 : ℝ) • e)
    (k : ℕ) (u : G) :
    (ad ℝ G e ^ (k + 1)) ⁅y, u⁆ =
      ⁅y, (ad ℝ G e ^ (k + 1)) u⁆ +
        (k + 1 : ℝ) • (⁅h, (ad ℝ G e ^ k) u⁆ - (k : ℝ) • (ad ℝ G e ^ k) u) := by
  induction k with
  | zero =>
    simp [ad_apply, leibniz_lie e y, hey, add_comm]
  | succ k ih =>
    have heh : ⁅e, h⁆ = -((2 : ℝ) • e) := by rw [← hhe, lie_skew]
    rw [pow_succ' _ (k + 1), mul_apply_eq_comp, ih, map_add, map_smul, map_sub,
      map_smul, mul_apply_eq_comp, pow_succ' _ k]
    simp only [mul_apply_eq_comp, ad_apply, leibniz_lie e y, hey, leibniz_lie e h,
      heh, neg_lie, smul_lie, Nat.cast_succ]
    module

theorem primitive_weight [Module.Finite ℝ G]
    (hey : ⁅e, y⁆ = h) (hhe : ⁅h, e⁆ = (2 : ℝ) • e)
    {v : G} (hv : v ≠ 0) (hev : ⁅e, v⁆ = 0)
    {a : ℝ} (hhv : ⁅h, v⁆ = a • v) :
    ∃ k : ℕ, a = k := by
  by_contra hens
  push Not at hens
  let E := ad ℝ G e
  have div : ∀ k : ℕ, ∃ u : G, (E ^ k) u = v := by
    intro k
    induction k with
    | zero => exact ⟨v, by simp⟩
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      have hs : (E ^ (k + 1)) u = 0 := by
        rw [pow_succ', mul_apply_eq_comp, hu]
        exact hev
      have hd : (k + 1 : ℝ) * (a - k) ≠ 0 :=
        mul_ne_zero (by positivity) (sub_ne_zero.mpr (hens k))
      refine ⟨((k + 1 : ℝ) * (a - k))⁻¹ • ⁅y, u⁆, ?_⟩
      rw [map_smul]
      have h := raising_power hey hhe k u
      change (E ^ (k + 1)) ⁅y, u⁆ = ⁅y, (E ^ (k + 1)) u⁆ +
        (k + 1 : ℝ) • (⁅_, (E ^ k) u⁆ - (k : ℝ) • (E ^ k) u) at h
      rw [h, hu, hs, lie_zero, zero_add, hhv, ← sub_smul, smul_smul (k + 1 : ℝ),
        inv_smul_smul₀ hd]
  obtain ⟨k, _, hk⟩ := Module.End.exists_ker_pow_eq_ker_pow_succ E
  obtain ⟨u, hu⟩ := div k
  apply hv
  rw [← hu, ← LinearMap.mem_ker, hk, LinearMap.mem_ker, pow_succ', mul_apply_eq_comp, hu]
  exact hev

theorem lower_unique [Module.Finite ℝ G]
    (hey : ⁅e, y⁆ = h) (hhe : ⁅h, e⁆ = (2 : ℝ) • e)
    {v : G} (hev : ⁅e, v⁆ = 0) (hhv : ⁅h, v⁆ + (2 : ℝ) • v = 0) : v = 0 := by
  by_contra hv
  have hneg : ⁅h, v⁆ = (-2 : ℝ) • v := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hhv
  obtain ⟨k, hk⟩ := primitive_weight hey hhe hv hev hneg
  exact (not_lt_of_ge (Nat.cast_nonneg (α := ℝ) k)) (hk ▸ (by norm_num : (-2 : ℝ) < 0))

theorem complete_triple_in [Module.Finite ℝ G]
    (he : e ≠ 0) (hey : ⁅e, y⁆ = h) (hhe : ⁅h, e⁆ = (2 : ℝ) • e)
    (W : Submodule ℝ G) (hW : ∀ z ∈ W, ⁅h, z⁆ ∈ W) (hy : ⁅h, y⁆ + (2 : ℝ) • y ∈ W) :
    ∃ f : G, IsSl2Triple h e f ∧ y - f ∈ W := by
  let T : Module.End ℝ G := ad ℝ G h + (2 : ℝ) • LinearMap.id
  let K := W ⊓ LinearMap.ker (ad ℝ G e)
  have heT (z : G) : ⁅e, T z⁆ = ⁅h, ⁅e, z⁆⁆ := by
    change ⁅e, ⁅h, z⁆ + (2 : ℝ) • z⁆ = _
    have heh : ⁅e, h⁆ = -((2 : ℝ) • e) := by rw [← hhe, lie_skew]
    rw [lie_add, leibniz_lie, heh, neg_lie, smul_lie, lie_smul]
    abel
  have hTK : ∀ z ∈ K, T z ∈ K := by
    intro z hz
    refine ⟨W.add_mem (hW z hz.1) (W.smul_mem 2 hz.1), ?_⟩
    change ⁅e, T z⁆ = 0
    rw [heT, show ⁅e, z⁆ = 0 from hz.2, lie_zero]
  have hinj : Function.Injective (T.restrict hTK) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    apply Subtype.ext
    have hz' : T z.val = 0 := congrArg Subtype.val hz
    exact lower_unique hey hhe z.property.2 hz'
  have hyK : T y ∈ K := by
    refine ⟨hy, ?_⟩
    change ⁅e, T y⁆ = 0
    rw [heT, hey, lie_self]
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨T y, hyK⟩
  have hez : ⁅e, z.val⁆ = 0 := z.property.2
  have hT : T (y - z.val) = 0 := by
    rw [map_sub, show T z.val = T y from congrArg Subtype.val hz, sub_self]
  refine ⟨y - z.val, ⟨?_, ?_, ?_, ?_⟩, by simpa using z.property.1⟩
  · intro hh
    rw [hh, zero_lie] at hhe
    exact (smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) he) hhe.symm
  · rw [lie_sub, hey, hez, sub_zero]
  · simpa only [two_smul] using hhe
  · have H : ⁅h, y - z.val⁆ = -((2 : ℝ) • (y - z.val)) := eq_neg_of_add_eq_zero_left hT
    simpa only [two_smul] using H

theorem complete_triple [Module.Finite ℝ G]
    (he : e ≠ 0) (hey : ⁅e, y⁆ = h) (hhe : ⁅h, e⁆ = (2 : ℝ) • e) :
    ∃ f : G, IsSl2Triple h e f := by
  obtain ⟨f, hf, _⟩ := complete_triple_in he hey hhe ⊤ (fun _ _ => trivial) trivial
  exact ⟨f, hf⟩

end WeakMitter
