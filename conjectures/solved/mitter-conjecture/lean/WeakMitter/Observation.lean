module

public import WeakMitter.Boundary

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


open Set

theorem unit_bound {g : Field n} (hg : Smooth g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Point n, lengthSq x ≤ 1 → |g x| ≤ B := by
  let T := {x : Point n | lengthSq x ≤ 1}
  have ht : IsCompact T := compact_of_length (isClosed_le sq_smooth.continuous continuous_const)
    1 fun _ hx => hx
  have he : (0 : Point n) ∈ T := by simp [T, lengthSq]
  obtain ⟨x, _, hm⟩ := ht.exists_isMaxOn ⟨_, he⟩ hg.continuous.abs.continuousOn
  exact ⟨|g x|, abs_nonneg _, fun y hy => hm (show y ∈ T from hy)⟩

namespace Dilation

variable {S : Model n m} {s : Block n} (D : Dilation S s)

include D

theorem observation_bound (hS : S.finite) (hs : s.Nonempty) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ x : Point n, R^2 ≤ blockSq s x ∧ blockSq sᶜ x ≤ 1 ∧
        ∀ j, |S.h j x| ≤ K * R := by
  obtain ⟨A, hA, ha⟩ := (D.adjusted_growth hS).cylinder
  obtain ⟨B, _, hb⟩ := (D.outward_growth hS).cylinder
  let E := 2 * (A + (radialConstant s)^2 + (sideConstant s B)^2)
  have he : 0 ≤ E := by unfold E; positivity
  refine ⟨Real.sqrt E, Real.sqrt_nonneg _, ?_⟩
  intro R hR
  let C : Cylinder n := ⟨s, R, hR⟩
  obtain ⟨x, hx, hp, hd⟩ := C.contact S hs
  obtain ⟨hr, hu, hz⟩ := C.region_bounds hx
  have h₀ := hb R hR x hu hz
  rw [pow_one] at h₀
  have h₁ := C.potential_upper S hx hp hd h₀
  change (S.adjusted s S.L).val x + 1/2 * (∑ j, (S.h j x)^2) ≤
    ((radialConstant s)^2 + (sideConstant s B)^2) * R^2 at h₁
  refine ⟨x, hr, hz, ?_⟩
  intro j
  have h₂ := (neg_le_abs _).trans (ha R hR x hu hz)
  have hh : (S.h j x)^2 ≤ ∑ i, (S.h i x)^2 :=
    Finset.single_le_sum (f := fun i => (S.h i x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hpos : 0 ≤ Real.sqrt E * R :=
    mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hR)
  rw [← abs_of_nonneg hpos, ← sq_le_sq, mul_pow, Real.sq_sqrt he]
  unfold E
  linarith

theorem excludes_mode (hS : S.finite) (hs : s.Nonempty) (j : Fin m) {z : ℝ} (hz : z ≠ 0)
    (h : ∀ x, S.h j x - S.h j (part sᶜ x) = z * quad s x) : False := by
  obtain ⟨K, _, hk⟩ := D.observation_bound hS hs
  obtain ⟨B, hB, hb⟩ := unit_bound (S.hh j)
  have hab := abs_pos.mpr hz
  obtain ⟨R, hr, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ 2 * (K + B) < |z| * R := by
    obtain ⟨R, hR⟩ := exists_gt (max 1 (2 * (K + B) / |z|))
    rw [max_lt_iff] at hR
    exact ⟨R, hR.1.le, by rw [mul_comm |z|]; exact (div_lt_iff₀ hab).mp hR.2⟩
  obtain ⟨x, hx, hy, hv⟩ := hk R hr
  have hh := (abs_sub _ _).trans (add_le_add (hv j) (hb _ hy))
  rw [h, abs_mul, abs_of_nonneg (quad_nonneg s x)] at hh
  rw [block_eq] at hx
  have hc := mul_lt_mul_of_pos_right hR (zero_lt_one.trans_le hr)
  have hl := mul_le_mul_of_nonneg_left hx hab.le
  have hb' := mul_le_mul_of_nonneg_left hr hB
  linarith

end Dilation

theorem Axes.observation_mode (U : Axes n) (d b : Point n) (c : ℝ) {z : ℝ}
    (hz : z ≠ 0) {s : Block n} (hs : ∀ i ∈ s, d i = z) (x : Point n) :
    U.diag d b c (U.change (fun i => b i / z) x) -
      U.diag d b c (U.change (fun i => b i / z) (part sᶜ x)) = z * quad s x := by
  simp only [diag, change, view_push, Pi.sub_apply, quad, Finset.mul_sum]
  have hsum : ∑ i ∈ s, z * (1/2 * (x i)^2) = ∑ i, if i ∈ s then z * (1/2 * (x i)^2) else 0 := by
    simp
  rw [hsum, add_sub_add_right_eq_sub, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · rw [hs i hi, part_notMem sᶜ (by simpa using hi), ite_eq_left hi]
    field_simp
    ring
  · rw [part_mem sᶜ (Finset.mem_compl.mpr hi), ite_eq_right hi, sub_self]

theorem Model.observation_affine (S : Model n m) (hS : S.finite) (j : Fin m) :
    IsAffine (S.h j) := by
  obtain ⟨U, d, b, c, he⟩ := S.diagonalize hS (S.obs j)
  suffices d = 0 by rw [he, this]; exact U.affine_diag_zero b c
  funext i
  change d i = 0
  by_contra hn
  let z := d i
  let s := Finset.univ.filter (fun k => d k = z)
  let v : Point n := fun k => b k / z
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hrad : S.Contains (U.radial s v) := U.radial_mem S.closed (he ▸ S.obs j) hn
  let T := S.transform U v
  have ht := S.transform_finite U v hS
  obtain ⟨D⟩ := T.has_dilation ht hs (S.transform_radial U v hrad)
  apply D.excludes_mode ht hs j hn
  intro x
  change S.h j (U.change v x) - S.h j (U.change v (part sᶜ x)) = _
  rw [he]
  exact U.observation_mode d b c hn (fun k hk => (Finset.mem_filter.mp hk).2) x

theorem weak_mitter : WeakMitterConjectureStatement := by
  intro n m f hf h hh hfin j
  exact (Model.mk f hf h hh).observation_affine hfin j

end WeakMitter
