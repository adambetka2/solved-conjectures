module

public import WeakMitter.Barrier

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


open Set Filter Topology

structure Cylinder (n : ℕ) where
  s : Block n
  R : ℝ
  large : 1 ≤ R

namespace Cylinder

variable (C : Cylinder n)

def factor : ℝ := 1 / C.R^2

def level : Field n := fun x => C.factor * blockSq C.s x - 2

def radial : Field n := bend C.level

def side : Field n := fun x => 1 - blockSq C.sᶜ x

def test : Field n := fun x => C.radial x^2 * C.side x^2

def region : Set (Point n) := {x | 0 ≤ C.radial x ∧ 0 ≤ C.side x}

theorem R_pos : 0 < C.R := zero_lt_one.trans_le C.large

theorem factor_pos : 0 < C.factor := one_div_pos.mpr (pow_pos C.R_pos 2)

theorem factor_le : C.factor ≤ 1 := one_div_le_one_div_of_le zero_lt_one
  (one_le_pow₀ C.large (n := 2)) |>.trans (by norm_num)

theorem factor_cancel : C.factor * C.R^2 = 1 := one_div_mul_cancel (pow_ne_zero _ C.R_pos.ne')

theorem smooth_level : Smooth C.level :=
  (contDiff_const.mul (block_smooth C.s)).sub contDiff_const

theorem smooth_radial : Smooth C.radial := bend_smooth C.smooth_level

theorem smooth_side : Smooth C.side := contDiff_const.sub (block_smooth C.sᶜ)

theorem smooth_test : Smooth C.test := (C.smooth_radial.pow 2).mul (C.smooth_side.pow 2)

theorem level_shape : Shape C.s C.level (2 * C.factor) := by
  intro i x
  unfold level
  rw [partialDeriv_sub _ (contDiff_const.mul (block_smooth C.s)) contDiff_const,
    partialDeriv_const, sub_zero, deriv_const_mul _ _ (block_smooth C.s), block_deriv]
  ring

theorem side_shape : Shape C.sᶜ C.side (-2) := by
  intro i x
  unfold side
  rw [partialDeriv_sub _ contDiff_const (block_smooth C.sᶜ), partialDeriv_const, block_deriv]
  ring

theorem orthogonal (x : Point n) : pairing C.radial C.side x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold radial
  rw [bend_deriv C.smooth_level, C.level_shape i x, C.side_shape i x]
  by_cases hi : i ∈ C.s <;> simp [part, hi]

theorem region_bounds {x : Point n} (hx : x ∈ C.region) :
    C.R^2 ≤ blockSq C.s x ∧ blockSq C.s x ≤ 3 * C.R^2 ∧ blockSq C.sᶜ x ≤ 1 := by
  have he : 0 ≤ 1 - C.level x ^ 2 := hx.1
  have h : -1 ≤ C.level x ∧ C.level x ≤ 1 := by constructor <;> nlinarith
  unfold level at h
  refine ⟨le_of_mul_le_mul_left ?_ C.factor_pos, le_of_mul_le_mul_left ?_ C.factor_pos,
    sub_nonneg.mp hx.2⟩
  · linarith [C.factor_cancel]
  · linarith [C.factor_cancel]

theorem compact : IsCompact C.region := by
  apply compact_of_length ((isClosed_le continuous_const C.smooth_radial.continuous).inter
    (isClosed_le continuous_const C.smooth_side.continuous)) (3 * C.R^2 + 1)
  intro x hx
  obtain ⟨_, h, h'⟩ := C.region_bounds hx
  rw [← block_total C.s x]
  exact add_le_add h h'

theorem witness (hs : C.s.Nonempty) : ∃ x ∈ C.region, 0 < C.test x := by
  obtain ⟨i, hi⟩ := hs
  let x : Point n := Pi.single i (Real.sqrt (2 * C.R^2))
  have hs₁ : blockSq C.s x = 2 * C.R^2 := by
    rw [block_sum]
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by simp [x, hj])]
    rw [show x i = _ from Pi.single_eq_same i _, Real.sq_sqrt (by positivity)]
  have hs₂ : blockSq C.sᶜ x = 0 := by
    rw [block_sum]
    simp [x, Pi.single_apply, ite_pow, hi]
  have he : C.level x = 0 := by rw [level, hs₁]; linarith [C.factor_cancel]
  have ha : C.radial x = 1 := by simp [radial, bend, he]
  have hb : C.side x = 1 := by simp [side, hs₂]
  exact ⟨x, ⟨ha.symm ▸ zero_le_one, hb.symm ▸ zero_le_one⟩, by simp [test, ha, hb]⟩

theorem interior {x : Point n} (hx : x ∈ C.region) (hp : 0 < C.test x) :
    0 < C.radial x ∧ 0 < C.side x := by
  refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
  · intro h
    simp [test, ← h] at hp
  · intro h
    simp [test, ← h] at hp

theorem contact (S : Model n m) (hs : C.s.Nonempty) :
    ∃ x ∈ C.region, 0 < C.test x ∧ S.adjoint C.s C.test x ≤ 0 := by
  obtain ⟨x, hx, hp⟩ := C.witness hs
  apply S.comparison C.s C.compact C.smooth_test hx hp
  intro y hy hp
  obtain ⟨ha, hb⟩ := C.interior hy hp
  have hu := (isOpen_lt continuous_const C.smooth_radial.continuous).mem_nhds ha
  have hv := (isOpen_lt continuous_const C.smooth_side.continuous).mem_nhds hb
  exact Filter.mem_of_superset (inter_mem hu hv) (fun _ h =>
    ⟨(show _ < _ from h.1).le, (show _ < _ from h.2).le⟩)

end Cylinder

end WeakMitter
