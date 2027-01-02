module

public import WeakMitter.BlockLength

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


open Set Filter Topology

structure Window (n : ℕ) where
  s : Block n
  K : ℝ
  l : ℝ
  pos : 0 < l

namespace Window

variable (W : Window n)

def Y (x : Point n) := W.K - blockSq W.s x

def Z (x : Point n) := 1 - W.l * blockSq W.sᶜ x

def Interior (x : Point n) : Prop := 0 < W.Y x ∧ 0 < W.Z x

def mass (A : Phase n) (x p : Point n) := |transport W.sᶜ A x p| * W.Y x * (W.Z x)^4

def domain : Set (Point n × Point n) :=
  {u | (0 ≤ W.Y u.1 ∧ 0 ≤ W.Z u.1) ∧ lengthSq u.2 = 1}

theorem Y_smooth : Smooth W.Y := contDiff_const.sub (block_smooth W.s)

theorem Z_smooth : Smooth W.Z := contDiff_const.sub (contDiff_const.mul (block_smooth W.sᶜ))

theorem open_interior : IsOpen {u : Point n × Point n | W.Interior u.1} :=
  (isOpen_lt continuous_const (W.Y_smooth.continuous.comp continuous_fst)).inter
    (isOpen_lt continuous_const (W.Z_smooth.continuous.comp continuous_fst))

theorem compact : IsCompact W.domain := by
  apply compact_phase _ (W.K + 1 / W.l + 1)
  · rintro ⟨x, p⟩ ⟨⟨hy, hz⟩, hp⟩
    change 0 ≤ W.K - blockSq W.s x at hy
    change 0 ≤ 1 - W.l * blockSq W.sᶜ x at hz
    have H : blockSq W.sᶜ x ≤ 1 / W.l := (le_div_iff₀ W.pos).mpr (by linarith)
    change lengthSq x + lengthSq p ≤ _
    rw [← block_total W.s x, show lengthSq p = 1 from hp]
    linarith
  · exact ((isClosed_le continuous_const (W.Y_smooth.continuous.comp continuous_fst)).inter
      (isClosed_le continuous_const (W.Z_smooth.continuous.comp continuous_fst))).inter
      (isClosed_eq (sq_smooth.continuous.comp continuous_snd) continuous_const)

variable {A : Phase n} {x p : Point n}

theorem mass_pos (hi : W.Interior x) (hg : transport W.sᶜ A x p ≠ 0) : 0 < W.mass A x p :=
  mul_pos (mul_pos (abs_pos.mpr hg) hi.1) (pow_pos hi.2 _)

theorem exists_peak (ha : FiberLinear A) (hi : W.Interior x) (hp : lengthSq p = 1)
    (hg : transport W.sᶜ A x p ≠ 0) :
    ∃ a b, W.Interior a ∧ lengthSq b = 1 ∧ 0 < W.mass A a b ∧
      W.mass A x p ≤ W.mass A a b ∧
      ∀ y q, W.Interior y → lengthSq q = 1 → W.mass A y q ≤ W.mass A a b := by
  have hc : Continuous (fun u : Point n × Point n => W.mass A u.1 u.2) :=
    (((ha.regular.transport' _).cont.abs).mul (W.Y_smooth.continuous.comp continuous_fst)).mul
      ((W.Z_smooth.continuous.comp continuous_fst).pow 4)
  have he : (x, p) ∈ W.domain := ⟨⟨hi.1.le, hi.2.le⟩, hp⟩
  obtain ⟨⟨a, b⟩, ⟨⟨hy, hz⟩, hb⟩, hm⟩ := W.compact.exists_isMaxOn ⟨_, he⟩ hc.continuousOn
  have h : 0 < W.mass A a b := lt_of_lt_of_le (W.mass_pos hi hg) (hm he)
  refine ⟨a, b, ⟨lt_of_le_of_ne hy ?_, lt_of_le_of_ne hz ?_⟩, hb, h, hm he, ?_⟩
  · rintro h'
    change 0 = W.Y a at h'
    simp [mass, ← h'] at h
  · rintro h'
    change 0 = W.Z a at h'
    simp [mass, ← h'] at h
  · intro y q h' hq
    have hh : (y,q) ∈ W.domain := ⟨⟨h'.1.le, h'.2.le⟩, hq⟩
    exact hm hh

theorem peak_bound (ha : FiberLinear A) (hg : poisson (transport W.sᶜ A) A = 0)
    (hm : ∀ y q, W.Interior y → lengthSq q = 1 → W.mass A y q ≤ W.mass A x p)
    (y q : Point n) (hi : W.Interior y) :
    W.mass A y q ≤ W.mass A x p * blockSq W.sᶜ q := by
  unfold mass
  rw [ha.transverse W.sᶜ hg y q, blockSq]
  by_cases hn : part W.sᶜ q = 0
  · simp [hn, transport, lengthSq]
  obtain ⟨r, v, _, hv, hr⟩ := normalization hn
  rw [hr, lengthSq_smul, hv, mul_one, ha.transport_smul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have he := mul_le_mul_of_nonneg_right (hm y v hi hv) (sq_nonneg r)
  unfold mass at he
  exact le_trans (le_of_eq (by ring)) he

theorem Y_ray (t : ℝ) (x : Point n) : W.Y (scale W.sᶜ t x) = W.Y x := by
  rw [Y, block_other_scale, Y]

theorem Z_ray (t : ℝ) (x : Point n) :
    W.Z (scale W.sᶜ t x) = 1 - (W.l * blockSq W.sᶜ x) * t^2 := by
  rw [Z, block_scale]
  ring

theorem along_ray (ha : FiberLinear A) (hg : poisson (transport W.sᶜ A) A = 0)
    (hi : W.Interior x) (hp : 0 < W.mass A x p)
    (hm : ∀ y q, W.Interior y → lengthSq q = 1 → W.mass A y q ≤ W.mass A x p) :
    |A x (part W.sᶜ x) - A (part W.s x) (part W.sᶜ x)| * W.Y x * (W.Z x)^3 ≤
      W.mass A x p * blockSq W.sᶜ x * rayFactor (W.l * blockSq W.sᶜ x) := by
  let a := W.l * blockSq W.sᶜ x
  let z := part W.sᶜ x
  let f := fun t => A (scale W.sᶜ t x) z * W.Y x
  let g := fun t => transport W.sᶜ A (scale W.sᶜ t x) z * W.Y x
  have h₀ : 0 ≤ a := mul_nonneg W.pos.le (block_nonneg _ _)
  have h₁ : a < 1 := sub_pos.mp hi.2
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t := by
    intro t _
    have he := scale_derivative W.sᶜ (ha.regular.x z) x t
    have he' : dirDeriv z (fun y => A y z) (scale W.sᶜ t x) =
        transport W.sᶜ A (scale W.sᶜ t x) z := by
      unfold dirDeriv transport
      rw [Finset.sum_subset (Finset.subset_univ W.sᶜ)
        (f := fun i => z i * dx i A (scale W.sᶜ t x) z)
        (fun i _ h => by simp [z, h])]
      rfl
    exact (he'.symm ▸ he.mul_const (W.Y x) : HasDerivAt _ _ _)
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, |g t| * (1 - a * t^2)^4 ≤ W.mass A x p * blockSq W.sᶜ x := by
    intro t ht
    have hu : W.Interior (scale W.sᶜ t x) :=
      ⟨by rw [Y_ray]; exact hi.1, by rw [Z_ray]; exact ray_positive h₀ h₁ ht⟩
    have H := W.peak_bound ha hg hm _ z hu
    have hz : blockSq W.sᶜ z = blockSq W.sᶜ x := by simp [blockSq, z]
    rw [hz, mass, Y_ray, Z_ray] at H
    unfold g
    rw [abs_mul, abs_of_pos hi.1]
    exact H
  have H := ray_bound h₀ h₁ (mul_nonneg hp.le (block_nonneg W.sᶜ x)) hd hb
  simp only [f, scale_one, scale_zero, compl_compl, ← sub_mul, abs_mul, abs_of_pos hi.1] at H
  exact H

end Window

end WeakMitter
