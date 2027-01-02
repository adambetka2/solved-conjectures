module

public import WeakMitter.Axes

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}

lemma dir_const (v : Point n) (a : ℝ) (x : Point n) :
    dirDeriv v (fun _ => a) x = 0 := by
  simp [dirDeriv, partialDeriv_const]

lemma dir_mul (v : Point n) {a b : Field n} (ha : Smooth a) (hb : Smooth b) (x : Point n) :
    dirDeriv v (fun y => a y * b y) x =
      dirDeriv v a x * b x + a x * dirDeriv v b x := by
  simp only [dirDeriv, partialDeriv_mul _ ha hb, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma dir_sq (v : Point n) {a : Field n} (ha : Smooth a) (x : Point n) :
    dirDeriv v (fun y => a y ^ 2) x = 2 * a x * dirDeriv v a x := by
  simp_rw [sq, dir_mul v ha ha]
  ring

namespace Axes

variable (U : Axes n) (d b : Point n)

def slope (i : Fin n) : Field n := fun x => d i * U.view x i + b i

theorem slope_smooth (i : Fin n) : Smooth (U.slope d b i) :=
  (contDiff_const.mul (U.view_smooth i)).add contDiff_const

theorem dir_slope (k i : Fin n) (x : Point n) :
    dirDeriv (U.axis k) (U.slope d b i) x = d i * (if i = k then 1 else 0) := by
  unfold slope
  rw [dirDeriv_add _ (contDiff_const.mul (U.view_smooth i)) contDiff_const,
    dirDeriv_smul _ _ (U.view_smooth i), dir_const, add_zero, dir_view]

theorem dir_diag (c : ℝ) (k : Fin n) (x : Point n) :
    dirDeriv (U.axis k) (U.diag d b c) x = U.slope d b k x := by
  have hd : ∀ i, Smooth (fun y => d i * (U.view y i) ^ 2) := fun i =>
    contDiff_const.mul ((U.view_smooth i).pow 2)
  have hb : ∀ i, Smooth (fun y => b i * U.view y i) := fun i =>
    contDiff_const.mul (U.view_smooth i)
  have hd' := ContDiff.sum (s := Finset.univ) fun i _ => hd i
  have hb' := ContDiff.sum (s := Finset.univ) fun i _ => hb i
  unfold diag
  rw [dirDeriv_add _ ((contDiff_const.mul hd').add hb') contDiff_const,
    dir_const, add_zero, dirDeriv_add _ (contDiff_const.mul hd') hb',
    dirDeriv_smul _ _ hd', dirDeriv_sum Finset.univ _ _ (fun i _ => hd i),
    dirDeriv_sum Finset.univ _ _ (fun i _ => hb i)]
  simp_rw [dirDeriv_smul _ _ ((U.view_smooth _).pow 2), dir_sq _ (U.view_smooth _),
    dirDeriv_smul _ _ (U.view_smooth _), dir_view]
  simp [mul_ite, slope]
  ring

def modes (w : ℝ → ℝ) : Field n := fun x => ∑ i, w (d i) * (U.slope d b i x)^2

theorem dir_modes (w : ℝ → ℝ) (k : Fin n) (x : Point n) :
    dirDeriv (U.axis k) (U.modes d b w) x =
      w (d k) * (2 * U.slope d b k x * d k) := by
  unfold modes
  rw [dirDeriv_sum Finset.univ _ (fun i y => w (d i) * (U.slope d b i y)^2)
    (fun i _ => contDiff_const.mul ((U.slope_smooth d b i).pow 2))]
  simp_rw [dirDeriv_smul _ _ ((U.slope_smooth d b _).pow 2),
    dir_sq _ (U.slope_smooth d b _), dir_slope]
  simp [mul_ite]

theorem pair_diag (c : ℝ) :
    pairing (U.diag d b c) (U.diag d b c) = U.modes d b (fun _ => 1) := by
  funext x
  rw [U.pairing_axes]
  simp [modes, dir_diag, sq]

theorem pair_modes (c : ℝ) (w : ℝ → ℝ) :
    pairing (U.diag d b c) (U.modes d b w) = U.modes d b (fun z => 2 * z * w z) := by
  funext x
  rw [U.pairing_axes]
  simp only [modes, dir_diag]
  exact Finset.sum_congr rfl fun i _ => by rw [dir_modes]; ring

theorem modes_filter {V : Field n → Prop} (hV : Closed V) {c : ℝ}
    (hg : V (U.diag d b c)) (z : ℝ) (s : Finset ℝ) (hz : z ∉ s) :
    ∃ w : ℝ → ℝ, w z = 1 ∧ (∀ t ∈ s, w t = 0) ∧ V (U.modes d b w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, rfl, by simp, ?_⟩
    rw [← pair_diag U d b c]
    exact hV.pair hg hg
  | @insert a s _ ih =>
    have ha : z ≠ a := fun h => hz (Finset.mem_insert.mpr (.inl h))
    have hs : z ∉ s := fun h => hz (Finset.mem_insert.mpr (.inr h))
    obtain ⟨w, hw, hw', hmem⟩ := ih hs
    refine ⟨fun t => (2 * t * w t + - (2 * a) * w t) / (2 * z - 2 * a), ?_, ?_, ?_⟩
    · dsimp only
      rw [hw]
      have hne : 2 * z - 2 * a ≠ 0 := sub_ne_zero.mpr (mul_right_injective₀ (by norm_num : (2 : ℝ) ≠ 0) |>.ne ha)
      rw [mul_one, mul_one, ← sub_eq_add_neg, div_self hne]
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · ring
      · simp [hw' t ht]
    · have h := hV.smul (2 * z - 2 * a)⁻¹
        (hV.add (hV.pair hg hmem) (hV.smul (-(2 * a)) hmem))
      rw [pair_modes] at h
      convert h using 1
      funext x
      simp only [modes, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

end Axes

end WeakMitter
