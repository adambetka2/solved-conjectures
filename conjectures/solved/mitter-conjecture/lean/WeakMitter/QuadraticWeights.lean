module

public import WeakMitter.HighestOrder

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


theorem mulOp_equality {g f : Field n} {hg : Smooth g} {hf : Smooth f}
    (h : mulOp g hg = mulOp f hf) : g = f := by
  funext x
  have he := congrArg (fun A : Operator n => (A (oneFn n)).1 x) h
  change g x * 1 = f x * 1 at he
  simpa using he

theorem part_scale (s : Block n) (x : Point n) (t : ℝ) :
    part s (scale s t x) = t • part s x := by
  funext i
  by_cases hi : i ∈ s <;> simp [part, scale, hi]

@[simp] theorem part_idem (s : Block n) (x : Point n) : part s (part s x) = part s x := by
  funext i
  by_cases hi : i ∈ s <;> simp [part, hi]

@[simp] theorem part_compl (s : Block n) (x : Point n) : part s (part sᶜ x) = 0 := by
  funext i
  by_cases hi : i ∈ s <;> simp [part, hi]

theorem scale_derivative (s : Block n) {g : Field n} (hg : Smooth g) (x : Point n) (t : ℝ) :
    HasDerivAt (fun u => g (scale s u x)) (dirDeriv (part s x) g (scale s t x)) t := by
  simp_rw [scale_eq]
  exact hasDerivAt_line _ _ hg _

theorem radial_scale (s : Block n) (g : Field n) (x : Point n) (t : ℝ) :
    radialDeriv s g (scale s t x) = t * dirDeriv (part s x) g (scale s t x) := by
  rw [radialDeriv_eq, part_scale, dirDeriv_smul_vec]

namespace Axes

variable (U : Axes n) (d b : Point n) (c : ℝ)

theorem view_line (a v : Point n) (t : ℝ) (i : Fin n) :
    U.view (a + t • v) i = U.view a i + t * U.view v i := by
  simp only [view, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

def second (v : Point n) : ℝ := (1 / 2 : ℝ) * ∑ i, d i * (U.view v i)^2

def first (a v : Point n) : ℝ := ∑ i, U.slope d b i a * U.view v i

theorem diag_line (a v : Point n) (t : ℝ) :
    U.diag d b c (a + t • v) =
    U.second d v * t^2 + U.first d b a v * t + U.diag d b c a := by
  simp only [diag, second, first, slope, view_line, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem diag_direction (a v : Point n) :
    dirDeriv v (U.diag d b c) a = U.first d b a v := by
  have ht := hasDerivAt_line a v (U.diag_smooth d b c) 0
  have hr := ((((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (U.second d v)).add
    ((hasDerivAt_id' 0).const_mul (U.first d b a v))).add_const (U.diag d b c a)
  simp_rw [diag_line] at ht
  simpa using ht.unique hr

theorem first_line (a v : Point n) (t : ℝ) :
    U.first d b (a + t • v) v = 2 * U.second d v * t + U.first d b a v := by
  simp only [first, second, slope, view_line, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem diag_radial (s : Block n) (x : Point n) (t : ℝ) :
    radialDeriv s (U.diag d b c) (scale s t x) =
    2 * U.second d (part s x) * t^2 + U.first d b (part sᶜ x) (part s x) * t := by
  rw [radial_scale, scale_eq, diag_direction, first_line]
  ring

theorem diag_scale (s : Block n) (x : Point n) (t : ℝ) :
    U.diag d b c (scale s t x) =
    U.second d (part s x) * t^2 + U.first d b (part sᶜ x) (part s x) * t +
      U.diag d b c (part sᶜ x) := by
  rw [scale_eq, diag_line]

theorem diag_weights {s : Block n} {k : ℝ}
    (h : radialDeriv s (U.diag d b c) = k • U.diag d b c) (x : Point n) :
    (2 - k) * U.second d (part s x) = 0 ∧
    (1 - k) * U.first d b (part sᶜ x) (part s x) = 0 ∧
    k * U.diag d b c (part sᶜ x) = 0 := by
  have H (t : ℝ) := congrFun h (scale s t x)
  simp only [diag_radial, Pi.smul_apply, smul_eq_mul, diag_scale] at H
  exact ⟨by linarith [H 0, H 1, H (-1)], by linarith [H 1, H (-1)], by linarith [H 0]⟩

theorem diag_two {s : Block n} (h : radialDeriv s (U.diag d b c) = (2 : ℝ) • U.diag d b c)
    (x : Point n) : U.diag d b c x = U.second d (part s x) := by
  obtain ⟨_, h1, h0⟩ := U.diag_weights d b c h x
  have he := U.diag_scale d b c s x 1
  rw [scale_one] at he
  linarith

end Axes

namespace Model

variable (S : Model n m) {s : Block n}

theorem weight_vanish (hS : S.finite) {g : Field n} (hg : S.Contains g)
    {k : ℝ} (hk : 2 < k) (hw : radialDeriv s g = k • g) : g = 0 := by
  obtain ⟨U, d, b, c, rfl⟩ := S.diagonalize hS hg
  funext x
  obtain ⟨h2, h1, h0⟩ := U.diag_weights d b c hw x
  have he := U.diag_scale d b c s x 1
  rw [scale_one] at he
  rw [he, (mul_eq_zero.mp h2).resolve_left (by linarith),
    (mul_eq_zero.mp h1).resolve_left (by linarith), (mul_eq_zero.mp h0).resolve_left (by linarith)]
  simp

theorem weight_one_value (hS : S.finite) {g : Field n} (hg : S.Contains g)
    (hw : radialDeriv s g = g) (x : Point n) :
    g x = dirDeriv (part s x) g (part sᶜ x) := by
  obtain ⟨U, d, b, c, rfl⟩ := S.diagonalize hS hg
  obtain ⟨h2, _, h0⟩ := U.diag_weights d b c (k := 1) (by rwa [one_smul]) x
  have he := U.diag_scale d b c s x 1
  rw [scale_one] at he
  rw [Axes.diag_direction]
  linarith

theorem weight_two_support (hS : S.finite) {g : Field n} (hg : S.Contains g)
    (hw : radialDeriv s g = (2 : ℝ) • g) :
    (∀ x, g (part s x) = g x) ∧ (∀ t : ℝ, ∀ x : Point n, g (t • x) = t^2 * g x) := by
  obtain ⟨U, d, b, c, rfl⟩ := S.diagonalize hS hg
  constructor
  · intro x
    rw [U.diag_two d b c hw, U.diag_two d b c hw x, part_idem]
  · intro t x
    rw [U.diag_two d b c hw, U.diag_two d b c hw x]
    have he : part s (t • x) = (0 : Point n) + t • part s x := by
      funext i
      by_cases hi : i ∈ s <;> simp [part, hi]
    simp only [he, Axes.second, U.view_line, show U.view 0 = 0 by ext; simp [Axes.view],
      Pi.zero_apply]
    simp only [zero_add, mul_pow]
    rw [mul_left_comm (t^2)]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Model

namespace Dilation

variable {S : Model n m} {s : Block n} (R : Dilation S s)

theorem multiplier_weight {P : S.algebra} {g : Field n} {hg : Smooth g} {k : ℝ}
    (hp : P.val = mulOp g hg) (h : ⁅R.H, P⁆ = k • P) : radialDeriv s g = k • g := by
  have he := R.radial_action hp
  rw [h] at he
  change k • P.val = _ at he
  rw [hp, ← mulOp_smul] at he
  exact mulOp_equality he.symm

theorem bound (hS : S.finite) : WeightBound R.H R.e := by
  intro k P hk hp
  obtain ⟨g, hg, he⟩ := S.multiplier (R.highest_zero_order hS hp hk.le)
  have hz := S.weight_vanish hS ⟨hg, he ▸ P.2⟩
    (by exact_mod_cast hk) (R.multiplier_weight he hp.2)
  apply Subtype.ext
  rw [he]
  ext φ x
  change g x * φ.val x = 0
  rw [hz, Pi.zero_apply, zero_mul]

end Dilation

end WeakMitter
