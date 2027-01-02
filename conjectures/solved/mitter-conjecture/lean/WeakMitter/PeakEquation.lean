module

public import WeakMitter.Window

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


open Filter Topology

variable {A B C : Phase n}

theorem poisson_product (hb : Regular B) (hc : Regular C) (A : Phase n) (x p : Point n) :
    poisson (fun y q => B y q * C y q) A x p =
    poisson B A x p * C x p + B x p * poisson C A x p :=
  bracket_product Finset.univ hb hc A x p

theorem poisson_scalar (a : ℝ) (hb : Regular B) (A : Phase n) (x p : Point n) :
    poisson (fun y q => a * B y q) A x p = a * poisson B A x p := by
  simp only [poisson, deriv_const_mul _ a (hb.x p), deriv_const_mul _ a (hb.p x), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem poisson_sub (hb : Regular B) (hc : Regular C) (A : Phase n) (x p : Point n) :
    poisson (fun y q => B y q - C y q) A x p =
    poisson B A x p - poisson C A x p := by
  simp only [poisson, partialDeriv_sub _ (hb.x p) (hc.x p), partialDeriv_sub _ (hb.p x) (hc.p x),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem poisson_sq (hb : Regular B) (A : Phase n) (x p : Point n) :
    poisson (fun y q => B y q ^ 2) A x p = 2 * B x p * poisson B A x p := by
  simp only [sq, poisson_product hb hb]
  ring

theorem poisson_four (hb : Regular B) (A : Phase n) (x p : Point n) :
    poisson (fun y q => B y q ^ 4) A x p = 4 * B x p ^ 3 * poisson B A x p := by
  have hh : Regular (fun y q => B y q ^ 2) := ContDiff.pow hb _
  simp_rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  rw [poisson_sq hh, poisson_sq hb]
  ring

namespace Window

variable (W : Window n) {x p : Point n}

theorem Y_action (A : Phase n) (hs : shear W.s A = 0) (x p : Point n) :
    poisson (fun y _ => W.Y y) A x p = 0 := by
  simpa only [Y, one_mul, hs, Pi.zero_apply, mul_zero] using width_bracket W.s W.K 1 A x p

theorem Z_action (ha : FiberLinear A) (x p : Point n) :
    poisson (fun y _ => W.Z y) A x p = 2 * W.l * A x (part W.sᶜ x) := by
  unfold Z
  rw [width_bracket, ha.shear_vector]

theorem signed_action (ha : FiberLinear A) (hs : shear W.s A = 0)
    (hg : poisson (transport W.sᶜ A) A = 0) (c : ℝ) (x p : Point n) :
    poisson (fun y q => c * (transport W.sᶜ A y q * W.Y y * W.Z y^4) -
      c^2 * blockSq W.sᶜ q) A x p =
    2 * c * transport W.sᶜ A x p * (4 * W.l * W.Y x * W.Z x^3 * A x (part W.sᶜ x) - c) := by
  have hY : Regular (fun y _ => W.Y y) := W.Y_smooth.comp contDiff_fst
  have hZ : Regular (fun y _ => W.Z y) := W.Z_smooth.comp contDiff_fst
  have hZ' : Regular (fun y _ => W.Z y ^ 4) := ContDiff.pow hZ _
  have hN : Regular (fun _ q => blockSq W.sᶜ q) := (block_smooth _).comp contDiff_snd
  have hG := ha.regular.transport' W.sᶜ
  have hGY : Regular (fun y q => transport W.sᶜ A y q * W.Y y) := ContDiff.mul hG hY
  have hGYZ : Regular (fun y q => transport W.sᶜ A y q * W.Y y * W.Z y^4) :=
    ContDiff.mul hGY hZ'
  have hu : Regular (fun y q => c * (transport W.sᶜ A y q * W.Y y * W.Z y^4)) :=
    contDiff_const.mul hGYZ
  have hv : Regular (fun _ q => c^2 * blockSq W.sᶜ q) := contDiff_const.mul hN
  rw [poisson_sub hu hv, poisson_scalar c hGYZ, poisson_scalar _ hN, momentum_bracket,
    poisson_product hGY hZ', poisson_product hG hY, poisson_four hZ,
    W.Y_action _ hs, W.Z_action ha, hg, Pi.zero_apply, Pi.zero_apply]
  ring

theorem peak_eq (ha : FiberLinear A) (hs : shear W.s A = 0)
    (hg : poisson (transport W.sᶜ A) A = 0) (hi : W.Interior x) (hu : lengthSq p = 1)
    (hp : 0 < W.mass A x p)
    (hm : ∀ y q, W.Interior y → lengthSq q = 1 → W.mass A y q ≤ W.mass A x p) :
    W.mass A x p = 4 * W.l * (|A x (part W.sᶜ x)| * W.Y x * W.Z x^3) := by
  let G := transport W.sᶜ A
  let c := G x p * W.Y x * W.Z x ^ 4
  have hc : |c| = W.mass A x p := by
    unfold c G
    rw [abs_mul, abs_mul, abs_of_pos hi.1, abs_of_pos (pow_pos hi.2 _)]
    rfl
  have hcn : c ≠ 0 := abs_pos.mp (hc.symm ▸ hp)
  have hgn : G x p ≠ 0 := by
    intro hz
    exact hcn (by simp [c, hz])
  let B : Phase n := fun y q => c * (G y q * W.Y y * W.Z y^4) - c^2 * blockSq W.sᶜ q
  have hb : 0 ≤ B x p := by
    change 0 ≤ c * c - c^2 * blockSq W.sᶜ p
    have H := mul_le_mul_of_nonneg_left ((block_le W.sᶜ p).trans hu.le) (sq_nonneg c)
    linarith
  have H : IsLocalMax (fun u : Point n × Point n => B u.1 u.2) (x, p) := by
    filter_upwards [W.open_interior.mem_nhds (show (x,p) ∈ {u : Point n × Point n |
        W.Interior u.1} from hi)] with u h
    change W.Interior u.1 at h
    refine le_trans (b := 0) ?_ hb
    apply sub_nonpos.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul _ (W.Z u.1 ^ 4), abs_mul _ (W.Y u.1), abs_of_pos h.1, abs_of_pos (pow_pos h.2 _)]
    have hh := mul_le_mul_of_nonneg_left (W.peak_bound ha hg hm u.1 u.2 h) (abs_nonneg c)
    rw [← hc, ← mul_assoc, ← sq, sq_abs] at hh
    exact hh
  have hd : poisson B A x p = 0 := bracket_at_max Finset.univ A (B := B) H
  unfold B G at hd
  rw [W.signed_action ha hs hg] at hd
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hcn) hgn))
  have hl := W.pos
  have hy := hi.1
  have hz := hi.2
  rw [← hc, ← he, abs_mul, abs_of_pos (by positivity)]
  ring

end Window

end WeakMitter
