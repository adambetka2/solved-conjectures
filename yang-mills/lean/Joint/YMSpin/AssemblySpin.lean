import Gap

noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace YM.Assembly
open Spin
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Witness (out : Z) (s t : ℝ) where
  E : Type
  I : Type
  J : Type
  D : Type
  [links : Fintype E]
  [first : Fintype I]
  [second : Fintype J]
  [channels : Fintype D]
  l : I → ℝ
  r : J → ℝ
  lp : ∀ i, 0 ≤ l i
  rp : ∀ j, 0 ≤ r j
  u : I → E → ℝ
  v : J → E → ℝ
  vp : ∀ j e, 0 ≤ v j e
  perLink : ∀ e, ∑ i, l i*u i e ≤ s
  total : ∑ j, ∑ e, r j*v j e ≤ t
  law : I → J → Law E D
  spins : ∀ i j e, cas ((law i j).a e)*cas ((law i j).a e+(law i j).x e) = u i e*v j e
  terms : I → J → D → Z
  charge : ∀ i j d, ‖terms i j d‖ ≤ (law i j).w d
  value : out = ∑ j, ∑ i, (l i*r j) •
    (∑ d, (∑ e, (law i j).symbol e d) • terms i j d)

attribute [instance] Witness.links Witness.first Witness.second Witness.channels

variable {out : Z} {s t : ℝ}

theorem atom (W : Witness out s t) (i : W.I) (j : W.J) :
    ‖(W.l i*W.r j) • (∑ d, (∑ e, (W.law i j).symbol e d) • W.terms i j d)‖ ≤
      ∑ e, (W.l i*W.u i e)*(W.r j*W.v j e)/3 := by
  have hp := mul_nonneg (W.lp i) (W.rp j)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (pair (W.law i j) _ (W.charge i j)) hp).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun e _ => by rw [W.spins]; exact le_of_eq (by ring)

theorem assemble (W : Witness out s t) (hs : 0 ≤ s) :
    ‖out‖ ≤ 1/3*s*t := by
  have h : ‖out‖ ≤ ∑ j, ∑ i, ∑ e, (W.l i*W.u i e)*(W.r j*W.v j e)/3 := by
    conv_lhs => rw [W.value]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => atom W i j)
  refine h.trans ((le_trans ?_ (mul_le_mul_of_nonneg_left W.total
    (show 0 ≤ 1/3*s by positivity))))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_div,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (W.perLink e) (mul_nonneg (W.rp j) (W.vp j e))]

def Approximable (z : Z) (s t : ℝ) :=
  ∃ a : ℕ → Z, Tendsto a atTop (𝓝 z) ∧ ∀ n, Nonempty (Witness (a n) s t)

theorem limiting {z : Z} (h : Approximable z s t) (hs : 0 ≤ s) :
    ‖z‖ ≤ 1/3*s*t := by
  obtain ⟨a,ha,hh⟩ := h
  exact le_of_tendsto ha.norm (Eventually.of_forall fun n => assemble (hh n).some hs)

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem physical (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (M : X →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (v : X) {b : ℝ} (hb : 0 ≤ b) (hs : b < 3/16) (hv : ‖v‖ ≤ 4*b)
    (vac : ∀ x y, Approximable (B x y) ‖x‖ ‖y‖)
    (modes : ∀ x y, Approximable (M x y) ‖x‖ ‖y‖) :
    ∃ z, ‖z‖ ≤ Gap.rad b ∧ v+B z z = z ∧ ∀ (lam : ℝ) (f y : Y), 0 ≤ lam → y ≠ 0 →
      6*‖f‖ ≤ ‖y‖ → Gap.drift M z y = lam • f → 6*Gap.root b ≤ lam :=
  Gap.physical B M v hb hs hv (fun x y => limiting (vac x y) (norm_nonneg _))
    (fun x y => limiting (modes x y) (norm_nonneg _))

end YM.Assembly

#print axioms YM.Assembly.atom
#print axioms YM.Assembly.assemble
#print axioms YM.Assembly.limiting
#print axioms YM.Assembly.physical
