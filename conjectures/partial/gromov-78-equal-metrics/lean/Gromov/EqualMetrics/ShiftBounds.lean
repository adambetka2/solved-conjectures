module

public import Gromov.EqualMetrics.NormalShift
public import Gromov.EqualMetrics.MixedRank

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Metric
variable {F G : Surface n} {y : R n → R n} {b : R n → ℝ}

lemma Pair.length (p : Pair F G) (hc : ∀ x, G x = fderiv ℝ G x (y x) + b x • normal G x)
    {s : ℝ} (hs : s*s = 1) (x : R n) :
    (F x - shift F y b s x) ⬝ᵥ (F x - shift F y b s x) = G x ⬝ᵥ G x := by
  unfold shift
  rw [sub_sub_cancel,hc x]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    dotProduct_comm (fderiv ℝ F x (y x)) (normal F x),
    dotProduct_comm (fderiv ℝ G x (y x)) (normal G x),perp,unit (p.fi x),unit (p.gi x),
    p.gram,smul_eq_mul]
  linear_combination (b x)^2 * hs

lemma small_dot (q : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧
    ∀ z : R q, ‖z‖ < ε → z ⬝ᵥ z < (1/8:ℝ)^2 := by
  have hh : Continuous (fun z : R q => z ⬝ᵥ z) := by
    unfold dotProduct
    fun_prop
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    (hh.continuousAt (x := (0 : R q)) (gt_mem_nhds
      (show (0 : R q) ⬝ᵥ 0 < (1/8:ℝ)^2 by rw [zero_dotProduct]; norm_num)))
  exact ⟨min ε (1/8),by positivity,min_le_right _ _,fun z hz =>
    he (mem_ball_zero_iff.mpr (lt_of_lt_of_le hz (min_le_left _ _)))⟩

lemma near (x : R n) (z : R (n+1)) (h : ‖z - inclusion x‖ < 1/8)
    {v : R (n+1)} (hv : (z-v) ⬝ᵥ (z-v) < (1/8:ℝ)^2) (i : Fin n) :
    ‖v i.castSucc - x i‖ < 1/4 := by
  have h₁ := (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/8)).mp h i.castSucc
  simp only [Pi.sub_apply,inclusion,Fin.snoc_castSucc,Real.norm_eq_abs] at h₁
  have h₂ : (z i.castSucc - v i.castSucc)^2 < (1/8:ℝ)^2 := by
    rw [sq]
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => (z-v) j * (z-v) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i.castSucc)) hv
  rw [Real.norm_eq_abs,abs_lt]
  rw [abs_lt] at h₁
  constructor <;> nlinarith

lemma Pair.impossible (p : Pair F G) (hn : 3 ≤ n)
    (h : ∀ x : R n, ‖x‖ ≤ 1 → ‖F x - inclusion x‖ < 1/8 ∧ G x ⬝ᵥ G x < (1/8:ℝ)^2) :
    False := by
  obtain ⟨y,b,hy,hb,hc⟩ := coords p.cg p.gi
  let A := shift F y b 1
  let B := shift F y b (-1)
  have ha := shift_diff p.cf p.fi hy hb 1
  have hd := shift_diff p.cf p.fi hy hb (-1)
  have he (x : R n) (hx : ‖x‖ ≤ 1) : ‖blend A B x - x‖ < 1/4 := by
    obtain ⟨h₁,h₂⟩ := h x hx
    apply (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/4)).mpr
    intro i
    rw [Pi.sub_apply,blend]
    split_ifs
    · exact near x (F x) h₁ ((p.length hc (one_mul 1) x).trans_lt h₂) i
    · exact near x (F x) h₁ ((p.length hc (by norm_num : (-1:ℝ)*(-1) = 1) x).trans_lt h₂) i
  obtain ⟨x,hx⟩ := Folding.derivative_detects (blend_diff ha hd) he
  refine p.singular hn ha hd x ?_ ?_ hx
  · intro i
    obtain ⟨a,h⟩ := p.row hy hb hc (one_mul 1) x i
    exact ⟨a,fun u => by rw [h,one_mul]; rfl⟩
  · intro i
    obtain ⟨a,h⟩ := p.row hy hb hc (by norm_num : (-1:ℝ)*(-1) = 1) x i
    exact ⟨a,fun u => by rw [h,neg_one_mul,sub_neg_eq_add]; rfl⟩

end Gromov.EqualMetrics.Normal
end
