module

public import Gromov.EqualMetrics.ThickImage
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Set Metric Module
variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ X]
open scoped NNReal ENNReal

def Stationary (S U : Set E) : Prop :=
  ∀ g : E → ℝ, ContDiffOn ℝ ∞ g U → (∀ y ∈ S, g y = 0) → ∀ x ∈ S, fderiv ℝ g x = 0

variable {S U : Set E} {f : E → F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma Stationary.zero (hs : Stationary S U) (hu : IsOpen U) (h : S ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ x ∈ S, f x = 0) (x : E) (hx : x ∈ S) :
    fderiv ℝ f x = 0 := by
  ext u
  change fderiv ℝ f x u = 0
  by_contra hn
  obtain ⟨L,hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) hn
  have he := hs (L ∘ f) (L.contDiff.comp_contDiffOn hf)
    (fun z hz' => by simp [hz z hz']) x hx
  rw [fderiv_comp _ L.differentiableAt ((hf.contDiffAt (hu.mem_nhds (h hx))).differentiableAt
    (by simp)), L.fderiv] at he
  exact one_ne_zero (α := ℝ) (hL.symm.trans (congrArg (fun M : E →L[ℝ] ℝ => M u) he))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma Stationary.estimate (hs : Stationary S U) (hu : IsOpen U) (h : S ⊆ U)
    {B : Set E} (hb : IsCompact B) (hc : Convex ℝ B) (hbu : B ⊆ U)
    (m : ℕ) (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ x ∈ S, fderiv ℝ f x = 0) :
    ∃ C : ℝ≥0, ∀ x ∈ S ∩ B, ∀ y ∈ B, ‖f y - f x‖ ≤ (C : ℝ) * ‖y - x‖ ^ (m+1) := by
  induction m generalizing F with
  | zero =>
    obtain ⟨C,hC⟩ := hb.exists_bound_of_continuousOn
      (((hf.fderiv_of_isOpen hu (m := ∞) (by simp)).continuousOn).mono hbu)
    refine ⟨C.toNNReal,fun x hx y hy => ?_⟩
    rw [zero_add,pow_one]
    exact hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hf.contDiffAt (hu.mem_nhds (hbu hz))).differentiableAt (by simp))
      (fun z hz => (hC z hz).trans (Real.le_coe_toNNReal _)) hx.2 hy
  | succ m ih =>
    have hd := hf.fderiv_of_isOpen hu (m := ∞) (by simp)
    obtain ⟨C,hC⟩ := ih hd (hs.zero hu h hd hz)
    refine ⟨C,fun x hx y hy => ?_⟩
    rw [pow_succ _ (m+1),← mul_assoc]
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := B ∩ closedBall x ‖y-x‖) (𝕜 := ℝ) (f := f) (C := (C : ℝ) * ‖y-x‖^(m+1))
      (fun z hZ => (hf.contDiffAt (hu.mem_nhds (hbu hZ.1))).differentiableAt (by simp)) ?_ (hc.inter (convex_closedBall x ‖y-x‖))
      ⟨hx.2,mem_closedBall_self (norm_nonneg _)⟩ ⟨hy,by simp [mem_closedBall,dist_eq_norm]⟩
    intro z hZ
    have hh := hC x hx z hZ.1
    rw [hz x hx.1,sub_zero] at hh
    have hl := mem_closedBall.mp hZ.2
    rw [dist_eq_norm] at hl
    exact hh.trans (by gcongr)


lemma Stationary.thin (hs : Stationary S U) (hu : IsOpen U) (h : S ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ x ∈ S, fderiv ℝ f x = 0)
    (hi : (interior (f '' S)).Nonempty) : finrank ℝ F = 0 := by
  let m := finrank ℝ E
  have hp : (0 : ℝ≥0) < ↑(m+1 : ℕ) := by positivity
  have hh : dimH (f '' S) ≤ dimH S / (↑(m+1 : ℕ) : ℝ≥0) := by
    apply dimH_image_le_of_locally_holder_on hp
    intro x hx
    obtain ⟨r,hr,hru⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (h hx))
    obtain ⟨C,hC⟩ := hs.estimate hu h (isCompact_closedBall x r) (convex_closedBall x r) hru m hf hz
    refine ⟨C,S ∩ closedBall x r,inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)),?_⟩
    intro y hy z hz'
    have hb := ENNReal.ofReal_le_ofReal (hC z hz' y hy.2)
    simpa only [edist_dist,dist_eq_norm,ENNReal.ofReal_mul (NNReal.coe_nonneg C),
      ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_coe_nnreal,NNReal.coe_natCast,
      ENNReal.rpow_natCast] using hb
  rw [Real.dimH_of_nonempty_interior hi] at hh
  have hl : dimH S ≤ (m : ℝ≥0∞) := (dimH_mono (subset_univ S)).trans_eq (Real.dimH_univ_eq_finrank E)
  have he : dimH S / (↑(m+1 : ℕ) : ℝ≥0) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (by simp)),one_mul,ENNReal.coe_natCast]
    exact hl.trans_lt (by exact_mod_cast Nat.lt_succ_self m)
  have : finrank ℝ F < 1 := by exact_mod_cast hh.trans_lt he
  omega

end Gromov.EqualMetrics.Normal
end
