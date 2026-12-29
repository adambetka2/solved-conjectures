module

public import Gromov.EqualMetrics.ShiftRank

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Module

lemma contraction_bound {A : R q →L[ℝ] R q} (h : ∀ v, A v ⬝ᵥ A v ≤ v ⬝ᵥ v) :
    ‖A‖ ≤ (q:ℝ)+1 := by
  apply A.opNorm_le_bound (by positivity)
  intro x
  have he : x ⬝ᵥ x ≤ (q:ℝ) * ‖x‖^2 := by
    have hu := Finset.sum_le_card_nsmul Finset.univ (fun i => x i * x i) (‖x‖^2)
      (fun i _ => by
        have hl := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at hl
        rw [← sq,← sq_abs]
        gcongr)
    simpa [dotProduct] using hu
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hb : (A x i)^2 ≤ (q:ℝ)*‖x‖^2 := by
    rw [sq]
    exact (Finset.single_le_sum (f := fun j => A x j * A x j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)).trans ((h x).trans he)
  have hc : (q:ℝ) ≤ ((q:ℝ)+1)^2 := by nlinarith
  have hd : (A x i)^2 ≤ (((q:ℝ)+1)*‖x‖)^2 := by rw [mul_pow]; exact hb.trans (by gcongr)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hd (by positivity))

lemma null_projection (V : Submodule ℝ (Twin q)) :
    ∃ P : R q →L[ℝ] R q, ‖P‖ ≤ (q:ℝ)+1 ∧ size P.toLinearMap + finrank ℝ V ≤ q+q ∧
      ∀ a : R q, ∀ z ∈ nullPart V, splitDot (a-P a,0) z = 0 := by
  obtain ⟨U,hu,ho,hk⟩ := null_coordinates V
  let L := (LinearMap.fst ℝ (R q) (R q)).comp (nullPart V).subtype
  let P := (L.comp (U.comp (LinearMap.inl ℝ (R q) (R q)))).toContinuousLinearMap
  have he (a : R q) (z : nullPart V) : P a ⬝ᵥ z.val.1 = a ⬝ᵥ z.val.1 := by
    change (U (a,0)).val.1 ⬝ᵥ z.val.1 = _
    rw [hu]
    simp [splitDot]
  refine ⟨P,contraction_bound ?_,?_,?_⟩
  · intro a
    have h : P a ⬝ᵥ P a = a ⬝ᵥ P a := he a (U (a,0))
    have hn : 0 ≤ (a - P a) ⬝ᵥ (a - P a) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (P a) a] at hn
    linarith
  · have hs : LinearMap.range P.toLinearMap ≤ LinearMap.range L := by
      rintro _ ⟨v,rfl⟩
      exact ⟨U (v,0),rfl⟩
    have hb := (Submodule.finrank_mono hs).trans L.finrank_range_le
    have hd := U.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ho,finrank_top,finrank_prod,finrank_fin_fun] at hd
    exact (Nat.add_le_add hb (Submodule.finrank_mono hk)).trans_eq hd
  · intro a z hz
    change (a-P a) ⬝ᵥ z.1 - (0:R q) ⬝ᵥ z.2 = 0
    rw [sub_dotProduct,zero_dotProduct,show P a ⬝ᵥ z.1 = a ⬝ᵥ z.1 from he a ⟨z,hz⟩,sub_self,sub_zero]

def residual (P : R q →L[ℝ] R q) (t : R q) : (R q × ℝ) →ₗ[ℝ] R q :=
  P.toLinearMap.comp (LinearMap.fst ℝ (R q) ℝ - (LinearMap.snd ℝ (R q) ℝ).smulRight t)

def remainder (P : R q →L[ℝ] R q) (t : R q) (w : R q × ℝ) :=
  w - (residual P t w,(0:ℝ))

structure Admissible (J : First n q) (B : Second n q) (b t : R q) (r : ℕ)
    (P : R q →L[ℝ] R q) : Prop where
  bounded : ‖P‖ ≤ (q:ℝ)+1
  cost : size P.toLinearMap + n + r ≤ q+q
  valid : ∀ w, pull J (scaled b (remainder P t w)) = 0
  small : ∀ w, size (difference B (scaled b (remainder P t w))) ≤ r

variable {J : First n q} {B : Second n q}

lemma FlatData.admissible (p : FlatData J B) (b : R q) :
    ∃ t : R q, t ⬝ᵥ t ≤ b ⬝ᵥ b ∧ ∃ r ≤ q+q, ∃ P, Admissible J B b t r P := by
  obtain ⟨z,hz⟩ := choose_slice J B
  let V := LinearMap.range (slices J B (1,z))
  obtain ⟨t,ht,he⟩ := transport V b
  obtain ⟨P,hp,hc,hl⟩ := null_projection V
  have hc' : size P.toLinearMap + size (slices J B (1,z)) ≤ q+q := hc
  have hg (w : R q × ℝ) := p.slice_cost z hz (scaled b (remainder P t w)) (by
    intro v hv
    let a := w.1 - w.2 • t
    have hw : scaled b (remainder P t w) = (a - P a,(0:R q)) + w.2 • (t,b) := by
      change (w.1 - P a,(w.2-0) • b) = _
      simp only [Prod.smul_mk,Prod.mk_add_mk,zero_add,sub_zero,a]
      congr 1
      abel
    rw [hw,split_add,hl a v hv,split_smul,he v hv,mul_zero,zero_add])
  have hn := (hg 0).2
  exact ⟨t,ht,size (slices J B (1,z))-n,by omega,P,hp,by omega,
    fun w => (hg w).1,fun w => by have := (hg w).2; omega⟩

end Gromov.EqualMetrics.Normal
end
