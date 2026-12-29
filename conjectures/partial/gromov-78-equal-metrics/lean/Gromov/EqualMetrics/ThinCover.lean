module

public import Gromov.EqualMetrics.ShiftGraph

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Set Metric Module
variable {ι : Type} [Fintype ι]

lemma thin_lift (V : Submodule ℝ (R n × ℝ)) (h : finrank ℝ V ≤ n) :
    IsNowhereDense {x : R n | (x,(1:ℝ)) ∈ V} := by
  let S := {x : R n | (x,(1:ℝ)) ∈ V}
  have hc : IsClosed S := V.isClosed_of_finiteDimensional.preimage
    (continuous_id.prodMk continuous_const)
  apply hc.isNowhereDense_iff.mpr
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  have he (v : R n) : (v,(0:ℝ)) ∈ V := by
    have e : Tendsto (fun t : ℝ => y + t • v) (𝓝[≠] 0) (𝓝 y) := by
      have hh : Continuous (fun t : ℝ => y + t • v) := by fun_prop
      simpa using (hh.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ)).tendsto
    obtain ⟨t,ht,ht'⟩ := ((e.eventually (mem_interior_iff_mem_nhds.mp hy)).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0)).exists
    have hv := V.sub_mem (show (y+t • v,(1:ℝ)) ∈ V from ht) (show (y,(1:ℝ)) ∈ V from (interior_subset (s := S) hy))
    simpa [Prod.mk_sub_mk,Prod.smul_mk,inv_smul_smul₀ ht'] using V.smul_mem t⁻¹ hv
  have htop : V = ⊤ := by
    apply top_unique
    rintro ⟨v,t⟩ _
    have hz := V.add_mem (he (v - t • y)) (V.smul_mem t (show (y,(1:ℝ)) ∈ V from (interior_subset (s := S) hy)))
    simpa [Prod.mk_add_mk,Prod.smul_mk] using hz
  rw [htop,finrank_top,finrank_prod,finrank_self,finrank_fin_fun] at h
  omega

lemma thin_weights (a : ι → R n) (w : ι → R n → ℝ)
    (hc : ∀ i, Continuous (w i)) (hp : ∀ i x, 0 ≤ w i x)
    (ha : ∀ x ∈ unitCube n, ∃ i, 0 < w i x)
    (hb : ∀ i x, 0 < w i x → ‖a i - x‖ < 1/8)
    (hr : ∀ x ∈ unitCube n, ∀ I : Finset ι, (∀ i ∈ I, 0 < w i x) → I.card ≤ n) :
    False := by
  classical
  let D (x : R n) := ∑ i, w i x
  have hd : Continuous D := continuous_finsetSum _ (fun i _ => hc i)
  have he (x : R n) (hx : x ∈ unitCube n) : 0 < D x := by
    obtain ⟨i,hi⟩ := ha x hx
    exact Finset.sum_pos' (fun j _ => hp j x) ⟨i,Finset.mem_univ _,hi⟩
  obtain ⟨c,hc',hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn
    (show (unitCube n).Nonempty from ⟨0,mem_closedBall_self (by norm_num)⟩) hd.continuousOn
  have hpc := he c hc'
  let H (x : R n) := (max (D c) (D x))⁻¹ • ∑ i, w i x • a i
  have hH : Continuous H :=
    ((continuous_const.max hd).inv₀ (fun x => (hpc.trans_le (le_max_left _ _)).ne')).smul
      (continuous_finsetSum _ (fun i _ => (hc i).smul continuous_const))
  have hval (x : R n) (hx : x ∈ unitCube n) :
      H x = (D x)⁻¹ • ∑ i, w i x • a i := by
    unfold H
    rw [max_eq_right (hmin hx)]
  have he' (x : R n) (hx : ‖x‖ ≤ 1) : ‖H x - x‖ < 1/4 := by
    have hx' := mem_closedBall_zero_iff.mpr hx
    have hpos := he x hx'
    have hh : H x - x = (D x)⁻¹ • ∑ i, w i x • (a i - x) := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
      rw [hval x hx',show (∑ i, w i x) = D x from rfl,inv_smul_smul₀ hpos.ne']
    rw [hh,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
    apply lt_of_le_of_lt (b := (1:ℝ)/8) _ (by norm_num)
    rw [inv_mul_le_iff₀ hpos,show D x = ∑ i, w i x from rfl,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp i x)]
    rcases (hp i x).eq_or_lt with h|h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (hb i x h).le h.le
  let P (I : Finset ι) := Submodule.span ℝ (range (fun i : I => (a i,(1:ℝ))))
  let B (I : Finset ι) := {y : R n | (y,(1:ℝ)) ∈ P I}
  let T := Finset.univ.filter (fun I : Finset ι => I.card ≤ n)
  have ht : IsNowhereDense (⋃ I ∈ T, B I) := by
    apply IsNowhereDense.biUnion
    intro I hI
    apply thin_lift
    exact (finrank_range_le_card _).trans (by simpa using (Finset.mem_filter.mp hI).2)
  have hsub : ball (0 : R n) (1/4) ⊆ ⋃ I ∈ T, B I := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Folding.ball_witness hH he' hy
    let I := Finset.univ.filter (fun i => 0 < w i x)
    have hi : I ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr x hx I (fun i h => (Finset.mem_filter.mp h).2)⟩
    refine mem_iUnion₂.mpr ⟨I,hi,?_⟩
    have hm : (∑ i, w i x • (a i,(1:ℝ))) ∈ P I := by
      apply Submodule.sum_mem
      intro i _
      rcases (hp i x).eq_or_lt with h|h
      · rw [← h,zero_smul]
        exact (P I).zero_mem
      · exact (P I).smul_mem _ (Submodule.subset_span
          ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,rfl⟩)
    have hv : (∑ i, w i x • (a i,(1:ℝ))) = (∑ i, w i x • a i,D x) := by
      ext <;> simp [Prod.fst_sum,Prod.snd_sum,D,Finset.sum_apply]
    rw [hv] at hm
    change (H x,(1:ℝ)) ∈ P I
    rw [hval x hx]
    simpa only [Prod.smul_mk,smul_eq_mul,inv_mul_cancel₀ (he x hx).ne'] using
      (P I).smul_mem (D x)⁻¹ hm
  exact isNowhereDense_iff_forall_notMem_nhds.mp (ht.mono hsub) 0
    (mem_ball_self (by norm_num)) (mem_of_superset (ball_mem_nhds _ (by norm_num)) subset_closure)


lemma color_cover (hn : q < 2*n) (C : ι → Set (R n)) (d : ι → ℕ)
    (hc : ∀ i, IsClosed (C i)) (hp : ∀ i, (C i).Nonempty)
    (hd : ∀ i, n+1 ≤ d i ∧ d i ≤ q+1)
    (hb : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ‖x - y‖ < 1/8)
    (hu : ∀ x ∈ unitCube n, ∃ i, x ∈ C i ∧ ∀ j, x ∈ C j → d i = d j → i = j) :
    False := by
  classical
  choose a ha using hp
  let others (i : ι) := Finset.univ.filter (fun j => j ≠ i ∧ d i = d j)
  let g (i j : ι) (x : R n) := max (0:ℝ) (infDist x (C j) - infDist x (C i))
  let w (i : ι) (x : R n) := max (0:ℝ) (1/8 - ‖a i - x‖) * ∏ j ∈ others i, g i j x
  have cmp (i j : ι) (x : R n) (hi : 0 < w i x) (hj : j ≠ i) (h : d i = d j) :
      infDist x (C i) < infDist x (C j) := by
    by_contra! hle
    have hz : g i j x = 0 := max_eq_left (sub_nonpos.mpr hle)
    have hmem : j ∈ others i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,h⟩
    exact hi.ne' (by unfold w; rw [Finset.prod_eq_zero hmem hz,mul_zero])
  apply thin_weights a w
  · intro i
    exact (continuous_const.max (continuous_const.sub (continuous_const.sub continuous_id).norm)).mul
      (continuous_finsetProd _ (fun j _ => continuous_const.max
        ((continuous_infDist_pt _).sub (continuous_infDist_pt _))))
  · intro i x
    exact mul_nonneg (le_max_left _ _) (Finset.prod_nonneg (fun _ _ => le_max_left _ _))
  · intro x hx
    obtain ⟨i,hi,hu'⟩ := hu x hx
    refine ⟨i,mul_pos ((sub_pos.mpr (hb i _ (ha i) _ hi)).trans_le (le_max_right _ _))
      (Finset.prod_pos ?_)⟩
    intro j hj
    obtain ⟨hne,hij⟩ := (Finset.mem_filter.mp hj).2
    have hh : x ∉ closure (C j) := by
      rw [(hc j).closure_eq]
      exact fun he => hne (hu' j he hij).symm
    unfold g
    rw [infDist_zero_of_mem hi,sub_zero]
    exact ((infDist_pos_iff_notMem_closure (s := C j) ⟨a j,ha j⟩).mp hh).trans_le (le_max_right _ _)
  · intro i x hi
    by_contra! hle
    exact hi.ne' (by unfold w; rw [max_eq_left (sub_nonpos.mpr hle),zero_mul])
  · intro x _ I hI
    have hi : Set.InjOn d (I : Set ι) := by
      intro i hi j hj he
      by_contra hne
      exact (cmp i j x (hI i hi) (Ne.symm hne) he).not_ge (cmp j i x (hI j hj) hne he.symm).le
    have hc' : I.card ≤ (Finset.Icc (n+1) (q+1)).card :=
      Finset.card_le_card_of_injOn d (fun i _ => Finset.mem_Icc.mpr (hd i)) hi
    rw [Nat.card_Icc] at hc'
    omega

end Gromov.EqualMetrics.Normal
end
