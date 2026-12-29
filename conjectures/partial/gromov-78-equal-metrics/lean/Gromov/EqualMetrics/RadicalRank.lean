module

public import Gromov.EqualMetrics.NullProjection

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Module Set
variable {J : First n q} {B : Second n q} {b t : R q} {r : ℕ} {P : R q →L[ℝ] R q}

lemma Admissible.at_shift (h : Admissible J B b t r P) :
    pull J (t,b) = 0 ∧ size (difference B (t,b)) ≤ r := by
  have he : remainder P t (t,1) = (t,1) := by
    change (t,(1:ℝ)) - (P (t - (1:ℝ) • t),(0:ℝ)) = _
    rw [one_smul,sub_self,map_zero,show ((0:R q),(0:ℝ)) = 0 from rfl,sub_zero]
  simpa only [he,scaled_one] using And.intro (h.valid (t,1)) (h.small (t,1))

lemma Admissible.factor (h : Admissible J B b t r P) (w : R q × ℝ) :
    leftPull J (residual P t w) = pull J (scaled b w) := by
  have he := h.valid w
  unfold remainder at he
  rw [map_sub,map_sub,sub_eq_zero] at he
  have hh (y : R q) : scaled b (y,0) = (y,0) := by
    change (y,(0:ℝ) • b) = _
    rw [zero_smul]
  rw [hh] at he
  exact he.symm

lemma Admissible.reduced (h : Admissible J B b t r P)
    (hi : Function.Injective (fun u => (J u).1)) {S : Set (R q × ℝ)}
    (hs : ∀ w ∈ S, pull J (scaled b w) = 0) :
    finrank ℝ (Submodule.span ℝ (residual P t '' S)) + 2*n + r ≤ 2*q := by
  let V := LinearMap.range (residual P t)
  let A := (leftPull J).comp V.subtype
  have ho : Function.Surjective A := by
    intro w
    obtain ⟨v,hv⟩ := left_surj J hi w
    refine ⟨⟨residual P t (v,0),⟨(v,0),rfl⟩⟩,?_⟩
    change leftPull J (residual P t (v,0)) = w
    rw [h.factor]
    change pull J (v,(0:ℝ) • b) = w
    rw [zero_smul]
    exact hv
  have he := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ho,finrank_top,finrank_fin_fun] at he
  have hsub : Submodule.span ℝ (residual P t '' S) ≤ (LinearMap.ker A).map V.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨⟨residual P t w,⟨w,rfl⟩⟩,LinearMap.mem_ker.mpr
      ((h.factor w).trans (hs w hw)),rfl⟩
  have ht := (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  have hv : V ≤ LinearMap.range P.toLinearMap := by
    rintro _ ⟨w,rfl⟩
    exact ⟨w.1-w.2 • t,rfl⟩
  have hl := Submodule.finrank_mono hv
  have hc := h.cost
  unfold size at hc
  omega

lemma residual_bound (D : (R q × ℝ) →ₗ[ℝ] (R n →ₗ[ℝ] R n))
    (L : (R q × ℝ) →ₗ[ℝ] R q) {S : Set (R q × ℝ)}
    (h : ∀ w ∈ S, size (D w) ≤ r) (hk : ∀ w, L w = 0 → size (D w) ≤ r)
    {w : R q × ℝ} (hw : w ∈ Submodule.span ℝ S) :
    size (D w) ≤ r * (finrank ℝ (Submodule.span ℝ (L '' S)) + 1) := by
  classical
  obtain ⟨a,ha,he,hl⟩ := exists_linearIndependent ℝ (L '' S)
  let := hl.finite
  let := Fintype.ofFinite a
  have hc := linearIndependent_iff_card_eq_finrank_span.mp hl
  rw [Subtype.range_coe,Set.finrank,he] at hc
  have hL : L w ∈ Submodule.span ℝ (L '' S) := by
    rw [Submodule.span_image]
    exact ⟨w,hw,rfl⟩
  rw [← he,← (Subtype.range_coe (s := a))] at hL
  obtain ⟨c,hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hL
  choose v hv hv' using fun i : a => ha i.property
  let u := ∑ i, c i • v i
  have hu : L u = L w := by unfold u; rw [map_sum]; simp only [map_smul,hv']; exact hc'
  have hu' : size (D u) ≤ r * Fintype.card a := by
    unfold u
    rw [map_sum,← Finset.card_univ]
    exact size_sum _ (fun i => by rw [map_smul]; exact (size_smul _ _).trans (h _ (hv i))) _
  have hz := hk (w-u) (by rw [map_sub,hu,sub_self])
  rw [← hc,mul_add,mul_one,show D w = D u + D (w-u) by rw [map_sub,add_sub_cancel]]
  exact (size_add _ _).trans (Nat.add_le_add hu' hz)

lemma radical_average {p : ℕ} (hq : q = n+p) (hi : Function.Injective (fun u => (J u).1))
    {S : Set (R q)} (hn : S.Nonempty)
    (h : ∀ s ∈ S, ∃ d ≤ q+q, ∃ A, Admissible J B b s d A)
    {u : R q} (hu : u ∈ closure (convexHull ℝ S)) :
    pull J (u,b) = 0 ∧ size (difference B (u,b)) ≤ p*(p+1) := by
  classical
  let M := (Finset.range (q+q+1)).filter (fun d => ∃ s ∈ S, ∃ A, Admissible J B b s d A)
  have hm : M.Nonempty := by
    obtain ⟨s,hs⟩ := hn
    obtain ⟨d,hd,A,hA⟩ := h s hs
    exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),s,hs,A,hA⟩⟩
  obtain ⟨k,hk,hmax⟩ := M.exists_max_image id hm
  obtain ⟨s,_,A,hA⟩ := (Finset.mem_filter.mp hk).2
  let T := (fun z => (z,(1:ℝ))) '' S
  have ht : ∀ w ∈ T, pull J (scaled b w) = 0 ∧ size (difference B (scaled b w)) ≤ k := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨d,hd,Q,hQ⟩ := h z hz
    have hdk : d ≤ k := hmax d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),z,hz,Q,hQ⟩)
    rw [scaled_one]
    exact ⟨hQ.at_shift.1,hQ.at_shift.2.trans hdk⟩
  have hw := homogenize S hu
  have hl : Submodule.span ℝ T ≤ LinearMap.ker ((pull J).comp (scaled b)) :=
    Submodule.span_le.mpr (fun z hz => (ht z hz).1)
  have hc := hA.reduced hi (S := T) (fun w h => (ht w h).1)
  rw [← scaled_one u b]
  refine ⟨hl hw,?_⟩
  apply (residual_bound ((difference B).comp (scaled b)) (residual A s)
    (S := T) (fun w h => (ht w h).2) ?_ hw).trans
  · let d := finrank ℝ (Submodule.span ℝ (residual A s '' T))
    change d + 2*n + k ≤ 2*q at hc
    change k * (d+1) ≤ p*(p+1)
    have hpd : d+k ≤ 2*p := by omega
    rcases le_or_gt k p with hkp|hkp
    · nlinarith [Nat.mul_le_mul_left k hpd,Nat.mul_le_mul (show k ≤ p from hkp) hkp]
    · have hp' : d < p := by omega
      nlinarith [Nat.mul_le_mul_right (d+1) hpd]
  · intro w hz
    have he : remainder A s w = w := by
      unfold remainder
      rw [hz,show ((0:R q),(0:ℝ)) = 0 from rfl,sub_zero]
    exact he ▸ hA.small w

end Gromov.EqualMetrics.Normal
end
