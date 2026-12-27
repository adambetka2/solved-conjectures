module

public import Gromov.CurvedNonlinear.Tools.KernelProjection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential.Relations

open Gromov.Curved Gromov.Curved.Conormal Gromov.Curved.Descent

variable {ι κ δ R S : Type} [Fintype ι] [CommRing R] [CommRing S]

open Gromov.Differential.Specialization Gromov.CurvedNonlinear.Characteristic
open Matrix

variable {α K F : Type} [Field K] [Field F] {p : R →+* K} {r : R →+* F}

def restrictColumns (A : κ → ι → R) (u : α → ι) : κ → α → R := fun j i => A j (u i)

def place [DecidableEq ι] [Fintype α] (u : α → ι) : (α → R) →ₗ[R] (ι → R) :=
  Fintype.linearCombination R (fun i => Pi.single (u i) 1)

omit [Fintype ι] in
lemma place_apply [DecidableEq ι] [Fintype α] (u : α → ι) (z : α → R) :
    place u z = ∑ i, z i • (Pi.single (u i) 1 : ι → R) := rfl

lemma restrict_zero [DecidableEq ι] [Fintype α] {A : κ → ι → R} {u : α → ι}
    {z : α → R} : annihilates (restrictColumns A u) z ↔ annihilates A (place u z) := by
  apply forall_congr'
  intro j
  rw [place_apply,dotProduct_sum]
  simp only [dotProduct_smul,dotProduct_single_one,smul_eq_mul]
  rw [dotProduct]
  exact Iff.of_eq (congrArg (· = (0 : R)) (Finset.sum_congr rfl fun _ _ => mul_comm _ _))

omit [Fintype ι] in
lemma place_change [DecidableEq ι] [Fintype α] (p : R →+* K) (u : α → ι) (z : α → R) :
    place u (p ∘ z) = p ∘ place u z := by
  funext i
  simp [place_apply,Pi.single_apply,Finset.sum_apply,apply_ite p]

omit [Fintype ι] in
lemma place_restrict [DecidableEq ι] [Fintype α] [DecidableEq α] (u : α → ι) (i : α)
    (z : α → R) (hz : z i = 0) :
    place (fun j : {a : α // a ≠ i} => u j.val) (fun j => z j.val) = place u z := by
  rw [place_apply,place_apply,← Finset.sum_subtype (Finset.univ.erase i)
    (fun a => by simp : ∀ a : α, a ∈ Finset.univ.erase i ↔ a ≠ i)
    (fun a => z a • (Pi.single (u a) (1 : R) : ι → R))]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),hz,zero_smul,zero_add]

theorem minimal (A : κ → ι → K) (W : Submodule K (ι → K))
    (h : ∃ z, annihilates A z ∧ z ∉ W) [DecidableEq ι] :
    ∃ (α : Type) (_ : Fintype α) (u : α → ι) (z : α → K),
      Function.Injective u ∧ annihilates (restrictColumns A u) z ∧ place u z ∉ W ∧
        (∀ i, z i ≠ 0) ∧ ∀ y, annihilates (restrictColumns A u) y → ∃ t : K, t • z = y := by
  classical
  let D (m : ℕ) := ∃ (α : Type) (_ : Fintype α) (u : α → ι) (z : α → K),
    Fintype.card α = m ∧ Function.Injective u ∧ annihilates (restrictColumns A u) z ∧ place u z ∉ W
  have he : ∃ m, D m := by
    obtain ⟨z,hz,hw⟩ := h
    have hu : place id z = z := by funext i; simp [place_apply,Finset.sum_apply,Pi.single_apply]
    exact ⟨_,ι,inferInstance,id,z,rfl,Function.injective_id,hz,by rwa [hu]⟩
  obtain ⟨α,hα,u,z,hm,hu,hz,hw⟩ := Nat.find_spec he
  have hh (y : α → K) (hy : annihilates (restrictColumns A u) y)
      (i : α) (hi : y i = 0) : place u y ∈ W := by
    by_contra hb
    let β := {a : α // a ≠ i}
    let v := fun j : β => u j.val
    let x := fun j : β => y j.val
    have hl : place v x = place u y := place_restrict u i y hi
    have hv : annihilates (restrictColumns A v) x := by
      rw [restrict_zero,hl]
      exact restrict_zero.mp hy
    have hh := Nat.find_min' he (show D (Fintype.card β) from
      ⟨β,inferInstance,v,x,rfl,hu.comp Subtype.val_injective,hv,by rwa [hl]⟩)
    rw [← hm] at hh
    exact (Fintype.card_subtype_lt (p := fun a => a ≠ i) (x := i) (fun h => h rfl)).not_ge hh
  have hn : ∀ i, z i ≠ 0 := fun i hi => hw (hh z hz i hi)
  refine ⟨α,hα,u,z,hu,hz,hw,hn,fun y hy => ?_⟩
  by_cases h0 : y = 0
  · exact ⟨0,by rw [zero_smul,h0]⟩
  obtain ⟨i,_⟩ := Function.ne_iff.mp h0
  let t := y i / z i
  have hc : annihilates (restrictColumns A u) (y - t • z) :=
    fun a => by rw [dotProduct_sub,dotProduct_smul,hy a,hz a,smul_zero,sub_zero]
  have hg := hh _ hc i (by simp [t,hn i])
  rw [map_sub,map_smul] at hg
  refine ⟨t,?_⟩
  funext j
  by_contra hne
  let s := y j / z j
  have hg' := hh (y - s • z)
    (fun a => by rw [dotProduct_sub,dotProduct_smul,hy a,hz a,smul_zero,sub_zero])
    j (by simp [s,hn j])
  rw [map_sub,map_smul] at hg'
  have ha := W.sub_mem hg' hg
  rw [sub_sub_sub_cancel_left,← sub_smul] at ha
  have hd : t - s ≠ 0 := sub_ne_zero.mpr (fun e => hne (by
    rw [Pi.smul_apply,smul_eq_mul,e]
    exact div_mul_cancel₀ _ (hn j)))
  have hb := W.smul_mem (t-s)⁻¹ ha
  rw [inv_smul_smul₀ hd] at hb
  exact hw hb

theorem rank_nullity (p : R →+* K) (A : κ → ι → R) :
    rowRank p A + Module.finrank K (LinearMap.ker (Matrix.of (change p A)).mulVecLin) =
      Fintype.card ι := by
  classical
  obtain ⟨β,u,_,he,hu⟩ := exists_linearIndependent' K (change p A)
  have := hu.finite
  let _ := Fintype.ofFinite β
  let M := Matrix.of (change p A ∘ u)
  have hk : LinearMap.ker (Matrix.of (change p A)).mulVecLin = LinearMap.ker M.mulVecLin := by
    ext x
    constructor
    · intro hx
      exact funext fun i => congrFun (LinearMap.mem_ker.mp hx) (u i)
    intro hx
    have hz : ∀ a ∈ Submodule.span K (Set.range (change p A ∘ u)), a ⬝ᵥ x = 0 := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i,rfl⟩ := hy
        exact congrFun (LinearMap.mem_ker.mp hx) i
      | zero => exact zero_dotProduct _
      | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,zero_add]
      | smul a x _ hx => rw [smul_dotProduct,hx,smul_zero]
    rw [he] at hz
    exact funext fun j => hz _ (Submodule.subset_span (Set.mem_range_self j))
  have hr : rowRank p A = Module.finrank K (LinearMap.range M.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin,← Matrix.finrank_span_range_row,rowRank,← he]
    rfl
  rw [hk,hr,LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi]

theorem circuit [DecidableEq ι] (A : κ → ι → R) (hr : Function.Injective r)
    (W : Submodule K (ι → K))
    (hw : ∀ z, annihilates A z → p ∘ z ∈ W)
    (h : ∃ z, annihilates (change p A) z ∧ z ∉ W) :
    ∃ (α : Type) (_ : Fintype α) (u : α → ι) (z : α → K), Function.Injective u ∧
      annihilates (change p (restrictColumns A u)) z ∧ place u z ∉ W ∧
      (∀ i, z i ≠ 0) ∧ rowRank p (restrictColumns A u) + 1 = Fintype.card α ∧
        rowRank r (restrictColumns A u) = Fintype.card α := by
  obtain ⟨α,hα,u,z,hu,hz,hn,hne,hb⟩ := minimal _ W h
  let B := restrictColumns A u
  have hd : rowRank p B < rowRank r B := by
    by_contra! hle
    obtain ⟨d,P,hd,hP,he⟩ := project_relations hr hle
    have hh : p d • place u z ∈ W := by
      rw [← map_smul,← he z hz,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul,place_change]
      exact W.smul_mem _ (hw _ (restrict_zero.mp (hP i)))
    have hh' := W.smul_mem (p d)⁻¹ hh
    rw [inv_smul_smul₀ hd] at hh'
    exact hn hh'
  have hz' : z ≠ 0 := fun he => hn (by rw [he,map_zero]; exact W.zero_mem)
  have hk : LinearMap.ker (Matrix.of (change p B)).mulVecLin = Submodule.span K {z} := by
    apply le_antisymm
    · exact fun y hy => Submodule.mem_span_singleton.mpr (hb y fun i =>
        congrFun (LinearMap.mem_ker.mp hy) i)
    apply Submodule.span_le.mpr
    rintro y (rfl : y = z)
    exact LinearMap.mem_ker.mpr (funext hz)
  have hc := rank_nullity p B
  rw [hk,finrank_span_singleton hz'] at hc
  have hg := rank_nullity r B
  exact ⟨α,hα,u,z,hu,hz,hn,hne,hc,show rowRank r B = Fintype.card α by omega⟩

end Gromov.Differential.Relations
end
