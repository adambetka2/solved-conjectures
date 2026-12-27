module

public import Gromov.CurvedNonlinear.Remaining.PivotReduction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

variable {P : Ideal (Pol n q)}

def component (u : Vec n q) (d : ℕ) : Vec n q := fun s => SymbolPair.layer (u s) d

lemma split_component (u : Vec n q) (s : SymSlot n) (d : ℕ) (a : MI n) :
    (component u d s).coeff (idx a) = if deg a = d then (u s).coeff (idx a) else 0 := by
  have hs : SymbolPair.size (idx a) = deg a := by simp [SymbolPair.size,deg]
  rw [component,SymbolPair.layer_coeff,hs]

lemma pair_component {u v : Vec n q} (h : Graded.Pair u v) (d : ℕ) :
    Graded.Pair (component u (d+1)) (component v d) := by
  intro m
  by_cases hm : m = d+1
  · subst m
    obtain ⟨w,hw,hh⟩ := h (d+1)
    refine ⟨w,hw,fun s a ha => ?_⟩
    rw [hh s a ha,split_component,split_component]
    split_ifs <;> first | omega | rfl
  refine ⟨0,Submodule.zero_mem _,fun s a ha => ?_⟩
  rw [split_component,split_component]
  split_ifs <;> first | omega | rfl

lemma sum_component (u : Vec n q) : ∃ T : Finset ℕ, ∑ d ∈ T, component u d = u := by
  let T := Finset.univ.biUnion (fun s => (u s).support.image SymbolPair.size)
  refine ⟨T,funext fun s => ?_⟩
  ext a
  rw [Finset.sum_apply,coeff_sum]
  by_cases ha : a ∈ (u s).support
  · have hh : SymbolPair.size a ∈ T := Finset.mem_biUnion.mpr
      ⟨s,Finset.mem_univ _,Finset.mem_image_of_mem _ ha⟩
    simp [component,SymbolPair.layer_coeff,hh]
  simp [component,SymbolPair.layer_coeff,notMem_support_iff.mp ha]

lemma expand_core {a : Pol n q} (h : a ∈ core (horizontal q) (RingHom.ker p)) :
    expand p a = 0 := by
  ext d
  induction d using Slice.power_induction generalizing a with
  | base =>
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,expand,Slice.pull,Slice.base_const,
      map_zero]
    exact core_le h
  | step d j ih =>
    apply Slice.next_coeff j
    rw [map_zero,map_zero,expand,Slice.pull]
    cases j with
    | none => rw [Slice.base_none,map_zero]
    | some i => rw [Slice.base_some]; exact ih (core_stable i _ h)

def zeroOver (P : Ideal (Pol n q)) (u : Vec n q) := ∀ j, entry j u ∈ P

lemma transfer_core {u : Vec n q}
    (hu : zeroOver (core (horizontal q) (RingHom.ker p)) u) :
    transfer p ∘ u = 0 := by
  funext s
  ext a : 1
  rw [Function.comp_apply,transfer,coeff_map,Pi.zero_apply,AddMonoidAlgebra.coeff_zero]
  exact expand_core (hu (s,a))

def survives (P : Ideal (Pol n q)) (v : Vec n q) :=
  ∀ c ∉ P, ∀ w ∈ Graded.leading n q,
    ¬zeroOver (core (horizontal q) P) ((C c : Symb n q) • v - w)

lemma survives_of {v : Vec n q} (h : transfer p ∘ v ∉ mapped p) :
    survives (RingHom.ker p) v := by
  intro c hc w hw he
  have ha := transfer_core he
  have hu : IsUnit (expand p c) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,expand,Slice.pull,Slice.base_const]
    exact isUnit_iff_ne_zero.mpr hc
  obtain ⟨z,hz⟩ := hu.exists_left_inv
  have hb : (C (expand p c) : symbols n K) • (transfer p ∘ v) = transfer p ∘ w := by
    funext s
    have hs := congrFun ha s
    simp only [Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,
      transfer,map_C,Pi.zero_apply,sub_eq_zero] at hs ⊢
    exact hs
  have hm : transfer p ∘ w ∈ mapped p := Submodule.subset_span ⟨w,hw,rfl⟩
  rw [← hb] at hm
  have hh := (mapped p).smul_mem (C z) hm
  rw [← mul_smul,← map_mul,hz,map_one,one_smul] at hh
  exact h hh

def singleDegree (d : ℕ) (u : Vec n q) :=
  ∀ j, entry j u ≠ 0 → SymbolPair.size j.2 = d

lemma single_component (d : ℕ) (u : Vec n q) : singleDegree d (component u d) := by
  intro j hj
  by_contra hn
  exact hj (by simp [entry,component,SymbolPair.layer_coeff,hn])

def LossPair (P : Ideal (Pol n q)) :=
  ∃ (d : ℕ) (u v : Vec n q), Graded.Pair u v ∧ singleDegree (d+1) u ∧ singleDegree d v ∧
    u ≠ 0 ∧ zeroOver P u ∧ survives P v

theorem homogeneous_defect {W : Submodule (symbols n K) (FV n K)} (hw : mapped p ≤ W)
    (h : ∃ v, Combination p 0 v ∧ v ∉ W) :
    ∃ (d : ℕ) (u v : Vec n q), Graded.Pair u v ∧ singleDegree (d+1) u ∧ singleDegree d v ∧
      u ≠ 0 ∧ zeroOver (RingHom.ker p) u ∧ transfer p ∘ v ∉ W := by
  obtain ⟨u,v,hh,hu,hv⟩ := polynomial_defect h
  obtain ⟨T,he⟩ := sum_component v
  have hex : ∃ d ∈ T, transfer p ∘ component v d ∉ W := by
    by_contra! hn
    apply hv
    have hs : transfer p ∘ v = ∑ d ∈ T, transfer p ∘ component v d := by
      funext s
      conv_lhs => rw [← he]
      simp only [Function.comp_apply,Finset.sum_apply,map_sum]
    rw [hs]
    exact Submodule.sum_mem _ hn
  obtain ⟨d,_,hd⟩ := hex
  have ha := pair_component hh d
  refine ⟨d,_,_,ha,single_component _ _,single_component _ _,?_,?_,hd⟩
  · intro hn
    rw [hn] at ha
    exact hd (hw (Submodule.subset_span ⟨_,ha.drop,rfl⟩))
  intro j
  rw [entry,component,SymbolPair.layer_coeff]
  split
  · exact hu j
  exact Ideal.zero_mem _

theorem loss_pair (h : Defect p) : LossPair (RingHom.ker p) := by
  obtain ⟨d,u,v,hh,hu,hv,hn,he,hd⟩ := homogeneous_defect (p := p) le_rfl h
  exact ⟨d,u,v,hh,hu,hv,hn,he,survives_of hd⟩

theorem stationary_loss (h : LossPair P) (hs : Stable (horizontal q) P) :
    ∃ (d : ℕ) (u v : Vec n q), Graded.Pair u v ∧ singleDegree (d+1) u ∧ singleDegree d v ∧
      u ≠ 0 ∧ zeroOver P u ∧
      ∀ c ∉ P, ∀ w ∈ Graded.leading n q, ¬zeroOver P ((C c : Symb n q) • v - w) := by
  obtain ⟨d,u,v,hh,hu,hv,hn,he,hj⟩ := h
  exact ⟨d,u,v,hh,hu,hv,hn,he,fun c hc w hw hz =>
    hj c hc w hw (fun i => into_core le_rfl hs (hz i))⟩

end Gromov.CurvedNonlinear.Characteristic
end
