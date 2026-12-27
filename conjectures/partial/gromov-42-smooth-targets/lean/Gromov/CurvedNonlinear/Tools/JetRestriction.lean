module

public import Gromov.CurvedNonlinear.Tools.KernelPrecision
public import Gromov.CurvedNonlinear.Tools.JetDirections

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Variation

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K]
variable (p : Pol n q →+* K) (S : Set (Address n q)) (T : Finset (Address n q))

abbrev parameters (T : Finset (Address n q)) := ↥T ⊕ Fin n
abbrev familyRing (T : Finset (Address n q)) (K : Type) [Field K] := MvPolynomial (parameters T) K

def fixedVars : MvPolynomial (↥S) ℝ →+* Pol n q :=
  (rename fun a : ↥S => a.val).toRingHom

def present : MvPolynomial (parameters T) (MvPolynomial (↥S) ℝ) →+* Symb n q :=
  eval₂Hom (C.comp (fixedVars S)) (Sum.elim (fun a => C (X a.val)) X)

open scoped Classical in
def vary : Pol n q →+* familyRing T K :=
  eval₂Hom (C.comp (p.comp C)) fun a =>
    if h : a ∈ T then X (Sum.inl ⟨a,h⟩) else C (p (X a))

def unfoldJets : Symb n q →+* familyRing T K :=
  eval₂Hom (vary p T) (fun i => X (Sum.inr i))

def atPoint : familyRing T K →+* Frame.fiberRing n K :=
  eval₂Hom C (Sum.elim (fun a => C (p (X a.val))) X)

theorem atPoint_unfold : (atPoint p T).comp (unfoldJets p T) = MvPolynomial.map p := by
  apply MvPolynomial.ringHom_ext
  · intro f
    rw [RingHom.comp_apply,unfoldJets,eval₂Hom_C,map_C]
    induction f using MvPolynomial.induction_on with
    | C a => simp [vary,atPoint]
    | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
    | mul_X f a hf =>
      rw [map_mul,map_mul,hf,map_mul,map_mul]
      by_cases ha : a ∈ T <;> simp [vary,atPoint,ha]
  intro i
  simp [unfoldJets,atPoint]

theorem fixed_injective (hi : Independent (RingHom.ker p) S) :
    Function.Injective (p.comp (fixedVars S)) := by
  intro f g h
  have hh : fixedVars S (f-g) = 0 := by
    refine hi _ ?_ ?_
    · intro a ha
      obtain ⟨x,_,rfl⟩ := mem_vars_rename (fun i : ↥S => i.val) (f-g) ha
      exact x.property
    rw [RingHom.mem_ker,← RingHom.comp_apply,map_sub,h,sub_self]
  rw [map_sub] at hh
  exact rename_injective _ Subtype.val_injective (sub_eq_zero.mp hh)

theorem unfold_present (hT : ∀ a ∈ T, a ∉ S) :
    (unfoldJets p T).comp (present S T) = MvPolynomial.map (p.comp (fixedVars S)) := by
  apply MvPolynomial.ringHom_ext
  · intro f
    rw [RingHom.comp_apply,present,eval₂Hom_C,RingHom.comp_apply,unfoldJets,eval₂Hom_C,map_C]
    induction f using MvPolynomial.induction_on with
    | C a => simp [vary,fixedVars]
    | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
    | mul_X f a hf =>
      rw [map_mul,map_mul,hf,map_mul,map_mul]
      have h : a.val ∉ T := fun ha => hT _ ha a.property
      simp [vary,fixedVars,h]
  rintro (a|i)
  · simp [present,unfoldJets,vary,a.property]
  simp [present,unfoldJets]

def represented (f : Symb n q) : Prop :=
  ∃ t : Finset (Address n q), (∀ a ∈ t, a ∉ S) ∧
    ∀ T : Finset (Address n q), t ⊆ T → ∃ x, present S T x = f

lemma represented_const (a : ℝ) : represented S (C (C a)) := by
  refine ⟨∅,by simp,fun T _ => ⟨C (C a),?_⟩⟩
  simp [present,fixedVars]

lemma represented_var (a : Address n q) : represented S (C (X a)) := by
  classical
  by_cases ha : a ∈ S
  · refine ⟨∅,by simp,fun T _ => ⟨C (X ⟨a,ha⟩),?_⟩⟩
    simp [present,fixedVars]
  refine ⟨{a},by simpa using ha,fun T h => ⟨X (Sum.inl ⟨a,h (Finset.mem_singleton_self _)⟩),?_⟩⟩
  simp [present]

variable {S}

lemma represented_pair {f g : Symb n q} (hf : represented S f) (hg : represented S g) :
    represented S (f+g) ∧ represented S (f*g) := by
  classical
  obtain ⟨s,hs,hh⟩ := hf
  obtain ⟨t,ht,he⟩ := hg
  have hu : ∀ a ∈ s ∪ t, a ∉ S := fun a ha =>
    (Finset.mem_union.mp ha).elim (hs a) (ht a)
  constructor
  · refine ⟨s ∪ t,hu,fun T h => ?_⟩
    obtain ⟨x,hx⟩ := hh T (Finset.subset_union_left.trans h)
    obtain ⟨y,hy⟩ := he T (Finset.subset_union_right.trans h)
    exact ⟨x+y,by rw [map_add,hx,hy]⟩
  refine ⟨s ∪ t,hu,fun T h => ?_⟩
  obtain ⟨x,hx⟩ := hh T (Finset.subset_union_left.trans h)
  obtain ⟨y,hy⟩ := he T (Finset.subset_union_right.trans h)
  exact ⟨x*y,by rw [map_mul,hx,hy]⟩

variable (S)

theorem represent (f : Symb n q) : represented S f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    induction a using MvPolynomial.induction_on with
    | C b => exact represented_const S b
    | add a b ha hb => rw [map_add]; exact (represented_pair ha hb).1
    | mul_X a i ha => rw [map_mul]; exact (represented_pair ha (represented_var S i)).2
  | add f g hf hg => exact (represented_pair hf hg).1
  | mul_X f i hf =>
    refine (represented_pair hf ?_).2
    exact ⟨∅,by simp,fun T _ => ⟨X (Sum.inr i),by simp [present]⟩⟩

theorem finite_parameters {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → Symb n q) :
    ∃ t : Finset (Address n q), (∀ a ∈ t, a ∉ S) ∧
      ∀ T : Finset (Address n q), t ⊆ T → ∀ i j, ∃ x, present S T x = A i j := by
  classical
  choose t ht he using fun x : ι × κ => represent S (A x.1 x.2)
  refine ⟨Finset.univ.biUnion t,?_,fun T h i j => he (i,j) T ?_⟩
  · intro a ha
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp ha
    exact ht x a hx
  exact fun a ha => h (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,ha⟩)

end Gromov.CurvedNonlinear.Characteristic.Variation
end
