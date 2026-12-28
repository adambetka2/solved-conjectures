module

public import ControlledCurvature.GlideAction
public import Mathlib.Topology.Instances.Int
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Metric

def orbits : Setoid Space where
  r x y := ∃ n : Index, motion n x = y
  iseqv := by
    refine ⟨fun x => ⟨0,motion_zero x⟩,?_,?_⟩
    · rintro x _ ⟨n,rfl⟩
      exact ⟨reverseIndex n,motion_left n x⟩
    rintro x _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
    exact ⟨combine m n,(motion_comp m n x).symm⟩

abbrev Source := Quotient orbits
def project : Space → Source := Quotient.mk orbits

lemma project_eq {x y : Space} :
    project x = project y ↔ ∃ n : Index, motion n x = y := Quotient.eq

lemma project_motion (n : Index) (x : Space) : project (motion n x) = project x :=
  (project_eq.mpr ⟨n,rfl⟩).symm

lemma projection_quotient : IsQuotientMap project := isQuotientMap_quotient_mk'

lemma projection_open : IsOpenMap project := by
  intro U hU
  apply projection_quotient.isCoinducing.isOpen_preimage.mp
  have he : project ⁻¹' (project '' U) = ⋃ n : Index, motion n ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨n,rfl⟩ := project_eq.mp h.symm
      exact mem_iUnion.mpr ⟨n,hy⟩
    intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact ⟨_,hn,project_motion n x⟩
  rw [he]
  exact isOpen_iUnion fun n => hU.preimage (motion_smooth n).continuous

instance sourceCountable : SecondCountableTopology Source :=
  IsOpenQuotientMap.secondCountableTopology ⟨projection_quotient.surjective,
    projection_quotient.continuous,projection_open⟩

def offsetSign (x y : Space) : ℝ := Real.cos ((y 0 - x 0)*Real.pi)

lemma offset_parity {x y : Space} {a : ℤ} (h : (a:ℝ) = y 0 - x 0) :
    offsetSign x y = parity a := by
  rw [offsetSign,← h,Real.cos_int_mul_pi,neg_one_zpow_eq_ite]
  simp [parity]

def offsets (x y : Space) : Space :=
  ![y 0 - x 0,y 1 - x 1,y 2 - offsetSign x y*x 2,y 3 - offsetSign x y*x 3,
    y 4 - offsetSign x y*x 4+(y 2 - offsetSign x y*x 2)*x 0+(y 3 - offsetSign x y*x 3)*x 1]

lemma offsets_motion (n : Index) (x : Space) (i : Fin 5) :
    offsets x (motion n x) i = n i := by
  have he : offsetSign x (motion n x) = sign n :=
    offset_parity (a := n 0) (by simp [motion])
  fin_cases i <;> simp only [offsets,he] <;> simp [motion]; ring

lemma offsets_eq (x y : Space) :
    project x = project y ↔ ∀ i, offsets x y i ∈ range ((↑) : ℤ → ℝ) := by
  rw [project_eq]
  constructor
  · rintro ⟨n,rfl⟩ i
    exact ⟨_,(offsets_motion n x i).symm⟩
  intro h
  choose n hn using h
  have he : offsetSign x y = sign n := offset_parity (a := n 0) (hn 0)
  have he' : ∀ i, (n i:ℝ) = offsets x y i := hn
  refine ⟨n,?_⟩
  funext i
  fin_cases i <;> simp [motion,he',offsets,he]; ring

instance sourceHausdorff : T2Space Source := by
  have hs : IsQuotientMap (Prod.map project project) :=
    (projection_open.prodMap projection_open).isQuotientMap
      (projection_quotient.continuous.prodMap projection_quotient.continuous)
      (projection_quotient.surjective.prodMap projection_quotient.surjective)
  rw [t2_iff_isClosed_diagonal,← hs.isCoinducing.isClosed_preimage]
  have he : Prod.map project project ⁻¹' diagonal Source =
      ⋂ i, (fun z : Space × Space => offsets z.1 z.2 i) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext z
    rw [mem_iInter]
    exact offsets_eq _ _
  rw [he]
  refine isClosed_iInter fun i => Int.isClosedEmbedding_coe_real.isClosed_range.preimage ?_
  fin_cases i <;> simp [offsets,offsetSign] <;> fun_prop

lemma fundamental (x : Space) : ∃ n, motion n x ∈ Icc 0 (fun _ => 1) := by
  let a := -⌊x 0⌋
  let s : ℝ := parity a
  let b := -⌊s*x 2⌋
  let c := -⌊s*x 3⌋
  let z := s*x 4 - (b:ℝ)*x 0 - (c:ℝ)*x 1
  let n : Index := ![a,-⌊x 1⌋,b,c,-⌊z⌋]
  have hz : motion n x 4 = z-⌊z⌋ := by
    change s*x 4 + ((-⌊z⌋:ℤ):ℝ) - (b:ℝ)*x 0 - (c:ℝ)*x 1 = _
    push_cast
    unfold z
    ring
  have he (r : ℝ) : r-⌊r⌋ ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one r]⟩
  have hh (i : Fin 5) : motion n x i ∈ Icc (0:ℝ) 1 := by
    fin_cases i
    · simpa [n,a,motion,sub_eq_add_neg] using he (x 0)
    · simpa [n,motion,sub_eq_add_neg] using he (x 1)
    · simpa [n,motion,b,s,sign,sub_eq_add_neg] using he (s*x 2)
    · simpa [n,motion,c,s,sign,sub_eq_add_neg] using he (s*x 3)
    change motion n x 4 ∈ Icc (0:ℝ) 1
    rw [hz]
    exact he _
  exact ⟨n,fun i => (hh i).1,fun i => (hh i).2⟩

instance sourceCompact : CompactSpace Source := by
  have he : project '' Icc 0 (fun _ => 1) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨x,rfl⟩ := projection_quotient.surjective p
    obtain ⟨n,hn⟩ := fundamental x
    exact ⟨motion n x,hn,project_motion n _⟩
  exact ⟨he ▸ isCompact_Icc.image projection_quotient.continuous⟩

end Obstruction

end Gromov.Controlled
end
