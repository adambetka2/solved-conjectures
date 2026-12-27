module

public import SquareGap.Range.SliceMean


@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Gromov.Quantum.ThermalScale (ci cp cp_pos)
open Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
set_option maxRecDepth 8192

def walk (p : Vertex × Dir × Dir) : Fin 4 → Edge :=
  let v := p.1
  let i := p.2.1
  let j := p.2.2
  ![(v,i),(stepVertexRect v i,j),(stepVertexRect v j,i),(v,j)]

def links (p : Vertex × Dir × Dir) : Finset Edge :=
  {(p.1,p.2.1),(stepVertexRect p.1 p.2.1,p.2.2),(stepVertexRect p.1 p.2.2,p.2.1),(p.1,p.2.2)}

variable {p q : Vertex × Dir × Dir} {e : Edge}

lemma succ_neq (x : Fin 4) : finSuccMod x ≠ x := by fin_cases x <;> decide

lemma step_neq (v : Vertex) (j : Dir) : stepVertexRect v j ≠ v := by
  obtain ⟨x,y,z⟩ := v
  fin_cases j <;> simp [stepVertexRect,succ_neq]

lemma distinct_step (v : Vertex) {i j : Dir} (h : i ≠ j) :
    stepVertexRect v i ≠ stepVertexRect v j := by
  obtain ⟨x,y,z⟩ := v
  fin_cases i <;> fin_cases j <;> first | contradiction |
    simp [stepVertexRect,succ_neq,(succ_neq _).symm]

lemma links_walk (p : Vertex × Dir × Dir) : links p = univ.image (walk p) := by
  rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp [walk,links]

lemma walk_inj (hp : p ∈ faces) : Function.Injective (walk p) := by
  have n := (face_mem p).mp hp
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [walk,step_neq,(step_neq _ _).symm,n.ne,n.ne']

lemma links_card (hp : p ∈ faces) : (links p).card = 4 := by
  rw [links_walk,card_image_of_injective _ (walk_inj hp),card_univ,Fintype.card_fin]

lemma links_det (hp : p ∈ faces) (hq : q ∈ faces)
    (h : links p ⊆ links q) : p = q := by
  obtain ⟨v,i,j⟩ := p
  obtain ⟨w,k,l⟩ := q
  have ij : i < j := (face_mem _).mp hp
  have kl : k < l := (face_mem _).mp hq
  have a := h (show (v,i) ∈ links (v,i,j) by simp [links])
  have b := h (show (v,j) ∈ links (v,i,j) by simp [links])
  simp only [links,mem_insert,mem_singleton,Prod.mk.injEq] at a b
  have hi : i = k ∨ i = l := by tauto
  have hj : j = k ∨ j = l := by tauto
  have d : i = k ∧ j = l := by
    rcases hi with h|h <;> rcases hj with g|g
    · exact (ij.ne (h.trans g.symm)).elim
    · exact ⟨h,g⟩
    · subst i; subst j; exact (lt_asymm ij kl).elim
    · exact (ij.ne (h.trans g.symm)).elim
  obtain ⟨rfl,rfl⟩ := d
  simp only [ij.ne,ij.ne',and_false,or_false,false_or,and_true] at a b
  have h' : v = w := by
    rcases a with r|r
    · exact r
    rcases b with l|l
    · exact (distinct_step w ij.ne (l.symm.trans r)).elim
    exact l
  rw [h']

lemma clean {p q : Vertex × Dir × Dir} (hp : p ∈ faces) (hq : q ∈ faces) (h : p ≠ q) :
    ∃ e ∈ links p, e ∉ links q := by
  by_contra! h'
  exact h (links_det hp hq fun _ => h' _)

lemma hol_frame (hp : p ∈ faces) (he : e ∈ links p) (X : Site) :
    Sheet.Frame (fun u =>
      spPlaqHol (Function.update X e u) p.1 p.2.1 p.2.2) := by
  rw [links_walk] at he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have c (u : SU2) : (Function.update X (walk p i) u) ∘ walk p =
      Function.update (X ∘ walk p) i u := by
    funext j
    by_cases h : j = i
    · subst j; simp
    simp [h,(walk_inj hp).ne h]
  change Sheet.Frame (fun u => Results.YMPlaquetteGap.square
    ((Function.update X (walk p i) u) ∘ walk p))
  simp_rw [c]
  exact Sheet.square_frame _ _

lemma face_other (he : e ∉ links p) (X : Site) (u : SU2) :
    face p (Function.update X e u) = face p X := by
  simp only [links,mem_insert,mem_singleton,not_or] at he
  simp only [face,spPlaqHol,Function.update_of_ne (Ne.symm he.1),
    Function.update_of_ne (Ne.symm he.2.1),Function.update_of_ne (Ne.symm he.2.2.1),
    Function.update_of_ne (Ne.symm he.2.2.2)]

end Results.YMSquareBound.Range.Cubic
