module

public import SquareGap.Range.SliceLaw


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
def anchor : Vertex := (0,0,1)
def marked := (anchor, (0 : Dir), (2 : Dir))

lemma face_equiv (b : ℝ) (P : Equiv.Perm Vertex) (D : Equiv.Perm Dir)
    (h : ∀ (v : Vertex) (i : Dir), P (stepVertexRect v i) = stepVertexRect (P v) (D i))
    (v : Vertex) (i j : Dir) :
    probMean b (face (v,i,j)) = probMean b (face (P v,D i,D j)) := by
  let e := P.prodCongr D
  have act (X : Site) (w : Vertex) (d k : Dir) :
      face (w,d,k) (X ∘ e) = face (P w,D d,D k) X := by
    simp only [face,spPlaqHol,Function.comp_apply,e,Equiv.prodCongr_apply,Prod.map,h]
  have sp (X : Site) : spAction (X ∘ e) = spAction X := by
    rw [sp_sum,sp_sum]
    refine Fintype.sum_equiv P _ _ fun w => ?_
    unfold siteSum
    rw [act,act,act]
    have hn (l r : Dir) (ne : l ≠ r) : D l ≠ D r := D.injective.ne ne
    have H := hn 0 1 (by decide)
    have J := hn 0 2 (by decide)
    have L := hn 1 2 (by decide)
    generalize D 0 = d₀, D 1 = d₁, D 2 = d₂ at H J L ⊢
    fin_cases d₀ <;> fin_cases d₁ <;> fin_cases d₂ <;>
      first | contradiction | simp only [Fin.isValue,Fin.reduceFinMk,
        face_rev (P w) 2 0,face_rev (P w) 2 1,face_rev (P w) 1 0]
    all_goals ring
  have f : Continuous (fun X => prob b X * face (v,i,j) X) := (prob_cont _).mul (face_cont _)
  simpa only [probMean,prob,magnetic,sp,act,ν,spaceHaar] using (RigidityStep.integral_piHaar_equiv e f).symm

lemma face_move (b : ℝ) (v w : Vertex) (i j : Dir) :
    probMean b (face (v,i,j)) = probMean b (face (w,i,j)) := by
  let P := Equiv.addRight (w-v)
  have h' (x y : Fin 4) : finSuccMod x + y = finSuccMod (x+y) := by
    change x + 1 + y = x + y + 1
    ac_rfl
  have h (x : Vertex) (d : Dir) : P (stepVertexRect x d) = stepVertexRect (P x) d := by
    change stepVertexRect x d + (w-v) = stepVertexRect (x + (w-v)) d
    fin_cases d <;> ext <;> simp [stepVertexRect,h']
  simpa [P,add_comm v,sub_add_cancel] using face_equiv b P (Equiv.refl _) h v i j

def rotate : Equiv.Perm Vertex where
  toFun v := (v.2.2,v.1,v.2.1)
  invFun v := (v.2.1,v.2.2,v.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma face_rotate (b : ℝ) (v : Vertex) (i j : Dir) :
    probMean b (face (v,i,j)) = probMean b (face (v,i+1,j+1)) := by
  have h (x : Vertex) (d : Dir) :
      rotate (stepVertexRect x d) = stepVertexRect (rotate x) (d+1) := by
    fin_cases d <;> rfl
  exact (face_equiv b rotate (Equiv.addRight 1) h v i j).trans (face_move _ _ _ _ _)

lemma mean_marked (b : ℝ) (p : Vertex × Dir × Dir) (hp : p ∈ faces) :
    probMean b (face p) = probMean b (face marked) := by
  obtain ⟨v,i,j⟩ := p
  apply (face_move b v anchor i j).trans
  have q : probMean b (face (anchor,0,1)) = probMean b (face marked) := by
    have h : face (anchor,0,1) = face (anchor,1,0) := funext (face_rev _ _ _)
    rw [h]
    exact (face_rotate b anchor 0 2).symm
  rw [faces,mem_product] at hp
  have m : (i,j) ∈ spPlaqPairs := hp.2
  rw [pairs_eq,mem_insert,mem_insert,mem_singleton] at m
  rcases m with e|e|e <;> cases e
  · exact q
  · rfl
  exact (face_rotate b anchor 0 1).symm.trans q

end Results.YMSquareBound.Range.Cubic
