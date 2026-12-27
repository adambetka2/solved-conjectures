module

public import SquareGap.Range.SliceGauge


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
abbrev Rim := Cell × Fin 4

def along (i : Rim) (X : Half) := X (i.1,i.2.castSucc)

def across (i : Rim) (p : Half × Half) := Ball.pair (along i) p

def mark : Rim := ((0,0),2)

def forward (c : Cell) : Cell := (finSuccMod c.1,c.2)
def upper (c : Cell) : Cell := (c.1,finSuccMod c.2)

def term (a b c d : SU2) := SU2.normTrace (a * b * c⁻¹ * d⁻¹)

def localAction (c : Cell) (X : Half) :=
  term (X (c,0)) (X (forward c,1)) (X (upper c,0)) (X (c,1)) +
  term (X (c,2)) (X (forward c,3)) (X (upper c,2)) (X (c,3)) +
  term (X (c,0)) (X (forward c,4)) (X (c,2)) (X (c,4)) +
  term (X (c,1)) (X (upper c,4)) (X (c,3)) (X (c,4))

def halfAction (X : Half) := ∑ c, localAction c X

attribute [local fun_prop] SU2.continuous_normTrace

lemma local_cont (c : Cell) : Continuous (localAction c) := by
  unfold localAction term
  fun_prop

lemma half_cont : Continuous halfAction :=
  continuous_finsetSum _ fun c _ => local_cont c

lemma along_cont (i : Rim) : Continuous (along i) := continuous_apply _

lemma across_cont (i : Rim) : Continuous (across i) := Ball.pair_cont (along_cont _)

lemma vert_rev (a b c d : SU2) :
    SU2.normTrace (c * b⁻¹ * a⁻¹ * (d⁻¹)⁻¹) = term a b c d := by
  rw [inv_inv,SU2.normTrace_mul_comm _ d,← SU2.normTrace_inv]
  unfold term
  congr 1
  group

lemma at_mark (p : Half × Half) : face marked (glued p) = across mark p := by
  change SU2.normTrace (p.1 ((0,0),2) * 1 * (p.2 ((0,0),2))⁻¹ * (1:SU2)⁻¹) =
    Sheet.dot (p.1 ((0,0),2)) (p.2 ((0,0),2))
  rw [mul_one, inv_one,mul_one,Sheet.dot_trace]

lemma level (p : Half × Half) (i j : Fin 4) :
    (∑ k : Fin 4, siteSum (glued p) (i,j,k)) =
      localAction (i,j) p.1 + localAction (i,j) p.2 +
        ∑ r : Fin 4, across ((i,j),r) p := by
  let c := (i,j)
  let A (t k : Fin 5) (X : Half) :=
    term (X (c,t)) (X (forward c,k)) (X (upper c,t)) (X (c,k))
  let B (d : Cell) (t k : Fin 5) (X : Half) := term (X (c,t)) (X (d,4)) (X (c,k)) (X (c,4))
  have g : siteSum (glued p) (i,j,0) =
      A 0 1 p.1 + B (forward c) 0 2 p.1 + B (upper c) 1 3 p.1 := by rfl
  have g' : siteSum (glued p) (i,j,2) =
      A 2 3 p.2 + B (forward c) 0 2 p.2 + B (upper c) 1 3 p.2 := by
    exact congrArg₂ (· + ·) (congrArg (A 2 3 p.2 + ·)
      (vert_rev (p.2 (c,0)) (p.2 (forward c,4)) (p.2 (c,2)) (p.2 (c,4))))
        (vert_rev (p.2 (c,1)) (p.2 (upper c,4)) (p.2 (c,3)) (p.2 (c,4)))
  have F (a b : SU2) : SU2.normTrace (a * 1 * b⁻¹ * (1:SU2)⁻¹) = Sheet.dot a b := by
    rw [mul_one, inv_one,mul_one,Sheet.dot_trace]
  have g₁ : siteSum (glued p) (i,j,1) =
      A 2 3 p.1 + across (c,2) p + across (c,3) p :=
    congrArg₂ (· + ·) (congrArg (A 2 3 p.1 + ·) (F (p.1 (c,2)) (p.2 (c,2))))
      (F (p.1 (c,3)) (p.2 (c,3)))
  have g₃ : siteSum (glued p) (i,j,3) =
      A 0 1 p.2 + across (c,0) p + across (c,1) p :=
    by
      have l (k : Fin 4) (d : Dir)
          (h : face ((i,j,3),d,2) (glued p) =
            SU2.normTrace (p.2 (c,k.castSucc) * 1 * (p.1 (c,k.castSucc))⁻¹ * (1:SU2)⁻¹)) :
          face ((i,j,3),d,2) (glued p) = across (c,k) p :=
        (h.trans (F _ _)).trans (Sheet.dot_symm _ _)
      unfold siteSum
      have z : finSuccMod 3 = (0:Fin 4) := by decide
      rw [l 0 0 (by simp only [face,spPlaqHol,stepVertexRect,z]; rfl),
          l 1 1 (by simp only [face,spPlaqHol,stepVertexRect,z]; rfl)]
      rfl
  rw [Fin.sum_univ_four, Fin.sum_univ_four, g,g₁,g',g₃]
  dsimp only [A,B,c,localAction]
  ring

lemma split_action (p : Half × Half) :
    spAction (glued p) = halfAction p.1 + halfAction p.2 + ∑ i, across i p := by
  rw [sp_sum,halfAction,halfAction]
  simp only [Vertex,VertexRect,Rim,Cell,Fintype.sum_prod_type,level,Finset.sum_add_distrib]

end Results.YMSquareBound.Range.Cubic
