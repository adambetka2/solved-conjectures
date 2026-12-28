module

public import MassGap.QuantumRigidity.WilsonPlaquettes
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
open scoped BigOperators
open MeasureTheory
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity

abbrev TorusVertex (L : ℕ) := Fin 3 → ZMod L
abbrev TorusEdge (L : ℕ) := TorusVertex L × Fin 3
abbrev CoordinatePlane := {p : Fin 3 × Fin 3 // p.1 < p.2}
abbrev TorusPlaquette (L : ℕ) := TorusVertex L × CoordinatePlane

variable (L : ℕ) [NeZero L] [Fact (1 < L)]

def torusStep (i : Fin 3) : TorusVertex L := Pi.single i 1

theorem torusStep_ne (x : TorusVertex L) (i : Fin 3) :
    x + torusStep L i ≠ x := by
  intro h
  have hh := congrFun h i
  simp only [Pi.add_apply,torusStep,Pi.single_eq_same] at hh
  exact one_ne_zero (add_left_cancel (hh.trans (add_zero _).symm))

def periodicEdgesOther (L : ℕ) [NeZero L] : ℕ := Fintype.card (TorusEdge L)-1

theorem periodic_edge_count : Fintype.card (TorusEdge L) = periodicEdgesOther L+1 := by
  have h : 0 < Fintype.card (TorusEdge L) := Fintype.card_pos_iff.mpr ⟨(0,0)⟩
  unfold periodicEdgesOther
  omega

def torusEdgeIndex (selected : TorusEdge L) : TorusEdge L ≃ Fin (periodicEdgesOther L+1) :=
  let e := Fintype.equivFin (TorusEdge L)
  (e.trans (Equiv.swap (e selected) 0)).trans (finCongr (periodic_edge_count L))

theorem torusEdgeIndex_selected (selected : TorusEdge L) :
    torusEdgeIndex L selected selected = 0 := by
  simp [torusEdgeIndex,finCongr]

def torusVertexIndex : TorusVertex L ≃ Fin (Fintype.card (TorusVertex L)) :=
  Fintype.equivFin _

def periodicSrc (selected : TorusEdge L) (e : Fin (periodicEdgesOther L+1)) :
    Fin (Fintype.card (TorusVertex L)) :=
  torusVertexIndex L ((torusEdgeIndex L selected).symm e).1

def periodicDst (selected : TorusEdge L) (e : Fin (periodicEdgesOther L+1)) :
    Fin (Fintype.card (TorusVertex L)) :=
  torusVertexIndex L (((torusEdgeIndex L selected).symm e).1+torusStep L ((torusEdgeIndex L selected).symm e).2)

def squareEdge (p : TorusPlaquette L) (j : Fin 4) : TorusEdge L :=
  ![(p.1,p.2.val.1),(p.1+torusStep L p.2.val.1,p.2.val.2),
    (p.1+torusStep L p.2.val.2,p.2.val.1),(p.1,p.2.val.2)] j

def squareInv (j : Fin 4) : Bool := ![false,false,true,true] j

theorem squareEdge_injective (p : TorusPlaquette L) : Function.Injective (squareEdge L p) := by
  have hij := ne_of_lt p.2.property
  have hstepi := torusStep_ne L p.1 p.2.val.1
  have hstepj := torusStep_ne L p.1 p.2.val.2
  have hstepi0 : torusStep L p.2.val.1 ≠ 0 := by
    intro h; apply hstepi; rw [h,add_zero]
  have hstepj0 : torusStep L p.2.val.2 ≠ 0 := by
    intro h; apply hstepj; rw [h,add_zero]
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [squareEdge,Prod.mk.injEq] at h ⊢
  all_goals tauto

def periodicSquare (selected : TorusEdge L) (p : TorusPlaquette L) :
    ClosedSquare (periodicSrc L selected) (periodicDst L selected) where
  edge := fun j => torusEdgeIndex L selected (squareEdge L p j)
  inv := squareInv
  distinct := (torusEdgeIndex L selected).injective.comp (squareEdge_injective L p)
  closed := by
    intro i
    fin_cases i <;> simp [fullStart,fullEnd,periodicSrc,periodicDst,squareEdge,squareInv] ; abel

def periodicModel (N : ℕ) (selected : TorusEdge L) :=
  squareModel N (periodicSquare L selected)

def periodicGeometry (N : ℕ) (selected : TorusEdge L) :
    PlaquetteGeometry (periodicModel L N selected) (Fintype.card (TorusVertex L)) :=
  squareGeometry N (periodicSquare L selected)

theorem periodicPotential_exact (N : ℕ) [Fact (2 ≤ N)] (selected : TorusEdge L)
    (J : ℝ) (x : RestCfg N (periodicEdgesOther L+1)) :
    fullPotential (periodicModel L N selected) J x =
      J * ∑ p : TorusPlaquette L, (1-normTrace (squareHol (periodicSquare L selected p) x)) :=
  squareModel_potential (periodicSquare L selected) J x

theorem periodicPhysicalVacuum (N : ℕ) [Fact (2 ≤ N)] (selected : TorusEdge L)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) :
    ∃ x : (physicalHamiltonian (periodicModel L N selected) (periodicGeometry L N selected) κ J hκ hJ).domain,
      ‖x.val‖=1 ∧
      physicalHamiltonian (periodicModel L N selected) (periodicGeometry L N selected) κ J hκ hJ x =
        fullBottom (periodicModel L N selected) κ J • x.val ∧
      (∀ᵐ u ∂restHaar N (periodicEdgesOther L+1), 0 ≤ x.val.val u) :=
  physical_nonnegative_vacuum _ _ _ _ _ _

end SUNRigidity
end YMMassGap
