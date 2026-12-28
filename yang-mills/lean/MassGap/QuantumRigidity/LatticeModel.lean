module

public import MassGap.QuantumRigidity.PhysicalVacuum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N n v : ℕ}

def fullStart (s t : Fin (n+1) → Fin v) (e : Fin (n+1)) (inv : Bool) : Fin v :=
  if inv then t e else s e

def fullEnd (s t : Fin (n+1) → Fin v) (e : Fin (n+1)) (inv : Bool) : Fin v :=
  if inv then s e else t e

structure ClosedSquare (s t : Fin (n+1) → Fin v) where
  edge : Fin 4 → Fin (n+1)
  inv : Fin 4 → Bool
  distinct : Function.Injective edge
  closed : ∀ i, fullEnd s t (edge i) (inv i) = fullStart s t (edge (i+1)) (inv (i+1))

variable {s t : Fin (n+1) → Fin v} {P : Type*} [Fintype P]
variable (Q : P → ClosedSquare s t)

def AwaySquare := {p : P // ∀ j, (Q p).edge j ≠ 0}
def TouchSquare := {p : P // ∃ j, (Q p).edge j = 0}

noncomputable instance : Fintype (AwaySquare Q) := by
  classical
  unfold AwaySquare
  infer_instance

noncomputable instance : Fintype (TouchSquare Q) := by
  classical
  unfold TouchSquare
  infer_instance

def awayIndex (p : AwaySquare Q) (j : Fin 4) : SignedLink n :=
  ⟨((Q p.val).edge j).pred (p.property j),(Q p.val).inv j⟩

def selectedIndex (p : TouchSquare Q) : Fin 4 := Classical.choose p.property

theorem selectedIndex_spec (p : TouchSquare Q) :
    (Q p.val).edge (selectedIndex Q p) = 0 := Classical.choose_spec p.property

def staplePosition (j : Fin 4) (inv : Bool) (i : Fin 3) : Fin 4 :=
  if inv then j-i.succ else j+i.succ

theorem staplePosition_ne (j : Fin 4) (inv : Bool) (i : Fin 3) :
    staplePosition j inv i ≠ j := by
  fin_cases j <;> fin_cases i <;> cases inv <;> decide

def touchPosition (p : TouchSquare Q) (i : Fin 3) :=
  staplePosition (selectedIndex Q p) ((Q p.val).inv (selectedIndex Q p)) i

theorem touchPosition_ne (p : TouchSquare Q) (i : Fin 3) :
    (Q p.val).edge (touchPosition Q p i) ≠ 0 := by
  intro h
  have he := (Q p.val).distinct (h.trans (selectedIndex_spec Q p).symm)
  exact staplePosition_ne _ _ _ he

def touchIndex (p : TouchSquare Q) (i : Fin 3) : SignedLink n :=
  ⟨((Q p.val).edge (touchPosition Q p i)).pred (touchPosition_ne Q p i),
    if (Q p.val).inv (selectedIndex Q p) then !((Q p.val).inv (touchPosition Q p i))
      else (Q p.val).inv (touchPosition Q p i)⟩

def squareModel (N : ℕ) (Q : P → ClosedSquare s t) :
    LocalModel N n (Fintype.card (AwaySquare Q)) (Fintype.card (TouchSquare Q)) where
  rest := fun p j => awayIndex Q ((Fintype.equivFin (AwaySquare Q)).symm p) j
  staple := fun p j => touchIndex Q ((Fintype.equivFin (TouchSquare Q)).symm p) j

theorem awayStart (p : AwaySquare Q) (j : Fin 4) :
    orientedStart s t (awayIndex Q p j) = fullStart s t ((Q p.val).edge j) ((Q p.val).inv j) := by
  simp [orientedStart,fullStart,awayIndex,Fin.succ_pred]

theorem awayEnd (p : AwaySquare Q) (j : Fin 4) :
    orientedEnd s t (awayIndex Q p j) = fullEnd s t ((Q p.val).edge j) ((Q p.val).inv j) := by
  simp [orientedEnd,fullEnd,awayIndex,Fin.succ_pred]

theorem touchStart (p : TouchSquare Q) (i : Fin 3) :
    orientedStart s t (touchIndex Q p i) =
      if (Q p.val).inv (selectedIndex Q p) then fullEnd s t ((Q p.val).edge (touchPosition Q p i))
        ((Q p.val).inv (touchPosition Q p i))
      else fullStart s t ((Q p.val).edge (touchPosition Q p i)) ((Q p.val).inv (touchPosition Q p i)) := by
  cases h : (Q p.val).inv (selectedIndex Q p) <;>
    cases hj : (Q p.val).inv (touchPosition Q p i) <;>
    simp [orientedStart,fullStart,fullEnd,touchIndex,h,hj,Fin.succ_pred]

theorem touchEnd (p : TouchSquare Q) (i : Fin 3) :
    orientedEnd s t (touchIndex Q p i) =
      if (Q p.val).inv (selectedIndex Q p) then fullStart s t ((Q p.val).edge (touchPosition Q p i))
        ((Q p.val).inv (touchPosition Q p i))
      else fullEnd s t ((Q p.val).edge (touchPosition Q p i)) ((Q p.val).inv (touchPosition Q p i)) := by
  cases h : (Q p.val).inv (selectedIndex Q p) <;>
    cases hj : (Q p.val).inv (touchPosition Q p i) <;>
    simp [orientedEnd,fullStart,fullEnd,touchIndex,h,hj,Fin.succ_pred]

theorem away_cycle (p : AwaySquare Q) :
    orientedEnd s t (awayIndex Q p 0) = orientedStart s t (awayIndex Q p 1) ∧
    orientedEnd s t (awayIndex Q p 1) = orientedStart s t (awayIndex Q p 2) ∧
    orientedEnd s t (awayIndex Q p 2) = orientedStart s t (awayIndex Q p 3) ∧
    orientedEnd s t (awayIndex Q p 3) = orientedStart s t (awayIndex Q p 0) := by
  simp only [awayEnd,awayStart]
  exact ⟨(Q p.val).closed 0,(Q p.val).closed 1,(Q p.val).closed 2,(Q p.val).closed 3⟩

def rotatedStart (A : ClosedSquare s t) (j : Fin 4) (i : Fin 3) : Fin v :=
  if A.inv j then fullEnd s t (A.edge (staplePosition j (A.inv j) i)) (A.inv (staplePosition j (A.inv j) i))
  else fullStart s t (A.edge (staplePosition j (A.inv j) i)) (A.inv (staplePosition j (A.inv j) i))

def rotatedEnd (A : ClosedSquare s t) (j : Fin 4) (i : Fin 3) : Fin v :=
  if A.inv j then fullStart s t (A.edge (staplePosition j (A.inv j) i)) (A.inv (staplePosition j (A.inv j) i))
  else fullEnd s t (A.edge (staplePosition j (A.inv j) i)) (A.inv (staplePosition j (A.inv j) i))

theorem rotated_cycle (A : ClosedSquare s t) (j : Fin 4) (hj : A.edge j=0) :
    rotatedEnd A j 0 = rotatedStart A j 1 ∧ rotatedEnd A j 1 = rotatedStart A j 2 ∧
    rotatedEnd A j 2 = s 0 ∧ t 0 = rotatedStart A j 0 := by
  have hc0 := A.closed 0
  have hc1 := A.closed 1
  have hc2 := A.closed 2
  have hc3 := A.closed 3
  change fullEnd s t (A.edge 0) (A.inv 0) = fullStart s t (A.edge 1) (A.inv 1) at hc0
  change fullEnd s t (A.edge 1) (A.inv 1) = fullStart s t (A.edge 2) (A.inv 2) at hc1
  change fullEnd s t (A.edge 2) (A.inv 2) = fullStart s t (A.edge 3) (A.inv 3) at hc2
  change fullEnd s t (A.edge 3) (A.inv 3) = fullStart s t (A.edge 0) (A.inv 0) at hc3
  fin_cases j
  · change A.edge 0 = 0 at hj
    change rotatedEnd A 0 0 = rotatedStart A 0 1 ∧ rotatedEnd A 0 1 = rotatedStart A 0 2 ∧ rotatedEnd A 0 2 = s 0 ∧ t 0 = rotatedStart A 0 0
    cases hi : A.inv 0
    · simp [rotatedEnd,rotatedStart,hi,staplePosition]
      change fullEnd s t (A.edge 1) (A.inv 1) = fullStart s t (A.edge 2) (A.inv 2) ∧ fullEnd s t (A.edge 2) (A.inv 2) = fullStart s t (A.edge 3) (A.inv 3) ∧ fullEnd s t (A.edge 3) (A.inv 3) = s 0 ∧ t 0 = fullStart s t (A.edge 1) (A.inv 1)
      have hlast := hc3
      rw [hj,hi] at hlast
      have hfirst := hc0
      rw [hj,hi] at hfirst
      exact ⟨hc1,hc2,hlast,hfirst⟩
    · simp [rotatedEnd,rotatedStart,hi,staplePosition]
      change fullStart s t (A.edge 3) (A.inv 3) = fullEnd s t (A.edge 2) (A.inv 2) ∧ fullStart s t (A.edge 2) (A.inv 2) = fullEnd s t (A.edge 1) (A.inv 1) ∧ fullStart s t (A.edge 1) (A.inv 1) = s 0 ∧ t 0 = fullEnd s t (A.edge 3) (A.inv 3)
      have hlast := hc0
      rw [hj,hi] at hlast
      have hfirst := hc3
      rw [hj,hi] at hfirst
      exact ⟨hc2.symm,hc1.symm,hlast.symm,hfirst.symm⟩
  · change A.edge 1 = 0 at hj
    change rotatedEnd A 1 0 = rotatedStart A 1 1 ∧ rotatedEnd A 1 1 = rotatedStart A 1 2 ∧ rotatedEnd A 1 2 = s 0 ∧ t 0 = rotatedStart A 1 0
    cases hi : A.inv 1
    · simp [rotatedEnd,rotatedStart,hi,staplePosition]
      have hlast := hc0
      rw [hj,hi] at hlast
      have hfirst := hc1
      rw [hj,hi] at hfirst
      exact ⟨hc2,hc3,hlast,hfirst⟩
    · simp [rotatedEnd,rotatedStart,hi,staplePosition]
      change fullStart s t (A.edge 0) (A.inv 0) = fullEnd s t (A.edge 3) (A.inv 3) ∧ fullStart s t (A.edge 3) (A.inv 3) = fullEnd s t (A.edge 2) (A.inv 2) ∧ fullStart s t (A.edge 2) (A.inv 2) = s 0 ∧ t 0 = fullEnd s t (A.edge 0) (A.inv 0)
      have hlast := hc1
      rw [hj,hi] at hlast
      have hfirst := hc0
      rw [hj,hi] at hfirst
      exact ⟨hc3.symm,hc2.symm,hlast.symm,hfirst.symm⟩
  · change A.edge 2 = 0 at hj
    change rotatedEnd A 2 0 = rotatedStart A 2 1 ∧ rotatedEnd A 2 1 = rotatedStart A 2 2 ∧ rotatedEnd A 2 2 = s 0 ∧ t 0 = rotatedStart A 2 0
    cases hi : A.inv 2
    · simp [rotatedEnd,rotatedStart,hi,staplePosition]
      have hlast := hc1
      rw [hj,hi] at hlast
      have hfirst := hc2
      rw [hj,hi] at hfirst
      exact ⟨hc3,hc0,hlast,hfirst⟩
    · simp [rotatedEnd,rotatedStart,hi,staplePosition]
      change fullStart s t (A.edge 1) (A.inv 1) = fullEnd s t (A.edge 0) (A.inv 0) ∧ fullStart s t (A.edge 0) (A.inv 0) = fullEnd s t (A.edge 3) (A.inv 3) ∧ fullStart s t (A.edge 3) (A.inv 3) = s 0 ∧ t 0 = fullEnd s t (A.edge 1) (A.inv 1)
      have hlast := hc2
      rw [hj,hi] at hlast
      have hfirst := hc1
      rw [hj,hi] at hfirst
      exact ⟨hc0.symm,hc3.symm,hlast.symm,hfirst.symm⟩
  · change A.edge 3 = 0 at hj
    change rotatedEnd A 3 0 = rotatedStart A 3 1 ∧ rotatedEnd A 3 1 = rotatedStart A 3 2 ∧ rotatedEnd A 3 2 = s 0 ∧ t 0 = rotatedStart A 3 0
    cases hi : A.inv 3
    · simp [rotatedEnd,rotatedStart,hi,staplePosition]
      have hlast := hc2
      rw [hj,hi] at hlast
      have hfirst := hc3
      rw [hj,hi] at hfirst
      exact ⟨hc0,hc1,hlast,hfirst⟩
    · simp [rotatedEnd,rotatedStart,hi,staplePosition]
      change fullStart s t (A.edge 2) (A.inv 2) = fullEnd s t (A.edge 1) (A.inv 1) ∧ fullStart s t (A.edge 1) (A.inv 1) = fullEnd s t (A.edge 0) (A.inv 0) ∧ fullStart s t (A.edge 0) (A.inv 0) = s 0 ∧ t 0 = fullEnd s t (A.edge 2) (A.inv 2)
      have hlast := hc3
      rw [hj,hi] at hlast
      have hfirst := hc2
      rw [hj,hi] at hfirst
      exact ⟨hc1.symm,hc0.symm,hlast.symm,hfirst.symm⟩

theorem staple_cycle (p : TouchSquare Q) :
    orientedEnd s t (touchIndex Q p 0) = orientedStart s t (touchIndex Q p 1) ∧
    orientedEnd s t (touchIndex Q p 1) = orientedStart s t (touchIndex Q p 2) ∧
    orientedEnd s t (touchIndex Q p 2) = s 0 ∧
    t 0 = orientedStart s t (touchIndex Q p 0) := by
  simp only [touchStart,touchEnd,touchPosition]
  exact rotated_cycle (Q p.val) (selectedIndex Q p) (selectedIndex_spec Q p)

def squareGeometry (N : ℕ) (Q : P → ClosedSquare s t) :
    PlaquetteGeometry (squareModel N Q) v where
  src := s
  dst := t
  restCycle := fun p => away_cycle Q ((Fintype.equivFin (AwaySquare Q)).symm p)
  incidentCycle := fun p => staple_cycle Q ((Fintype.equivFin (TouchSquare Q)).symm p)

end SUNRigidity
end YMMassGap
