module

public import MassGap.QuantumRigidity.LatticeModel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
open scoped BigOperators
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N n v : ℕ} [Fact (2 ≤ N)]
variable {s t : Fin (n+1) → Fin v} {P : Type*} [Fintype P]
variable (Q : P → ClosedSquare s t)

def fullEval (e : Fin (n+1)) (inv : Bool) (x : RestCfg N (n+1)) : SUN N :=
  if inv then (x e)⁻¹ else x e

def squareFactors (A : ClosedSquare s t) (x : RestCfg N (n+1)) (j : Fin 4) : SUN N :=
  fullEval (A.edge j) (A.inv j) x

def squareHol (A : ClosedSquare s t) (x : RestCfg N (n+1)) : SUN N :=
  squareFactors A x 0 * squareFactors A x 1 * squareFactors A x 2 * squareFactors A x 3

def rotateFactor (A : ClosedSquare s t) (x : RestCfg N (n+1)) (j : Fin 4) (i : Fin 3) : SUN N :=
  if A.inv j then (squareFactors A x (staplePosition j (A.inv j) i))⁻¹
  else squareFactors A x (staplePosition j (A.inv j) i)

def normalizedHol (A : ClosedSquare s t) (x : RestCfg N (n+1)) (j : Fin 4) : SUN N :=
  rotateFactor A x j 0 * rotateFactor A x j 1 * rotateFactor A x j 2 *
    (if A.inv j then (squareFactors A x j)⁻¹ else squareFactors A x j)

theorem trace_rotate_one (a b c d : SUN N) :
    normTrace (b*c*d*a) = normTrace (a*b*c*d) := by
  rw [normTrace_mul_comm (b*c*d) a]
  congr 1; group

theorem trace_rotate_two (a b c d : SUN N) :
    normTrace (c*d*a*b) = normTrace (a*b*c*d) := by
  rw [trace_rotate_one b c d a,trace_rotate_one a b c d]

theorem trace_rotate_three (a b c d : SUN N) :
    normTrace (d*a*b*c) = normTrace (a*b*c*d) := by
  rw [← trace_rotate_one d a b c]

theorem normalizedHol_trace (A : ClosedSquare s t) (x : RestCfg N (n+1)) (j : Fin 4) :
    normTrace (normalizedHol A x j) = normTrace (squareHol A x) := by
  let a := squareFactors A x 0
  let b := squareFactors A x 1
  let c := squareFactors A x 2
  let d := squareFactors A x 3
  fin_cases j
  · change normTrace (normalizedHol A x 0) = normTrace (squareHol A x)
    cases h : A.inv 0
    · simp [normalizedHol,rotateFactor,staplePosition,h]
      exact trace_rotate_one a b c d
    · simp [normalizedHol,rotateFactor,staplePosition,h]
      change normTrace (d⁻¹*c⁻¹*b⁻¹*a⁻¹) = normTrace (a*b*c*d)
      rw [← normTrace_inv (a*b*c*d)]
      congr 1; group
  · change normTrace (normalizedHol A x 1) = normTrace (squareHol A x)
    cases h : A.inv 1
    · simp [normalizedHol,rotateFactor,staplePosition,h]
      exact trace_rotate_two a b c d
    · simp [normalizedHol,rotateFactor,staplePosition,h]
      change normTrace (a⁻¹*d⁻¹*c⁻¹*b⁻¹) = normTrace (a*b*c*d)
      rw [← trace_rotate_one a b c d,← normTrace_inv (b*c*d*a)]
      congr 1; group
  · change normTrace (normalizedHol A x 2) = normTrace (squareHol A x)
    cases h : A.inv 2
    · simp [normalizedHol,rotateFactor,staplePosition,h]
      exact trace_rotate_three a b c d
    · simp [normalizedHol,rotateFactor,staplePosition,h]
      change normTrace (b⁻¹*a⁻¹*d⁻¹*c⁻¹) = normTrace (a*b*c*d)
      rw [← trace_rotate_two a b c d,← normTrace_inv (c*d*a*b)]
      congr 1; group
  · change normTrace (normalizedHol A x 3) = normTrace (squareHol A x)
    cases h : A.inv 3
    · simp [normalizedHol,rotateFactor,staplePosition,h,squareHol]
    · simp [normalizedHol,rotateFactor,staplePosition,h]
      change normTrace (c⁻¹*b⁻¹*a⁻¹*d⁻¹) = normTrace (a*b*c*d)
      rw [← trace_rotate_three a b c d,← normTrace_inv (d*a*b*c)]
      congr 1; group

theorem awayIndex_eval (p : AwaySquare Q) (j : Fin 4) (x : RestCfg N (n+1)) :
    (awayIndex Q p j).eval (splitCfg x).2 = squareFactors (Q p.val) x j := by
  simp [awayIndex,SignedLink.eval,splitCfg,squareFactors,fullEval,Fin.succ_pred]

theorem touchIndex_eval (p : TouchSquare Q) (i : Fin 3) (x : RestCfg N (n+1)) :
    (touchIndex Q p i).eval (splitCfg x).2 = rotateFactor (Q p.val) x (selectedIndex Q p) i := by
  have hh : touchPosition Q p i = staplePosition (selectedIndex Q p) ((Q p.val).inv (selectedIndex Q p)) i := rfl
  unfold SignedLink.eval touchIndex rotateFactor squareFactors fullEval
  simp only [splitCfg,Fin.succ_pred,← hh]
  cases h : (Q p.val).inv (selectedIndex Q p) <;>
    cases hj : (Q p.val).inv (touchPosition Q p i) <;>
    simp [*]

theorem selectedFactor_eval (p : TouchSquare Q) (x : RestCfg N (n+1)) :
    (if (Q p.val).inv (selectedIndex Q p) then (squareFactors (Q p.val) x (selectedIndex Q p))⁻¹
      else squareFactors (Q p.val) x (selectedIndex Q p)) = x 0 := by
  cases h : (Q p.val).inv (selectedIndex Q p) <;>
    simp [h,squareFactors,fullEval,selectedIndex_spec Q p]

def allSquarePotential (J : ℝ) (x : RestCfg N (n+1)) : ℝ :=
  J * ∑ p, (1-normTrace (squareHol (Q p) x))

theorem squareModel_rest_trace (p : Fin (Fintype.card (AwaySquare Q))) (x : RestCfg N (n+1)) :
    normTrace ((squareModel N Q).restHol p (splitCfg x).2) =
      normTrace (squareHol (Q ((Fintype.equivFin (AwaySquare Q)).symm p).val) x) := by
  unfold LocalModel.restHol squareModel squareHol
  simp_rw [awayIndex_eval]

theorem squareModel_touch_trace (p : Fin (Fintype.card (TouchSquare Q))) (x : RestCfg N (n+1)) :
    normTrace ((squareModel N Q).stapleHol p (splitCfg x).2 * (splitCfg x).1) =
      normTrace (squareHol (Q ((Fintype.equivFin (TouchSquare Q)).symm p).val) x) := by
  let a := (Fintype.equivFin (TouchSquare Q)).symm p
  have heq : (squareModel N Q).stapleHol p (splitCfg x).2 * (splitCfg x).1 =
      normalizedHol (Q a.val) x (selectedIndex Q a) := by
    unfold LocalModel.stapleHol squareModel normalizedHol
    simp_rw [touchIndex_eval Q]
    rw [selectedFactor_eval Q]
    rfl
  rw [heq,normalizedHol_trace]

theorem squareModel_potential (J : ℝ) (x : RestCfg N (n+1)) :
    fullPotential (squareModel N Q) J x = allSquarePotential Q J x := by
  classical
  unfold fullPotential LocalModel.restPotential LocalModel.incPotential allSquarePotential
  simp_rw [squareModel_rest_trace Q,squareModel_touch_trace Q]
  rw [(Fintype.equivFin (AwaySquare Q)).symm.sum_comp (fun a => 1-normTrace (squareHol (Q a.val) x)),
    (Fintype.equivFin (TouchSquare Q)).symm.sum_comp (fun a => 1-normTrace (squareHol (Q a.val) x))]
  congr 1
  let prop (p : P) := ∀ j, (Q p).edge j ≠ 0
  have he : (fun p => ¬ prop p) = (fun p => ∃ j, (Q p).edge j=0) := by
    funext p
    dsimp [prop]
    simp
  have h := Fintype.sum_subtype_add_sum_subtype prop (fun p => 1-normTrace (squareHol (Q p) x))
  let e : TouchSquare Q ≃ {p : P // ¬ prop p} := Equiv.subtypeEquivProp he.symm
  have hs := e.sum_comp (fun a : {p : P // ¬ prop p} => 1-normTrace (squareHol (Q a.val) x))
  change Finset.sum Finset.univ (fun a : TouchSquare Q => 1-normTrace (squareHol (Q a.val) x)) = _ at hs
  rw [hs]
  exact h

end SUNRigidity
end YMMassGap
