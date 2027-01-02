module

public import Conway99.DefectProjection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G
local notation "U" => reduced G
local notation "B" => potential G
local notation "H" => halfLaplacian G
local notation "d" => impulse x y u v
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def fourthLoss (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ) : ℚ :=
  let Z := reflection G X
  let R := contactDefect G X
  (R * R).trace - (signProjection G R * signProjection G R).trace +
    657/2 - overlap G Z Z / 2

lemma fourth_loss_floor (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    881/2 - overlap G (reflection G d) (reflection G d) / 2 ≤ fourthLoss G d := by
  simp only [fourthLoss]
  linarith only [defect_close h q]

lemma fourth_loss_eq (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    fourthLoss G d = 187/4 * (T d * T d).trace + 9/4 * (U d * U d).trace -
      (U (U d) * U (U d)).trace - 935/2 := by
  simp only [fourthLoss]
  rw [defect_overlap h q,defect_projected_norm h (impulse_signs h q)]
  ring

lemma contact_factor (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    T (P X) = T X := by
  rw [contact_apply, (sign_proj h).map_id _ ((sign_proj h).map_mem X)]
  rfl

lemma contact_impulse_trace (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (T d * T d).trace = 16 * T (T (Matrix.single x y 1)) x y := by
  rw [contact_adjoint h,trace_impulse (contact_signs h _) q,← impulse_projection h q,
    map_smul,map_smul,contact_factor h, Matrix.smul_apply, smul_eq_mul]
  ring

lemma reduced_impulse_trace (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (U d * U d).trace = 16 * U (U (Matrix.single x y 1)) x y := by
  rw [reduced_adjoint h (impulse_signs h q) (reduced_signs h _),trace_impulse (reduced_signs h _) q,
    ← impulse_projection h q,map_smul,map_smul,reduced_factor h,Matrix.smul_apply,smul_eq_mul]
  ring

lemma fourth_impulse_trace (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (U (U d) * U (U d)).trace = 16 * U (U (U (U (Matrix.single x y 1)))) x y := by
  rw [reduced_adjoint h (reduced_signs h _) (reduced_signs h _),
    reduced_adjoint h (impulse_signs h q) (reduced_signs h _),
    trace_impulse (reduced_signs h _) q,← impulse_projection h q,
    map_smul,map_smul,map_smul,map_smul,reduced_factor h,Matrix.smul_apply,smul_eq_mul]
  ring

lemma Opposed.out (p : Opposed G X) (m : y ∉ Diagonal.across G x) : X x y = 0 := by
  by_cases n : x = y
  · subst y; exact p.diag _
  exact p.edge (by_contra fun t => m (Diagonal.mem_across.mpr ⟨n,t⟩))

theorem fourth_trace_of_loss (h : G.IsSRGWith 99 14 1 2) (z : ℚ)
    (b : ∀ ⦃x u y v⦄, circuit G x u y v → z ≤ fourthLoss G (impulse x y u v)) :
    tr (U ∘ₗ U ∘ₗ U ∘ₗ U) ≤ 49 * tr (U ∘ₗ U) - 2079/4 * z := by
  let S := (U ∘ₗ U ∘ₗ U ∘ₗ U) - (187/4 : ℚ) • (T ∘ₗ T) - (9/4 : ℚ) • (U ∘ₗ U)
  have f (X : Matrix V V ℚ) : Opposed G (S X) := by
    refine (signs G).sub_mem ((signs G).sub_mem (reduced_signs h _) ?_) ?_
    · exact (signs G).smul_mem _ (contact_signs h _)
    · exact (signs G).smul_mem _ (reduced_signs h _)
  have g : tr S ≤ 8316 * ((-z-935/2)/16) := by
    apply trace_across_le h _ (fun X _ _ => (f X).out)
    intro x y m
    obtain ⟨u,v,q⟩ := circuit_of_across h m
    have t := b q
    rw [fourth_loss_eq h q,contact_impulse_trace h q,reduced_impulse_trace h q,
      fourth_impulse_trace h q] at t
    simp only [S,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul]
    linarith only [t]
  simp only [S,map_sub,map_smul,smul_eq_mul,(removed_moments h).1] at g
  linarith only [g]

end Conway99.Correspondence
