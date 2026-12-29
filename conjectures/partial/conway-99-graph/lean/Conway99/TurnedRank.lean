module

public import Conway99.TurnedEnergy
public import Conway99.MomentCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

lemma centered_eigen (h : G.IsSRGWith 99 14 1 2) (w : G.Dart → ℚ) (s : ∀ a, w a.symm = w a)
    (e : (parallel G).adjMatrix ℚ *ᵥ w = (-11 : ℚ) • w)
    (z : ∀ a, w a + w (turn h a) + w (turn h (turn h a)) = 0) (a : G.Dart) :
    centeredSteps h a ⬝ᵥ w = 1334 * w a := by
  have f (d : G.Dart) : ∑ b, once d b * w b = -22 * w d := by
    rw [once_dots _ _ s,← _root_.SimpleGraph.adjMatrix_mulVec_apply,e]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have g : (∑ b, twice a b * w b) = 218 * w a := by
    rw [twice_dots _ _ s]
    change 2 * (twoSteps G *ᵥ w) a = _
    rw [steps_eigen w e,Pi.smul_apply,smul_eq_mul]
    ring
  have k : (∑ b, allStarts h a b * w b) = 0 := by
    simp only [allStarts,add_mul,sum_add_distrib,f]
    linarith only [z a]
  simp only [dotProduct,centeredSteps,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,g,f,k]
  ring

lemma edge_injection (h : G.IsSRGWith 99 14 1 2) :
    Function.Injective ((onDarts G).domRestrict (edgeKernel G)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w e
  apply Subtype.ext
  ext x y
  by_cases q : x = y
  · subst y
    exact (edge_diagonal h w.property x).1
  by_cases r : G.Adj x y
  · exact congrFun e ⟨(x,y),r⟩
  exact w.property.1.2 q r

theorem turned_kernel_test (h : G.IsSRGWith 99 14 1 2) :
    4122^2 * (Module.finrank ℚ (edgeKernel G) : ℚ) + 216*returnMass G ≤ 1386*146880 := by
  let f := (onDarts G).domRestrict (edgeKernel G)
  let B : Matrix G.Dart G.Dart ℚ := Matrix.of (turnedRow h)
  have v (w : edgeKernel G) : B *ᵥ f w = (4122 : ℚ) • f w := by
    have d (a : G.Dart) : f w a.symm = f w a :=
      Matrix.IsSymm.apply w.property.1.1 a.fst a.snd
    funext a
    have t := centered_eigen h (f w) d (edge_action h w.property) (edge_turn h w.property) a
    have s : starTurn h a ⬝ᵥ f w = 0 := star_turn_dot h w.property a
    change turnedRow h a ⬝ᵥ f w = 4122 * f w a
    rw [turnedRow,add_dotProduct,add_dotProduct,smul_dotProduct,
      removeMean_dot (rotation h) (turn_thrice h) (centeredSteps h a) (f w) (edge_turn h w.property),
      pulse_dot h a (f w) (edge_turn h w.property),t,s,d,smul_eq_mul]
    ring
  exact (add_le_add_left (multiplicity_bound B 4122 f (edge_injection h) v) _).trans
    (turned_energy h)

theorem turned_kernel (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (edgeKernel G) ≤ 11 := by
  by_contra! p
  have q : (12 : ℚ) ≤ Module.finrank ℚ (edgeKernel G) := by exact_mod_cast p
  linarith only [q, return_nonneg G h,turned_kernel_test h]

theorem turned_bounds (h : G.IsSRGWith 99 14 1 2) :
    45 + Module.finrank ℚ (silent G) ≤ Module.finrank ℚ (balancedSpace G) ∧
    Module.finrank ℚ (balancedSpace G) ≤ 878 + Module.finrank ℚ (silent G) ∧
    Module.finrank ℚ (balancedSpace G) ≤ 889 ∧
    287 ≤ Module.finrank ℚ (squareSpace G) ∧ Module.finrank ℚ (squareSpace G) ≤ 1120 := by
  have t := (fourth_bounds h).1
  have b := boundary_kernel h
  have k := turned_kernel h
  have l := square_lower h
  have q := dimension_sum h
  unfold silent at l t ⊢
  omega

theorem turned_primitive (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    56 ≤ Module.finrank ℚ (primitive c) ∧ Module.finrank ℚ (primitive c) ≤ 889 := by
  have s := primitive_exact h c
  have u := turned_bounds h
  omega

end Conway99.Correspondence
