module

public import Conway99.BalancedDiagonal
public import Conway99.SquareExcess

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

def SeventyBalanced : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → 70 ≤ Module.finrank ℚ (balancedSpace G)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ}

noncomputable def surplusRow (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :=
  (3 : ℚ) • removeMean (rotation h) (folded G a) + starTurn h a + (15 : ℚ) • edgePulse h a

set_option maxHeartbeats 600000 in
lemma surplus_energy (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    ∑ b, (surplusRow h a b)^2 ≤ 75756 := by
  let R := removeMean (rotation h) (folded G a)
  let S := starTurn h a
  let E := edgePulse h a
  have r : R ⬝ᵥ R ≤ 6 * (1296 + 4 * cornerCount h a) := by
    simp only [dotProduct,← sq,R,removeMean_sq (rotation h) (turn_thrice h),
      show ∀ x, rotation h x = turn h x from fun _ => rfl]
    linarith [folded_sq h a,folded_turn h a]
  have s : S ⬝ᵥ S = 2064 := by
    simpa only [dotProduct,← sq,S] using star_turn_norm h a
  have v : R ⬝ᵥ S ≤ 3 * (-144 - 2 * cornerCount h a) := by
    unfold R S
    rw [removeMean_dot (rotation h) (turn_thrice h) _ _ (star_turn_cycle h a)]
    exact mul_le_mul_of_nonneg_left (folded_star h a) (by norm_num)
  have f : E ⬝ᵥ R = 0 := by
    have c (b : G.Dart) : R b + R (turn h b) + R (turn h (turn h b)) = 0 := by
      simp only [R,removeMean,show ∀ x, rotation h x = turn h x from fun _ => rfl,turn_thrice]
      ring
    rw [pulse_dot h a R c]
    unfold R
    rw [folded_diagonal h (Or.inl rfl),folded_diagonal h (Or.inr rfl)]
    norm_num
  have g : E ⬝ᵥ S = -24 := by
    rw [pulse_dot h a S (star_turn_cycle h a)]
    unfold S
    rw [star_diagonal h (Or.inl rfl),star_diagonal h (Or.inr rfl)]
    norm_num
  have j : E ⬝ᵥ E = 12 := by
    rw [pulse_dot h a E (pulse_cycle h a)]
    unfold E
    rw [pulse_start,pulse_reverse]
    norm_num
  change (∑ b, ((3 : ℚ) • R + S + (15 : ℚ) • E : G.Dart → ℚ) b ^ 2) ≤ 75756
  simp only [sq]
  change ((3 : ℚ) • R + S + (15 : ℚ) • E) ⬝ᵥ ((3 : ℚ) • R + S + (15 : ℚ) • E) ≤ 75756
  simp only [dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm R E,dotProduct_comm S E,dotProduct_comm S R]
  have c : cornerCount h a ≤ 24 := bent_sum h a
  linarith

theorem surplus_kernel (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (edgeKernel G) ≤ 12 := by
  let f := (onDarts G).domRestrict (edgeKernel G)
  have i : Function.Injective f := by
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
  let B : Matrix G.Dart G.Dart ℚ := Matrix.of (surplusRow h)
  have u (w : edgeKernel G) : B *ᵥ f w = (2844 : ℚ) • f w := by
    have d (a : G.Dart) : f w a.symm = f w a :=
      Matrix.IsSymm.apply w.property.1.1 a.fst a.snd
    have e := folded_action (f w) d (edge_action h w.property)
    funext a
    have t : folded G a ⬝ᵥ f w = 306 * f w a := congrFun e a
    have s : starTurn h a ⬝ᵥ f w = 0 := star_turn_dot h w.property a
    change surplusRow h a ⬝ᵥ f w = 2844 * f w a
    rw [surplusRow,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
      removeMean_dot (rotation h) (turn_thrice h) (folded G a) (f w) (edge_turn h w.property),
      pulse_dot h a (f w) (edge_turn h w.property),t,s,d]
    simp only [smul_eq_mul]
    ring
  have t := (multiplicity_bound B 2844 f i u).trans
    (sum_le_sum (s := univ) (fun a _ => surplus_energy h a))
  rw [sum_const,card_univ,dart_count h,nsmul_eq_mul] at t
  by_contra! p
  have q : (13 : ℚ) ≤ Module.finrank ℚ (edgeKernel G) := by exact_mod_cast p
  norm_num at t
  linarith

theorem surplus_lower (h : G.IsSRGWith 99 14 1 2) :
    43 + Module.finrank ℚ (silent G) ≤ Module.finrank ℚ (balancedSpace G) := by
  have a := square_lower h
  have d := dimension_sum h
  have s := surplus_kernel h
  omega

end Conway99.Correspondence
