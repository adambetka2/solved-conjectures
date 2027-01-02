module

public import Conway99.TurnedStars

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

variable (h : G.IsSRGWith 99 14 1 2)

local notation "H" => (once (G := G))
local notation "K" => (twice (G := G))
local notation "N" => (allStarts h)
local notation "S" => (starTurn h)

noncomputable def centeredSteps (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :=
  4 * twice a b - 21 * once a b + 6 * allStarts h a b

local notation "C" => (centeredSteps h)

lemma centered_dot (g : G.Dart → G.Dart → ℚ) :
    dartPair C g = 4 * dartPair K g - 21 * dartPair H g + 6 * dartPair N g := by
  simp only [dartPair,centeredSteps,add_mul,sub_mul,mul_assoc,sum_add_distrib,
    sum_sub_distrib,← mul_sum]

lemma centered_turns (g : G.Dart → G.Dart → ℚ) :
    turnPair h C g = 4 * turnPair h K g - 21 * turnPair h H g + 6 * turnPair h N g :=
  centered_dot h _

lemma centered_norm :
    dartPair C C ≤ 20952*1386 - 40*returnMass G + 64*bendMass h := by
  rw [centered_dot,dart_pair_comm K,dart_pair_comm H,dart_pair_comm N,centered_dot,centered_dot,
    centered_dot,dart_pair_comm N H,dart_pair_comm N K,dart_pair_comm K H,
    once_self h,start_twice h,once_all h,all_norm h]
  have k := third_energy h
  unfold returnMass at *
  linarith

lemma centered_cross :
    -288*returnMass G - 120*bendMass h ≤ turnPair h C C := by
  have v : turnPair h K H = bendMass h := bend_mass_right h
  rw [centered_turns,turn_pair_comm h K,turn_pair_comm h H,turn_pair_comm h N,
    centered_turns,centered_turns,centered_turns,turn_pair_comm h N H,turn_pair_comm h N K,
    turn_pair_comm h H K,once_off,once_all_turn,all_turn,v]
  linarith only [twice_turn h,twice_all_turn h]

lemma centered_stars :
    dartPair C S ≤ -240*1386 - 24*returnMass G - 8*bendMass h := by
  rw [centered_dot,vertex_once h,vertex_all]
  linarith only [vertex_twice h]

lemma centered_zero (p : a.fst = b.fst ∨ a.snd = b.fst) :
    centeredSteps h a b = 0 := by
  have e : once a b = 0 := by
    by_contra v
    have r := (star_once h v).2.1
    rcases p with p|p
    · rw [← p,(star_ends a).1] at r
      exact zero_ne_one r
    rw [← p,(star_ends a).2] at r
    exact zero_ne_one r
  have t := folded_start h p
  rw [folded_sub,e,mul_zero,sub_zero] at t
  have z : allStarts h a b = 0 := by
    have q (u : G.Dart) (v : u.fst = b.fst ∨ u.snd = b.fst ∨ tip h u = b.fst) :
        once u b = 0 := by
      by_contra n
      rcases once_ne n with i|i
      · rcases v with v|v|v
        · exact (square_iff.mp i).2.2.2.2.2.ne v.symm
        · exact (square_iff.mp i).2.1 v
        exact tip_separate h i.symm v.symm
      rcases v with v|v|v
      · exact (square_iff.mp i).1 v
      · exact (square_iff.mp i).2.2.2.1.ne v
      exact tip_clear h i.symm v.symm
    rw [allStarts,e,q (turn h a) (by
      rw [tip_turn]
      exact p.elim (fun f => .inr (.inr f)) (fun f => .inl f)),q (turn h (turn h a)) (by
      rw [tip_turn,turn_twice]
      exact p.elim (fun f => .inr (.inl f)) (fun f => .inr (.inr f)))]
    norm_num
  rw [centeredSteps,z,t,e]
  norm_num

lemma centered_flip (a b : G.Dart) : centeredSteps h a b.symm = centeredSteps h a b := by
  rw [centeredSteps,centeredSteps,once_flip,twice_flip,all_starts_flip]

lemma centered_diagonal (p : a = b ∨ a.symm = b) :
    removeMean (rotation h) (centeredSteps h a) b = 0 := by
  have u : a.fst = b.fst ∨ a.snd = b.fst := by
    rcases p with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  have v : a.fst = b.snd ∨ a.snd = b.snd := by
    rcases p with rfl|rfl
    · exact .inr rfl
    exact .inl rfl
  have e : centeredSteps h a (turn h (turn h b)) = 0 := by
    rw [← bend_twice,centered_flip]
    exact centered_zero h u
  change 2 * centeredSteps h a b - centeredSteps h a (turn h b) - centeredSteps h a (turn h (turn h b)) = 0
  rw [centered_zero h u,centered_zero h (b := turn h b) v,e]
  norm_num

noncomputable def turnedRow (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :=
  removeMean (rotation h) (centeredSteps h a) + starTurn h a + (20 : ℚ) • edgePulse h a

lemma turned_norm (a : G.Dart) :
    (∑ b, (turnedRow h a b)^2) =
      6 * (∑ b, C a b * C a b) - 3 * (∑ b, C a b * otherTurns h (C a) b) +
        6 * (∑ b, C a b * S a b) + 5904 := by
  let R := removeMean (rotation h) (C a)
  let x := starTurn h a
  let y := edgePulse h a
  have t : R ⬝ᵥ R =
      6 * (∑ b, C a b * C a b) - 3 * (∑ b, C a b * otherTurns h (C a) b) := by
    simpa only [dotProduct,sq] using turn_pair_self h (C a)
  have f : y ⬝ᵥ R = 0 := by
    have q (b : G.Dart) : R b + R (turn h b) + R (turn h (turn h b)) = 0 := by
      simp only [R,removeMean,show ∀ x, rotation h x = turn h x from fun _ => rfl,turn_thrice]
      ring
    rw [pulse_dot h a R q]
    unfold R
    rw [centered_diagonal h (Or.inl rfl),centered_diagonal h (Or.inr rfl)]
    norm_num
  have s : x ⬝ᵥ x = 2064 := by
    simpa only [dotProduct,← sq,x] using star_turn_norm h a
  have v : R ⬝ᵥ x = 3 * (∑ b, C a b * S a b) :=
    removeMean_dot (rotation h) (turn_thrice h) _ _ (star_turn_cycle h a)
  have g : y ⬝ᵥ x = -24 := by
    rw [pulse_dot h a x (star_turn_cycle h a)]
    unfold x
    rw [star_diagonal h (Or.inl rfl),star_diagonal h (Or.inr rfl)]
    norm_num
  have j : y ⬝ᵥ y = 12 := by
    rw [pulse_dot h a y (pulse_cycle h a)]
    unfold y
    rw [pulse_start,pulse_reverse]
    norm_num
  simp only [sq]
  change ((R + x + (20 : ℚ) • y) ⬝ᵥ (R + x + (20 : ℚ) • y)) = _
  simp only [dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm R y,dotProduct_comm x y,dotProduct_comm x R]
  linarith only [t,f,s,v,g,j]

lemma return_nonneg (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (p : G.IsSRGWith 99 14 1 2) : 0 ≤ returnMass G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (once_nonneg _ _) (twice_nonneg p _ _)

theorem turned_energy :
    (∑ a, ∑ b, (turnedRow h a b)^2) + 216*returnMass G ≤ 1386*146880 := by
  have e : (∑ a, ∑ b, (turnedRow h a b)^2) =
      6 * dartPair C C - 3 * turnPair h C C + 6 * dartPair C S + 1386*5904 := by
    simp only [turned_norm,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
      dart_count h,nsmul_eq_mul,Nat.cast_ofNat,dartPair,turnPair]
  linarith only [e,centered_norm h,centered_cross h,centered_stars h,turn_budget h]

end Conway99.Correspondence
