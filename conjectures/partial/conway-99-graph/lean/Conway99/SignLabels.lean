module

public import Conway99.LabelRigidity

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f : V → ℚ} {x y z u v : V}

structure SignLabel (G : _root_.SimpleGraph V) (f : V → ℚ) : Prop where
  sign : ∀ x, f x = 1 ∨ f x = -1
  square : SquareProduct G f

def halfTurn (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ) (x : V) : ℚ :=
  f x * near G f x / 2

lemma SignLabel.sq (p : SignLabel G f) (x : V) : f x * f x = 1 := by
  rcases p.sign x with e|e <;> rw [e] <;> norm_num

lemma half_near (p : SignLabel G f) (x : V) : near G f x = 2 * f x * halfTurn G f x := by
  unfold halfTurn
  linear_combination -near G f x * p.sq x

lemma half_step (h : G.IsSRGWith 99 14 1 2) (p : SignLabel G f) (a : G.Adj x u) :
    halfTurn G f u = halfTurn G f x + f (mate h x u) * (f u - f x) / 2 := by
  have s := near_relation h p.square a
  unfold halfTurn
  linear_combination f x * f u * s / 2 - (f u * (near G f u - f x - f (mate h x u))) / 2 * p.sq x +
    (f x * (near G f x - f u - f (mate h x u))) / 2 * p.sq u

lemma pair_sum (h : G.IsSRGWith 99 14 1 2) (p : SignLabel G f) (x : V) :
    ∑ y ∈ G.neighborFinset x, f y * f (mate h x y) =
      4 * halfTurn G f x + 4 * (halfTurn G f x)^2 - 12 - 2 * f x * ∑ y, f y := by
  have s := far_identity h p.square x
  have a : ∑ y ∈ G.neighborFinset x, (f y)^2 = 14 := by
    have b (y : V) : (f y)^2 = 1 := by rw [_root_.sq]; exact p.sq y
    simp only [b,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,nsmul_eq_mul]
    norm_num
  rw [a,half_near p] at s
  linear_combination s + (2 + 4 * halfTurn G f x + 4 * (halfTurn G f x)^2) * p.sq x

lemma near_half (h : G.IsSRGWith 99 14 1 2) (p : SignLabel G f) (x : V) :
    near G (halfTurn G f) x = 2 * (halfTurn G f x)^2 + 15 * halfTurn G f x - 6 -
      f x * ∑ y, f y := by
  have a : near G (halfTurn G f) x = ∑ u ∈ G.neighborFinset x,
      (halfTurn G f x + (f u * f (mate h x u) - f x * f (mate h x u)) / 2) := by
    refine sum_congr rfl fun u m => ?_
    rw [half_step h p (show G.Adj x u by simpa using m)]
    ring
  rw [a,sum_add_distrib,← sum_div,sum_sub_distrib,← mul_sum,mate_near h f,pair_sum h p,half_near p,
    sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,nsmul_eq_mul]
  push_cast
  linear_combination -halfTurn G f x * p.sq x

lemma near_half_square (h : G.IsSRGWith 99 14 1 2) (p : SignLabel G f) (x : V) :
    near G (fun y => (halfTurn G f y)^2) x = 4 * (halfTurn G f x)^3 + 16 * (halfTurn G f x)^2 -
      13 * halfTurn G f x + 7 - 2 * f x * halfTurn G f x * ∑ y, f y := by
  have a : near G (fun y => (halfTurn G f y)^2) x = ∑ u ∈ G.neighborFinset x,
      ((halfTurn G f x)^2 + 1/2 + halfTurn G f x * (f u * f (mate h x u) - f x * f (mate h x u)) -
        f x * f u / 2) := by
    refine sum_congr rfl fun u m => ?_
    change (halfTurn G f u)^2 = _
    rw [half_step h p (show G.Adj x u by simpa using m)]
    linear_combination ((f u - f x)^2 / 4) * p.sq (mate h x u) + p.sq u / 4 + p.sq x / 4
  rw [a,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_div,← mul_sum,sum_sub_distrib,← mul_sum,
    mate_near h f,pair_sum h p]
  change _ - f x * near G f x / 2 = _
  rw [half_near p,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,
    nsmul_eq_mul]
  push_cast
  linear_combination (-2 * (halfTurn G f x)^2 - halfTurn G f x) * p.sq x

theorem half_cubic (h : G.IsSRGWith 99 14 1 2) (p : SignLabel G f) (x : V) :
    4 * (halfTurn G f x)^3 + 32 * (halfTurn G f x)^2 + 101 * halfTurn G f x -
      (3 * halfTurn G f x + 8) * (f x * ∑ y, f y) = ∑ y, halfTurn G f y + 83 := by
  have a := near_twice h (halfTurn G f) x
  have b : ∑ u ∈ G.neighborFinset x, near G (halfTurn G f) u =
      2 * near G (fun y => (halfTurn G f y)^2) x + 15 * near G (halfTurn G f) x - 84 -
        near G f x * ∑ y, f y := by
    simp only [near_half h p,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,nsmul_eq_mul]
    unfold near
    have c := near_half h p x
    unfold near at c
    rw [c]
    push_cast
    ring
  rw [b,near_half_square h p,near_half h p,half_near p] at a
  linear_combination a / 2

lemma half_integer (h : G.IsSRGWith 99 14 1 2) (p : SignLabel G f) (x : V) :
    ∃ n : ℤ, halfTurn G f x = n := by
  refine ⟨7 - ((G.neighborFinset x).filter fun y => f y ≠ f x).card,?_⟩
  have a : f x * near G f x = ∑ y ∈ G.neighborFinset x, ((1 : ℚ) - if f y ≠ f x then 2 else 0) := by
    unfold near
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rcases p.sign x with e|e <;> rcases p.sign y with g|g <;> rw [e,g] <;> norm_num
  unfold halfTurn
  rw [a,sum_sub_distrib,← sum_filter,sum_const,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x]
  simp only [nsmul_eq_mul]
  push_cast
  ring

lemma sign_total_ne (h : G.IsSRGWith 99 14 1 2) (p : SignLabel G f) : ∑ x, f x ≠ 0 := by
  intro z
  have a : ∑ x, f x = ∑ x, ((1 : ℚ) - if f x = -1 then 2 else 0) := by
    refine sum_congr rfl fun x _ => ?_
    rcases p.sign x with e|e <;> rw [e] <;> norm_num
  rw [z,sum_sub_distrib,← sum_filter,sum_const,sum_const,card_univ,h.card] at a
  simp only [nsmul_eq_mul] at a
  have b : (99 : ℚ) = 2 * (univ.filter fun x => f x = -1).card := by push_cast at a; linarith
  have c : 99 = 2 * (univ.filter fun x => f x = -1).card := by exact_mod_cast b
  omega

lemma mate_swap (h : G.IsSRGWith 99 14 1 2) (a : G.Adj x u) : mate h u x = mate h x u :=
  mate_eq h a.symm (mate_adj h a).2 (mate_adj h a).1

lemma pair_relation (h : G.IsSRGWith 99 14 1 2) (p : SignLabel G f) (a b : ℚ)
    (e : ∀ y, G.Adj x y → (1 + a * f y) * (1 + b * f (mate h x y)) = 0) :
    14 + (a + b) * (2 * f x * halfTurn G f x) + a * b * (4 * halfTurn G f x +
      4 * (halfTurn G f x)^2 - 12 - 2 * f x * ∑ y, f y) = 0 := by
  have s : ∑ y ∈ G.neighborFinset x, (1 + a * f y) * (1 + b * f (mate h x y)) = 0 :=
    sum_eq_zero fun y m => e y (by simpa using m)
  have t : ∑ y ∈ G.neighborFinset x, (1 + a * f y) * (1 + b * f (mate h x y)) =
      14 + (a + b) * near G f x + a * b * ∑ y ∈ G.neighborFinset x, f y * f (mate h x y) := by
    have k : ∑ y ∈ G.neighborFinset x, (1 + a * f y) * (1 + b * f (mate h x y)) =
        ∑ y ∈ G.neighborFinset x, (1 + a * f y + b * f (mate h x y) +
          a * b * (f y * f (mate h x y))) := sum_congr rfl fun _ _ => by ring
    rw [k,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
      mate_near h f,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,
      nsmul_eq_mul]
    unfold near
    push_cast
    ring
  rw [t,half_near p,pair_sum h p] at s
  exact s

lemma sign_split_shape (h : G.IsSRGWith 99 14 1 2) (p : SignLabel G f) (t : 0 < ∑ x, f x)
    (a : G.Adj x u) (i : f x = 1) (j : f u = -1) : ProductForm G 3 1 f := by
  let k := halfTurn G f
  have low {y w : V} (e : f y = -1) (g : f w = -1) : k y = k w := by
    have s := half_cubic h p y
    have r := half_cubic h p w
    rw [e] at s
    rw [g] at r
    have q : (k y - k w) * (4 * ((k y)^2 + k y * k w + (k w)^2) + 32 * (k y + k w) + 101 +
        3 * ∑ x, f x) = 0 := by linear_combination s - r
    refine sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right (ne_of_gt ?_))
    nlinarith [sq_nonneg (k y - k w),sq_nonneg (k y + k w + 16/3)]
  have step {y w : V} (b : G.Adj y w) (e : f y = 1) (g : f w = -1) : k y = k u + f (mate h y w) := by
    have s := half_step h p b
    rw [e,g] at s
    have r := low g j
    change k w = k y + _ at s
    linarith
  have first {y w : V} (b : G.Adj y w) (e : f y = 1) (g : f w = -1) (z : f (mate h y w) = 1) :
      ∑ x, f x = 2 * (k u + 1)^2 + 1 := by
    have s := step b e g
    have r := pair_relation (x := y) h p (-1) (-1) fun v c => by
      rcases p.sign v with l|l
      · rw [l]; norm_num
      have q := step c e l
      rw [show f (mate h y v) = 1 by linarith]
      norm_num
    change 14 + (-1 + -1) * (2 * f y * k y) + -1 * -1 * (4 * k y + 4 * (k y)^2 - 12 -
      2 * f y * ∑ y, f y) = 0 at r
    rw [e,s,z] at r
    linarith
  have second {y w : V} (b : G.Adj y w) (e : f y = 1) (g : f w = -1) (z : f (mate h y w) = -1) :
      ∑ x, f x = 2 * (k u - 1)^2 + 2 * (k u - 1) - 13 := by
    have s := step b e g
    have r := pair_relation (x := y) h p (-1) 1 fun v c => by
      rcases p.sign v with l|l
      · rw [l]; norm_num
      have q := step c e l
      rw [show f (mate h y v) = -1 by linarith]
      norm_num
    change 14 + (-1 + 1) * (2 * f y * k y) + -1 * 1 * (4 * k y + 4 * (k y)^2 - 12 -
      2 * f y * ∑ y, f y) = 0 at r
    rw [e,s,z] at r
    linarith
  obtain ⟨n,kn⟩ := half_integer h p u
  change k u = n at kn
  have apart (c : ∑ x, f x = 2 * (k u + 1)^2 + 1)
      (d : ∑ x, f x = 2 * (k u - 1)^2 + 2 * (k u - 1) - 13) : False := by
    rw [kn] at c d
    have e : (6 * n + 16 : ℚ) = 0 := by linarith
    have e' : 6 * n + 16 = 0 := by exact_mod_cast e
    omega
  have total : ∑ x, f x = 9 ∧ k u = 1 := by
    rcases p.sign (mate h x u) with z|z
    · have c := first a i j z
      have r := pair_relation (x := u) h p 1 (-1) fun v b => by
        rcases p.sign v with l|l
        · rcases p.sign (mate h u v) with m|m
          · rw [m]; norm_num
          have q := second b.symm l j (by rw [mate_swap h b]; exact m)
          exact (apart c q).elim
        rw [l]; norm_num
      change 14 + (1 + -1) * (2 * f u * k u) + 1 * -1 * (4 * k u + 4 * (k u)^2 - 12 -
        2 * f u * ∑ y, f y) = 0 at r
      rw [j] at r
      have q : (k u - 1) * (2 * k u + 5) = 0 := by linear_combination -r/4 + c/2
      rcases mul_eq_zero.mp q with q|q
      · have w : k u = 1 := sub_eq_zero.mp q
        rw [w] at c
        exact ⟨by linarith,w⟩
      rw [kn] at q
      have q' : 2 * n + 5 = 0 := by exact_mod_cast q
      omega
    exfalso
    have c := second a i j z
    have r := pair_relation (x := u) h p 1 1 fun v b => by
      rcases p.sign v with l|l
      · rcases p.sign (mate h u v) with m|m
        · have q := first b.symm l j (by rw [mate_swap h b]; exact m)
          exact (apart q c).elim
        rw [m]; norm_num
      rw [l]; norm_num
    change 14 + (1 + 1) * (2 * f u * k u) + 1 * 1 * (4 * k u + 4 * (k u)^2 - 12 -
      2 * f u * ∑ y, f y) = 0 at r
    rw [j] at r
    nlinarith [sq_nonneg (k u)]
  obtain ⟨tt,ku⟩ := total
  refine ⟨fun y => ?_,p.square⟩
  change near G f y = _
  rw [half_near p]
  change 2 * f y * k y = _
  rcases p.sign y with e|e
  · by_cases o : ∃ w, G.Adj y w ∧ f w = -1
    · obtain ⟨w,b,g⟩ := o
      have s := step b e g
      rcases p.sign (mate h y w) with z|z
      · rw [e,s,z,ku]; norm_num
      have q := second b e g z
      rw [tt,ku] at q
      norm_num at q
    exfalso
    push Not at o
    have s : near G f y = 14 := by
      unfold near
      rw [sum_congr rfl fun w m => (p.sign w).resolve_right (o w (by simpa using m)),sum_const,
        _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular y]
      norm_num
    have r : k y = 7 := by
      change f y * near G f y / 2 = 7
      rw [e,s]; norm_num
    have c := half_cubic h p y
    have d := half_cubic h p u
    change 4 * (k y)^3 + 32 * (k y)^2 + 101 * k y - (3 * k y + 8) * (f y * _) = _ at c
    change 4 * (k u)^3 + 32 * (k u)^2 + 101 * k u - (3 * k u + 8) * (f u * _) = _ at d
    rw [r,e,tt] at c
    rw [ku,j,tt] at d
    linarith
  rw [e,low e j,ku]
  norm_num

theorem sign_labels (h : G.IsSRGWith 99 14 1 2) (p : SignLabel G f) (x y : V) : f x = f y := by
  have main {g : V → ℚ} (p : SignLabel G g) (t : 0 < ∑ x, g x) {x y : V} (i : g x = 1)
      (j : g y = -1) : False := by
    have n : x ≠ y := by
      rintro rfl
      rw [i] at j
      norm_num at j
    by_cases a : G.Adj x y
    · exact sign_split_false h (sign_split_shape h p t a i j) p.sign
    obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,a⟩)
    rcases p.sign u with l|l
    · exact sign_split_false h (sign_split_shape h p t q.2.2.2.1 l j) p.sign
    exact sign_split_false h (sign_split_shape h p t q.2.2.1 i l) p.sign
  have neg : SignLabel G fun x => -f x := by
    refine ⟨fun x => ?_,fun x u y v q => ?_⟩
    · rcases p.sign x with e|e <;> rw [e] <;> norm_num
    change -f x * -f y = -f u * -f v
    rw [neg_mul_neg,neg_mul_neg]
    exact p.square q
  have both {x y : V} (i : f x = 1) (j : f y = -1) : False := by
    rcases lt_or_gt_of_ne (sign_total_ne h p) with t|t
    · refine main (x := y) (y := x) neg ?_ ?_ ?_
      · rw [sum_neg_distrib]; linarith
      · change -f y = 1; rw [j]; norm_num
      change -f x = -1
      rw [i]
    exact main p t i j
  rcases p.sign x with i|i <;> rcases p.sign y with j|j
  · rw [i,j]
  · exact (both i j).elim
  · exact (both j i).elim
  rw [i,j]

end Conway99.Correspondence
