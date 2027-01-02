module

public import Conway99.SquareLabels
public import Mathlib.Data.Complex.BigOperators

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f : V → ℂ} {x y z u v : V}

structure UnitLabel (G : _root_.SimpleGraph V) (f : V → ℂ) : Prop where
  unit : ∀ x, star (f x) * f x = 1
  square : ∀ ⦃x u y v⦄, circuit G x u y v → f x * f y = f u * f v

def around (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℂ) (x : V) : ℂ :=
  ∑ y ∈ G.neighborFinset x, f y

def turnValue (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℂ) (x : V) : ℂ :=
  star (f x) * around G f x

lemma around_edge (h : G.IsSRGWith 99 14 1 2) (p : UnitLabel G f) (a : G.Adj x u) :
    f x * (around G f u - f x - f (mate h x u)) =
      f u * (around G f x - f u - f (mate h x u)) := by
  let b : G.Dart := ⟨(x,u),a⟩
  have s : ∑ d ∈ (parallel G).neighborFinset b, f b.fst * f d.snd =
      ∑ d ∈ (parallel G).neighborFinset b, f b.snd * f d.fst := by
    refine sum_congr rfl fun d m => ?_
    exact p.square (square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))
  have t := exterior_label h b.symm f
  rw [tip_flip] at t
  rw [← mul_sum,← mul_sum,parallel_sum h (tip_left h b) (tip_right h b) f,
    parallel_sum_snd h (tip_left h b) (tip_right h b) f,exterior_label] at s
  change f x * _ = _ at s
  change (∑ x ∈ exterior G b.snd b.fst (tip h b), f x) = around G f u - f x - f (mate h x u) at t
  rw [t] at s
  exact s

lemma around_mate (h : G.IsSRGWith 99 14 1 2) (f : V → ℂ) (x : V) :
    ∑ y ∈ G.neighborFinset x, f (mate h x y) = around G f x := by
  refine sum_nbij' (fun y => mate h x y) (fun y => mate h x y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun y a => by simpa using (mate_adj h (by simpa using a)).1
  · exact fun y a => by simpa using (mate_adj h (by simpa using a)).1
  all_goals
    intro y a
    have b : G.Adj x y := by simpa using a
    exact mate_eq h (mate_adj h b).1 b (mate_adj h b).2.symm

lemma around_far (h : G.IsSRGWith 99 14 1 2) (p : UnitLabel G f) (x : V) :
    2 * f x * ∑ y, f y = 2 * (f x)^2 + 2 * f x * around G f x + (around G f x)^2 -
      ∑ y ∈ G.neighborFinset x, (f y)^2 - ∑ y ∈ G.neighborFinset x, f y * f (mate h x y) := by
  have s := sum_congr (s₁ := G.neighborFinset x) rfl fun u m =>
    around_edge h p (show G.Adj x u by simpa using m)
  have t := label_twice h f x
  change ∑ u ∈ G.neighborFinset x, around G f u = 12 • f x - around G f x + 2 • ∑ y, f y at t
  simp only [mul_sub,sum_sub_distrib,← mul_sum,t,around_mate h,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,nsmul_eq_mul,← sum_mul] at s
  rw [h.regular x] at s
  change _ = around G f x * around G f x - _ - _ at s
  simp only [← sq] at s
  push_cast at s
  linear_combination s

lemma around_swap (h : G.IsSRGWith 99 14 1 2) (f g : V → ℂ) :
    ∑ x, g x * around G f x = ∑ x, around G g x * f x := by
  have a (g f : V → ℂ) : ∑ x, g x * around G f x = ∑ x, ∑ y, if G.Adj x y then g x * f y else 0 := by
    refine sum_congr rfl fun x _ => ?_
    rw [around,mul_sum,← sum_filter,_root_.SimpleGraph.neighborFinset_eq_filter]
  rw [a,sum_comm]
  simp only [mul_comm (around G g _)]
  rw [a]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [_root_.SimpleGraph.adj_comm _ y x,mul_comm (g y)]

lemma around_star (f : V → ℂ) (x : V) : around G (fun y => star (f y)) x = star (around G f x) := by
  rw [around,around,star_sum]

lemma around_norm (h : G.IsSRGWith 99 14 1 2) (p : UnitLabel G f) :
    ∑ x, star (around G f x) * around G f x =
      1188 - ∑ x, turnValue G f x + 2 * (star (∑ x, f x) * ∑ x, f x) := by
  have a : ∑ x, star (around G f x) * around G f x = ∑ x, star (f x) * around G (around G f) x := by
    symm
    rw [around_swap h (around G f) (fun x => star (f x))]
    simp only [around_star]
  rw [a]
  have t (x : V) : star (f x) * around G (around G f) x =
      12 - turnValue G f x + 2 * star (f x) * ∑ y, f y := by
    have k := label_twice h f x
    change around G (around G f) x = 12 • f x - around G f x + 2 • ∑ y, f y at k
    rw [k,turnValue]
    simp only [nsmul_eq_mul]
    push_cast
    linear_combination 12 * p.unit x
  simp only [t,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,h.card,← sum_mul,← mul_sum,
    star_sum,nsmul_eq_mul]
  push_cast
  ring

noncomputable def edgeCharge (h : G.IsSRGWith 99 14 1 2) (f : V → ℂ) (b : G.Dart) : ℂ :=
  1 + star (f b.fst) * f b.snd - (star (f b.fst) * f b.snd)^2 -
    (star (f b.fst))^2 * (f b.snd * f (tip h b))

omit [DecidableEq V] in
lemma dart_sum (g : V → V → ℂ) :
    (∑ b : G.Dart, g b.fst b.snd) = ∑ x, ∑ y ∈ G.neighborFinset x, g x y := by
  let e : (Σ i, G.neighborSet i) ≃ G.Dart :=
    { toFun := fun s => ⟨(s.fst,s.snd),s.snd.property⟩
      invFun := fun t => ⟨t.fst,t.snd,t.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e (fun b => g b.fst b.snd),Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  exact (Finset.sum_subtype (p := fun j => j ∈ G.neighborSet i)
    (G.neighborFinset i) (fun j => by simp) (g i)).symm

lemma charge_total (h : G.IsSRGWith 99 14 1 2) (p : UnitLabel G f) :
    ∑ x, (star (turnValue G f x) * turnValue G f x - (turnValue G f x)^2) =
      ∑ b, edgeCharge h f b := by
  have n (x : V) : f x * star (f x) = 1 := by rw [mul_comm]; exact p.unit x
  have a (x : V) : (turnValue G f x)^2 = 2 * star (f x) * ∑ y, f y - 2 - 2 * turnValue G f x +
      ∑ y ∈ G.neighborFinset x, (star (f x) * f y)^2 +
      ∑ y ∈ G.neighborFinset x, (star (f x))^2 * (f y * f (mate h x y)) := by
    have s := around_far h p x
    simp only [mul_pow,← mul_sum]
    unfold turnValue
    linear_combination (star (f x))^2 * (-s) - (2 * star (f x) * f x + 2 -
      2 * star (f x) * ∑ y, f y + 2 * star (f x) * around G f x) * p.unit x
  have b (x : V) : star (turnValue G f x) * turnValue G f x =
      star (around G f x) * around G f x := by
    unfold turnValue
    rw [star_mul',star_star]
    linear_combination (star (around G f x) * around G f x) * p.unit x
  have c : ∑ b, edgeCharge h f b = ∑ x, (14 + turnValue G f x -
      ∑ y ∈ G.neighborFinset x, (star (f x) * f y)^2 -
      ∑ y ∈ G.neighborFinset x, (star (f x))^2 * (f y * f (mate h x y))) := by
    change ∑ b : G.Dart, (1 + star (f b.fst) * f b.snd - (star (f b.fst) * f b.snd)^2 -
      (star (f b.fst))^2 * (f b.snd * f (mate h b.fst b.snd))) = _
    rw [dart_sum fun x y => 1 + star (f x) * f y - (star (f x) * f y)^2 -
      (star (f x))^2 * (f y * f (mate h x y))]
    refine sum_congr rfl fun x _ => ?_
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,turnValue,around,mul_sum,
      nsmul_eq_mul]
    push_cast
    ring
  rw [c]
  simp only [sum_sub_distrib,sum_add_distrib,a,b,around_norm h p,sum_const,card_univ,h.card,
    nsmul_eq_mul,← sum_mul,← mul_sum,star_sum]
  push_cast
  ring

def side (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℂ) (x : V) : ℝ :=
  (turnValue G f x).im

lemma side_total (h : G.IsSRGWith 99 14 1 2) (f : V → ℂ) : ∑ x, side G f x = 0 := by
  have a : ∑ x, star (turnValue G f x) = ∑ x, turnValue G f x := by
    unfold turnValue
    simp only [star_mul',star_star]
    rw [around_swap h f (fun x => star (f x))]
    refine sum_congr rfl fun x _ => ?_
    rw [around_star,mul_comm]
  have b := congrArg Complex.im a
  rw [Complex.im_sum,Complex.im_sum] at b
  simp only [Complex.star_def,Complex.conj_im,sum_neg_distrib] at b
  unfold side
  linarith

lemma side_square (h : G.IsSRGWith 99 14 1 2) (p : UnitLabel G f) :
    2 * ∑ x, (side G f x)^2 = ∑ b, (edgeCharge h f b).re := by
  have t := congrArg Complex.re (charge_total h p)
  rw [Complex.re_sum,Complex.re_sum] at t
  rw [← t,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [side,Complex.star_def,Complex.sub_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,sq]
  ring

lemma side_step (h : G.IsSRGWith 99 14 1 2) (p : UnitLabel G f) (b : G.Dart) :
    side G f b.snd - side G f b.fst =
      (star (f b.snd) * f b.fst + star (f b.snd) * f (tip h b) - star (f b.fst) * f b.snd -
        star (f b.fst) * f (tip h b)).im := by
  have s := around_edge h p b.adj
  have e : turnValue G f b.snd - turnValue G f b.fst =
      star (f b.snd) * f b.fst + star (f b.snd) * f (tip h b) - star (f b.fst) * f b.snd -
        star (f b.fst) * f (tip h b) := by
    unfold turnValue tip
    linear_combination star (f b.fst) * star (f b.snd) * s -
      star (f b.snd) * (around G f b.snd - f b.fst - f (mate h b.fst b.snd)) * p.unit b.fst +
      star (f b.fst) * (around G f b.fst - f b.snd - f (mate h b.fst b.snd)) * p.unit b.snd
  rw [← e,Complex.sub_im]
  rfl

lemma side_gap (h : G.IsSRGWith 99 14 1 2) {s : V → ℝ} (z : ∑ x, s x = 0) :
    22 * ∑ x, (s x)^2 ≤ ∑ b : G.Dart, (s b.snd - s b.fst)^2 := by
  let S (x : V) := ∑ y ∈ G.neighborFinset x, s y
  have w (g : V → ℝ) : ∑ x, ∑ y ∈ G.neighborFinset x, g y = 14 * ∑ x, g x := by
    have a : ∑ x, ∑ y ∈ G.neighborFinset x, g y = ∑ x, ∑ y, if G.Adj x y then g y else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter,_root_.SimpleGraph.neighborFinset_eq_filter]
    rw [a,sum_comm,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_filter,sum_const]
    have b : (univ.filter fun x => G.Adj x y) = G.neighborFinset y := by
      ext x; simp [_root_.SimpleGraph.adj_comm]
    rw [b,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular y,nsmul_eq_mul]
    norm_num
  have q : ∑ x, (S x)^2 = 12 * ∑ x, (s x)^2 - ∑ x, s x * S x := by
    have a : ∑ x, (S x)^2 = ∑ x, s x * ∑ y ∈ G.neighborFinset x, S y := by
      have b (g k : V → ℝ) : ∑ x, g x * ∑ y ∈ G.neighborFinset x, k y =
          ∑ x, ∑ y, if G.Adj x y then g x * k y else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum,← sum_filter,_root_.SimpleGraph.neighborFinset_eq_filter]
      simp only [sq]
      change ∑ x, S x * ∑ y ∈ G.neighborFinset x, s y = _
      rw [b,b,sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [_root_.SimpleGraph.adj_comm _ y x,mul_comm (S y)]
    rw [a]
    have b (x : V) : ∑ y ∈ G.neighborFinset x, S y = 12 * s x - S x := by
      have k := label_twice h s x
      rw [z,smul_zero,add_zero] at k
      change ∑ y ∈ G.neighborFinset x, S y = 12 • s x - S x at k
      rw [k,nsmul_eq_mul]
      norm_num
    simp only [b,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have d : ∑ b : G.Dart, (s b.snd - s b.fst)^2 =
      28 * ∑ x, (s x)^2 - 2 * ∑ x, s x * S x := by
    let e : (Σ i, G.neighborSet i) ≃ G.Dart :=
      { toFun := fun s => ⟨(s.fst,s.snd),s.snd.property⟩
        invFun := fun t => ⟨t.fst,t.snd,t.adj⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have a : ∑ b : G.Dart, (s b.snd - s b.fst)^2 =
        ∑ x, ∑ y ∈ G.neighborFinset x, (s y - s x)^2 := by
      rw [← Equiv.sum_comp e (fun b => (s b.snd - s b.fst)^2),Fintype.sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      exact (Finset.sum_subtype (p := fun j => j ∈ G.neighborSet i)
        (G.neighborFinset i) (fun j => by simp) (fun j => (s j - s i)^2)).symm
    have b (x : V) : ∑ y ∈ G.neighborFinset x, (s y - s x)^2 =
        ∑ y ∈ G.neighborFinset x, (s y)^2 - 2 * (s x * S x) + 14 * (s x)^2 := by
      simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,
        _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,nsmul_eq_mul]
      rw [show s x * S x = ∑ y ∈ G.neighborFinset x, s x * s y from mul_sum _ _ _,mul_sum]
      push_cast
      congr 2
      exact sum_congr rfl fun _ _ => by ring
    rw [a]
    simp only [b,sum_add_distrib,sum_sub_distrib,← mul_sum,w fun y => (s y)^2]
    ring
  have n : 0 ≤ ∑ x, (S x - 3 * s x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have o : ∑ x, (S x - 3 * s x)^2 = ∑ x, (S x)^2 - 6 * ∑ x, s x * S x + 9 * ∑ x, (s x)^2 := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [o,q] at n
  rw [d]
  linarith

end Conway99.Correspondence
