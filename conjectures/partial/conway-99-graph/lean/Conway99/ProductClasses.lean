module

public import Conway99.ProductNegative

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f g : V → ℚ} {r c : ℚ} {x y z u v : V}

lemma near_total (h : G.IsSRGWith 99 14 1 2) (g : V → ℚ) :
    ∑ x, near G g x = 14 * ∑ x, g x := by
  have a : ∑ x, near G g x = ∑ x, ∑ y, G.adjMatrix ℚ x y * g y := by
    refine sum_congr rfl fun x _ => ?_
    exact (_root_.SimpleGraph.adjMatrix_mulVec_apply _ _ _).symm
  have k (y : V) : ∑ x, G.adjMatrix ℚ x y = 14 := by
    have q := congrFun (congrFun (ones_adj_mul h) y) y
    simpa [Matrix.mul_apply,onesMatrix] using q
  rw [a,sum_comm]
  simp only [← sum_mul,k,mul_sum]

lemma nonzero_squares (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G (-4) 0 f) (n : f x ≠ 0)
    (m : f y ≠ 0) : (f y)^2 = (f x)^2 := by
  by_cases e : x = y
  · rw [e]
  by_cases a : G.Adj x y
  · exact equal_squares h p a n m
  obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨e,a⟩)
  have s := p.square q
  have k : f u ≠ 0 := left_ne_zero_of_mul (s ▸ mul_ne_zero n m)
  exact (equal_squares h p q.2.2.2.1 k m).trans (equal_squares h p q.2.2.1 n k)

lemma near_nonzero (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G (-4) 0 f) (n : f x ≠ 0) :
    near G (fun y => (f y)^2) x = 8 * (f x)^2 ∧
      near G (fun y => ((f y)^2)^2) x = 8 * (f x)^4 := by
  have a : ∀ y ∈ G.neighborFinset x, (f y)^2 + (f (mate h x y))^2 =
      (f x)^2 + (if f y = f x ∧ f (mate h x y) = f x then (f x)^2 else 0) ∧
      ((f y)^2)^2 + ((f (mate h x y))^2)^2 =
      (f x)^4 + if f y = f x ∧ f (mate h x y) = f x then (f x)^4 else 0 := by
    intro y m
    have b : G.Adj x y := by simpa using m
    have d := mate_adj h b
    split_ifs with q
    · rw [q.1,q.2]; constructor <;> ring
    have s := (product_triangle h p b d.1 d.2).resolve_left q
    have t : f y = 0 ∨ f (mate h x y) = 0 := by
      by_contra! t
      have i := nonzero_squares h p n t.1
      have j := nonzero_squares h p n t.2
      have k : f (mate h x y) = -f x - f y := by linarith
      rw [k] at j
      have l : f x * (f x + 2 * f y) = 0 := by linarith
      have o := (mul_eq_zero.mp l).resolve_left n
      have w : f x = -2 * f y := by linarith
      rw [w] at i
      exact t.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith))
    rcases t with t|t
    · have k : f (mate h x y) = -f x := by linarith
      rw [t,k]; constructor <;> ring
    have k : f y = -f x := by linarith
    rw [t,k]; constructor <;> ring
  have e (k : ℚ) : ∑ y ∈ G.neighborFinset x, (if f y = f x ∧ f (mate h x y) = f x then k else 0) =
      2 * k := by
    rw [← sum_filter,sum_const]
    change (levels h f x).card • _ = _
    rw [nonzero_level h p n,nsmul_eq_mul]
    norm_num
  have d : (G.neighborFinset x).card = 14 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]; exact h.regular x
  have s := sum_congr rfl fun y m => (a y m).1
  have t := sum_congr rfl fun y m => (a y m).2
  rw [sum_add_distrib,sum_add_distrib,e,sum_const,d,mate_near h (fun y => (f y)^2) x] at s
  rw [sum_add_distrib,sum_add_distrib,e,sum_const,d,mate_near h (fun y => ((f y)^2)^2) x] at t
  change near G _ x + _ = _ at s
  change near G _ x + _ = _ at t
  simp only [nsmul_eq_mul] at s t
  push_cast at s t
  constructor <;> linarith

lemma near_zero (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G (-4) 0 f) (n : f x ≠ 0)
    (z : f y = 0) : near G (fun w => (f w)^2) y ≤ 2 * (f x)^2 := by
  by_cases e : ∃ u ∈ G.neighborFinset y, f u ≠ 0
  · obtain ⟨u,m,k⟩ := e
    have a : G.Adj y u := by simpa using m
    have b := mate_adj h a
    have s : ∑ w ∈ ({u,mate h y u} : Finset V), (f w)^2 = near G (fun w => (f w)^2) y := by
      refine sum_subset ?_ ?_
      · intro w i
        rcases mem_insert.mp i with rfl|i
        · exact m
        rw [mem_singleton.mp i]
        simpa using b.1
      intro w i j
      have g : G.Adj y w := by simpa using i
      simp only [mem_insert,mem_singleton,not_or] at j
      obtain ⟨v,q⟩ := far_corner h a g (Ne.symm j.1) (apart h a b.1 b.2 g j.2)
      have o := p.square q
      rw [z,zero_mul] at o
      rw [(mul_eq_zero.mp o.symm).resolve_left k]
      norm_num
    rw [← s,sum_pair b.2.ne]
    have l (w : V) : (f w)^2 ≤ (f x)^2 := by
      by_cases i : f w = 0
      · rw [i]; nlinarith [sq_nonneg (f x)]
      exact (nonzero_squares h p n i).le
    linarith [l u,l (mate h y u)]
  push Not at e
  have s : near G (fun w => (f w)^2) y = 0 := sum_eq_zero fun u m => by rw [e u m]; norm_num
  rw [s]
  positivity

theorem negative_zero (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G (-4) 0 f) (x : V) :
    f x = 0 := by
  by_contra n
  have t := total_identity h p n
  obtain ⟨a,b⟩ := near_nonzero h p n
  rw [a,b] at t
  have q : 0 < (f x)^2 := by positivity
  have s : ∑ y, (f y)^2 = 36 * (f x)^2 := by
    apply mul_left_cancel₀ (show 2 * (f x)^2 ≠ 0 by positivity)
    linear_combination t
  have l : ∑ y, near G (fun w => (f w)^2) y ≤ ∑ y, (2 * (f x)^2 + 6 * (f y)^2) := by
    refine sum_le_sum fun y _ => ?_
    by_cases z : f y = 0
    · have k := near_zero h p n z
      rw [z]
      linarith
    rw [(near_nonzero h p z).1,nonzero_squares h p n z]
    linarith
  have k : ∑ y, (2 * (f x)^2 + 6 * (f y)^2) = 99 * (2 * (f x)^2) + 6 * ∑ y, (f y)^2 := by
    rw [sum_add_distrib,sum_const,card_univ,h.card,nsmul_eq_mul,mul_sum]
    push_cast
    rfl
  rw [near_total h,k,s] at l
  linarith

theorem product_negative (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G (-4) c f) :
    ∃ a, ∀ x, f x = a := by
  by_cases z : c = 0
  · subst z
    exact ⟨0,negative_zero h p⟩
  have q := p.scale c⁻¹
  rw [inv_mul_cancel₀ z] at q
  generalize e : (fun x => c⁻¹ * f x) = k at q
  have two (x : V) : k x ≠ 2 := by
    intro i
    obtain ⟨n,l,m⟩ := negative_level h q x
    have o : n ≤ 5 := by
      unfold negativeValues at m
      rw [i] at m
      norm_num at m
      omega
    obtain ⟨y,z,u,v,_,_,s,t,_,_,⟨w,a⟩,_⟩ := split_corners h q o l
    have pair {s t : V} (i : 2 + k s + k t = 1) : k s = -1/2 := by
      have hs := (negative_level h q s).choose_spec.2
      have ht := (negative_level h q t).choose_spec.2
      rcases hs with ⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩ <;>
        rcases ht with ⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩ <;>
        rw [j,l] at i <;> norm_num at i <;> exact j
    rw [i] at s t a
    rw [pair s,pair t] at a
    have hw := (negative_level h q w).choose_spec.2
    rcases hw with ⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩ <;> rw [j] at a <;> norm_num at a
  have all (x : V) : k x = 1/18 := by
    obtain ⟨n,l,m⟩ := negative_level h q x
    by_cases o : n ≤ 6
    · obtain ⟨y,z,_,_,_,s,_⟩ := split_triangle h q o l
      have hx := two x
      have hy := two y
      have hz := two z
      have my := (negative_level h q y).choose_spec.2
      have mz := (negative_level h q z).choose_spec.2
      exfalso
      rcases m with ⟨n,i⟩|⟨n,i⟩|⟨n,i⟩|⟨n,i⟩|⟨n,i⟩|⟨n,i⟩|⟨n,i⟩ <;>
        first
        | exact hx i
        | omega
        | (rcases my with ⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩ <;>
            first
            | exact hy j
            | (rcases mz with ⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩ <;>
                first
                | exact hz l
                | (rw [i,j,l] at s; norm_num at s)))
    unfold negativeValues at m
    rcases m with ⟨n,i⟩|⟨n,i⟩|⟨n,i⟩|⟨n,i⟩|⟨n,i⟩|⟨n,i⟩|⟨n,i⟩ <;> first | exact i | omega
  refine ⟨c * (1/18),fun x => ?_⟩
  have a := all x
  rw [← e] at a
  change c⁻¹ * f x = _ at a
  rw [← a,← mul_assoc,mul_inv_cancel₀ z,one_mul]

end Conway99.Correspondence
