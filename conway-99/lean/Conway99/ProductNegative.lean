module

public import Conway99.ProductMagnitude

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f g : V → ℚ} {x y z u v : V}

lemma nonzero_level (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G (-4) 0 f) (n : f x ≠ 0) :
    (levels h f x).card = 2 := by
  obtain ⟨k,_,e,q⟩ := level_count h p x
  rw [mul_zero,mul_eq_zero] at q
  have t : (3 * k : ℚ) = 3 := by linarith [q.resolve_right n]
  have s : 3 * k = 3 := by exact_mod_cast t
  omega

lemma fourth_sum (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G (-4) 0 f) (n : f x ≠ 0) :
    ∑ y ∈ G.neighborFinset x, (f y)^2 * (f (mate h x y))^2 =
      10 * (f x)^4 - 2 * (f x)^2 * near G (fun y => (f y)^2) x +
        near G (fun y => ((f y)^2)^2) x := by
  have a : ∑ y ∈ G.neighborFinset x, (f y)^2 * (f (mate h x y))^2 =
      ∑ y ∈ G.neighborFinset x, (((f x)^4 - 2 * (f x)^2 * ((f y)^2 + (f (mate h x y))^2) +
        (((f y)^2)^2 + ((f (mate h x y))^2)^2)) / 2 +
          if f y = f x ∧ f (mate h x y) = f x then 3/2 * (f x)^4 else 0) := by
    refine sum_congr rfl fun y m => ?_
    have b : G.Adj x y := by simpa using m
    split_ifs with q
    · rw [q.1,q.2]; ring
    have s := (product_triangle h p b (mate_adj h b).1 (mate_adj h b).2).resolve_left q
    have k : f (mate h x y) = -f x - f y := by linarith
    rw [k]
    ring
  have b := mate_near h (fun y => (f y)^2) x
  have c := mate_near h (fun y => ((f y)^2)^2) x
  have d : (G.neighborFinset x).card = 14 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]; exact h.regular x
  have e : ∑ y ∈ G.neighborFinset x, (if f y = f x ∧ f (mate h x y) = f x then 3/2 * (f x)^4 else 0) =
      3 * (f x)^4 := by
    rw [← sum_filter,sum_const]
    change (levels h f x).card • _ = _
    rw [nonzero_level h p n,nsmul_eq_mul]
    push_cast
    ring
  rw [a,sum_add_distrib,e,← sum_div]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,b,c,sum_const,d,nsmul_eq_mul]
  change (_ - 2 * (f x)^2 * (near G (fun y => (f y)^2) x + _) +
    (near G (fun y => ((f y)^2)^2) x + _))/2 + _ = _
  push_cast
  ring

lemma total_identity (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G (-4) 0 f) (n : f x ≠ 0) :
    2 * (f x)^2 * ∑ y, (f y)^2 = -8 * (f x)^4 +
      4 * (f x)^2 * near G (fun y => (f y)^2) x + (near G (fun y => (f y)^2) x)^2 -
        2 * near G (fun y => ((f y)^2)^2) x := by
  have a := far_identity h (product_square (g := f) p.square) x
  rw [fourth_sum h p n] at a
  change _ = _ - near G (fun y => ((f y)^2)^2) x - _ at a
  linarith

lemma other_positive (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G (-4) 0 f) (n : f x ≠ 0)
    (a : G.Adj x u) (q : ¬(f u = f x ∧ f (mate h x u) = f x)) :
    0 < (near G (fun y => (f y)^2) x - (f u)^2 - (f (mate h x u))^2)^2 -
      (near G (fun y => ((f y)^2)^2) x - (f u)^4 - (f (mate h x u))^4) -
      (∑ y ∈ G.neighborFinset x, (f y)^2 * (f (mate h x y))^2 -
        2 * (f u)^2 * (f (mate h x u))^2) := by
  let z := mate h x u
  let R := ((G.neighborFinset x).erase u).erase z
  have b := mate_adj h a
  have mu : u ∈ G.neighborFinset x := by simpa using a
  have mz : z ∈ (G.neighborFinset x).erase u := mem_erase.mpr ⟨b.2.ne.symm,by simpa using b.1⟩
  have mm : mate h x z = u := mate_eq h b.1 a b.2.symm
  have cut (k : V → ℚ) : ∑ y ∈ R, k y = ∑ y ∈ G.neighborFinset x, k y - k u - k z := by
    linarith only [sum_erase_add _ k mu,sum_erase_add _ k mz]
  let N := ∑ y ∈ R, (f y)^2
  have e : (near G (fun y => (f y)^2) x - (f u)^2 - (f z)^2)^2 -
      (near G (fun y => ((f y)^2)^2) x - (f u)^4 - (f z)^4) -
      (∑ y ∈ G.neighborFinset x, (f y)^2 * (f (mate h x y))^2 - 2 * (f u)^2 * (f z)^2) =
      ∑ y ∈ R, (f y)^2 * (N - (f y)^2 - (f (mate h x y))^2) := by
    have c := cut fun y => (f y)^2
    have d := cut fun y => ((f y)^2)^2
    have k := cut fun y => (f y)^2 * (f (mate h x y))^2
    simp only [mm] at k
    change N = near G _ x - _ - _ at c
    change _ = near G _ x - _ - _ at d
    have l : ∑ y ∈ R, (f y)^2 * (N - (f y)^2 - (f (mate h x y))^2) =
        N * N - ∑ y ∈ R, ((f y)^2)^2 - ∑ y ∈ R, (f y)^2 * (f (mate h x y))^2 := by
      have t : ∑ y ∈ R, (f y)^2 = N := rfl
      have o : ∑ y ∈ R, (f y)^2 * (f y)^2 = ∑ y ∈ R, ((f y)^2)^2 :=
        sum_congr rfl fun _ _ => (sq _).symm
      simp only [mul_sub,sum_sub_distrib,← sum_mul,t,o]
    rw [l,d,k,← c]
    ring
  change 0 < _
  rw [show f (mate h x u) = f z from rfl,e]
  have inside {y : V} (m : y ∈ R) : mate h x y ∈ R ∧ mate h x y ≠ y := by
    obtain ⟨i,j⟩ := mem_erase.mp m
    obtain ⟨j,l⟩ := mem_erase.mp j
    have g : G.Adj x y := by simpa using l
    have o := mate_adj h g
    have s := mate_eq h o.1 g o.2.symm
    refine ⟨mem_erase.mpr ⟨fun t => j ?_,mem_erase.mpr ⟨fun t => i ?_,by simpa using o.1⟩⟩,o.2.ne.symm⟩
    · rw [← s,t,mm]
    rw [← s,t]
  have low {y : V} (m : y ∈ R) : 0 ≤ N - (f y)^2 - (f (mate h x y))^2 := by
    obtain ⟨i,j⟩ := inside m
    have t := sum_le_sum_of_subset_of_nonneg (insert_subset m (singleton_subset_iff.mpr i))
      (fun w _ _ => sq_nonneg (f w))
    rw [sum_pair j.symm] at t
    linarith
  have lc := nonzero_level h p n
  obtain ⟨y,m⟩ := card_pos.mp (by rw [lc]; norm_num : 0 < (levels h f x).card)
  obtain ⟨i,j,l⟩ := mem_filter.mp m
  have g : G.Adj x y := by simpa using i
  have yr : y ∈ R := by
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,i⟩⟩
    · rintro rfl
      rw [mm] at l
      exact q ⟨l,j⟩
    · rintro rfl
      exact q ⟨j,l⟩
  obtain ⟨w,k⟩ : ∃ w ∈ R, w ∉ levels h f x := by
    by_contra! t
    have s := card_le_card (show R ⊆ levels h f x from t)
    have a := pred_card_le_card_erase (s := G.neighborFinset x) (a := u)
    have b := pred_card_le_card_erase (s := (G.neighborFinset x).erase u) (a := z)
    have d : (G.neighborFinset x).card = 14 := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]; exact h.regular x
    change _ ≤ R.card at b
    omega
  obtain ⟨wr,wl⟩ := k
  obtain ⟨vr,vn⟩ := inside wr
  have wx : G.Adj x w := by
    have t := (mem_erase.mp (mem_erase.mp wr).2).2
    simpa using t
  have o := mate_adj h wx
  have ws := (product_triangle h p wx o.1 o.2).resolve_left
    fun t => wl (mem_filter.mpr ⟨by simpa using wx,t⟩)
  have ms := mate_eq h o.1 wx o.2.symm
  have big : 0 < N - (f y)^2 - (f (mate h x y))^2 := by
    obtain ⟨yi,yj⟩ := inside yr
    have ml : mate h x y ∈ levels h f x := by
      refine mem_filter.mpr ⟨by simpa using (mate_adj h g).1,l,?_⟩
      rwa [mate_eq h (mate_adj h g).1 g (mate_adj h g).2.symm]
    have vl : mate h x w ∉ levels h f x := by
      intro t
      obtain ⟨_,r,s⟩ := mem_filter.mp t
      rw [ms] at s
      exact wl (mem_filter.mpr ⟨by simpa using wx,s,r⟩)
    have t := sum_le_sum_of_subset_of_nonneg (s := {y,mate h x y,w,mate h x w}) (t := R)
      (by
        intro r t
        simp only [mem_insert,mem_singleton] at t
        rcases t with rfl|rfl|rfl|rfl <;> assumption)
      (fun w _ _ => sq_nonneg (f w))
    rw [sum_insert,sum_insert,sum_pair vn.symm] at t
    · have r : 0 < (f w)^2 + (f (mate h x w))^2 := by
        by_contra! s
        have a : f w = 0 := by nlinarith [sq_nonneg (f w),sq_nonneg (f (mate h x w))]
        have b : f (mate h x w) = 0 := by nlinarith [sq_nonneg (f w),sq_nonneg (f (mate h x w))]
        rw [a,b] at ws
        exact n (by linarith)
      change _ ≤ N at t
      linarith
    · simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun t => wl (t ▸ ml),fun t => vl (t ▸ ml)⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨yj.symm,fun t => wl (t ▸ m),fun t => vl (t ▸ m)⟩
  refine sum_pos' (fun y m => mul_nonneg (sq_nonneg _) (low m)) ⟨y,yr,mul_pos ?_ big⟩
  rw [j]
  positivity

lemma equal_squares (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G (-4) 0 f) (a : G.Adj x u)
    (n : f x ≠ 0) (m : f u ≠ 0) : (f u)^2 = (f x)^2 := by
  by_cases q : f u = f x ∧ f (mate h x u) = f x
  · rw [q.1]
  have b := mate_adj h a
  have s := (product_triangle h p a b.1 b.2).resolve_left q
  have r := near_relation h (product_square (g := f) p.square) a
  have t := near_relation h (product_square (product_square (g := f) p.square)) a
  have i := total_identity h p n
  have j := total_identity h p m
  have k := other_positive h p n a q
  rw [fourth_sum h p n] at k
  have z : f (mate h x u) = -f x - f u := by linarith
  rw [z] at r t k
  have c : (f u)^2 * ((f x)^2 - (f u)^2) *
      ((near G (fun y => (f y)^2) x - (f u)^2 - (-f x - f u)^2)^2 -
        (near G (fun y => ((f y)^2)^2) x - (f u)^4 - (-f x - f u)^4) -
        (10 * (f x)^4 - 2 * (f x)^2 * near G (fun y => (f y)^2) x +
          near G (fun y => ((f y)^2)^2) x - 2 * (f u)^2 * (-f x - f u)^2)) = 0 := by
    generalize near G (fun y => (f y)^2) x = n₂ at *
    generalize near G (fun y => ((f y)^2)^2) x = n₄ at *
    generalize near G (fun y => (f y)^2) u = m₂ at *
    generalize near G (fun y => ((f y)^2)^2) u = m₄ at *
    generalize f x = α at *
    generalize f u = β at *
    generalize ∑ y, (f y)^2 = T at *
    have e : m₂ = α^2 + (-α - β)^2 + β^2 * (n₂ - β^2 - (-α - β)^2) / α^2 := by
      field_simp
      linear_combination r
    have g : m₄ = α^4 + (-α - β)^4 + β^4 * (n₄ - β^4 - (-α - β)^4) / α^4 := by
      field_simp
      linear_combination t
    have v : α^2 * (β^2 * (-8 * α^4 + 4 * α^2 * n₂ + n₂^2 - 2 * n₄) -
        α^2 * (-8 * β^4 + 4 * β^2 * m₂ + m₂^2 - 2 * m₄)) = 0 := by
      linear_combination α^2 * (α^2 * j - β^2 * i)
    rw [e,g] at v
    field_simp at v
    have w : α^2 ≠ 0 := pow_ne_zero 2 n
    apply mul_left_cancel₀ w
    linear_combination α^2 * v
  rcases mul_eq_zero.mp c with d|d
  · rcases mul_eq_zero.mp d with d|d
    · exact (m (pow_eq_zero_iff (by norm_num) |>.mp d)).elim
    linarith
  exact (k.ne' d).elim

end Conway99.Correspondence
