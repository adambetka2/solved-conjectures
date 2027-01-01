module

public import Conway99.ProductForms

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f : V → ℚ} {r c : ℚ} {x y z u v : V}

lemma split_corners (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G r c f) {n : ℕ} (m : n ≤ 5)
    (e : (levels h f x).card = 2 * n) :
    ∃ y z u v, G.Adj x y ∧ G.Adj x z ∧ f x + f y + f z = c ∧ f x + f u + f v = c ∧
      ¬(f y = f x ∧ f z = f x) ∧ ¬(f u = f x ∧ f v = f x) ∧
      (∃ w, f x * f w = f y * f u) ∧ (∃ w, f x * f w = f y * f v) ∧
      (∃ w, f x * f w = f z * f u) ∧ ∃ w, f x * f w = f z * f v := by
  obtain ⟨y,z,u,v,a,b,d,g,i,j,k,l,s,t,q,o⟩ := two_splits h p m e
  have vy : v ≠ y := by
    rintro rfl
    exact l (mate_eq h i g j.symm |>.symm.trans (mate_eq h a b d))
  have vz : v ≠ z := by
    rintro rfl
    exact k (mate_eq h i g j.symm |>.symm.trans (mate_eq h b a d.symm))
  have w {s t : V} (a : G.Adj x s) (b : G.Adj x t) (n : s ≠ t) (e : ¬G.Adj s t) :
      ∃ w, f x * f w = f s * f t := by
    obtain ⟨w,q⟩ := far_corner h a b n e
    exact ⟨w,p.square q⟩
  exact ⟨y,z,u,v,a,b,s,t,q,o,w a g k.symm (apart h a b d g l),w a i vy.symm (apart h a b d i vz),
    w b g l.symm (apart h b a d.symm g k),w b i vz.symm (apart h b a d.symm i vy)⟩

lemma level_seven (h : G.IsSRGWith 99 14 1 2) (e : (levels h f x).card = 14)
    (a : G.Adj x y) : f y = f x := by
  have q : levels h f x = G.neighborFinset x := by
    refine eq_of_subset_of_card_le (filter_subset _ _) ?_
    rw [e,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x]
  have m : y ∈ levels h f x := by rw [q]; simpa using a
  exact (mem_filter.mp m).2.1

lemma spread (h : G.IsSRGWith 99 14 1 2) {a : ℚ}
    (s : ∀ x y, G.Adj x y → f x = a → f y = a) (e : f x = a) (y : V) : f y = a := by
  by_cases n : x = y
  · exact n ▸ e
  by_cases k : G.Adj x y
  · exact s x y k e
  obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,k⟩)
  exact s u y q.2.2.2.1 (s x u q.2.2.1 e)

lemma positive_not_zero_level (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G 3 1 f) (x : V) :
    f x ≠ 3/5 := by
  intro e
  obtain ⟨n,k,q⟩ := positive_level h p x
  have m : n ≤ 5 := by
    unfold positiveValues at q
    rw [e] at q
    norm_num at q
    omega
  obtain ⟨y,z,u,v,_,_,s,t,_,_,⟨w,a⟩,⟨w',a'⟩,⟨w'',a''⟩,⟨o,b⟩⟩ := split_corners h p m k
  have hy := (positive_level h p y).choose_spec.2
  have hz := (positive_level h p z).choose_spec.2
  have hu := (positive_level h p u).choose_spec.2
  have hv := (positive_level h p v).choose_spec.2
  have hw := (positive_level h p w).choose_spec.2
  have hw' := (positive_level h p w').choose_spec.2
  have hw'' := (positive_level h p w'').choose_spec.2
  have ho := (positive_level h p o).choose_spec.2
  rw [e] at s t a a' a'' b
  have pair {s t : V} (i : 3/5 + f s + f t = 1) :
      f s = -1/5 ∨ f t = -1/5 := by
    have hs := (positive_level h p s).choose_spec.2
    have ht := (positive_level h p t).choose_spec.2
    rcases hs with ⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩ <;>
      rcases ht with ⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩ <;>
      rw [j,l] at i <;> norm_num at i <;> simp [j,l]
  have bad {w : V} (i : 3/5 * f w = -1/5 * (-1/5)) : False := by
    have hw := (positive_level h p w).choose_spec.2
    rcases hw with ⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩ <;> rw [j] at i <;>
      norm_num at i
  rcases pair s with j|j <;> rcases pair t with l|l
  · exact bad (by rw [a,j,l])
  · exact bad (by rw [a',j,l])
  · exact bad (by rw [a'',j,l])
  exact bad (by rw [b,j,l])

theorem positive_values (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G 3 1 f) (x : V) :
    f x = 1 ∨ f x = -1 ∨ f x = 0 ∨ f x = 1/11 := by
  obtain ⟨n,k,q⟩ := positive_level h p x
  have pair (a : ℚ) {s t : V} (i : a + f s + f t = 1) (b : a = 5/7 ∨ a = 3 ∨ a = -1/5) :
      a = 3 ∧ f s = -1 ∧ f t = -1 := by
    have ns := positive_not_zero_level h p s
    have nt := positive_not_zero_level h p t
    have hs := (positive_level h p s).choose_spec.2
    have ht := (positive_level h p t).choose_spec.2
    rcases hs with ⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩ <;>
      rcases ht with ⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩ <;>
      first
      | exact absurd j ns
      | exact absurd l nt
      | (rcases b with rfl|rfl|rfl <;> rw [j,l] at i <;> norm_num at i <;>
          exact ⟨rfl,j,l⟩)
  have key (m : n ≤ 5) (b : f x = 5/7 ∨ f x = 3 ∨ f x = -1/5) : False := by
    obtain ⟨y,z,u,v,_,_,s,t,_,_,⟨w,a⟩,_⟩ := split_corners h p m k
    obtain ⟨e,j,_⟩ := pair _ s b
    obtain ⟨_,l,_⟩ := pair _ t b
    rw [e,j,l] at a
    have hw := (positive_level h p w).choose_spec.2
    rcases hw with ⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩|⟨_,j⟩ <;> rw [j] at a <;>
      norm_num at a
  rcases q with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact (positive_not_zero_level h p x j).elim
  · exact (key (by omega) (.inl j)).elim
  · exact .inl j
  · exact (key (by omega) (.inr (.inl j))).elim
  · exact .inr (.inl j)
  · exact (key (by omega) (.inr (.inr j))).elim
  · exact .inr (.inr (.inl j))
  exact .inr (.inr (.inr j))

theorem positive_cases (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G 3 1 f) :
    (∀ x, f x = 1/11) ∨ (∀ x, f x = 1 ∨ f x = 0) ∨ ∀ x, f x = 1 ∨ f x = -1 := by
  have a (x : V) (e : f x = 1/11) : ∀ y, f y = 1/11 := by
    refine spread h (fun x y k e => ?_) e
    obtain ⟨n,l,q⟩ := positive_level h p x
    have m : n = 7 := by
      unfold positiveValues at q
      rw [e] at q
      norm_num at q
      exact q
    exact (level_seven (f := f) h (by rw [l,m]) k).trans e
  by_cases e : ∃ x, f x = 1/11
  · exact .inl (e.elim a)
  push Not at e
  have t (x : V) : f x = 1 ∨ f x = -1 ∨ f x = 0 := by
    rcases positive_values h p x with i|i|i|i
    · exact .inl i
    · exact .inr (.inl i)
    · exact .inr (.inr i)
    exact (e x i).elim
  have g {x y : V} (k : G.Adj x y) (i : f x = -1) (j : f y = 0) : False := by
    obtain ⟨z,b,d⟩ := Diagonal.triangle h k
    rcases product_triangle h p k b d with s|s
    · rw [i,j] at s; norm_num at s
    · rw [i,j] at s
      rcases t z with l|l|l <;> rw [l] at s <;> norm_num at s
  right
  by_cases o : ∃ x, f x = 0
  · obtain ⟨y,j⟩ := o
    left
    intro x
    rcases t x with i|i|i
    · exact .inl i
    · exfalso
      by_cases n : x = y
      · rw [n,j] at i; norm_num at i
      by_cases k : G.Adj x y
      · exact g k i j
      obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,k⟩)
      have s := p.square q
      rw [j,mul_zero] at s
      rcases mul_eq_zero.mp s.symm with l|l
      · exact g q.2.2.1 i l
      exact g q.2.2.2.2.2.symm i l
    exact .inr i
  push Not at o
  right
  intro x
  rcases t x with i|i|i
  · exact .inl i
  · exact .inr i
  exact (o x i).elim

end Conway99.Correspondence
