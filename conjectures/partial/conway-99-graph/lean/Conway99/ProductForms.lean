module

public import Conway99.EdgeMoments
public import Conway99.GridPeriods

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f : V → ℚ} {r c : ℚ} {x y z u v : V}

structure ProductForm (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (r c : ℚ) (f : V → ℚ) :
    Prop where
  load : ∀ x, ∑ y ∈ G.neighborFinset x, f y = r * f x + c
  square : ∀ ⦃x u y v⦄, circuit G x u y v → f x * f y = f u * f v

lemma exterior_load (h : G.IsSRGWith 99 14 1 2) (b : G.Dart) (f : V → ℚ) :
    ∑ x ∈ exterior G b.fst b.snd (tip h b), f x =
      ∑ x ∈ G.neighborFinset b.fst, f x - f b.snd - f (tip h b) := by
  have m : b.snd ∈ G.neighborFinset b.fst := by simp
  have n : tip h b ∈ (G.neighborFinset b.fst).erase b.snd :=
    mem_erase.mpr ⟨(tip_right h b).ne.symm, by simpa using tip_left h b⟩
  unfold exterior
  linarith only [sum_erase_add _ f m,sum_erase_add _ f n]

lemma product_dart (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G r c f) (b : G.Dart) :
    f b.fst = f b.snd ∨ f b.fst + f b.snd + f (tip h b) = c := by
  have s : ∑ d ∈ (parallel G).neighborFinset b, f b.fst * f d.snd =
      ∑ d ∈ (parallel G).neighborFinset b, f b.snd * f d.fst := by
    refine sum_congr rfl fun d m => ?_
    exact p.square (square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))
  have t := exterior_load h b.symm f
  rw [tip_flip] at t
  change (∑ x ∈ exterior G b.snd b.fst (tip h b), f x) =
    ∑ x ∈ G.neighborFinset b.snd, f x - f b.fst - _ at t
  rw [← mul_sum,← mul_sum,parallel_sum h (tip_left h b) (tip_right h b) f,
    parallel_sum_snd h (tip_left h b) (tip_right h b) f,exterior_load,t,p.load,p.load] at s
  have e : (f b.fst - f b.snd) * (f b.fst + f b.snd + f (tip h b) - c) = 0 := by
    linear_combination -s
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp

lemma product_triangle (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G r c f)
    (a : G.Adj x y) (b : G.Adj x z) (d : G.Adj y z) :
    (f y = f x ∧ f z = f x) ∨ f x + f y + f z = c := by
  have t := product_dart h p ⟨(x,y),a⟩
  have u := product_dart h p ⟨(x,z),b⟩
  have e : tip h ⟨(x,y),a⟩ = z := mate_eq h a b d
  have g : tip h ⟨(x,z),b⟩ = y := mate_eq h b a d.symm
  rw [e] at t
  rw [g] at u
  change f x = f y ∨ f x + f y + f z = c at t
  change f x = f z ∨ f x + f z + f y = c at u
  rcases t with t|t
  · rcases u with u|u
    · exact .inl ⟨t.symm,u.symm⟩
    exact .inr (by linarith)
  exact .inr t

noncomputable def levels (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) (x : V) : Finset V :=
  (G.neighborFinset x).filter fun y => f y = f x ∧ f (mate h x y) = f x

lemma levels_even (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) (x : V) :
    ∃ n, (levels h f x).card = 2 * n := by
  have t : ∑ _y ∈ levels h f x, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun y _ => mate h x y) (fun _ _ => by decide) ?_ ?_ ?_
    · intro y m _ e
      have a : G.Adj x y := by simpa using (mem_filter.mp m).1
      exact (mate_adj h a).2.ne e.symm
    · intro y m
      obtain ⟨n,p,q⟩ := mem_filter.mp m
      have a : G.Adj x y := by simpa using n
      have b := mate_adj h a
      refine mem_filter.mpr ⟨by simpa using b.1,q,?_⟩
      rwa [mate_eq h b.1 a b.2.symm]
    · intro y m
      have a : G.Adj x y := by simpa using (mem_filter.mp m).1
      exact mate_eq h (mate_adj h a).1 a (mate_adj h a).2.symm
  rw [sum_const,nsmul_eq_mul,mul_one] at t
  obtain ⟨n,e⟩ := (ZMod.natCast_eq_zero_iff _ 2).mp t
  exact ⟨n,e⟩

lemma level_count (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G r c f) (x : V) :
    ∃ n : ℕ, n ≤ 7 ∧ (levels h f x).card = 2 * n ∧ (3 * (n : ℚ) - 7 - r) * f x = (n - 6) * c := by
  obtain ⟨n,e⟩ := levels_even h f x
  have d : (G.neighborFinset x).card = 14 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]
    exact h.regular x
  have l := card_filter_le (G.neighborFinset x) fun y => f y = f x ∧ f (mate h x y) = f x
  change (levels h f x).card ≤ _ at l
  refine ⟨n,by omega,e,?_⟩
  have m : ∑ y ∈ G.neighborFinset x, f (mate h x y) = ∑ y ∈ G.neighborFinset x, f y := by
    refine sum_nbij' (fun y => mate h x y) (fun y => mate h x y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun y a => by simpa using (mate_adj h (by simpa using a)).1
    · exact fun y a => by simpa using (mate_adj h (by simpa using a)).1
    all_goals
      intro y a
      have b : G.Adj x y := by simpa using a
      exact mate_eq h (mate_adj h b).1 b (mate_adj h b).2.symm
  have s : ∑ y ∈ G.neighborFinset x, (f x + f y + f (mate h x y)) =
      ∑ y ∈ G.neighborFinset x, if f y = f x ∧ f (mate h x y) = f x then 3 * f x else c := by
    refine sum_congr rfl fun y a => ?_
    have b : G.Adj x y := by simpa using a
    split_ifs with q
    · rw [q.1,q.2]; ring
    exact (product_triangle h p b (mate_adj h b).1 (mate_adj h b).2).resolve_left q
  have k := card_filter_add_card_filter_not (s := G.neighborFinset x)
    (fun y => f y = f x ∧ f (mate h x y) = f x)
  change (levels h f x).card + _ = _ at k
  rw [sum_ite,sum_const,sum_const,sum_add_distrib,sum_add_distrib,m,p.load,sum_const,d] at s
  change _ = (levels h f x).card • _ + _ at s
  rw [d,e] at k
  have w : ((#{y ∈ G.neighborFinset x | ¬(f y = f x ∧ f (mate h x y) = f x)} : ℕ) : ℚ) =
      14 - 2 * n := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (by omega : #{y ∈ G.neighborFinset x | ¬(f y = f x ∧ f (mate h x y) = f x)} +
      2 * n = 14)
  simp only [nsmul_eq_mul,w,e] at s
  push_cast at s
  linarith

lemma ProductForm.scale (p : ProductForm G r c f) (a : ℚ) :
    ProductForm G r (a * c) (fun x => a * f x) where
  load x := by rw [← mul_sum,p.load]; ring
  square _ _ _ _ q := by linear_combination a^2 * p.square q

lemma split_triangle (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G r c f) {n : ℕ} (m : n ≤ 6)
    (e : (levels h f x).card = 2 * n) :
    ∃ y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ f x + f y + f z = c ∧ ¬(f y = f x ∧ f z = f x) := by
  by_contra! t
  have q : levels h f x = G.neighborFinset x := by
    refine filter_true_of_mem fun y a => ?_
    have b : G.Adj x y := by simpa using a
    have k := mate_adj h b
    by_contra! w
    exact (t y _ b k.1 k.2 ((product_triangle h p b k.1 k.2).resolve_left
      (fun u => w u.1 u.2))).elim fun u v => w u v
  rw [q,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x] at e
  omega

lemma two_splits (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G r c f) {n : ℕ} (m : n ≤ 5)
    (e : (levels h f x).card = 2 * n) :
    ∃ y z u v, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ G.Adj x u ∧ G.Adj x v ∧ G.Adj u v ∧
      u ≠ y ∧ u ≠ z ∧ f x + f y + f z = c ∧ f x + f u + f v = c ∧
      ¬(f y = f x ∧ f z = f x) ∧ ¬(f u = f x ∧ f v = f x) := by
  obtain ⟨y,z,a,b,d,s,w⟩ := split_triangle h p (by omega) e
  have k := card_filter_add_card_filter_not (s := G.neighborFinset x)
    (fun y => f y = f x ∧ f (mate h x y) = f x)
  change (levels h f x).card + _ = _ at k
  rw [e,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x] at k
  let R := (G.neighborFinset x).filter fun y => ¬(f y = f x ∧ f (mate h x y) = f x)
  have l : 0 < ((R.erase y).erase z).card := by
    have i := pred_card_le_card_erase (s := R) (a := y)
    have j := pred_card_le_card_erase (s := R.erase y) (a := z)
    change _ + R.card = 14 at k
    omega
  obtain ⟨u,i⟩ := card_pos.mp l
  obtain ⟨i,j,q⟩ := mem_erase.mp i |>.imp_right mem_erase.mp
  obtain ⟨q,t⟩ := mem_filter.mp q
  have g : G.Adj x u := by simpa using q
  have o := mate_adj h g
  exact ⟨y,z,u,_,a,b,d,g,o.1,o.2,j,i,s,(product_triangle h p g o.1 o.2).resolve_left t,w,t⟩

lemma far_corner (h : G.IsSRGWith 99 14 1 2) (a : G.Adj x y) (b : G.Adj x u) (n : y ≠ u)
    (e : ¬G.Adj y u) : ∃ w, circuit G x y w u := by
  obtain ⟨s,t,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,e⟩)
  have m : x ∈ Diagonal.common G y u := Diagonal.mem_common.mpr ⟨a.symm,b.symm⟩
  rw [q.parents h,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact ⟨t,q.2.1,q.1,a,q.2.2.2.2.2.symm,q.2.2.2.2.1.symm,b.symm⟩
  · exact ⟨s,q.2.1.symm,q.1,a,q.2.2.1,q.2.2.2.1,b.symm⟩

lemma apart (h : G.IsSRGWith 99 14 1 2) (a : G.Adj x y) (b : G.Adj x z) (d : G.Adj y z)
    (g : G.Adj x u) (n : u ≠ z) : ¬G.Adj y u := by
  intro k
  exact n ((mate_eq h a g k).symm.trans (mate_eq h a b d))

def positiveValues (n : ℕ) (a : ℚ) : Prop :=
  (n = 0 ∧ a = 3/5) ∨ (n = 1 ∧ a = 5/7) ∨ (n = 2 ∧ a = 1) ∨ (n = 3 ∧ a = 3) ∨
    (n = 4 ∧ a = -1) ∨ (n = 5 ∧ a = -1/5) ∨ (n = 6 ∧ a = 0) ∨ (n = 7 ∧ a = 1/11)

lemma positive_level (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G 3 1 f) (x : V) :
    ∃ n, (levels h f x).card = 2 * n ∧ positiveValues n (f x) := by
  obtain ⟨n,l,e,q⟩ := level_count h p x
  refine ⟨n,e,?_⟩
  unfold positiveValues
  interval_cases n <;> norm_num at q <;> norm_num <;> linarith

def negativeValues (n : ℕ) (a : ℚ) : Prop :=
  (n = 0 ∧ a = 2) ∨ (n = 2 ∧ a = -4/3) ∨ (n = 3 ∧ a = -1/2) ∨
    (n = 4 ∧ a = -2/9) ∨ (n = 5 ∧ a = -1/12) ∨ (n = 6 ∧ a = 0) ∨ (n = 7 ∧ a = 1/18)

lemma negative_level (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G (-4) 1 f) (x : V) :
    ∃ n, (levels h f x).card = 2 * n ∧ negativeValues n (f x) := by
  obtain ⟨n,l,e,q⟩ := level_count h p x
  refine ⟨n,e,?_⟩
  unfold negativeValues
  interval_cases n <;> norm_num at q <;> norm_num <;> linarith

end Conway99.Correspondence
