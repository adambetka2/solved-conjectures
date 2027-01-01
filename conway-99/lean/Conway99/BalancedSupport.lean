module

public import Conway99.BalancedWitnesses
public import Conway99.NeighborPairs
public import Conway99.CornerSpace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y z u v t : V} {f : V → ℚ} {r c : ℚ}

open Rigidity

def SingleVectorBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ f : V → ℚ, vecMulVec f f ∈ squareTests G ↔
      (∃ c : ℚ, ∀ i, f i = c) ∨ ∃ S ∈ Diagonal.grids G, ∃ c : ℚ, f = c • marker S

def oppositeProduct (G : _root_.SimpleGraph V) (f : V → ℚ) : Prop :=
  ∀ ⦃i a j b⦄, circuit G i a j b → f i * f j = f a * f b

def affineLaw (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ) (r c : ℚ) : Prop :=
  ∀ i, ∑ j ∈ G.neighborFinset i, f j = r * f i + c

def vectorSites (f : V → ℚ) : Finset V := univ.filter (fun i => f i ≠ 0)

omit [DecidableEq V] in
lemma site_iff : x ∈ vectorSites f ↔ f x ≠ 0 := by simp [vectorSites]
lemma exterior_clique (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (n : y ∉ vectorSites f) (a : x ∈ vectorSites f) (b : z ∈ vectorSites f)
    (e : G.Adj x y) (d : G.Adj y z) (m : x ≠ z) : G.Adj x z := by
  by_contra v
  obtain ⟨w,t,r⟩ := exists_mem_ne (s := Diagonal.common G x z)
    (by rw [Diagonal.two h (Diagonal.mem_across.mpr ⟨m,v⟩)]; decide) y
  obtain ⟨j,k⟩ := Diagonal.mem_common.mp t
  have g : f y = 0 := not_ne_iff.mp (mt site_iff.mpr n)
  have l := p (show circuit G x y z w from ⟨m,r.symm,e,d,k,j.symm⟩)
  rw [g,zero_mul] at l
  exact mul_ne_zero (site_iff.mp a) (site_iff.mp b) l

lemma exterior_split (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (a : x ∈ vectorSites f) (e : G.Adj x y)
    (n : y ∉ vectorSites f) :
    (hit G (vectorSites f) y = 1 ∧ f x = c) ∨
    (hit G (vectorSites f) y = 2 ∧ f x ≠ c ∧
      CornerForms.mate h x y ∈ vectorSites f ∧ f (CornerForms.mate h x y) ≠ c) := by
  let z := CornerForms.mate h x y
  obtain ⟨g,b⟩ := CornerForms.mate_adj h e
  have m : x ∈ vectorSites f ∩ G.neighborFinset y := mem_inter.mpr ⟨a,by simpa using e.symm⟩
  have t {u : V} (k : u ∈ vectorSites f ∩ G.neighborFinset y) (d : x ≠ u) : z = u := by
    obtain ⟨i,j⟩ := mem_inter.mp k
    have l : G.Adj y u := by simpa using j
    exact CornerForms.mate_eq h e (exterior_clique h p n a i e l d) l
  have w : ∑ u ∈ vectorSites f ∩ G.neighborFinset y, f u = c := by
    rw [sum_subset (inter_subset_right (s₁ := vectorSites f)) (by
      intro u j k
      exact not_ne_iff.mp fun v => k (mem_inter.mpr ⟨site_iff.mpr v,j⟩)),q y,
      not_ne_iff.mp (mt site_iff.mpr n),mul_zero,zero_add]
  rw [Diagonal.hit_eq]
  by_cases k : z ∈ vectorSites f
  · have l : vectorSites f ∩ G.neighborFinset y = {x,z} := by
      refine le_antisymm ?_ (insert_subset m (singleton_subset_iff.mpr (mem_inter.mpr
        ⟨k,by simpa using b⟩)))
      intro u i
      by_cases d : x = u
      · simp [d]
      simp [t i d]
    have d : x ≠ z := g.ne
    rw [l,sum_insert (by simpa using d : x ∉ ({z} : Finset V)),sum_singleton] at w
    have i := site_iff.mp k
    have j := site_iff.mp a
    refine Or.inr ⟨by rw [l,card_pair d]; norm_num,?_,k,?_⟩
    · exact fun g => i (by linarith)
    change f z ≠ c
    exact fun g => j (by linarith)
  have l : vectorSites f ∩ G.neighborFinset y = {x} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨m,fun u i => ?_⟩
    by_contra d
    exact k ((t i (Ne.symm d)).symm ▸ (mem_inter.mp i).1)
  rw [l,sum_singleton] at w
  exact Or.inl ⟨by rw [l,card_singleton]; norm_num,w⟩

lemma exterior_two (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (n : y ∉ vectorSites f) : hit G (vectorSites f) y ≤ 2 := by
  by_contra! a
  obtain ⟨x,m,e⟩ := Diagonal.hit_pos.mp (lt_trans (by norm_num) a)
  rcases exterior_split h p q m e.symm n with t | t <;> omega

lemma interior_tangent (h : G.IsSRGWith 99 14 1 2) (S : Finset V) (b t : ℤ) (n : 0 ≤ t)
    (e : ∀ i ∉ S, hit G S i ≤ b) :
    2*t*((14+b)*S.card-99*b) - t^2*S.card ≤ 2*S.card*(S.card-1:ℤ) := by
  have u := sum_le_card_nsmul (univ \ S) (hit G S) b
    (fun i a => e i (mem_sdiff.mp a).2)
  have a := card_le_univ S
  rw [h.card] at a
  rw [nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,h.card,Nat.cast_sub a] at u
  push_cast at u
  have r := sum_sdiff (f := hit G S) (subset_univ S)
  rw [total h] at r
  have d : (14+b)*S.card-99*b ≤ mass G S S := by unfold mass; linarith
  have k := moment h S S
  rw [inter_self] at k
  have y : ∑ i ∈ S, (2*t*hit G S i-t^2) ≤ ∑ i ∈ S, hit G S i * hit G S i := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (t-hit G S i)]
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at y
  have v : ∑ i ∈ univ \ S, hit G S i ≤ ∑ i ∈ univ \ S, hit G S i * hit G S i := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [hit_nonneg (G := G) S i]
  have z := sum_sdiff (f := fun i => hit G S i * hit G S i) (subset_univ S)
  rw [k] at z
  have f := mul_le_mul_of_nonneg_left d n
  unfold mass at *
  linarith only [v,y,z,f,r]

theorem support_size (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (d : vectorSites f ≠ univ) : (vectorSites f).card ≤ 28 := by
  have a := (card_lt_iff_ne_univ _).mpr d
  rw [h.card] at a
  have b := interior_tangent h _ 2 14 (by norm_num) (fun _ => exterior_two h p q)
  by_contra! m
  have u : (28 : ℤ) < (vectorSites f).card := by exact_mod_cast m
  have v : ((vectorSites f).card : ℤ) < 99 := by exact_mod_cast a
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr u) (sub_neg.mpr v)]
lemma local_mark_sum (S : Finset V) (x : V) :
    ∑ y ∈ G.neighborFinset x, mark S y = hit G S x := by
  rw [Diagonal.hit_eq]
  simp [mark,inter_comm]

lemma local_pair_sum (h : G.IsSRGWith 99 14 1 2) (x : V) (g : V → ℤ) :
    ∑ y ∈ G.neighborFinset x, g (CornerForms.mate h x y) = ∑ y ∈ G.neighborFinset x, g y := by
  have a (y : V) (p : y ∈ G.neighborFinset x) : G.Adj x y := by simpa using p
  have b (y : V) (p : y ∈ G.neighborFinset x) :
      CornerForms.mate h x y ∈ G.neighborFinset x := by
    simpa using (CornerForms.mate_adj h (a y p)).1
  have d (y : V) (p : y ∈ G.neighborFinset x) :
      CornerForms.mate h x (CornerForms.mate h x y) = y := CornerForms.mate_mate h (a y p)
  exact sum_bij' (fun y _ => CornerForms.mate h x y)
    (fun y _ => CornerForms.mate h x y) b b d d fun _ _ => rfl

lemma local_hit_sum (h : G.IsSRGWith 99 14 1 2) (m : x ∈ S) :
    ∑ y ∈ G.neighborFinset x, hit G S y = 12 + 2 * S.card - hit G S x := by
  rw [← mass, mass_symm, Shift.center_count h m]

lemma local_hit_bound (h : G.IsSRGWith 99 14 1 2) (S : Finset V) (x : V) : hit G S x ≤ 14 := by
  rw [Diagonal.hit_eq]
  have a := card_le_card (inter_subset_right (s₁ := S) (s₂ := G.neighborFinset x))
  rw [G.card_neighborFinset_eq_degree,h.regular x] at a
  exact_mod_cast a

lemma local_hit_strict (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) (n : y ∉ S) :
    hit G S x < 14 := by
  by_contra! p
  have t : S ∩ G.neighborFinset x = G.neighborFinset x := by
    apply eq_of_subset_of_card_le inter_subset_right
    rw [G.card_neighborFinset_eq_degree,h.regular x]
    rw [Diagonal.hit_eq] at p
    exact_mod_cast p
  have m : y ∈ S ∩ G.neighborFinset x := by rw [t]; simpa using e
  exact n (mem_inter.mp m).1

lemma exceptional_seven (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (a : x ∈ vectorSites f) (b : f x ≠ c) :
    7 ≤ hit G (vectorSites f) x := by
  have t : ∑ _y ∈ G.neighborFinset x, (1 : ℤ) ≤ ∑ y ∈ G.neighborFinset x,
      (mark (vectorSites f) y + mark (vectorSites f) (CornerForms.mate h x y)) := by
    refine sum_le_sum fun y m => ?_
    by_cases v : y ∈ vectorSites f
    · simp only [mark,ite_eq_left v]
      split <;> norm_num
    have e : G.Adj x y := by simpa using m
    have u := (exterior_split h p q a e v).resolve_left (fun g => b g.2)
    simp [mark,v,u.2.2.1]
  rw [sum_add_distrib,local_pair_sum,local_mark_sum,sum_const,G.card_neighborFinset_eq_degree,
    h.regular x,nsmul_eq_mul] at t
  omega

lemma interior_degree (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (d : vectorSites f ≠ univ) (a : x ∈ vectorSites f) :
    ((vectorSites f).card : ℤ) - 1 ≤ 7 * hit G (vectorSites f) x := by
  by_cases b : f x = c
  swap
  · have u := exceptional_seven h p q a b
    have t := support_size h p q d
    omega
  have t : ∑ y ∈ G.neighborFinset x, hit G (vectorSites f) y ≤
      ∑ y ∈ G.neighborFinset x, (13 * mark (vectorSites f) y + 1) := by
    refine sum_le_sum fun y m => ?_
    by_cases v : y ∈ vectorSites f
    · simpa [mark,v] using local_hit_bound h (vectorSites f) y
    have e : G.Adj x y := by simpa using m
    have u := (exterior_split h p q a e v).resolve_right (fun g => g.2.1 b)
    simp [mark,v,u.1]
  rw [local_hit_sum h a,sum_add_distrib,← mul_sum,local_mark_sum,sum_const,
    G.card_neighborFinset_eq_degree,h.regular x,nsmul_eq_mul] at t
  omega

lemma exceptional_pair (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (d : vectorSites f ≠ univ) (a : x ∈ vectorSites f)
    (b : f x ≠ c) (e : G.Adj x y) :
    63 + (2*((vectorSites f).card : ℤ)-65) *
      (mark (vectorSites f) y + mark (vectorSites f) (CornerForms.mate h x y) - 1) ≤
    7 * (hit G (vectorSites f) y + hit G (vectorSites f) (CornerForms.mate h x y)) := by
  by_cases v : y ∈ vectorSites f
  · by_cases w : CornerForms.mate h x y ∈ vectorSites f
    · have l := interior_degree h p q d v
      have j := interior_degree h p q d w
      simp only [mark,ite_eq_left v,ite_eq_left w]
      linarith
    have t := (exterior_split h p q a (CornerForms.mate_adj h e).1 w).resolve_left
      (fun g => b g.2)
    rw [CornerForms.mate_mate h e] at t
    have l := exceptional_seven h p q v t.2.2.2
    simp only [mark,ite_eq_left v,ite_eq_right w,t.1]
    linarith
  have t := (exterior_split h p q a e v).resolve_left (fun g => b g.2)
  have l := exceptional_seven h p q t.2.2.1 t.2.2.2
  simp only [mark,ite_eq_right v,ite_eq_left t.2.2.1,t.1]
  linarith

theorem boundary_value (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (d : vectorSites f ≠ univ) (a : x ∈ vectorSites f)
    (e : G.Adj x y) (n : y ∉ vectorSites f) : f x = c := by
  by_contra b
  have z : ∑ i ∈ G.neighborFinset x,
      (63 + (2*((vectorSites f).card : ℤ)-65) *
        (mark (vectorSites f) i + mark (vectorSites f) (CornerForms.mate h x i) - 1)) ≤
      ∑ i ∈ G.neighborFinset x,
        (7 * (hit G (vectorSites f) i + hit G (vectorSites f) (CornerForms.mate h x i))) :=
    sum_le_sum fun _ m => exceptional_pair h p q d a b (by simpa using m)
  rw [sum_add_distrib,sum_const,← mul_sum,sum_sub_distrib,sum_add_distrib,local_pair_sum,
    local_mark_sum,sum_const,← mul_sum,sum_add_distrib,local_pair_sum,local_hit_sum h a,
    G.card_neighborFinset_eq_degree,h.regular x,nsmul_eq_mul,nsmul_eq_mul] at z
  push_cast at z
  have m : ((vectorSites f).card : ℤ) < 29 := by have u := support_size h p q d; omega
  have t := local_hit_strict h e n
  linarith only [z,mul_pos (sub_pos.mpr m) (sub_pos.mpr t)]
theorem supported_nine (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (d : vectorSites f ≠ univ) : (vectorSites f).card ≤ 9 := by
  have t : ∀ i ∉ vectorSites f, hit G (vectorSites f) i ≤ 1 := by
    intro i n
    by_contra! a
    obtain ⟨x,m,e⟩ := Diagonal.hit_pos.mp (lt_trans (by norm_num) a)
    have b := boundary_value h p q d m e.symm n
    exact (not_le.mpr a) ((exterior_split h p q m e.symm n).resolve_right (fun k => k.2.1 b)).1.le
  have z := interior_tangent h _ 1 4 (by norm_num) t
  have v := support_size h p q d
  by_contra! m
  have u : (9 : ℤ) < (vectorSites f).card := by exact_mod_cast m
  have w : ((vectorSites f).card : ℤ) < 44 := by omega
  linarith only [z,mul_neg_of_pos_of_neg (sub_pos.mpr u) (sub_neg.mpr w)]

lemma support_marker (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (d : vectorSites f ≠ univ) : f = c • marker (vectorSites f) := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,marker]
  by_cases a : i ∈ vectorSites f
  · have u : ∃ j ∈ G.neighborFinset i, j ∉ vectorSites f := by
      by_contra! b
      have g := card_le_card (show G.neighborFinset i ⊆ vectorSites f from b)
      rw [G.card_neighborFinset_eq_degree,h.regular i] at g
      have t := supported_nine h p q d
      omega
    obtain ⟨j,e,n⟩ := u
    rw [ite_eq_left a,mul_one,boundary_value h p q d a (by simpa using e : G.Adj i j) n]
  rw [ite_eq_right a,mul_zero]
  exact not_ne_iff.mp (mt site_iff.mpr a)

lemma marker_neighbors (S : Finset V) (x : V) :
    ∑ y ∈ G.neighborFinset x, marker S y = (hit G S x : ℚ) := by
  simp_rw [marker_cast,← Int.cast_sum,local_mark_sum]

theorem support_grid (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (d : vectorSites f ≠ univ) (n : f ≠ 0)
    (a : r = 3 ∨ r = -4) : vectorSites f ∈ Diagonal.grids G := by
  have v := support_marker h p q d
  have t : c ≠ 0 := by intro z; rw [z,zero_smul] at v; exact n v
  have g (i : V) : (hit G (vectorSites f) i : ℚ) = r * marker (vectorSites f) i + 1 := by
    have m := q i
    conv_lhs at m => arg 2; ext j; rw [congrFun v j,Pi.smul_apply,smul_eq_mul]
    rw [← mul_sum,marker_neighbors,congrFun v i,Pi.smul_apply,smul_eq_mul] at m
    apply mul_left_cancel₀ t
    linarith
  have b : r = 3 := by
    refine a.resolve_right ?_
    intro z
    obtain ⟨x,m⟩ := Function.ne_iff.mp n
    have w : x ∈ vectorSites f := site_iff.mpr m
    have l := g x
    rw [marker,ite_eq_left w,z] at l
    have j : (0 : ℚ) ≤ hit G (vectorSites f) x := by exact_mod_cast hit_nonneg _ _
    linarith
  have k (i : V) : hit G (vectorSites f) i = 3 * mark (vectorSites f) i + 1 := by
    have k := g i
    rw [b,marker_cast] at k
    exact_mod_cast k
  have s := total h (vectorSites f)
  simp_rw [k] at s
  rw [sum_add_distrib,← mul_sum,mark_sum,sum_const,card_univ,h.card,nsmul_eq_mul] at s
  refine Diagonal.mem_grids.mpr ⟨by omega,fun i m => ?_⟩
  rw [k,mark,ite_eq_left m]
  norm_num

end Conway99.Correspondence
