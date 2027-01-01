module

public import Conway99.DartSquares

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {z : V}

def reversal (G : _root_.SimpleGraph V) : Equiv.Perm G.Dart :=
  ⟨fun a => a.symm,fun a => a.symm,fun _ => _root_.SimpleGraph.Dart.symm_symm _,
    fun _ => _root_.SimpleGraph.Dart.symm_symm _⟩

omit [DecidableEq V] in
lemma reverse_sum (f : G.Dart → ℚ) : ∑ b : G.Dart, f b.symm = ∑ b, f b :=
  Equiv.sum_comp (reversal G) f

lemma reverse_neighborhood (a : G.Dart) (f : G.Dart → ℚ) :
    ∑ d ∈ (parallel G).neighborFinset a.symm, f d =
      ∑ d ∈ (parallel G).neighborFinset a, f d.symm := by
  symm
  refine sum_nbij' (fun d => d.symm) (fun d => d.symm) ?_ ?_
    (fun d _ => d.symm_symm) (fun d _ => d.symm_symm) (fun _ _ => rfl)
  · exact fun _ m => (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
      (parallel_symm ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))
  · exact fun _ m => (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
      (parallel_symm (a := a.symm) ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))

omit [Fintype V] in
lemma parallel_reverse (a b : G.Dart) :
    (parallel G).adjMatrix ℚ a.symm b.symm = (parallel G).adjMatrix ℚ a b := by
  simp only [_root_.SimpleGraph.adjMatrix_apply]
  exact if_congr ⟨fun e => parallel_symm (a := a.symm) (b := b.symm) e,parallel_symm⟩ rfl rfl

lemma two_reverse (a b : G.Dart) :
    twoSteps G a.symm b.symm = twoSteps G a b := by
  rw [twoSteps, Matrix.sub_apply, Matrix.sub_apply, _root_.SimpleGraph.adjMatrix_mul_apply,
    _root_.SimpleGraph.adjMatrix_mul_apply, reverse_neighborhood]
  simp only [parallel_reverse, Matrix.smul_apply, Matrix.one_apply]
  congr 2
  exact if_congr (reversal G).injective.eq_iff rfl rfl

lemma two_diagonal (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : twoSteps G a a = 0 := by
  rw [twoSteps, Matrix.sub_apply, _root_.SimpleGraph.adjMatrix_mul_self_apply_self, parallel_degree h]
  norm_num

lemma two_off (n : a ≠ b) : twoSteps G a b =
    ∑ d ∈ (parallel G).neighborFinset a, (parallel G).adjMatrix ℚ d b := by
  rw [twoSteps, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right n, smul_zero,
    sub_zero, _root_.SimpleGraph.adjMatrix_mul_apply]

lemma two_path (h : G.IsSRGWith 99 14 1 2) (n : twoSteps G a b ≠ 0) :
    ∃ d, (parallel G).Adj a d ∧ (parallel G).Adj d b := by
  have t : a ≠ b := fun p => n (p ▸ two_diagonal h a)
  rw [two_off t] at n
  by_contra! e
  apply n
  refine sum_eq_zero fun d m => ?_
  rw [_root_.SimpleGraph.adjMatrix_apply,
    ite_eq_right (e d ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))]

lemma path_cross (h : G.IsSRGWith 99 14 1 2) (n : twoSteps G a b ≠ 0) : a.snd ≠ b.fst := by
  obtain ⟨d,i,j⟩ := two_path h n
  exact fun p => (square_iff.mp j).rot.missing h (p ▸ (square_iff.mp i).2.2.2.1.symm)

lemma near_reverse (h : G.IsSRGWith 99 14 1 2) (e : G.Adj a.fst b.fst) :
    twoSteps G a b.symm = 0 := by
  by_contra n
  obtain ⟨d,i,j⟩ := two_path h n
  have t : b.fst ∈ Diagonal.common G a.fst d.snd :=
    Diagonal.mem_common.mpr ⟨e,(square_iff.mp j).2.2.2.1⟩
  rw [(square_iff.mp i).parents h, mem_insert, mem_singleton] at t
  rcases t with p|p
  · have s := parallel_inj h (parallel_symm i.symm) (parallel_symm j) p.symm
    have q : a = b.symm := (reversal G).injective s
    exact n (q ▸ two_diagonal h a)
  · exact (square_iff.mp j).1 p.symm

lemma near_bound (h : G.IsSRGWith 99 14 1 2) (e : G.Adj a.fst b.fst) :
    twoSteps G a b ≤ 1 := by
  have n : a ≠ b := fun p => e.ne (p ▸ rfl)
  rw [two_off n]
  by_cases t : ∃ d, (parallel G).Adj a d ∧ (parallel G).Adj d b
  · obtain ⟨d,i,j⟩ := t
    rw [sum_eq_single_of_mem d ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr i),
      _root_.SimpleGraph.adjMatrix_apply, ite_eq_left j]
    · intro u m q
      have l := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
      rw [_root_.SimpleGraph.adjMatrix_apply, ite_eq_right]
      intro k
      exact q (parallel_inj h l i (Diagonal.unique h e (square_iff.mp l).2.2.2.2.2.symm
        (square_iff.mp k).2.2.2.2.2 (square_iff.mp i).2.2.2.2.2.symm (square_iff.mp j).2.2.2.2.2))
  · push Not at t
    rw [sum_eq_zero]
    · norm_num
    intro d m
    rw [_root_.SimpleGraph.adjMatrix_apply,
      ite_eq_right (t d ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))]

def firstContact (a b : G.Dart) := G.adjMatrix ℚ a.fst b.fst

omit [Fintype V] [DecidableEq V] in
lemma first_comm (a b : G.Dart) : firstContact a b = firstContact b a := by
  simp only [firstContact, _root_.SimpleGraph.adjMatrix_apply]
  exact if_congr (_root_.SimpleGraph.adj_comm _ _ _) rfl rfl

lemma first_neighbor (h : G.IsSRGWith 99 14 1 2) (e : (parallel G).Adj a d) :
    ∑ b ∈ (parallel G).neighborFinset d, firstContact a b = 1 := by
  obtain ⟨z,i,j⟩ := Diagonal.triangle h d.adj
  have t := square_iff.mp e
  have k := t.2.2.2.2.2.symm
  obtain ⟨w,l,m⟩ := Diagonal.triangle h k
  have n : w ≠ d.snd := fun p => t.missing h (p ▸ l)
  have f : w ≠ z := by
    intro p
    subst z
    exact t.1 (Diagonal.unique h m k.symm l.symm d.adj j.symm)
  unfold firstContact
  rw [parallel_sum h i j (fun x => G.adjMatrix ℚ a.fst x),
    sum_eq_single_of_mem w (by simp [exterior, f, n, m]), _root_.SimpleGraph.adjMatrix_apply,
    ite_eq_left l]
  intro y u g
  simp only [exterior, mem_erase, _root_.SimpleGraph.mem_neighborFinset] at u
  rw [_root_.SimpleGraph.adjMatrix_apply, ite_eq_right]
  exact fun q => g (Diagonal.unique h k q u.2.2 l m)

lemma two_first (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    ∑ b, twoSteps G a b * firstContact a b = 12 := by
  have t (b : G.Dart) : twoSteps G a b * firstContact a b =
      ∑ d ∈ (parallel G).neighborFinset a, (parallel G).adjMatrix ℚ d b * firstContact a b := by
    by_cases q : a = b
    · subst b
      simp [firstContact]
    rw [two_off q, sum_mul]
  simp_rw [t]
  rw [sum_comm]
  have z (d : G.Dart) (m : d ∈ (parallel G).neighborFinset a) :
      ∑ b, (parallel G).adjMatrix ℚ d b * firstContact a b = 1 := by
    change ((parallel G).adjMatrix ℚ *ᵥ firstContact a) d = _
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
    exact first_neighbor h ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
  rw [sum_congr rfl z, sum_const, _root_.SimpleGraph.card_neighborFinset_eq_degree, parallel_degree h]
  norm_num

lemma two_second (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    ∑ b : G.Dart, twoSteps G a b * firstContact a.symm b.symm = 12 := by
  rw [← reverse_sum (fun b : G.Dart => twoSteps G a b * firstContact a.symm b.symm)]
  simp only [_root_.SimpleGraph.Dart.symm_symm]
  have z := two_first h a.symm
  convert z using 1
  refine sum_congr rfl fun b _ => ?_
  rw [← two_reverse a b.symm, _root_.SimpleGraph.Dart.symm_symm]

def arrival (a b : G.Dart) : ℚ := twoSteps G a b - 4 * (parallel G).adjMatrix ℚ a b

def folded (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix G.Dart G.Dart ℚ :=
  Matrix.of fun a b => arrival a b + arrival a b.symm

lemma folded_flip (a b : G.Dart) : folded G a b.symm = folded G a b := by
  simp only [folded, Matrix.of_apply, _root_.SimpleGraph.Dart.symm_symm, add_comm]

lemma folded_reverse (a b : G.Dart) : folded G a.symm b.symm = folded G a b := by
  simp only [folded, Matrix.of_apply, arrival, two_reverse, parallel_reverse]

lemma contact_square (h : G.IsSRGWith 99 14 1 2) (n : twoSteps G a b ≠ 0)
    (i : G.Adj a.fst b.fst) (j : G.Adj a.snd b.snd) : (parallel G).Adj a b := by
  have t : twoSteps G a.symm b.symm ≠ 0 := by rwa [two_reverse]
  exact square_iff.mpr ⟨path_cross h t, path_cross h n, a.adj, j, b.adj.symm, i.symm⟩

lemma folded_cost (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    folded G a b * arrival a b ≤
        4 * twoSteps G a b - 3 * (twoSteps G a b * firstContact a b) -
        3 * (twoSteps G a b * firstContact a.symm b.symm) + 16 * (parallel G).adjMatrix ℚ a b := by
  have n := (steps_entries h a b).1
  have t := (steps_entries h a b).2
  have u := (steps_entries h a b.symm).2
  have z : 0 ≤ (parallel G).adjMatrix ℚ a b.symm := by
    rw [_root_.SimpleGraph.adjMatrix_apply]
    split <;> norm_num
  have p := mul_nonneg n z
  have near (i : G.Adj a.fst b.fst ∨ G.Adj a.snd b.snd) :
      twoSteps G a b ≤ 1 ∧ twoSteps G a b.symm = 0 := by
    rcases i with i|i
    · exact ⟨near_bound h i, near_reverse h i⟩
    · have l := near_bound h (a := a.symm) (b := b.symm) i
      have m := near_reverse h (a := a.symm) (b := b.symm) i
      rw [two_reverse] at l m
      exact ⟨l,m⟩
  simp only [folded, Matrix.of_apply, arrival, firstContact, _root_.SimpleGraph.adjMatrix_apply]
  simp only [_root_.SimpleGraph.adjMatrix_apply] at z p
  change _ ≤ 4 * twoSteps G a b - 3 * (twoSteps G a b * if G.Adj a.fst b.fst then 1 else 0) -
    3 * (twoSteps G a b * if G.Adj a.snd b.snd then 1 else 0) +
    16 * (if (parallel G).Adj a b then 1 else 0)
  by_cases e : (parallel G).Adj a b
  · have l := square_iff.mp e
    have i := l.2.2.2.2.2.symm
    have j := l.2.2.2.1
    have q : ¬ (parallel G).Adj a b.symm := fun r => (square_iff.mp r).missing h i
    rw [ite_eq_left e, ite_eq_left i, ite_eq_left j, ite_eq_right q, (near (.inl i)).2]
    nlinarith
  rw [ite_eq_right e]
  by_cases i : G.Adj a.fst b.fst
  · rw [ite_eq_left i, (near (.inl i)).2]
    by_cases j : G.Adj a.snd b.snd
    · have l : twoSteps G a b = 0 := by
        by_contra v
        exact e (contact_square h v i j)
      simp [l]
    rw [ite_eq_right j]
    nlinarith [(near (.inl i)).1]
  rw [ite_eq_right i]
  by_cases j : G.Adj a.snd b.snd
  · rw [ite_eq_left j, (near (.inr j)).2]
    nlinarith [(near (.inr j)).1]
  rw [ite_eq_right j]
  nlinarith [mul_le_mul_of_nonneg_right u n]

lemma folded_sq (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : ∑ b, (folded G a b)^2 ≤ 1296 := by
  have t := sum_le_sum (s := univ) (fun b _ => folded_cost h a b)
  have f : ∑ b, (parallel G).adjMatrix ℚ a b = 12 := by
    simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using
      (show ((parallel G).adjMatrix ℚ *ᵥ (1 : G.Dart → ℚ)) a = 12 by
        simp [_root_.SimpleGraph.adjMatrix_mulVec_apply, parallel_degree h])
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, two_first h, two_second h, steps_sum h,
    f] at t
  have q (b : G.Dart) : (folded G a b)^2 =
      folded G a b * arrival a b + folded G a b.symm * arrival a b.symm := by
    rw [folded_flip]
    change (arrival a b + arrival a b.symm)^2 = _
    rw [← mul_add, pow_two]
    rfl
  simp_rw [q]
  rw [sum_add_distrib, reverse_sum (fun b => folded G a b * arrival a b)]
  linarith

end Conway99.Correspondence
