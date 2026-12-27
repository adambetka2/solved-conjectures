module

public import Conway99.EigenVectors

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure IsRoot (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℤ) : Prop where
  eigen : IsEigenvector G b
  norm : ∑ v, b v ^ 2 = 14

omit [DecidableEq V] in
theorem IsRoot.neg {b : V → ℤ} (h : IsRoot G b) : IsRoot G (-b) :=
  ⟨h.eigen.neg, by simpa using h.norm⟩

omit [DecidableEq V] in
theorem IsRoot.ne_zero {b : V → ℤ} (h : IsRoot G b) : b ≠ 0 := by
  rintro rfl
  have h1 := h.norm
  simp at h1

theorem IsRoot.sum_pos (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) :
    ∑ v, posPart b v = 7 := by
  have h1 := h.eigen.seven_le hG h.ne_zero
  have h2 := h.eigen.sum_parts hG
  have h3 := sum_abs_defect b
  have h4 : 0 ≤ ∑ v, |b v| * (|b v| - 1) := Finset.sum_nonneg fun v _ => abs_defect_nonneg _
  have h5 := h.norm
  omega

theorem IsRoot.values (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) (v : V) :
    b v = 0 ∨ b v = 1 ∨ b v = -1 := by
  have h1 := h.sum_pos hG
  have h2 := h.eigen.sum_parts hG
  have h3 := sum_abs_defect b
  rw [h.norm, h2, h1] at h3
  have h4 : ∑ v, |b v| * (|b v| - 1) = 0 := by omega
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => abs_defect_nonneg (b v)).mp h4 v
    (Finset.mem_univ v)
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact Or.inl (abs_eq_zero.mp h6)
  · exact Or.inr (abs_eq (by norm_num) |>.mp (by omega))

theorem IsRoot.sum_neg_sq (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) :
    ∑ v, posPart b v ^ 2 = 7 ∧ ∑ v, negPart b v ^ 2 = 7 := by
  have h1 : ∀ c : V → ℤ, IsRoot G c → ∑ v, posPart c v ^ 2 = 7 := by
    intro c hc
    rw [← hc.sum_pos hG]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold posPart
    rcases hc.values hG v with h2 | h2 | h2 <;> rw [h2] <;> norm_num
  refine ⟨h1 b h, ?_⟩
  have h2 := h1 (-b) h.neg
  rwa [posPart_neg] at h2

theorem IsRoot.negSum_values (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) :
    (∀ v, b v = 1 → neighborSum G (negPart b) v = 4) ∧
      (∀ v, b v ≠ 1 → neighborSum G (negPart b) v = 0 ∨ neighborSum G (negPart b) v = 1) ∧
      ∀ v, b v = -1 → neighborSum G (negPart b) v = 0 := by
  have h1 := h.eigen.defect_identity hG
  rw [(h.sum_neg_sq hG).1, (h.sum_neg_sq hG).2, h.sum_pos hG] at h1
  norm_num at h1
  have h2 : ∀ v, 0 ≤ (neighborSum G (negPart b) v - 4 * posPart b v) *
      (neighborSum G (negPart b) v + 4 * posPart b v - 1) := fun v =>
    sq_gap (le_max_right _ _) (h.eigen.four_mul_le v)
  have h0 : ∀ v, 0 ≤ neighborSum G (negPart b) v := fun v =>
    neighborSum_nonneg (fun w => le_max_right _ _) v
  have h3 : ∀ v, 0 ≤ negPart b v * neighborSum G (negPart b) v := fun v =>
    mul_nonneg (le_max_right _ _) (h0 v)
  have h4 := Finset.sum_nonneg fun v (_ : v ∈ univ) => h2 v
  have h5 := Finset.sum_nonneg fun v (_ : v ∈ univ) => h3 v
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => h2 v).mp (by linarith)
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => h3 v).mp (by linarith)
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have h8 := h6 v (Finset.mem_univ v)
    have h9 : posPart b v = 1 := by simp [posPart, hv]
    rw [h9] at h8
    rcases mul_eq_zero.mp h8 with h10 | h10
    · linarith
    · linarith [h0 v]
  · have h8 := h6 v (Finset.mem_univ v)
    have h9 : posPart b v = 0 := by
      unfold posPart
      rcases h.values hG v with h2 | h2 | h2
      · rw [h2]; norm_num
      · exact absurd h2 hv
      · rw [h2]; norm_num
    rw [h9] at h8
    rcases mul_eq_zero.mp h8 with h10 | h10
    · left; linarith
    · right; linarith
  · have h8 := h7 v (Finset.mem_univ v)
    have h9 : negPart b v = 1 := by simp [negPart, hv]
    rwa [h9, one_mul] at h8

theorem two_le_neighborSum {c : V → ℤ} (hc : ∀ v, 0 ≤ c v) {v x y : V} (hxy : x ≠ y)
    (hx : G.Adj v x) (hy : G.Adj v y) (h1 : 1 ≤ c x) (h2 : 1 ≤ c y) :
    2 ≤ neighborSum G c v := by
  have h3 : ∑ w ∈ ({x, y} : Finset V), G.adjMatrix ℤ v w * c w ≤ neighborSum G c v := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ =>
      mul_nonneg ?_ (hc w)
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  rw [Finset.sum_pair hxy] at h3
  simp only [SimpleGraph.adjMatrix_apply, hx, hy, ↓reduceIte, one_mul] at h3
  linarith

omit [DecidableEq V] in
theorem one_le_neighborSum {c : V → ℤ} (hc : ∀ v, 0 ≤ c v) {v x : V} (hx : G.Adj v x)
    (h1 : 1 ≤ c x) : 1 ≤ neighborSum G c v := by
  have h3 : G.adjMatrix ℤ v x * c x ≤ neighborSum G c v :=
    Finset.single_le_sum (f := fun w => G.adjMatrix ℤ v w * c w) (fun w _ =>
      mul_nonneg (by rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num) (hc w))
      (Finset.mem_univ x)
  simp only [SimpleGraph.adjMatrix_apply, hx, ↓reduceIte, one_mul] at h3
  linarith

theorem IsRoot.not_adj (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) {x y : V}
    (hx : b x = -1) (hy : b y = -1) : ¬ G.Adj x y := by
  intro hxy
  have h1 := (h.negSum_values hG).2.2 x hx
  have h2 : 1 ≤ neighborSum G (negPart b) x :=
    one_le_neighborSum (fun w => le_max_right _ _) hxy (by simp [hy])
  omega

theorem IsRoot.common_neighbor (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) {x y v : V}
    (hxy : x ≠ y) (hx : b x = -1) (hy : b y = -1) (hvx : G.Adj v x) (hvy : G.Adj v y) :
    b v = 1 := by
  by_contra hv
  have h1 := (h.negSum_values hG).2.1 v hv
  have h2 : 2 ≤ neighborSum G (negPart b) v :=
    two_le_neighborSum (fun w => le_max_right _ _) hxy hvx hvy (by simp [hx])
      (by simp [hy])
  omega

theorem root_pair_count (hG : IsConway99 G) {b c : V → ℤ} (hb : IsRoot G b) (hc : IsRoot G c) :
    ((univ.filter fun v => b v = -1 ∧ c v = -1).offDiag).card ≤
      ((univ.filter fun v => b v = 1 ∧ c v = 1).offDiag).card := by
  set A := univ.filter fun v => b v = -1 ∧ c v = -1 with hA
  set C := univ.filter fun v => b v = 1 ∧ c v = 1 with hC
  let N : V × V → Finset V := fun p => G.commonNeighborFinset p.1 p.2
  have hcard : ∀ p : V × V, p.1 ≠ p.2 → ¬ G.Adj p.1 p.2 → (N p).offDiag.card = 2 := by
    intro p hp hadj
    rw [Finset.offDiag_card, hG.card_commonNeighborFinset_not_adj hp hadj]
  have hNA : ∀ p ∈ A.offDiag, (N p).offDiag.card = 2 := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    exact hcard p hp.2.2 (hb.not_adj hG (Finset.mem_filter.mp hp.1).2.1
      (Finset.mem_filter.mp hp.2.1).2.1)
  have hNC : ∀ p ∈ C.offDiag, (N p).offDiag.card = 2 := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    refine hcard p hp.2.2 (hb.neg.not_adj hG ?_ ?_)
    · simp [(Finset.mem_filter.mp hp.1).2.1]
    · simp [(Finset.mem_filter.mp hp.2.1).2.1]
  have hsub : ∀ p ∈ A.offDiag, N p ⊆ C := by
    intro p hp v hv
    rw [Finset.mem_offDiag] at hp
    have h1 := (Finset.mem_filter.mp hp.1).2
    have h2 := (Finset.mem_filter.mp hp.2.1).2
    have h3 := (G.mem_commonNeighborFinset).mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      hb.common_neighbor hG hp.2.2 h1.1 h2.1 (G.symm h3.1) (G.symm h3.2),
      hc.common_neighbor hG hp.2.2 h1.2 h2.2 (G.symm h3.1) (G.symm h3.2)⟩
  have h1 : ∑ p ∈ A.offDiag, (N p).offDiag.card =
      ∑ p ∈ A.offDiag, ∑ r ∈ C.offDiag, if r ∈ (N p).offDiag then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.offDiag_mono (hsub p hp))]
    simp
  have h2 : ∀ r ∈ C.offDiag, (∑ p ∈ A.offDiag, if r ∈ (N p).offDiag then 1 else 0) ≤ 2 := by
    intro r hr
    rw [← hNC r hr, Finset.sum_boole]
    simp only [Nat.cast_id]
    refine Finset.card_le_card fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_offDiag] at hp
    rw [Finset.mem_offDiag]
    have h3 := (G.mem_commonNeighborFinset).mp hp.2.1
    have h4 := (G.mem_commonNeighborFinset).mp hp.2.2.1
    exact ⟨(G.mem_commonNeighborFinset).mpr ⟨G.symm h3.1, G.symm h4.1⟩,
      (G.mem_commonNeighborFinset).mpr ⟨G.symm h3.2, G.symm h4.2⟩, hp.1.2.2⟩
  have h3 : A.offDiag.card * 2 ≤ C.offDiag.card * 2 := by
    calc A.offDiag.card * 2 = ∑ p ∈ A.offDiag, (N p).offDiag.card := by
          rw [Finset.sum_congr rfl hNA, Finset.sum_const, smul_eq_mul]
      _ = ∑ r ∈ C.offDiag, ∑ p ∈ A.offDiag, if r ∈ (N p).offDiag then 1 else 0 := by
          rw [h1, Finset.sum_comm]
      _ ≤ ∑ _r ∈ C.offDiag, 2 := Finset.sum_le_sum h2
      _ = C.offDiag.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
  omega

theorem inner_ne_seven (hG : IsConway99 G) {b c : V → ℤ} (hb : IsRoot G b) (hc : IsRoot G c) :
    ∑ v, b v * c v ≠ 7 := by
  intro h
  have hd : IsRoot G (b - c) := by
    refine ⟨hb.eigen.sub hc.eigen, ?_⟩
    have h1 : ∑ v, (b - c) v ^ 2 = ∑ v, b v ^ 2 + ∑ v, c v ^ 2 - 2 * ∑ v, b v * c v := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by simp only [Pi.sub_apply]; ring
    rw [h1, hb.norm, hc.norm, h]
    norm_num
  have h1 := root_pair_count hG hb hc
  have h2 := root_pair_count hG hb.neg hc.neg
  simp only [Pi.neg_apply, neg_eq_iff_eq_neg, neg_neg] at h2
  have h3 : ((univ.filter fun v => b v = -1 ∧ c v = -1).card : ℤ) +
      (univ.filter fun v => b v = 1 ∧ c v = 1).card = 7 := by
    rw [← h, Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h4 := hd.values hG v
    simp only [Pi.sub_apply] at h4
    rcases hb.values hG v with h5 | h5 | h5 <;> rcases hc.values hG v with h6 | h6 | h6 <;>
      rw [h5, h6] at h4 ⊢ <;> first | (norm_num; done) | (norm_num at h4)
  rw [Finset.offDiag_card, Finset.offDiag_card] at h1 h2
  set i := (univ.filter fun v => b v = -1 ∧ c v = -1).card
  set j := (univ.filter fun v => b v = 1 ∧ c v = 1).card
  have h4 : j = 7 - i := by omega
  have h5 : i ≤ 7 := by omega
  rw [h4] at h1 h2
  interval_cases i <;> omega

theorem root_inner (hG : IsConway99 G) {b c : V → ℤ} (hb : IsRoot G b) (hc : IsRoot G c)
    (h7 : (7 : ℤ) ∣ ∑ v, b v * c v) : ∑ v, b v * c v = 0 ∨ b = c ∨ b = -c := by
  have key : ∀ d : V → ℤ, IsRoot G d → 14 ≤ ∑ v, b v * d v → b = d := by
    intro d hd h
    have h1 : ∑ v, (b v - d v) ^ 2 = 28 - 2 * ∑ v, b v * d v := by
      have h2 : ∑ v, (b v - d v) ^ 2 = ∑ v, b v ^ 2 + ∑ v, d v ^ 2 - 2 * ∑ v, b v * d v := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [h2, hb.norm, hd.norm]
      norm_num
    have h3 : 0 ≤ ∑ v, (b v - d v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg (b v - d v)).mp
      (show ∑ v, (b v - d v) ^ 2 = 0 by omega)
    funext v
    have h5 := pow_eq_zero_iff (two_ne_zero) |>.mp (h4 v (Finset.mem_univ v))
    omega
  have hneg : ∑ v, b v * (-c) v = -∑ v, b v * c v := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp
  have h1 := inner_ne_seven hG hb hc
  have h2 := inner_ne_seven hG hb hc.neg
  rw [hneg] at h2
  by_cases h3 : 14 ≤ ∑ v, b v * c v
  · exact Or.inr (Or.inl (key c hc h3))
  · by_cases h4 : ∑ v, b v * c v ≤ -14
    · exact Or.inr (Or.inr (key (-c) hc.neg (by rw [hneg]; omega)))
    · left
      omega

end Conway99
