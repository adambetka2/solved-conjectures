module

public import Conway99.RootVectors

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def farIndicator (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℤ) (v : V) : ℤ :=
  if b v = 0 ∧ neighborSum G (negPart b) v = 0 then 1 else 0

omit [DecidableEq V] in
theorem farIndicator_mem (b : V → ℤ) (v : V) :
    farIndicator G b v = 0 ∨ farIndicator G b v = 1 := by
  unfold farIndicator
  split_ifs <;> simp

theorem IsRoot.negSum_eq (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) (v : V) :
    neighborSum G (negPart b) v =
      1 + 3 * b v ^ 2 - farIndicator G b v - 4 * negPart b v := by
  obtain ⟨h1, h2, h3⟩ := h.negSum_values hG
  unfold farIndicator
  rcases h.values hG v with hv | hv | hv
  · have h4 : negPart b v = 0 := by simp [negPart, hv]
    rcases h2 v (by omega) with h5 | h5 <;> simp [h4, h5, hv]
  · have h4 : negPart b v = 0 := by simp [negPart, hv]
    simp [h4, h1 v hv, hv]
  · have h4 : negPart b v = 1 := by simp [negPart, hv]
    simp [h4, h3 v hv, hv]

omit [Fintype V] [DecidableEq V] in
theorem posPart_sub_negPart (b : V → ℤ) (v : V) : posPart b v - negPart b v = b v := by
  rcases part_cases b v with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rw [h1, h2] <;> ring

theorem IsRoot.part_sum (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) (v : V) :
    posPart b v + negPart b v = b v ^ 2 := by
  unfold posPart negPart
  rcases h.values hG v with hv | hv | hv <;> rw [hv] <;> norm_num

omit [DecidableEq V] in
theorem neighborSum_congr {b c : V → ℤ} (h : ∀ v, b v = c v) (v : V) :
    neighborSum G b v = neighborSum G c v := by rw [funext h]

omit [DecidableEq V] in
theorem neighborSum_linear (b c : V → ℤ) (r s : ℤ) (v : V) :
    neighborSum G (fun w => r * b w + s * c w) v =
      r * neighborSum G b v + s * neighborSum G c v := by
  unfold neighborSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem IsRoot.neighborSum_sq (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) (v : V) :
    neighborSum G (fun w => b w ^ 2) v = 2 * neighborSum G (negPart b) v - 4 * b v := by
  have h1 : neighborSum G (fun w => b w ^ 2) v =
      neighborSum G (fun w => 1 * posPart b w + 1 * negPart b w) v :=
    neighborSum_congr (fun w => by rw [one_mul, one_mul, h.part_sum hG]) v
  rw [h1, neighborSum_linear, h.eigen.neighborSum_negPart v]
  ring

theorem neighborSum_one (hG : IsConway99 G) (v : V) : neighborSum G (fun _ => 1) v = 14 := by
  unfold neighborSum
  simp only [mul_one]
  exact sum_adj hG v

theorem IsRoot.sum_negPart (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) :
    ∑ v, negPart b v = 7 := by rw [h.eigen.sum_parts hG, h.sum_pos hG]

theorem IsRoot.neighborSum_far (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) (v : V) :
    neighborSum G (farIndicator G b) v =
      3 * neighborSum G (negPart b) v - 12 * posPart b v := by
  have h1 : ∀ w, farIndicator G b w = 1 * (1 * 1 + 3 * b w ^ 2) +
      (-1) * (1 * neighborSum G (negPart b) w + 4 * negPart b w) := by
    intro w
    have h2 := h.negSum_eq hG w
    linarith
  rw [neighborSum_congr h1, neighborSum_linear, neighborSum_linear (fun _ => 1),
    neighborSum_linear (neighborSum G (negPart b)), neighborSum_one hG, h.neighborSum_sq hG,
    neighborSum_neighborSum hG, h.sum_negPart hG]
  have h3 := posPart_sub_negPart b v
  linarith

theorem IsRoot.sum_far (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) :
    ∑ v, farIndicator G b v = 15 := by
  have h1 := sum_neighborSum hG (negPart b)
  rw [h.sum_negPart hG, Finset.sum_congr rfl fun v _ => h.negSum_eq hG v] at h1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h.norm,
    h.sum_negPart hG, Finset.sum_const, Finset.card_univ, hG.card_eq] at h1
  norm_num at h1
  linarith

omit [DecidableEq V] in
theorem IsRoot.farIndicator_neg {b : V → ℤ} (h : IsRoot G b) :
    farIndicator G (-b) = farIndicator G b := by
  funext v
  unfold farIndicator
  have h1 := h.eigen.neighborSum_negPart v
  rw [negPart_neg]
  refine if_congr ?_ rfl rfl
  simp only [Pi.neg_apply, neg_eq_zero]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨h2, by rw [h1, h3, h2]; norm_num⟩
  · rintro ⟨h2, h3⟩
    refine ⟨h2, ?_⟩
    rw [h3, h2] at h1
    linarith

theorem IsRoot.pair_relation (hG : IsConway99 G) {b c : V → ℤ} (hb : IsRoot G b)
    (hc : IsRoot G c) :
    5 * ∑ v, farIndicator G b v * c v ^ 2 + 3 * ∑ v, b v ^ 2 * c v ^ 2 -
      2 * ∑ v, farIndicator G b v * farIndicator G c v = 12 := by
  have h1 := sum_mul_neighborSum (G := G) (farIndicator G b) (fun w => c w ^ 2)
  have h2 : ∀ v, farIndicator G b v * neighborSum G (fun w => c w ^ 2) v =
      2 * farIndicator G b v + 2 * (farIndicator G b v * c v ^ 2) -
        2 * (farIndicator G b v * farIndicator G c v) := by
    intro v
    rw [hc.neighborSum_sq hG, hc.negSum_eq hG]
    linear_combination (-4 * farIndicator G b v) * (hc.part_sum hG v) +
      (4 * farIndicator G b v) * posPart_sub_negPart c v
  have h3 : ∀ v, neighborSum G (farIndicator G b) v * c v ^ 2 =
      3 * c v ^ 2 - 3 * (b v ^ 2 * c v ^ 2) - 3 * (farIndicator G b v * c v ^ 2) := by
    intro v
    rw [hb.neighborSum_far hG, hb.negSum_eq hG]
    linear_combination (-12 * c v ^ 2) * hb.part_sum hG v
  rw [Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_congr rfl fun v _ => h3 v] at h1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hb.sum_far hG,
    hc.norm] at h1
  linarith

theorem IsRoot.balance (hG : IsConway99 G) {b c : V → ℤ} (hb : IsRoot G b) (hc : IsRoot G c)
    (horth : ∑ v, b v * c v = 0) :
    ∑ v, (farIndicator G b v + posPart b v) * c v = 7 * ∑ v, posPart b v * c v := by
  have h1 := sum_mul_neighborSum (G := G) (farIndicator G b) c
  have h2 : ∀ v, farIndicator G b v * neighborSum G c v = -4 * (farIndicator G b v * c v) := by
    intro v
    rw [hc.eigen v]
    ring
  have h3 : ∀ v, neighborSum G (farIndicator G b) v * c v =
      3 * c v - 3 * (farIndicator G b v * c v) - 6 * (posPart b v * c v) +
        3 * (b v * c v) := by
    intro v
    rw [hb.neighborSum_far hG, hb.negSum_eq hG]
    linear_combination (-9 * c v) * hb.part_sum hG v + 3 * c v * posPart_sub_negPart b v
  rw [Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_congr rfl fun v _ => h3 v] at h1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hc.eigen.sum_eq_zero hG, horth] at h1
  simp only [add_mul, Finset.sum_add_distrib]
  linarith

theorem IsRoot.far_add_pos (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) (v : V) :
    farIndicator G b v + posPart b v = 0 ∨ farIndicator G b v + posPart b v = 1 := by
  unfold farIndicator posPart
  rcases h.values hG v with hv | hv | hv <;> simp only [hv] <;> split_ifs <;> simp_all

theorem IsRoot.no_positive_balance (hG : IsConway99 G) {b c : V → ℤ} (hb : IsRoot G b)
    (hc : IsRoot G c) (horth : ∑ v, b v * c v = 0) : ∑ v, posPart b v * c v ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have horth' : ∑ v, (-b) v * c v = 0 := by
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, horth, neg_zero]
  have hpn : ∑ v, posPart (-b) v * c v = ∑ v, posPart b v * c v := by
    rw [posPart_neg]
    have h1 : ∑ v, b v * c v = ∑ v, posPart b v * c v - ∑ v, negPart b v * c v := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [← sub_mul, posPart_sub_negPart]
    linarith
  have key : ∀ d : V → ℤ, IsRoot G d → ∑ v, d v * c v = 0 → 0 < ∑ v, posPart d v * c v →
      ∀ v, (c v = 1 → farIndicator G d v + posPart d v = 1) ∧
        (c v = -1 → farIndicator G d v + posPart d v = 0) := by
    intro d hd ho hp
    have h1 := hd.balance hG hc ho
    have h2 : ∀ v, 0 ≤ posPart c v - (farIndicator G d v + posPart d v) * c v := by
      intro v
      unfold posPart at *
      rcases hd.far_add_pos hG v with h3 | h3 <;> unfold posPart at h3 <;> rw [h3] <;>
        rcases hc.values hG v with h4 | h4 | h4 <;> rw [h4] <;> norm_num
    have h3 : ∑ v, (posPart c v - (farIndicator G d v + posPart d v) * c v) = 0 := by
      have h4 := Finset.sum_nonneg fun v (_ : v ∈ univ) => h2 v
      have h5 : ∑ v, (posPart c v - (farIndicator G d v + posPart d v) * c v) =
          7 - 7 * ∑ v, posPart d v * c v := by
        rw [Finset.sum_sub_distrib, h1, hc.sum_pos hG]
      omega
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => h2 v).mp h3
    intro v
    have h5 := h4 v (Finset.mem_univ v)
    constructor
    · intro hv
      have h6 : posPart c v = 1 := by simp [posPart, hv]
      rw [hv, h6] at h5
      linarith
    · intro hv
      have h6 : posPart c v = 0 := by simp [posPart, hv]
      rw [hv, h6] at h5
      linarith
  have h1 := key b hb horth hcon
  have h2 := key (-b) hb.neg horth' (by rw [hpn]; exact hcon)
  rw [hb.farIndicator_neg, posPart_neg] at h2
  have h3 : ∑ v, posPart b v * c v = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    have h4 : 0 ≤ farIndicator G b v := by
      rcases farIndicator_mem (G := G) b v with h | h <;> omega
    have h5 : 0 ≤ posPart b v := le_max_right _ _
    rcases hc.values hG v with hv | hv | hv
    · rw [hv, mul_zero]
    · have h6 := (h1 v).1 hv
      have h7 := (h2 v).1 hv
      have h8 : posPart b v = negPart b v := by omega
      have h9 : posPart b v = 0 := by
        rcases part_cases b v with ⟨h10, h11, -⟩ | ⟨h10, -, -⟩ <;> omega
      rw [h9, zero_mul]
    · have h6 := (h1 v).2 hv
      have h9 : posPart b v = 0 := by omega
      rw [h9, zero_mul]
  omega

theorem IsRoot.balanced (hG : IsConway99 G) {b c : V → ℤ} (hb : IsRoot G b) (hc : IsRoot G c)
    (horth : ∑ v, b v * c v = 0) : ∑ v, posPart b v * c v = 0 := by
  have h1 := hb.no_positive_balance hG hc horth
  have horth' : ∑ v, b v * (-c) v = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, horth, neg_zero]
  have h2 := hb.no_positive_balance hG hc.neg horth'
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h2
  linarith

theorem neighborSum_negPart_card (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) (v : V) :
    neighborSum G (negPart b) v = ((univ.filter fun u => G.Adj v u ∧ b u = -1).card : ℤ) := by
  unfold neighborSum
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [SimpleGraph.adjMatrix_apply]
  unfold negPart
  rcases h.values hG u with hu | hu | hu <;> by_cases ha : G.Adj v u <;> simp [hu, ha]

theorem neighborSum_posPart_card (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) (v : V) :
    neighborSum G (posPart b) v = ((univ.filter fun u => G.Adj v u ∧ b u = 1).card : ℤ) := by
  have h1 := neighborSum_negPart_card hG h.neg v
  rw [negPart_neg] at h1
  simpa using h1

theorem IsRoot.card_neg (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) :
    (univ.filter fun u => b u = -1).card = 7 := by
  have h1 := h.sum_negPart hG
  have h2 : ∑ v, negPart b v = ((univ.filter fun u => b u = -1).card : ℤ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold negPart
    rcases h.values hG u with hu | hu | hu <;> simp [hu]
  rw [h2] at h1
  exact_mod_cast h1

theorem IsRoot.coclique (hG : IsConway99 G) {b : V → ℤ} (h : IsRoot G b) {x y : V}
    (hx : farIndicator G b x + posPart b x = 1) (hy : farIndicator G b y + posPart b y = 1) :
    ¬ G.Adj x y := by
  intro hxy
  have hz : ∀ v, farIndicator G b v + posPart b v = 1 → neighborSum G (farIndicator G b) v = 0 ∧
      neighborSum G (posPart b) v = 0 := by
    intro v hv
    have h1 := h.neighborSum_far hG v
    have h2 := h.negSum_eq hG v
    have h3 := h.eigen.neighborSum_negPart v
    have h4 := h.part_sum hG v
    have h5 := posPart_sub_negPart b v
    rcases h.values hG v with h6 | h6 | h6
    · rw [h6] at h2 h3 h4 h5
      constructor <;> linarith
    · rw [h6] at h2 h3 h4 h5
      constructor <;> linarith
    · exfalso
      have h7 : posPart b v = 0 := by simp [posPart, h6]
      have h8 : farIndicator G b v = 0 := by simp [farIndicator, h6]
      omega
  have h1 := hz x hx
  have h2 : 0 ≤ farIndicator G b y := by
    rcases farIndicator_mem (G := G) b y with h | h <;> omega
  have h3 : 0 ≤ posPart b y := le_max_right _ _
  have h4 : ∀ v, 0 ≤ farIndicator G b v := fun v => by
    rcases farIndicator_mem (G := G) b v with h | h <;> omega
  rcases eq_or_lt_of_le h2 with h5 | h5
  · have := one_le_neighborSum (c := posPart b) (fun w => le_max_right _ _) hxy (by omega)
    omega
  · have := one_le_neighborSum (c := farIndicator G b) h4 hxy (by omega)
    omega

theorem IsRoot.meet_le_one (hG : IsConway99 G) {b c : V → ℤ} (hb : IsRoot G b)
    (hc : IsRoot G c) (horth : ∑ v, b v * c v = 0) :
    ∑ v, (farIndicator G b v + posPart b v) * posPart c v ≤ 1 := by
  have hcard : ∀ d : V → ℤ, IsRoot G d →
      ∑ v, (farIndicator G b v + posPart b v) * posPart d v =
      ((univ.filter fun v => farIndicator G b v + posPart b v = 1 ∧ d v = 1).card : ℤ) := by
    intro d hd
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rcases hb.far_add_pos hG u with h1 | h1 <;> rw [h1] <;> unfold posPart <;>
      rcases hd.values hG u with hu | hu | hu <;> simp [hu]
  have heq : ∑ v, (farIndicator G b v + posPart b v) * posPart c v =
      ∑ v, (farIndicator G b v + posPart b v) * posPart (-c) v := by
    have h1 := hb.balance hG hc horth
    rw [hb.balanced hG hc horth, mul_zero] at h1
    rw [posPart_neg, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h1]
    exact Finset.sum_congr rfl fun v _ => by rw [← mul_sub, posPart_sub_negPart]
  by_contra hcon
  push Not at hcon
  have h1 := hcon
  rw [hcard c hc] at h1
  have h2 := hcon
  rw [heq, hcard (-c) hc.neg] at h2
  set Hp := univ.filter fun v => farIndicator G b v + posPart b v = 1 ∧ c v = 1 with hHp
  set Hn := univ.filter fun v => farIndicator G b v + posPart b v = 1 ∧ (-c) v = 1 with hHn
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by exact_mod_cast h1 : 1 < Hp.card)
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  let N : V → Finset V := fun v => univ.filter fun u => G.Adj v u ∧ c u = -1
  have hN : ∀ v, c v = 1 → (N v).card = 4 := by
    intro v hv
    have h3 := (hc.negSum_values hG).1 v hv
    rw [neighborSum_negPart_card hG hc] at h3
    exact_mod_cast h3
  have hinter : (N x ∩ N y).card ≤ 2 := by
    rw [← hG.card_commonNeighborFinset_not_adj hxy (hb.coclique hG hx'.1 hy'.1)]
    refine Finset.card_le_card fun u hu => ?_
    simp only [N, Finset.mem_inter, Finset.mem_filter] at hu
    exact (G.mem_commonNeighborFinset).mpr ⟨hu.1.2.1, hu.2.2.1⟩
  have hunion := Finset.card_union_add_card_inter (N x) (N y)
  rw [hN x hx'.2, hN y hy'.2] at hunion
  have hdisj : Disjoint (N x ∪ N y) Hn := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    have h3 := (Finset.mem_filter.mp hu').2.1
    simp only [N, Finset.mem_union, Finset.mem_filter] at hu
    rcases hu with hu | hu
    · exact hb.coclique hG hx'.1 h3 hu.2.1
    · exact hb.coclique hG hy'.1 h3 hu.2.1
  have hsub : (N x ∪ N y) ∪ Hn ⊆ univ.filter fun u => c u = -1 := by
    intro u hu
    simp only [N, hHn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Pi.neg_apply] at hu ⊢
    rcases hu with (hu | hu) | hu
    · exact hu.2
    · exact hu.2
    · linarith [hu.2]
  have h4 := Finset.card_le_card hsub
  rw [hc.card_neg hG, Finset.card_union_of_disjoint hdisj] at h4
  have h5 : 1 < Hn.card := by exact_mod_cast h2
  omega

theorem root_pair_structure (hG : IsConway99 G) {b c : V → ℤ} (hb : IsRoot G b)
    (hc : IsRoot G c) (horth : ∑ v, b v * c v = 0) :
    (∀ v, farIndicator G b v * c v ^ 2 = 0) ∧
      (∀ v, farIndicator G b v * farIndicator G c v = 0) ∧
      ∑ v, posPart b v * posPart c v = 1 := by
  have hbn : ∑ v, (-b) v * c v = 0 := by
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, horth, neg_zero]
  have hcn : ∑ v, b v * (-c) v = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, horth, neg_zero]
  have hbcn : ∑ v, (-b) v * (-c) v = 0 := by
    simp only [Pi.neg_apply, neg_mul_neg, horth]
  have h1 := hb.meet_le_one hG hc horth
  have h2 := hb.meet_le_one hG hc.neg hcn
  have h3 := hb.neg.meet_le_one hG hc hbn
  have h4 := hb.neg.meet_le_one hG hc.neg hbcn
  rw [hb.farIndicator_neg] at h3 h4
  simp only [posPart_neg] at h2 h3 h4
  have h5 := hb.pair_relation hG hc
  have hF : ∀ d : V → ℤ, ∀ v, 0 ≤ farIndicator G d v := fun d v => by
    rcases farIndicator_mem (G := G) d v with h | h <;> omega
  have hsum : ∑ v, (farIndicator G b v + posPart b v) * posPart c v +
      ∑ v, (farIndicator G b v + posPart b v) * negPart c v +
      (∑ v, (farIndicator G b v + negPart b v) * posPart c v +
      ∑ v, (farIndicator G b v + negPart b v) * negPart c v) =
      2 * ∑ v, farIndicator G b v * c v ^ 2 + ∑ v, b v ^ 2 * c v ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hb.part_sum hG v, ← hc.part_sum hG v]
    ring
  have ha : 0 ≤ ∑ v, farIndicator G b v * c v ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hF b v) (sq_nonneg _)
  have hd : 0 ≤ ∑ v, farIndicator G b v * farIndicator G c v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hF b v) (hF c v)
  have ha0 : ∑ v, farIndicator G b v * c v ^ 2 = 0 := by linarith
  have hd0 : ∑ v, farIndicator G b v * farIndicator G c v = 0 := by linarith
  have h6 : ∀ v, farIndicator G b v * c v ^ 2 = 0 := fun v =>
    (Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (hF b v) (sq_nonneg (c v))).mp ha0 v
      (Finset.mem_univ v)
  refine ⟨h6, fun v => (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (hF b v) (hF c v)).mp hd0 v (Finset.mem_univ v), ?_⟩
  have h7 : ∑ v, (farIndicator G b v + posPart b v) * posPart c v = 1 := by linarith
  rw [← h7]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases mul_eq_zero.mp (h6 v) with h8 | h8
  · rw [h8, zero_add]
  · have h9 : posPart c v = 0 := by
      have : c v = 0 := pow_eq_zero_iff two_ne_zero |>.mp h8
      simp [posPart, this]
    rw [h9, mul_zero, mul_zero]

theorem root_quadrant (hG : IsConway99 G) {b c : V → ℤ} (hb : IsRoot G b) (hc : IsRoot G c)
    (horth : ∑ v, b v * c v = 0) : (univ.filter fun v => b v = 1 ∧ c v = 1).card = 1 := by
  have h1 := (root_pair_structure hG hb hc horth).2.2
  have h2 : ∑ v, posPart b v * posPart c v =
      ((univ.filter fun v => b v = 1 ∧ c v = 1).card : ℤ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold posPart
    rcases hb.values hG v with h3 | h3 | h3 <;> rcases hc.values hG v with h4 | h4 | h4 <;>
      simp [h3, h4]
  rw [h2] at h1
  exact_mod_cast h1

theorem root_support (hG : IsConway99 G) {b c : V → ℤ} (hb : IsRoot G b) (hc : IsRoot G c)
    (horth : ∑ v, b v * c v = 0) : ∑ v, b v ^ 2 * c v ^ 2 = 4 := by
  have h1 := hb.pair_relation hG hc
  have h2 := root_pair_structure hG hb hc horth
  rw [Finset.sum_congr rfl fun v _ => h2.1 v, Finset.sum_congr rfl fun v _ => h2.2.1 v] at h1
  simp only [Finset.sum_const_zero] at h1
  linarith

end Conway99
