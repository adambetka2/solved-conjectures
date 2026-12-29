module

public import Conway99.PlaneParity

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def binaryOp (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V (ZMod 2) :=
  (Matrix.of (edge G) - 1).map binaryCast

def indicator (S : Finset V) : V → ZMod 2 := fun x => if x ∈ S then 1 else 0

omit [Fintype V] in
lemma indicator_symmDiff (A B : Finset V) :
    indicator (symmDiff A B) = indicator A + indicator B := by
  funext x
  simp only [indicator, Pi.add_apply, mem_symmDiff]
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
    simp [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide]

lemma binaryOp_mulVec_indicator (S : Finset V) (i : V) :
    (binaryOp G *ᵥ indicator S) i = (hit G S i : ZMod 2) + (if i ∈ S then 1 else 0) := by
  simp only [binaryOp, mulVec, dotProduct, Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply, indicator, binaryCast, eq_intCast]
  have h1 : ∀ j : V, ((edge G i j - if i = j then (1 : ℤ) else 0 : ℤ) : ZMod 2) *
      (if j ∈ S then (1 : ZMod 2) else 0) =
      (if j ∈ S then (edge G i j : ZMod 2) else 0) +
      (if j ∈ S ∧ i = j then (1 : ZMod 2) else 0) := by
    intro j
    by_cases hadj : G.Adj i j <;> by_cases hj : j ∈ S <;> by_cases hij : i = j <;>
      simp [edge, hadj, hj, hij, show (-1 : ZMod 2) = 1 by decide]
  simp_rw [h1, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]
  congr 1
  · simp [hit]
  · by_cases hi : i ∈ S
    · have hf : univ.filter (fun j => j ∈ S ∧ i = j) = {i} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hi, h.symm⟩⟩
      simp [hi, hf]
    · have hf : univ.filter (fun j => j ∈ S ∧ i = j) = ∅ := by
        ext j
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro hj hij
        exact hi (hij ▸ hj)
      simp [hi, hf]

lemma int_zmod2_zero_iff_even (a : ℤ) : (a : ZMod 2) = 0 ↔ Even a := by
  have q : (a : ZMod 2) = ((0 : ℤ) : ZMod 2) ↔ a ≡ 0 [ZMOD 2] := ZMod.intCast_eq_intCast_iff a 0 2
  rw [Int.cast_zero] at q
  rw [q, Int.modEq_zero_iff_dvd, even_iff_two_dvd]

lemma int_zmod2_one_iff_odd (a : ℤ) : (a : ZMod 2) = 1 ↔ Odd a := by
  have q : (a : ZMod 2) = ((1 : ℤ) : ZMod 2) ↔ a ≡ 1 [ZMOD 2] := ZMod.intCast_eq_intCast_iff a 1 2
  rw [Int.cast_one] at q
  rw [q, Int.ModEq, Int.odd_iff]
  rfl

lemma ker_hit_parity {S : Finset V} (hk : binaryOp G *ᵥ indicator S = 0) :
    (∀ x ∈ S, Odd (hit G S x)) ∧ (∀ x ∉ S, Even (hit G S x)) := by
  constructor
  · intro x hx
    have h0 := congrFun hk x
    rw [binaryOp_mulVec_indicator, ite_eq_left hx, Pi.zero_apply] at h0
    have h1 : (hit G S x : ZMod 2) = 1 := by
      have f : ∀ u : ZMod 2, u + 1 = 0 → u = 1 := by decide
      exact f _ h0
    exact (int_zmod2_one_iff_odd _).mp h1
  · intro x hx
    have h0 := congrFun hk x
    rw [binaryOp_mulVec_indicator, ite_eq_right hx, add_zero, Pi.zero_apply] at h0
    exact (int_zmod2_zero_iff_even _).mp h0

lemma odd_sq_ge {a : ℤ} (ho : Odd a) : 4 * a - 3 ≤ a * a := by
  rcases ho with ⟨k, rfl⟩
  rcases le_or_gt k 0 with hk | hk <;> nlinarith

lemma even_sq_ge {a : ℤ} (he : Even a) : 2 * a ≤ a * a := by
  rcases he with ⟨k, rfl⟩
  rcases le_or_gt k 0 with hk | hk <;> nlinarith

lemma ker_moment_ineq (h : G.IsSRGWith 99 14 1 2) {S : Finset V}
    (hk : binaryOp G *ᵥ indicator S = 0) :
    3 * mass G S S ≤ 2 * (S.card : ℤ) ^ 2 - 13 * (S.card : ℤ) ∧
    (S.card : ℤ) ≤ mass G S S := by
  obtain ⟨hin, hout⟩ := ker_hit_parity hk
  have hmass : (S.card : ℤ) ≤ mass G S S := by
    unfold mass
    calc (S.card : ℤ) = ∑ _x ∈ S, (1 : ℤ) := by simp
      _ ≤ ∑ x ∈ S, hit G S x := by
        refine sum_le_sum fun x hx => ?_
        have hnn := hit_nonneg (G := G) S x
        rcases hin x hx with ⟨k, hk'⟩
        omega
  have hsum_in : 4 * mass G S S - 3 * (S.card : ℤ) ≤ ∑ x ∈ S, hit G S x * hit G S x := by
    have := sum_le_sum (s := S) fun x hx => odd_sq_ge (hin x hx)
    simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at this
    unfold mass
    linarith
  have hsum_out : 2 * (14 * (S.card : ℤ) - mass G S S) ≤ ∑ x ∈ Sᶜ, hit G S x * hit G S x := by
    have h1 := sum_le_sum (s := Sᶜ) fun x hx => even_sq_ge (hout x (mem_compl.mp hx))
    rw [← mul_sum] at h1
    have htot := sum_add_sum_compl S (hit G S)
    rw [total h S] at htot
    change mass G S S + ∑ x ∈ Sᶜ, hit G S x = 14 * (S.card : ℤ) at htot
    linarith
  have hfull := sum_add_sum_compl S (fun x => hit G S x * hit G S x)
  rw [moment h S S, inter_self] at hfull
  exact ⟨by linarith, hmass⟩

theorem ker_weight_ge_eight (h : G.IsSRGWith 99 14 1 2) {S : Finset V}
    (hk : binaryOp G *ᵥ indicator S = 0) (hne : S.Nonempty) : 8 ≤ S.card := by
  obtain ⟨h1, h2⟩ := ker_moment_ineq h hk
  have hp : (0 : ℤ) < S.card := by exact_mod_cast card_pos.mpr hne
  nlinarith

theorem ker_weight_eight_structure (h : G.IsSRGWith 99 14 1 2) {S : Finset V}
    (hk : binaryOp G *ᵥ indicator S = 0) (hc : S.card = 8) :
    (∀ x ∈ S, hit G S x = 1) ∧ (∀ y ∉ S, hit G S y = 0 ∨ hit G S y = 2) := by
  obtain ⟨hin, hout⟩ := ker_hit_parity hk
  obtain ⟨h1, h2⟩ := ker_moment_ineq h hk
  have hmass : mass G S S = 8 := by
    rw [hc] at h1 h2
    omega
  have hall1 : ∀ x ∈ S, hit G S x = 1 := by
    intro x hx
    have hge : ∀ z ∈ S, (1 : ℤ) ≤ hit G S z := fun z hz => by
      have hnn := hit_nonneg (G := G) S z
      rcases hin z hz with ⟨k, hk'⟩
      omega
    have hsum : ∑ z ∈ S, (hit G S z - 1) = 0 := by
      rw [sum_sub_distrib, sum_const, hc, nsmul_eq_mul, mul_one]
      change mass G S S - 8 = 0
      omega
    have hzero := (sum_eq_zero_iff_of_nonneg fun z hz => sub_nonneg.mpr (hge z hz)).mp hsum x hx
    omega
  have hout02 : ∀ y ∉ S, hit G S y = 0 ∨ hit G S y = 2 := by
    intro y hy
    have hsum_in : ∑ x ∈ S, hit G S x * hit G S x = 8 := by
      rw [sum_congr rfl fun x hx => by rw [hall1 x hx, mul_one], sum_const, hc]
      norm_num
    have htot := sum_add_sum_compl S (hit G S)
    rw [total h S, hc] at htot
    change mass G S S + ∑ z ∈ Sᶜ, hit G S z = 14 * (8 : ℤ) at htot
    have hfull := sum_add_sum_compl S (fun z => hit G S z * hit G S z)
    rw [moment h S S, inter_self, hc, hmass, hsum_in] at hfull
    norm_num at hfull
    have hdiff : ∑ z ∈ Sᶜ, (hit G S z * hit G S z - 2 * hit G S z) = 0 := by
      rw [sum_sub_distrib, ← mul_sum]
      linarith
    have hnn : ∀ z ∈ Sᶜ, 0 ≤ hit G S z * hit G S z - 2 * hit G S z := fun z hz =>
      sub_nonneg.mpr (even_sq_ge (hout z (mem_compl.mp hz)))
    have hzy := (sum_eq_zero_iff_of_nonneg hnn).mp hdiff y (mem_compl.mpr hy)
    have : hit G S y * (hit G S y - 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h2'
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨hall1, hout02⟩

lemma weight_le_four_collision (h : G.IsSRGWith 99 14 1 2) {A B : Finset V}
    (ha : A.card ≤ 4) (hb : B.card ≤ 4) (hne : A ≠ B)
    (heq : binaryOp G *ᵥ indicator A = binaryOp G *ᵥ indicator B) :
    A.card = 4 ∧ B.card = 4 ∧ Disjoint A B ∧
    (∀ x ∈ A ∪ B, hit G (A ∪ B) x = 1) ∧
    (∀ y ∉ A ∪ B, hit G (A ∪ B) y = 0 ∨ hit G (A ∪ B) y = 2) := by
  let S := symmDiff A B
  have hk : binaryOp G *ᵥ indicator S = 0 := by
    rw [indicator_symmDiff, mulVec_add, heq]
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    have f : ∀ u : ZMod 2, u + u = 0 := by decide
    exact f _
  have hneS : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro he
    exact hne (symmDiff_eq_bot.mp he)
  have hge8 : 8 ≤ S.card := ker_weight_ge_eight h hk hneS
  have hle : S.card ≤ A.card + B.card := by
    have hsub : S ⊆ A ∪ B := symmDiff_subset_union
    exact (card_le_card hsub).trans (card_union_le A B)
  have ha4 : A.card = 4 := by omega
  have hb4 : B.card = 4 := by omega
  have hS8 : S.card = 8 := by omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hi
    have hpos : 0 < (A ∩ B).card := card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hi)
    have hcard : S.card + 2 * (A ∩ B).card = A.card + B.card := by
      have hu : (A ∪ B).card = S.card + (A ∩ B).card := by
        have hp : S ∪ (A ∩ B) = A ∪ B := by
          ext x; simp [S]
        have hd : Disjoint S (A ∩ B) := disjoint_left.mpr fun x hx hxi => by
          simp only [S, mem_symmDiff, mem_inter] at hx hxi
          tauto
        rw [← hp, card_union_of_disjoint hd]
      have hiu := card_union_add_card_inter A B
      omega
    omega
  have hSu : S = A ∪ B := by
    ext x
    simp only [S, mem_symmDiff, mem_union]
    have hx : x ∈ A → x ∉ B := fun ha => disjoint_left.mp hdisj ha
    tauto
  have hstr := ker_weight_eight_structure h hk hS8
  rw [hSu] at hstr
  exact ⟨ha4, hb4, hdisj, hstr.1, hstr.2⟩

omit [Fintype V] in
lemma hit_union_disjoint {A B : Finset V} (hd : Disjoint A B) (x : V) :
    hit G (A ∪ B) x = hit G A x + hit G B x := by
  unfold hit
  exact sum_union hd

omit [Fintype V] in
lemma hit_biUnion_disjoint {ι : Type*} {F : Finset ι} {f : ι → Finset V}
    (hd : (F : Set ι).PairwiseDisjoint f) (x : V) :
    hit G (F.biUnion f) x = ∑ i ∈ F, hit G (f i) x := by
  unfold hit
  exact sum_biUnion hd

lemma fiber_card_ne_five (h : G.IsSRGWith 99 14 1 2) (F : Finset (Finset V))
    (hcard : ∀ A ∈ F, A.card = 4) (w : V → ZMod 2)
    (heq : ∀ A ∈ F, binaryOp G *ᵥ indicator A = w) (hF5 : F.card = 5) : False := by
  classical
  have hm2 : 2 ≤ F.card := by omega
  obtain ⟨A₀, hA₀⟩ := card_pos.mp (by omega : 0 < F.card)
  have hFne : (F.erase A₀).Nonempty := by
    rw [← card_pos, card_erase_of_mem hA₀]
    omega
  obtain ⟨A₁, hA₁e⟩ := hFne
  have hA₁ : A₁ ∈ F := mem_of_mem_erase hA₁e
  have h01 : A₀ ≠ A₁ := (ne_of_mem_erase hA₁e).symm
  have hpair : ∀ A ∈ F, ∀ B ∈ F, A ≠ B →
      Disjoint A B ∧ (∀ x ∈ A ∪ B, hit G (A ∪ B) x = 1) ∧
      (∀ y ∉ A ∪ B, hit G (A ∪ B) y = 0 ∨ hit G (A ∪ B) y = 2) := by
    intro A hA B hB hne
    have c := weight_le_four_collision h (hcard A hA).le (hcard B hB).le hne
      ((heq A hA).trans (heq B hB).symm)
    exact ⟨c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩
  have hpw : (F : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact (hpair A hA B hB hne).1
  let T : Finset V := F.biUnion id
  have hTcard : T.card = 4 * F.card := by
    rw [card_biUnion hpw]
    simp only [id_eq]
    rw [sum_congr rfl fun A hA => hcard A hA, sum_const, smul_eq_mul, mul_comm]
  have hA_hit_in : ∀ A ∈ F, ∀ x ∈ A, hit G A x = 0 ∨ hit G A x = 1 := by
    intro A hA x hx
    obtain ⟨B, hBe⟩ : (F.erase A).Nonempty := by
      rw [← card_pos, card_erase_of_mem hA]; omega
    have hB : B ∈ F := mem_of_mem_erase hBe
    have hne : A ≠ B := (ne_of_mem_erase hBe).symm
    obtain ⟨hd, h1, _⟩ := hpair A hA B hB hne
    have h1x := h1 x (mem_union_left B hx)
    rw [hit_union_disjoint hd] at h1x
    have hnnA := hit_nonneg (G := G) A x
    have hnnB := hit_nonneg (G := G) B x
    omega
  have hA_hit_out : ∀ A ∈ F, ∀ y ∉ A, hit G A y = 0 ∨ hit G A y = 1 ∨ hit G A y = 2 := by
    intro A hA y hy
    obtain ⟨B, hBe⟩ : (F.erase A).Nonempty := by
      rw [← card_pos, card_erase_of_mem hA]; omega
    have hB : B ∈ F := mem_of_mem_erase hBe
    have hne : A ≠ B := (ne_of_mem_erase hBe).symm
    obtain ⟨hd, h1, h02⟩ := hpair A hA B hB hne
    have hnnA := hit_nonneg (G := G) A y
    have hnnB := hit_nonneg (G := G) B y
    by_cases hyB : y ∈ B
    · have h1y := h1 y (mem_union_right A hyB)
      rw [hit_union_disjoint hd] at h1y
      omega
    · have h02y := h02 y (by simp [hy, hyB])
      rw [hit_union_disjoint hd] at h02y
      omega
  have hsame_r : ∀ A ∈ F, mass G A A = mass G A₀ A₀ := by
    intro A hA
    by_cases hAA₀ : A = A₀
    · rw [hAA₀]
    obtain ⟨hd, h1, _⟩ := hpair A hA A₀ hA₀ hAA₀
    have hsumA : mass G A A + mass G A A₀ = 4 := by
      have : ∑ x ∈ A, hit G (A ∪ A₀) x = 4 := by
        rw [sum_congr rfl fun x hx => h1 x (mem_union_left A₀ hx), sum_const, hcard A hA]
        norm_num
      simp_rw [hit_union_disjoint hd] at this
      rw [sum_add_distrib] at this
      exact this
    have hsum0 : mass G A₀ A + mass G A₀ A₀ = 4 := by
      have : ∑ x ∈ A₀, hit G (A ∪ A₀) x = 4 := by
        rw [sum_congr rfl fun x hx => h1 x (mem_union_right A hx), sum_const, hcard A₀ hA₀]
        norm_num
      simp_rw [hit_union_disjoint hd] at this
      rw [sum_add_distrib] at this
      exact this
    rw [mass_symm] at hsum0
    omega
  let r : ℤ := 4 - mass G A₀ A₀
  have hr_bounds : 0 ≤ r ∧ r ≤ 4 := by
    have hnn := mass_nonneg (G := G) A₀ A₀
    have hle : mass G A₀ A₀ ≤ 4 := by
      unfold mass
      calc ∑ x ∈ A₀, hit G A₀ x ≤ ∑ _x ∈ A₀, (1 : ℤ) := by
            refine sum_le_sum fun x hx => ?_
            rcases hA_hit_in A₀ hA₀ x hx with h0 | h1 <;> omega
        _ = 4 := by simp [hcard A₀ hA₀]
    omega
  have hT_deg : ∀ A ∈ F, ∀ x ∈ A,
      (hit G A x = 1 → hit G T x = 1) ∧ (hit G A x = 0 → hit G T x = (F.card : ℤ) - 1) := by
    intro A hA x hx
    have hTx : hit G T x = hit G A x + ∑ B ∈ F.erase A, hit G B x := by
      rw [hit_biUnion_disjoint hpw]
      simp only [id_eq]
      rw [← add_sum_erase _ _ hA]
    constructor
    · intro h1x
      have h0B : ∀ B ∈ F.erase A, hit G B x = 0 := by
        intro B hBe
        obtain ⟨hd, h1, _⟩ := hpair A hA B (mem_of_mem_erase hBe) (ne_of_mem_erase hBe).symm
        have := h1 x (mem_union_left B hx)
        rw [hit_union_disjoint hd, h1x] at this
        omega
      rw [hTx, h1x, sum_eq_zero h0B, add_zero]
    · intro h0x
      have h1B : ∀ B ∈ F.erase A, hit G B x = 1 := by
        intro B hBe
        obtain ⟨hd, h1, _⟩ := hpair A hA B (mem_of_mem_erase hBe) (ne_of_mem_erase hBe).symm
        have := h1 x (mem_union_left B hx)
        rw [hit_union_disjoint hd, h0x, zero_add] at this
        exact this
      rw [hTx, h0x, zero_add, sum_congr rfl h1B, sum_const, card_erase_of_mem hA]
      simp only [nsmul_eq_mul, mul_one]
      omega
  have hT_mass : mass G T T = (4 - r) * F.card + r * F.card * ((F.card : ℤ) - 1) := by
    unfold mass
    rw [sum_biUnion hpw]
    simp only [id_eq]
    have hA_sum : ∀ A ∈ F, ∑ x ∈ A, hit G T x = (4 - r) + r * ((F.card : ℤ) - 1) := by
      intro A hA
      have hpt : ∀ x ∈ A, hit G T x =
          hit G A x + (1 - hit G A x) * ((F.card : ℤ) - 1) := by
        intro x hx
        rcases hA_hit_in A hA x hx with h0 | h1
        · rw [(hT_deg A hA x hx).2 h0, h0]; ring
        · rw [(hT_deg A hA x hx).1 h1, h1]; ring
      rw [sum_congr rfl hpt, sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, hcard A hA]
      have hms := hsame_r A hA
      change mass G A A + ((4 : ℤ) - mass G A A) * ((F.card : ℤ) - 1) = _
      rw [hms]
      dsimp [r]
      ring
    rw [sum_congr rfl hA_sum, sum_const, nsmul_eq_mul]
    ring
  have hT_sq : ∑ x ∈ T, hit G T x * hit G T x =
      (4 - r) * F.card + r * F.card * ((F.card : ℤ) - 1) ^ 2 := by
    rw [sum_biUnion hpw]
    simp only [id_eq]
    have hA_sum : ∀ A ∈ F, ∑ x ∈ A, hit G T x * hit G T x =
        (4 - r) + r * ((F.card : ℤ) - 1) ^ 2 := by
      intro A hA
      have hpt : ∀ x ∈ A, hit G T x * hit G T x =
          hit G A x + (1 - hit G A x) * ((F.card : ℤ) - 1) ^ 2 := by
        intro x hx
        rcases hA_hit_in A hA x hx with h0 | h1
        · rw [(hT_deg A hA x hx).2 h0, h0]; ring
        · rw [(hT_deg A hA x hx).1 h1, h1]; ring
      rw [sum_congr rfl hpt, sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, hcard A hA]
      have hms := hsame_r A hA
      change mass G A A + ((4 : ℤ) - mass G A A) * ((F.card : ℤ) - 1) ^ 2 = _
      rw [hms]
      dsimp [r]
      ring
    rw [sum_congr rfl hA_sum, sum_const, nsmul_eq_mul]
    ring
  let W : Finset V := univ.filter fun y => w y = 1
  have hW_card : (W.card : ℤ) = r + 32 := by
    have hpt : ∀ y : V, (if y ∈ W then (1 : ℤ) else 0) =
        if y ∈ A₀ then 1 - hit G A₀ y else 2 * hit G A₀ y - hit G A₀ y * hit G A₀ y := by
      intro y
      have hwy : w y = (hit G A₀ y : ZMod 2) + (if y ∈ A₀ then 1 else 0) := by
        rw [← heq A₀ hA₀, binaryOp_mulVec_indicator]
      by_cases hy : y ∈ A₀
      · rw [ite_eq_left hy]
        rcases hA_hit_in A₀ hA₀ y hy with h0 | h1
        · simp [W, hwy, hy, h0]
        · simp [W, hwy, hy, h1, show (1 : ZMod 2) + 1 = 0 by decide]
      · rw [ite_eq_right hy]
        rcases hA_hit_out A₀ hA₀ y hy with h0 | h1 | h2
        · simp [W, hwy, hy, h0]
        · simp [W, hwy, hy, h1]
        · simp [W, hwy, hy, h2, show (2 : ZMod 2) = 0 by decide]
    have hsumW : (W.card : ℤ) = ∑ y : V, if y ∈ W then (1 : ℤ) else 0 := by
      simp
    rw [hsumW, sum_congr rfl fun y _ => hpt y]
    have hsplit := sum_add_sum_compl A₀ (fun y =>
      if y ∈ A₀ then 1 - hit G A₀ y else 2 * hit G A₀ y - hit G A₀ y * hit G A₀ y)
    rw [← hsplit]
    have h1 : ∑ y ∈ A₀, (if y ∈ A₀ then 1 - hit G A₀ y else
        2 * hit G A₀ y - hit G A₀ y * hit G A₀ y) = r := by
      rw [sum_congr rfl fun y hy => ite_eq_left hy, sum_sub_distrib, sum_const, hcard A₀ hA₀]
      simp only [nsmul_eq_mul, mul_one]
      rfl
    have h2 : ∑ y ∈ A₀ᶜ, (if y ∈ A₀ then 1 - hit G A₀ y else
        2 * hit G A₀ y - hit G A₀ y * hit G A₀ y) = 32 := by
      rw [sum_congr rfl fun y hy => ite_eq_right (mem_compl.mp hy)]
      have hsub := sum_add_sum_compl A₀ (fun y => 2 * hit G A₀ y - hit G A₀ y * hit G A₀ y)
      have hin0 : ∑ y ∈ A₀, (2 * hit G A₀ y - hit G A₀ y * hit G A₀ y) = mass G A₀ A₀ := by
        refine sum_congr rfl fun y hy => ?_
        rcases hA_hit_in A₀ hA₀ y hy with h' | h' <;> simp [h']
      have htot0 : ∑ y : V, (2 * hit G A₀ y - hit G A₀ y * hit G A₀ y) =
          32 + mass G A₀ A₀ := by
        rw [sum_sub_distrib, ← mul_sum, total h A₀, moment h A₀ A₀, inter_self, hcard A₀ hA₀]
        norm_num
        ring
      linarith
    linarith
  let W_in : Finset V := W ∩ T
  let W_out : Finset V := W \ T
  have hWin_card : (W_in.card : ℤ) = r * F.card := by
    have hsum : (W_in.card : ℤ) = ∑ x ∈ T, if x ∈ W then (1 : ℤ) else 0 := by
      rw [← sum_filter, show T.filter (· ∈ W) = W_in by ext; simp [W_in, and_comm]]
      simp
    rw [hsum, sum_biUnion hpw]
    simp only [id_eq]
    have hA_w : ∀ A ∈ F, ∑ x ∈ A, (if x ∈ W then (1 : ℤ) else 0) = r := by
      intro A hA
      have hpt : ∀ x ∈ A, (if x ∈ W then (1 : ℤ) else 0) = 1 - hit G A x := by
        intro x hx
        have hwx : w x = (hit G A x : ZMod 2) + 1 := by
          rw [← heq A hA, binaryOp_mulVec_indicator, ite_eq_left hx]
        rcases hA_hit_in A hA x hx with h0 | h1
        · simp [W, hwx, h0]
        · simp [W, hwx, h1, show (1 : ZMod 2) + 1 = 0 by decide]
      rw [sum_congr rfl hpt, sum_sub_distrib, sum_const, hcard A hA, nsmul_eq_mul, mul_one]
      change 4 - mass G A A = r
      rw [hsame_r A hA]
    rw [sum_congr rfl hA_w, sum_const, nsmul_eq_mul]
    ring
  have hWout_card : (W_out.card : ℤ) = r + 32 - r * F.card := by
    have hu := card_sdiff_add_card_inter W T
    have : (W_out.card : ℤ) + (W_in.card : ℤ) = (W.card : ℤ) := by exact_mod_cast hu
    linarith
  have hWout_hit : ∀ y ∈ W_out, hit G T y = (F.card : ℤ) := by
    intro y hy
    obtain ⟨hyW, hyT⟩ := mem_sdiff.mp hy
    rw [hit_biUnion_disjoint hpw]
    simp only [id_eq]
    have h1 : ∀ A ∈ F, hit G A y = 1 := by
      intro A hA
      have hyA : y ∉ A := fun h => hyT (mem_biUnion.mpr ⟨A, hA, h⟩)
      have hwy : w y = (hit G A y : ZMod 2) := by
        rw [← heq A hA, binaryOp_mulVec_indicator, ite_eq_right hyA, add_zero]
      have hw1 : w y = 1 := (mem_filter.mp hyW).2
      rcases hA_hit_out A hA y hyA with h0 | h1 | h2
      · exfalso; rw [h0, Int.cast_zero] at hwy; exact zero_ne_one (hwy.symm.trans hw1)
      · exact h1
      · exfalso; rw [h2] at hwy; exact (by decide : ((2 : ℤ) : ZMod 2) ≠ 1) (hwy.symm.trans hw1)
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  let R : Finset V := univ \ (T ∪ W_out)
  have hR_even : ∀ y ∈ R, Even (hit G T y) := by
    intro y hy
    have hyT : y ∉ T := fun h => (mem_sdiff.mp hy).2 (mem_union_left W_out h)
    have hyW : y ∉ W := fun h => (mem_sdiff.mp hy).2 (mem_union_right T (mem_sdiff.mpr ⟨h, hyT⟩))
    rw [hit_biUnion_disjoint hpw]
    simp only [id_eq]
    have hev : ∀ A ∈ F, Even (hit G A y) := by
      intro A hA
      have hyA : y ∉ A := fun h => hyT (mem_biUnion.mpr ⟨A, hA, h⟩)
      have hwy : w y = (hit G A y : ZMod 2) := by
        rw [← heq A hA, binaryOp_mulVec_indicator, ite_eq_right hyA, add_zero]
      have hw0 : w y = 0 := by
        have hne1 : w y ≠ 1 := fun h1 => hyW (mem_filter.mpr ⟨mem_univ y, h1⟩)
        have f : ∀ u : ZMod 2, u ≠ 1 → u = 0 := by decide
        exact f _ hne1
      exact (int_zmod2_zero_iff_even _).mp (hwy.symm.trans hw0)
    exact Finset.even_sum _ hev
  have hdTW : Disjoint T W_out := disjoint_sdiff_self_right
  have hdTWR : Disjoint (T ∪ W_out) R := disjoint_sdiff_self_right
  have huTWR : (T ∪ W_out) ∪ R = univ := union_sdiff_of_subset (subset_univ _)
  have hR_sum : ∑ y ∈ R, hit G T y = (20 + r) * F.card := by
    have htot := total h T
    rw [← huTWR, sum_union hdTWR, sum_union hdTW] at htot
    have hWsum : ∑ y ∈ W_out, hit G T y = (W_out.card : ℤ) * F.card := by
      rw [sum_congr rfl hWout_hit, sum_const, nsmul_eq_mul]
    change mass G T T + ∑ y ∈ W_out, hit G T y + ∑ y ∈ R, hit G T y = 14 * (T.card : ℤ) at htot
    rw [hT_mass, hWsum, hWout_card, hTcard] at htot
    push_cast at htot ⊢
    linarith
  have hR_sq : ∑ y ∈ R, hit G T y * hit G T y = 2 * ∑ y ∈ R, hit G T y := by
    have hmom := moment h T T
    rw [inter_self, ← huTWR, sum_union hdTWR, sum_union hdTW] at hmom
    have hWsq : ∑ y ∈ W_out, hit G T y * hit G T y = (W_out.card : ℤ) * (F.card : ℤ) ^ 2 := by
      rw [sum_congr rfl fun y hy => by rw [hWout_hit y hy], sum_const, nsmul_eq_mul]
      ring
    rw [hT_sq, hWsq, hWout_card, hT_mass, hTcard] at hmom
    push_cast at hmom ⊢
    linarith
  have hR_02 : ∀ y ∈ R, hit G T y = 0 ∨ hit G T y = 2 := by
    intro y hy
    have hdiff : ∑ z ∈ R, (hit G T z * hit G T z - 2 * hit G T z) = 0 := by
      rw [sum_sub_distrib, ← mul_sum, hR_sq, sub_self]
    have hnn : ∀ z ∈ R, 0 ≤ hit G T z * hit G T z - 2 * hit G T z := fun z hz =>
      sub_nonneg.mpr (even_sq_ge (hR_even z hz))
    have hzy := (sum_eq_zero_iff_of_nonneg hnn).mp hdiff y hy
    have : hit G T y * (hit G T y - 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h2'
    · exact Or.inl h0
    · exact Or.inr (by omega)
  let R₂ : Finset V := R.filter fun y => hit G T y = 2
  have hR2_card : 2 * (R₂.card : ℤ) = (20 + r) * F.card := by
    have h1 : ∑ y ∈ R, hit G T y = ∑ y ∈ R₂, (2 : ℤ) := by
      rw [sum_filter]
      refine sum_congr rfl fun y hy => ?_
      rcases hR_02 y hy with h' | h' <;> simp [h']
    rw [hR_sum, sum_const, nsmul_eq_mul] at h1
    linarith
  have hR2_le : R₂.card ≤ R.card := card_le_card (filter_subset _ _)
  have hcard_univ : T.card + W_out.card + R.card = 99 := by
    have := congrArg Finset.card huTWR
    rw [card_union_of_disjoint hdTWR, card_union_of_disjoint hdTW, card_univ, h.card] at this
    exact this
  have hineq : (28 - r) * (F.card : ℤ) ≤ 134 - 2 * r := by
    have h1 : (T.card : ℤ) + W_out.card + R₂.card ≤ 99 := by omega
    rw [hTcard, hWout_card] at h1
    push_cast at h1
    linarith
  have hr_cases : r = 0 ∨ r = 2 ∨ r = 4 := by
    obtain ⟨k, hk⟩ := mass_even G A₀
    dsimp [r] at hr_bounds ⊢
    omega
  rcases hr_cases with hr0 | hr2 | hr4
  · rw [hF5, hr0] at hineq
    norm_num at hineq
  · let iso (A : Finset V) : Finset V := A.filter fun x => hit G A x = 0
    have hiso_card : ∀ A ∈ F, (iso A).card = 2 := by
      intro A hA
      have hmA : mass G A A = 2 := by
        rw [hsame_r A hA]
        dsimp [r] at hr2
        omega
      have hne0 : (A.filter fun x => ¬ hit G A x = 0).card = 2 := by
        have hs : mass G A A = ∑ x ∈ A.filter (fun x => ¬ hit G A x = 0), (1 : ℤ) := by
          unfold mass
          rw [sum_filter]
          refine sum_congr rfl fun x hx => ?_
          rcases hA_hit_in A hA x hx with h' | h' <;> simp [h']
        rw [sum_const, nsmul_eq_mul, mul_one] at hs
        omega
      have htot := card_filter_add_card_filter_not (s := A) (fun x => hit G A x = 0)
      rw [hcard A hA] at htot
      change (iso A).card + _ = 4 at htot
      omega
    have hhit_iso_step : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∀ x ∈ iso A,
        hit G B x = 1 ∧ (∀ y ∈ B, G.Adj x y → y ∈ iso B) := by
      intro A hA B hB hAB x hx
      obtain ⟨hxA, hx0⟩ := mem_filter.mp hx
      obtain ⟨hd, h1, _⟩ := hpair A hA B hB hAB
      have hx1 : hit G B x = 1 := by
        have := h1 x (mem_union_left B hxA)
        rw [hit_union_disjoint hd, hx0, zero_add] at this
        exact this
      refine ⟨hx1, fun y hyB hxy => mem_filter.mpr ⟨hyB, ?_⟩⟩
      have h1y := h1 y (mem_union_right A hyB)
      rw [hit_union_disjoint hd] at h1y
      have hAy : 1 ≤ hit G A y := by
        unfold hit
        have hle := single_le_sum (f := fun z => edge G y z)
          (fun z _ => by unfold edge; split <;> norm_num) hxA
        have he1 : edge G y x = 1 := by simp [edge, hxy.symm]
        linarith
      have hnnB := hit_nonneg (G := G) B y
      omega
    have hhit_filter_card : ∀ (S : Finset V) (x : V),
        ((S.filter (G.Adj x)).card : ℤ) = hit G S x := by
      intro S x
      unfold hit edge
      rw [sum_boole]
    obtain ⟨a₀, b₀, ha₀b₀, hiso0⟩ := card_eq_two.mp (hiso_card A₀ hA₀)
    have ha₀_iso : a₀ ∈ iso A₀ := hiso0 ▸ by simp
    have hb₀_iso : b₀ ∈ iso A₀ := hiso0 ▸ by simp
    have ha₀A₀ : a₀ ∈ A₀ := (mem_filter.mp ha₀_iso).1
    have hb₀A₀ : b₀ ∈ A₀ := (mem_filter.mp hb₀_iso).1
    let F' : Finset (Finset V) := F.erase A₀
    have hF'card : F'.card = 4 := by rw [card_erase_of_mem hA₀, hF5]
    have hf_ex : ∀ B ∈ F', ∃ y ∈ iso B, G.Adj a₀ y := by
      intro B hBe
      have hB := mem_of_mem_erase hBe
      have hne := (ne_of_mem_erase hBe).symm
      obtain ⟨h1, hisoB⟩ := hhit_iso_step A₀ hA₀ B hB hne a₀ ha₀_iso
      have hc1 : (B.filter (G.Adj a₀)).card = 1 := by
        have := hhit_filter_card B a₀
        omega
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (B.filter (G.Adj a₀)).card)
      obtain ⟨hyB, hadj⟩ := mem_filter.mp hy
      exact ⟨y, hisoB y hyB hadj, hadj⟩
    have hg_ex : ∀ B ∈ F', ∃ y ∈ iso B, G.Adj b₀ y := by
      intro B hBe
      have hB := mem_of_mem_erase hBe
      have hne := (ne_of_mem_erase hBe).symm
      obtain ⟨h1, hisoB⟩ := hhit_iso_step A₀ hA₀ B hB hne b₀ hb₀_iso
      have hc1 : (B.filter (G.Adj b₀)).card = 1 := by
        have := hhit_filter_card B b₀
        omega
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (B.filter (G.Adj b₀)).card)
      obtain ⟨hyB, hadj⟩ := mem_filter.mp hy
      exact ⟨y, hisoB y hyB hadj, hadj⟩
    let f (B : Finset V) : V := if hB : B ∈ F' then Classical.choose (hf_ex B hB) else a₀
    let g (B : Finset V) : V := if hB : B ∈ F' then Classical.choose (hg_ex B hB) else b₀
    have hf_prop : ∀ B ∈ F', f B ∈ iso B ∧ G.Adj a₀ (f B) := by
      intro B hB
      simpa [f, hB] using Classical.choose_spec (hf_ex B hB)
    have hg_prop : ∀ B ∈ F', g B ∈ iso B ∧ G.Adj b₀ (g B) := by
      intro B hB
      simpa [g, hB] using Classical.choose_spec (hg_ex B hB)
    have hf_nadj_b0 : ∀ B ∈ F', ¬ G.Adj (f B) b₀ := by
      intro B hBe hadjb
      have hB := mem_of_mem_erase hBe
      have hne := (ne_of_mem_erase hBe).symm
      obtain ⟨hd, h1, _⟩ := hpair A₀ hA₀ B hB hne
      have hfB : f B ∈ B := (mem_filter.mp (hf_prop B hBe).1).1
      have h1f := h1 (f B) (mem_union_right A₀ hfB)
      rw [hit_union_disjoint hd] at h1f
      have hA0f : 2 ≤ hit G A₀ (f B) := by
        have hsub : ({a₀, b₀} : Finset V) ⊆ A₀ := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · exact ha₀A₀
          · rw [mem_singleton.mp hz']; exact hb₀A₀
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun z => edge G (f B) z) hsub
          (fun z _ _ => by unfold edge; split <;> norm_num)
        rw [sum_pair ha₀b₀] at hle
        have h1' : edge G (f B) a₀ = 1 := by simp [edge, (hf_prop B hBe).2.symm]
        have h2' : edge G (f B) b₀ = 1 := by simp [edge, hadjb]
        unfold hit
        linarith
      have hnnB := hit_nonneg (G := G) B (f B)
      omega
    have hfg_ne : ∀ B ∈ F', f B ≠ g B := by
      intro B hBe heq'
      exact hf_nadj_b0 B hBe (heq'.symm ▸ (hg_prop B hBe).2.symm)
    have hiso_eq : ∀ B ∈ F', iso B = {f B, g B} := by
      intro B hBe
      have hsub : ({f B, g B} : Finset V) ⊆ iso B := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact (hf_prop B hBe).1
        · rw [mem_singleton.mp hz']; exact (hg_prop B hBe).1
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair (hfg_ne B hBe),
        hiso_card B (mem_of_mem_erase hBe)])).symm
    let Sa : Finset V := F'.image f
    let Sb : Finset V := F'.image g
    have hf_inj : (F' : Set (Finset V)).InjOn f := by
      intro B₁ hB₁ B₂ hB₂ heq'
      by_contra hne
      have h1 : f B₁ ∈ B₁ := (mem_filter.mp (hf_prop B₁ hB₁).1).1
      have h2 : f B₁ ∈ B₂ := heq' ▸ (mem_filter.mp (hf_prop B₂ hB₂).1).1
      exact disjoint_left.mp (hpw (mem_of_mem_erase hB₁) (mem_of_mem_erase hB₂) hne) h1 h2
    have hg_inj : (F' : Set (Finset V)).InjOn g := by
      intro B₁ hB₁ B₂ hB₂ heq'
      by_contra hne
      have h1 : g B₁ ∈ B₁ := (mem_filter.mp (hg_prop B₁ hB₁).1).1
      have h2 : g B₁ ∈ B₂ := heq' ▸ (mem_filter.mp (hg_prop B₂ hB₂).1).1
      exact disjoint_left.mp (hpw (mem_of_mem_erase hB₁) (mem_of_mem_erase hB₂) hne) h1 h2
    have hSaSb_disj : Disjoint Sa Sb := by
      rw [disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hz₁
      obtain ⟨B₂, hB₂, heq'⟩ := mem_image.mp hz₂
      have hB12 : B₁ = B₂ := by
        by_contra hne
        have h1 : f B₁ ∈ B₁ := (mem_filter.mp (hf_prop B₁ hB₁).1).1
        have h2 : f B₁ ∈ B₂ := heq' ▸ (mem_filter.mp (hg_prop B₂ hB₂).1).1
        exact disjoint_left.mp (hpw (mem_of_mem_erase hB₁) (mem_of_mem_erase hB₂) hne) h1 h2
      subst hB12
      exact hfg_ne B₁ hB₁ heq'.symm
    have hSaSb_union : Sa ∪ Sb = F'.biUnion iso := by
      ext z
      simp only [Sa, Sb, mem_union, mem_image, mem_biUnion]
      constructor
      · rintro (⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
        · exact ⟨B, hB, (hf_prop B hB).1⟩
        · exact ⟨B, hB, (hg_prop B hB).1⟩
      · rintro ⟨B, hB, hz⟩
        rw [hiso_eq B hB, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Or.inl ⟨B, hB, rfl⟩
        · exact Or.inr ⟨B, hB, rfl⟩
    have hpw_iso : (F' : Set (Finset V)).PairwiseDisjoint iso := by
      intro B₁ hB₁ B₂ hB₂ hne
      exact (hpw (mem_of_mem_erase hB₁) (mem_of_mem_erase hB₂) hne).mono
        (filter_subset _ _) (filter_subset _ _)
    have hf_deg : ∀ B ∈ F', hit G Sa (f B) = 1 ∧ hit G Sb (f B) = 2 := by
      intro B hB
      have hsum3 : hit G Sa (f B) + hit G Sb (f B) = 3 := by
        rw [← hit_union_disjoint hSaSb_disj, hSaSb_union, hit_biUnion_disjoint hpw_iso,
          ← add_sum_erase _ _ hB]
        have hself0 : hit G (iso B) (f B) = 0 := by
          have h0 : hit G B (f B) = 0 := (mem_filter.mp (hf_prop B hB).1).2
          have hle : hit G (iso B) (f B) ≤ hit G B (f B) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun z _ _ => by unfold edge; split <;> norm_num)
          have hnn := hit_nonneg (G := G) (iso B) (f B)
          omega
        have hother1 : ∀ C ∈ F'.erase B, hit G (iso C) (f B) = 1 := by
          intro C hCe
          have hC := mem_of_mem_erase hCe
          have hBC := (ne_of_mem_erase hCe).symm
          obtain ⟨h1C, hisoC⟩ := hhit_iso_step B (mem_of_mem_erase hB) C (mem_of_mem_erase hC) hBC
            (f B) (hf_prop B hB).1
          rw [← h1C]
          unfold hit
          refine sum_subset (filter_subset _ _) fun z hzC hznot => ?_
          have hna : ¬ G.Adj (f B) z := fun hadj => hznot (hisoC z hzC hadj)
          simp [edge, hna]
        rw [hself0, zero_add, sum_congr rfl hother1, sum_const, card_erase_of_mem hB, hF'card]
        norm_num
      have hSa_le : hit G Sa (f B) ≤ 1 := by
        rw [← hhit_filter_card]
        have hsub : Sa.filter (G.Adj (f B)) ⊆ (G.commonNeighbors a₀ (f B)).toFinset := by
          intro z hz
          obtain ⟨hzS, hadj⟩ := mem_filter.mp hz
          obtain ⟨C, hC, rfl⟩ := mem_image.mp hzS
          rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]
          exact ⟨(hf_prop C hC).2, hadj⟩
        have hc := card_le_card hsub
        rw [Set.toFinset_card, h.of_adj a₀ (f B) (hf_prop B hB).2] at hc
        exact_mod_cast hc
      have hSb_le : hit G Sb (f B) ≤ 2 := by
        rw [← hhit_filter_card]
        have hsub : Sb.filter (G.Adj (f B)) ⊆ (G.commonNeighbors b₀ (f B)).toFinset := by
          intro z hz
          obtain ⟨hzS, hadj⟩ := mem_filter.mp hz
          obtain ⟨C, hC, rfl⟩ := mem_image.mp hzS
          rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]
          exact ⟨(hg_prop C hC).2, hadj⟩
        have hc := card_le_card hsub
        have hne_bf : b₀ ≠ f B := fun e =>
          disjoint_left.mp (hpw hA₀ (mem_of_mem_erase hB) (ne_of_mem_erase hB).symm)
            hb₀A₀ (e ▸ (mem_filter.mp (hf_prop B hB).1).1)
        have hna_bf : ¬ G.Adj b₀ (f B) := fun e => hf_nadj_b0 B hB e.symm
        rw [Set.toFinset_card, h.of_not_adj hne_bf hna_bf] at hc
        exact_mod_cast hc
      omega
    obtain ⟨B₁, hB₁⟩ := card_pos.mp (by rw [hF'card]; decide : 0 < F'.card)
    have hSa1 : (Sa.filter (G.Adj (f B₁))).card = 1 := by
      have := hhit_filter_card Sa (f B₁)
      have := (hf_deg B₁ hB₁).1
      omega
    obtain ⟨z₂, hz₂⟩ := card_pos.mp (by omega : 0 < (Sa.filter (G.Adj (f B₁))).card)
    obtain ⟨hz₂S, h12adj⟩ := mem_filter.mp hz₂
    obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp hz₂S
    have hB12 : B₁ ≠ B₂ := fun e => by subst e; exact h12adj.ne rfl
    let F'' : Finset (Finset V) := (F'.erase B₁).erase B₂
    have hB₂_e1 : B₂ ∈ F'.erase B₁ := mem_erase.mpr ⟨hB12.symm, hB₂⟩
    have hF''card : F''.card = 2 := by
      rw [card_erase_of_mem hB₂_e1, card_erase_of_mem hB₁, hF'card]
    obtain ⟨B₃, hB₃''⟩ := card_pos.mp (by rw [hF''card]; decide : 0 < F''.card)
    have hB₃ : B₃ ∈ F' := mem_of_mem_erase (mem_of_mem_erase hB₃'')
    have hSb_split : Sb = insert (g B₁) (insert (g B₂) (F''.image g)) := by
      have h1 : F' = insert B₁ (insert B₂ F'') := by
        rw [insert_erase hB₂_e1, insert_erase hB₁]
      rw [show Sb = F'.image g from rfl, h1, image_insert, image_insert]
    have hnot_g1 : g B₁ ∉ insert (g B₂) (F''.image g) := by
      simp only [mem_insert, mem_image, not_or, not_exists, not_and]
      refine ⟨fun e => hB12 (hg_inj hB₁ hB₂ e), fun C hC e => ?_⟩
      have hC1 : C ≠ B₁ := ne_of_mem_erase (mem_of_mem_erase hC)
      exact hC1 (hg_inj (mem_of_mem_erase (mem_of_mem_erase hC)) hB₁ e)
    have hnot_g2 : g B₂ ∉ F''.image g := by
      simp only [mem_image, not_exists, not_and]
      intro C hC e
      exact (ne_of_mem_erase hC) (hg_inj (mem_of_mem_erase (mem_of_mem_erase hC)) hB₂ e)
    have hadj_g3 : ∀ B ∈ ({B₁, B₂} : Finset (Finset V)), G.Adj (f B) (g B₃) := by
      intro B hB12mem
      have hB : B ∈ F' := by
        rcases mem_insert.mp hB12mem with h' | h'
        · rw [h']; exact hB₁
        · rw [mem_singleton.mp h']; exact hB₂
      have hna1 : ¬ G.Adj (f B) (g B₁) := by
        rcases mem_insert.mp hB12mem with h' | h'
        · rw [h']
          intro hadj
          have h0 : hit G B₁ (f B₁) = 0 := (mem_filter.mp (hf_prop B₁ hB₁).1).2
          have hge : 1 ≤ hit G B₁ (f B₁) := by
            have := single_le_sum (f := fun z => edge G (f B₁) z)
              (fun z _ => by unfold edge; split <;> norm_num) (mem_filter.mp (hg_prop B₁ hB₁).1).1
            have : edge G (f B₁) (g B₁) = 1 := by simp [edge, hadj]
            unfold hit; linarith
          omega
        · rw [mem_singleton.mp h']
          intro hadj
          have h1 : hit G B₁ (f B₂) = 1 :=
            (hhit_iso_step B₂ (mem_of_mem_erase hB₂) B₁ (mem_of_mem_erase hB₁) hB12.symm
              (f B₂) (hf_prop B₂ hB₂).1).1
          have hsub : ({f B₁, g B₁} : Finset V) ⊆ B₁ := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz'
            · exact (mem_filter.mp (hf_prop B₁ hB₁).1).1
            · rw [mem_singleton.mp hz']; exact (mem_filter.mp (hg_prop B₁ hB₁).1).1
          have hle := sum_le_sum_of_subset_of_nonneg (f := fun z => edge G (f B₂) z) hsub
            (fun z _ _ => by unfold edge; split <;> norm_num)
          rw [sum_pair (hfg_ne B₁ hB₁)] at hle
          have e1 : edge G (f B₂) (f B₁) = 1 := by simp [edge, h12adj.symm]
          have e2 : edge G (f B₂) (g B₁) = 1 := by simp [edge, hadj]
          unfold hit at h1; linarith
      have hna2 : ¬ G.Adj (f B) (g B₂) := by
        rcases mem_insert.mp hB12mem with h' | h'
        · rw [h']
          intro hadj
          have h1 : hit G B₂ (f B₁) = 1 :=
            (hhit_iso_step B₁ (mem_of_mem_erase hB₁) B₂ (mem_of_mem_erase hB₂) hB12
              (f B₁) (hf_prop B₁ hB₁).1).1
          have hsub : ({f B₂, g B₂} : Finset V) ⊆ B₂ := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz'
            · exact (mem_filter.mp (hf_prop B₂ hB₂).1).1
            · rw [mem_singleton.mp hz']; exact (mem_filter.mp (hg_prop B₂ hB₂).1).1
          have hle := sum_le_sum_of_subset_of_nonneg (f := fun z => edge G (f B₁) z) hsub
            (fun z _ _ => by unfold edge; split <;> norm_num)
          rw [sum_pair (hfg_ne B₂ hB₂)] at hle
          have e1 : edge G (f B₁) (f B₂) = 1 := by simp [edge, h12adj]
          have e2 : edge G (f B₁) (g B₂) = 1 := by simp [edge, hadj]
          unfold hit at h1; linarith
        · rw [mem_singleton.mp h']
          intro hadj
          have h0 : hit G B₂ (f B₂) = 0 := (mem_filter.mp (hf_prop B₂ hB₂).1).2
          have hge : 1 ≤ hit G B₂ (f B₂) := by
            have := single_le_sum (f := fun z => edge G (f B₂) z)
              (fun z _ => by unfold edge; split <;> norm_num) (mem_filter.mp (hg_prop B₂ hB₂).1).1
            have : edge G (f B₂) (g B₂) = 1 := by simp [edge, hadj]
            unfold hit; linarith
          omega
      have hhit_rest : hit G (F''.image g) (f B) = 2 := by
        have h2 := (hf_deg B hB).2
        unfold hit at h2 ⊢
        rw [hSb_split, sum_insert hnot_g1, sum_insert hnot_g2,
          show edge G (f B) (g B₁) = 0 by simp [edge, hna1],
          show edge G (f B) (g B₂) = 0 by simp [edge, hna2]] at h2
        omega
      have hcard_img : (F''.image g).card = 2 := by
        rw [card_image_of_injOn (hg_inj.mono (by
          intro C hC; exact mem_of_mem_erase (mem_of_mem_erase hC))), hF''card]
      have hall : ∀ z ∈ F''.image g, edge G (f B) z = 1 := by
        intro z hz
        have hsum0 : ∑ u ∈ F''.image g, (1 - edge G (f B) u) = 0 := by
          rw [sum_sub_distrib, sum_const, hcard_img, nsmul_eq_mul, mul_one]
          change (2 : ℤ) - hit G (F''.image g) (f B) = 0
          omega
        have hnn : ∀ u ∈ F''.image g, 0 ≤ 1 - edge G (f B) u := fun u _ => by
          unfold edge; split <;> norm_num
        have hz0 := (sum_eq_zero_iff_of_nonneg hnn).mp hsum0 z hz
        omega
      have he1 := hall (g B₃) (mem_image_of_mem g hB₃'')
      by_contra hna
      simp [edge, hna] at he1
    have hcomm_a0 : a₀ ∈ G.commonNeighbors (f B₁) (f B₂) :=
      ⟨(hf_prop B₁ hB₁).2.symm, (hf_prop B₂ hB₂).2.symm⟩
    have hcomm_g3 : g B₃ ∈ G.commonNeighbors (f B₁) (f B₂) :=
      ⟨hadj_g3 B₁ (by simp), hadj_g3 B₂ (by simp)⟩
    have hcard1 : Fintype.card (G.commonNeighbors (f B₁) (f B₂)) = 1 := h.of_adj _ _ h12adj
    have heq_ag : (⟨a₀, hcomm_a0⟩ : G.commonNeighbors (f B₁) (f B₂)) = ⟨g B₃, hcomm_g3⟩ :=
      Fintype.card_le_one_iff.mp (le_of_eq hcard1) _ _
    have ha0_eq : a₀ = g B₃ := congrArg Subtype.val heq_ag
    exact disjoint_left.mp (hpw hA₀ (mem_of_mem_erase hB₃) (ne_of_mem_erase hB₃).symm)
      ha₀A₀ (ha0_eq ▸ (mem_filter.mp (hg_prop B₃ hB₃).1).1)
  · have hT20 : T.card = 20 := by rw [hTcard, hF5]
    have hWout16 : W_out.card = 16 := by rw [hF5, hr4] at hWout_card; omega
    have hR63 : R.card = 63 := by omega
    have hR2_60 : R₂.card = 60 := by rw [hF5, hr4] at hR2_card; omega
    let R₀ : Finset V := R \ R₂
    have hR2sub : R₂ ⊆ R := filter_subset _ _
    have hR0_card : R₀.card = 3 := by
      have := card_sdiff_add_card_eq_card hR2sub
      change R₀.card + R₂.card = R.card at this
      omega
    have hdR20 : Disjoint R₂ R₀ := disjoint_sdiff_self_right
    have huR20 : R₂ ∪ R₀ = R := union_sdiff_of_subset hR2sub
    have hT_hit4 : ∀ x ∈ T, hit G T x = 4 := by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
      have hmA : mass G A A = 0 := by
        rw [hsame_r A hA]
        dsimp [r] at hr4
        omega
      have hx0 : hit G A x = 0 :=
        (sum_eq_zero_iff_of_nonneg fun z _ => hit_nonneg (G := G) A z).mp hmA x hxA
      have h4 := (hT_deg A hA x hxA).2 hx0
      rw [hF5] at h4
      norm_num at h4
      exact h4
    have hR0_hit0 : ∀ z ∈ R₀, hit G T z = 0 := by
      intro z hz
      obtain ⟨hzR, hznot⟩ := mem_sdiff.mp hz
      rcases hR_02 z hzR with h0 | h2
      · exact h0
      · exact (hznot (mem_filter.mpr ⟨hzR, h2⟩)).elim
    have hR2_hit2 : ∀ z ∈ R₂, hit G T z = 2 := fun z hz => (mem_filter.mp hz).2
    have hWout_R0 : ∀ y ∈ W_out, 3 ≤ hit G R₀ y := by
      intro y hy
      have hyT : y ∉ T := (mem_sdiff.mp hy).2
      have hyhit5 : hit G T y = 5 := by
        have := hWout_hit y hy
        rw [hF5] at this
        exact this
      have hmom := moment h {y} T
      have hinter : ({y} ∩ T : Finset V) = ∅ := by
        ext z; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
        rintro rfl hzT; exact hyT hzT
      have hmass_yT : mass G {y} T = 5 := by
        simp [mass, hyhit5]
      rw [hinter, card_empty, card_singleton, hT20, hmass_yT] at hmom
      have hsum_mom : ∑ v : V, edge G y v * hit G T v = 35 := by
        have hl : ∀ v : V, hit G {y} v * hit G T v = edge G y v * hit G T v := fun v => by
          simp [hit, Rigidity.symm v y]
        rw [sum_congr rfl fun v _ => hl v] at hmom
        norm_num at hmom
        linarith
      have hsplit_mom : 4 * hit G T y + 5 * hit G W_out y + 2 * hit G R₂ y = 35 := by
        rw [← huTWR, sum_union hdTWR, sum_union hdTW, ← huR20, sum_union hdR20] at hsum_mom
        have sT : ∑ v ∈ T, edge G y v * hit G T v = 4 * hit G T y := by
          rw [sum_congr rfl fun v hv => by rw [hT_hit4 v hv], ← sum_mul, mul_comm]; rfl
        have sW : ∑ v ∈ W_out, edge G y v * hit G T v = 5 * hit G W_out y := by
          rw [sum_congr rfl fun v hv => by rw [hWout_hit v hv, hF5], ← sum_mul, mul_comm]
          norm_num; rfl
        have sR2 : ∑ v ∈ R₂, edge G y v * hit G T v = 2 * hit G R₂ y := by
          rw [sum_congr rfl fun v hv => by rw [hR2_hit2 v hv], ← sum_mul, mul_comm]; rfl
        have sR0 : ∑ v ∈ R₀, edge G y v * hit G T v = 0 :=
          sum_eq_zero fun v hv => by rw [hR0_hit0 v hv, mul_zero]
        linarith
      have hdeg := degree h y
      rw [← huTWR, sum_union hdTWR, sum_union hdTW, ← huR20, sum_union hdR20] at hdeg
      change hit G T y + hit G W_out y + (hit G R₂ y + hit G R₀ y) = 14 at hdeg
      have hnnW := hit_nonneg (G := G) W_out y
      have hnn2 := hit_nonneg (G := G) R₂ y
      have hnn0 := hit_nonneg (G := G) R₀ y
      omega
    have hmass_lo : 48 ≤ mass G W_out R₀ := by
      have := sum_le_sum hWout_R0
      rw [sum_const, hWout16, nsmul_eq_mul] at this
      norm_num at this
      unfold mass
      linarith
    have hmass_hi : mass G W_out R₀ ≤ 42 := by
      rw [mass_symm]
      unfold mass
      calc ∑ z ∈ R₀, hit G W_out z ≤ ∑ z ∈ R₀, (14 : ℤ) := by
            refine sum_le_sum fun z _ => ?_
            rw [← degree h z]
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
              (fun v _ _ => by unfold edge; split <;> norm_num)
        _ = 42 := by rw [sum_const, hR0_card]; norm_num
    omega

lemma fiber_card_le_four (h : G.IsSRGWith 99 14 1 2) (F : Finset (Finset V))
    (hcard : ∀ A ∈ F, A.card = 4) (w : V → ZMod 2)
    (heq : ∀ A ∈ F, binaryOp G *ᵥ indicator A = w) : F.card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨F₀, hsub, hF₀5⟩ := exists_subset_card_eq (by omega : 5 ≤ F.card)
  exact fiber_card_ne_five h F₀ (fun A hA => hcard A (hsub hA)) w
    (fun A hA => heq A (hsub hA)) hF₀5

end Conway99.Transport
