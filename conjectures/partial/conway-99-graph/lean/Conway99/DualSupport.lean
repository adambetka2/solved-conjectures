module

public import Conway99.BinarySupport
public import Conway99.TriangleComponents
public import Conway99.ModularRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def adjOp (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V (ZMod 2) :=
  (Matrix.of (edge G)).map binaryCast

lemma adjOp_mulVec_indicator (S : Finset V) (i : V) :
    (adjOp G *ᵥ indicator S) i = (hit G S i : ZMod 2) := by
  simp only [adjOp, mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, indicator, binaryCast,
    eq_intCast]
  have h1 : ∀ j : V, (edge G i j : ZMod 2) * (if j ∈ S then (1 : ZMod 2) else 0) =
      if j ∈ S then (edge G i j : ZMod 2) else 0 := by
    intro j
    by_cases hj : j ∈ S <;> simp [hj]
  simp_rw [h1, ← sum_filter, filter_mem_eq_inter, univ_inter]
  simp [hit]

omit [Fintype V] in
lemma binaryOp_eq_adjOp_sub_one : binaryOp G = adjOp G - 1 := by
  ext i j
  simp only [binaryOp, adjOp, Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply, binaryCast, map_sub, eq_intCast]
  by_cases hij : i = j <;> simp [hij]

omit [Fintype V] in
lemma binaryOp_transpose : (binaryOp G)ᵀ = binaryOp G := by
  ext i j
  simp only [binaryOp, Matrix.transpose_apply, Matrix.map_apply, Matrix.sub_apply,
    Matrix.of_apply, Matrix.one_apply, Rigidity.symm j i, eq_comm]

theorem adjOp_rank_le_54 (h : G.IsSRGWith 99 14 1 2) : (adjOp G).rank ≤ 54 := by
  let LQ : Matrix V V ℚ := (liftThree G).map (Int.castRingHom ℚ)
  let P : Matrix V V ℚ := ((77 : ℚ)⁻¹) • LQ
  have hLsq : LQ * LQ = (77 : ℚ) • LQ := by
    have hZ := lift_square h
    have hmap := congrArg ((Int.castRingHom ℚ).mapMatrix) hZ
    rw [map_mul, map_zsmul] at hmap
    ext i j
    have hij := congrFun (congrFun hmap i) j
    simpa [LQ, RingHom.mapMatrix_apply, zsmul_eq_mul, smul_eq_mul] using hij
  have hPsq : P * P = P := by
    dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, hLsq, smul_smul, smul_smul]
    norm_num
  have hPtr : P.trace = 54 := by
    dsimp only [P, LQ]
    rw [Matrix.trace_smul, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.map_apply, lift_diagonal, eq_intCast, Int.cast_ofNat,
      sum_const, card_univ, h.card, nsmul_eq_mul, smul_eq_mul]
    norm_num
  have hPrankQ : (P.rank : ℚ) = 54 := by
    rw [← trace_eq_rank_of_idempotent hPsq, hPtr]
  have hPrank : P.rank = 54 := by exact_mod_cast hPrankQ
  have hLQrank : LQ.rank = 54 := by
    have hrange : LinearMap.range P.mulVecLin = LinearMap.range LQ.mulVecLin := by
      ext v
      simp only [LinearMap.mem_range, mulVecLin_apply]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨((77 : ℚ)⁻¹) • x, ?_⟩
        simp [P, smul_mulVec, mulVec_smul]
      · rintro ⟨x, rfl⟩
        refine ⟨(77 : ℚ) • x, ?_⟩
        simp only [P, smul_mulVec, mulVec_smul, smul_smul]
        norm_num
    rw [← Matrix.finrank_range_mulVecLin, ← hrange, Matrix.finrank_range_mulVecLin, hPrank]
  have hred : adjOp G = (liftThree G).map (Int.castRingHom (ZMod 2)) := by
    have hr := red_lift G
    simpa [adjOp, RingHom.mapMatrix_apply, binaryCast] using hr.symm
  rw [hred, ← hLQrank]
  exact rank_zmod_le_rank_rat (p := 2) (liftThree G)

lemma adj_ker_hit_even {S : Finset V} (hk : adjOp G *ᵥ indicator S = 0) :
    ∀ x : V, Even (hit G S x) := by
  intro x
  have h0 := congrFun hk x
  rw [adjOp_mulVec_indicator, Pi.zero_apply] at h0
  exact (int_zmod2_zero_iff_even _).mp h0

lemma adj_ker_moment_ineq (h : G.IsSRGWith 99 14 1 2) {S : Finset V}
    (hk : adjOp G *ᵥ indicator S = 0) :
    mass G S S ≤ 2 * (S.card : ℤ) ^ 2 - 16 * (S.card : ℤ) := by
  have hev := adj_ker_hit_even hk
  have hle := sum_le_sum (s := univ) fun x _ => even_sq_ge (hev x)
  rw [← mul_sum, total h S, moment h S S, inter_self] at hle
  linarith

theorem adj_ker_weight_ge_eight (h : G.IsSRGWith 99 14 1 2) {S : Finset V}
    (hk : adjOp G *ᵥ indicator S = 0) (hne : S.Nonempty) : 8 ≤ S.card := by
  have hm := adj_ker_moment_ineq h hk
  have hnn := mass_nonneg (G := G) S S
  have hp : (0 : ℤ) < S.card := by exact_mod_cast card_pos.mpr hne
  nlinarith

theorem adj_ker_weight_eight_structure (h : G.IsSRGWith 99 14 1 2) {S : Finset V}
    (hk : adjOp G *ᵥ indicator S = 0) (hc : S.card = 8) :
    mass G S S = 0 ∧ ∀ v : V, hit G S v = 0 ∨ hit G S v = 2 := by
  have hev := adj_ker_hit_even hk
  have hm := adj_ker_moment_ineq h hk
  have hnn := mass_nonneg (G := G) S S
  have hm0 : mass G S S = 0 := by rw [hc] at hm; norm_num at hm; omega
  have hdiff : ∑ v : V, (hit G S v * hit G S v - 2 * hit G S v) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, total h S, moment h S S, inter_self, hc, hm0]
    norm_num
  have h02 : ∀ v : V, hit G S v = 0 ∨ hit G S v = 2 := by
    intro v
    have hnn' : ∀ z ∈ (univ : Finset V), 0 ≤ hit G S z * hit G S z - 2 * hit G S z := fun z _ =>
      sub_nonneg.mpr (even_sq_ge (hev z))
    have hv := (sum_eq_zero_iff_of_nonneg hnn').mp hdiff v (mem_univ v)
    have hfac : hit G S v * (hit G S v - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h2
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨hm0, h02⟩

lemma adj_weight_le_four_collision (h : G.IsSRGWith 99 14 1 2) {A B : Finset V}
    (ha : A.card ≤ 4) (hb : B.card ≤ 4) (hne : A ≠ B)
    (heq : adjOp G *ᵥ indicator A = adjOp G *ᵥ indicator B) :
    A.card = 4 ∧ B.card = 4 ∧ Disjoint A B ∧ mass G A A = 0 ∧
    mass G (A ∪ B) (A ∪ B) = 0 ∧ ∀ v : V, hit G (A ∪ B) v = 0 ∨ hit G (A ∪ B) v = 2 := by
  let S := symmDiff A B
  have hk : adjOp G *ᵥ indicator S = 0 := by
    rw [indicator_symmDiff, mulVec_add, heq]
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    have f : ∀ u : ZMod 2, u + u = 0 := by decide
    exact f _
  have hneS : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro he
    exact hne (symmDiff_eq_bot.mp he)
  have hge8 : 8 ≤ S.card := adj_ker_weight_ge_eight h hk hneS
  have hle : S.card ≤ A.card + B.card :=
    (card_le_card symmDiff_subset_union).trans (card_union_le A B)
  have ha4 : A.card = 4 := by omega
  have hb4 : B.card = 4 := by omega
  have hS8 : S.card = 8 := by omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hi
    have hpos : 0 < (A ∩ B).card := card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hi)
    have hu : (A ∪ B).card = S.card + (A ∩ B).card := by
      have hp : S ∪ (A ∩ B) = A ∪ B := by ext x; simp [S]
      have hd : Disjoint S (A ∩ B) := disjoint_left.mpr fun x hx hxi => by
        simp only [S, mem_symmDiff, mem_inter] at hx hxi
        tauto
      rw [← hp, card_union_of_disjoint hd]
    have hiu := card_union_add_card_inter A B
    omega
  have hSu : S = A ∪ B := by
    ext x
    simp only [S, mem_symmDiff, mem_union]
    have hx : x ∈ A → x ∉ B := fun ha' => disjoint_left.mp hdisj ha'
    tauto
  obtain ⟨hm0, h02⟩ := adj_ker_weight_eight_structure h hk hS8
  rw [hSu] at hm0 h02
  have hmA0 : mass G A A = 0 := by
    have hleA : mass G A A ≤ mass G (A ∪ B) (A ∪ B) := by
      unfold mass
      calc ∑ x ∈ A, hit G A x ≤ ∑ x ∈ A, hit G (A ∪ B) x := by
            refine sum_le_sum fun x _ => ?_
            rw [hit_union_disjoint hdisj]
            linarith [hit_nonneg (G := G) B x]
        _ ≤ ∑ x ∈ A ∪ B, hit G (A ∪ B) x :=
            sum_le_sum_of_subset_of_nonneg subset_union_left fun x _ _ => hit_nonneg _ x
    have hnnA := mass_nonneg (G := G) A A
    omega
  exact ⟨ha4, hb4, hdisj, hmA0, hm0, h02⟩

lemma adj_fiber_card_le_four (h : G.IsSRGWith 99 14 1 2) (F : Finset (Finset V))
    (hcard : ∀ A ∈ F, A.card = 4) (w : V → ZMod 2)
    (heq : ∀ A ∈ F, adjOp G *ᵥ indicator A = w) : F.card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨A₀, hA₀⟩ := card_pos.mp (by omega : 0 < F.card)
  have hpair : ∀ A ∈ F, ∀ B ∈ F, A ≠ B →
      Disjoint A B ∧ mass G (A ∪ B) (A ∪ B) = 0 ∧
      ∀ v : V, hit G (A ∪ B) v = 0 ∨ hit G (A ∪ B) v = 2 := by
    intro A hA B hB hne
    have c := adj_weight_le_four_collision h (hcard A hA).le (hcard B hB).le hne
      ((heq A hA).trans (heq B hB).symm)
    exact ⟨c.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2⟩
  have hpw : (F : Set (Finset V)).PairwiseDisjoint id := fun A hA B hB hne =>
    (hpair A hA B hB hne).1
  let T : Finset V := F.biUnion id
  have hTcard : T.card = 4 * F.card := by
    rw [card_biUnion hpw]
    simp only [id_eq]
    rw [sum_congr rfl fun A hA => hcard A hA, sum_const, smul_eq_mul, mul_comm]
  have hT_indep : ∀ x ∈ T, hit G T x = 0 := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
    rw [hit_biUnion_disjoint hpw]
    simp only [id_eq]
    refine sum_eq_zero fun B hB => ?_
    by_cases hAB : A = B
    · subst hAB
      obtain ⟨C, hCe⟩ : (F.erase A).Nonempty := by
        rw [← card_pos, card_erase_of_mem hA]; omega
      obtain ⟨hd, hm0, _⟩ := hpair A hA C (mem_of_mem_erase hCe) (ne_of_mem_erase hCe).symm
      have h0 := (sum_eq_zero_iff_of_nonneg fun z _ => hit_nonneg (G := G) (A ∪ C) z).mp hm0 x
        (mem_union_left C hxA)
      rw [hit_union_disjoint hd] at h0
      linarith [hit_nonneg (G := G) A x, hit_nonneg (G := G) C x]
    · obtain ⟨hd, hm0, _⟩ := hpair A hA B hB hAB
      have h0 := (sum_eq_zero_iff_of_nonneg fun z _ => hit_nonneg (G := G) (A ∪ B) z).mp hm0 x
        (mem_union_left B hxA)
      rw [hit_union_disjoint hd] at h0
      linarith [hit_nonneg (G := G) A x, hit_nonneg (G := G) B x]
  have hT_mass0 : mass G T T = 0 := sum_eq_zero hT_indep
  have hA_hit012 : ∀ A ∈ F, ∀ v : V, hit G A v = 0 ∨ hit G A v = 1 ∨ hit G A v = 2 := by
    intro A hA v
    obtain ⟨B, hBe⟩ : (F.erase A).Nonempty := by
      rw [← card_pos, card_erase_of_mem hA]; omega
    obtain ⟨hd, _, h02⟩ := hpair A hA B (mem_of_mem_erase hBe) (ne_of_mem_erase hBe).symm
    have hv := h02 v
    rw [hit_union_disjoint hd] at hv
    have hnnA := hit_nonneg (G := G) A v
    have hnnB := hit_nonneg (G := G) B v
    omega
  have hA0_mass0 : mass G A₀ A₀ = 0 := by
    obtain ⟨B, hBe⟩ : (F.erase A₀).Nonempty := by
      rw [← card_pos, card_erase_of_mem hA₀]; omega
    exact (adj_weight_le_four_collision h (hcard A₀ hA₀).le
      (hcard B (mem_of_mem_erase hBe)).le (ne_of_mem_erase hBe).symm
      ((heq A₀ hA₀).trans (heq B (mem_of_mem_erase hBe)).symm)).2.2.2.1
  let W : Finset V := univ.filter fun y => w y = 1
  have hW_card : (W.card : ℤ) = 32 := by
    have hpt : ∀ v : V, (if v ∈ W then (1 : ℤ) else 0) =
        2 * hit G A₀ v - hit G A₀ v * hit G A₀ v := by
      intro v
      have hwv : w v = (hit G A₀ v : ZMod 2) := by
        rw [← heq A₀ hA₀, adjOp_mulVec_indicator]
      rcases hA_hit012 A₀ hA₀ v with h0 | h1 | h2
      · simp [W, hwv, h0]
      · simp [W, hwv, h1]
      · have h2z : (2 : ZMod 2) ≠ 1 := by decide
        simp [W, hwv, h2, h2z]
    have hsumW : (W.card : ℤ) = ∑ v : V, if v ∈ W then (1 : ℤ) else 0 := by simp
    rw [hsumW, sum_congr rfl fun v _ => hpt v, sum_sub_distrib, ← mul_sum, total h A₀,
      moment h A₀ A₀, inter_self, hcard A₀ hA₀, hA0_mass0]
    norm_num
  have hWT_disj : Disjoint T W := by
    rw [disjoint_left]
    intro x hxT hxW
    have hx0 := hT_indep x hxT
    have hA0x : hit G A₀ x = 0 := by
      have hsub : A₀ ⊆ T := fun z hz => mem_biUnion.mpr ⟨A₀, hA₀, hz⟩
      have hle : hit G A₀ x ≤ hit G T x :=
        sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => by unfold edge; split <;> norm_num
      linarith [hit_nonneg (G := G) A₀ x]
    have hwx : w x = 0 := by rw [← heq A₀ hA₀, adjOp_mulVec_indicator, hA0x, Int.cast_zero]
    exact zero_ne_one (hwx.symm.trans (mem_filter.mp hxW).2)
  have hW_hit : ∀ y ∈ W, hit G T y = (F.card : ℤ) := by
    intro y hy
    have hw1 : w y = 1 := (mem_filter.mp hy).2
    rw [hit_biUnion_disjoint hpw]
    simp only [id_eq]
    have h1 : ∀ A ∈ F, hit G A y = 1 := by
      intro A hA
      have hwy : w y = (hit G A y : ZMod 2) := by rw [← heq A hA, adjOp_mulVec_indicator]
      rcases hA_hit012 A hA y with h0 | h1 | h2
      · exfalso; rw [h0, Int.cast_zero] at hwy; exact zero_ne_one (hwy.symm.trans hw1)
      · exact h1
      · exfalso; rw [h2] at hwy; exact (by decide : ((2 : ℤ) : ZMod 2) ≠ 1) (hwy.symm.trans hw1)
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  let R : Finset V := univ \ (T ∪ W)
  have hR_even : ∀ y ∈ R, Even (hit G T y) := by
    intro y hy
    have hyW : y ∉ W := fun h' => (mem_sdiff.mp hy).2 (mem_union_right T h')
    rw [hit_biUnion_disjoint hpw]
    simp only [id_eq]
    refine Finset.even_sum _ fun A hA => ?_
    have hwy : w y = (hit G A y : ZMod 2) := by rw [← heq A hA, adjOp_mulVec_indicator]
    have hw0 : w y = 0 := by
      have hne1 : w y ≠ 1 := fun h1 => hyW (mem_filter.mpr ⟨mem_univ y, h1⟩)
      have f : ∀ u : ZMod 2, u ≠ 1 → u = 0 := by decide
      exact f _ hne1
    exact (int_zmod2_zero_iff_even _).mp (hwy.symm.trans hw0)
  have hdTWR : Disjoint (T ∪ W) R := disjoint_sdiff_self_right
  have huTWR : (T ∪ W) ∪ R = univ := union_sdiff_of_subset (subset_univ _)
  have hR_sum : ∑ y ∈ R, hit G T y = 24 * (F.card : ℤ) := by
    have htot := total h T
    rw [← huTWR, sum_union hdTWR, sum_union hWT_disj] at htot
    have hWsum : ∑ y ∈ W, hit G T y = 32 * (F.card : ℤ) := by
      rw [sum_congr rfl hW_hit, sum_const, nsmul_eq_mul, hW_card]
    change mass G T T + ∑ y ∈ W, hit G T y + ∑ y ∈ R, hit G T y = 14 * (T.card : ℤ) at htot
    rw [hT_mass0, hWsum, hTcard] at htot
    push_cast at htot
    linarith
  have hR_sq : ∑ y ∈ R, hit G T y * hit G T y = 2 * ∑ y ∈ R, hit G T y := by
    have hmom := moment h T T
    rw [inter_self, ← huTWR, sum_union hdTWR, sum_union hWT_disj] at hmom
    have hTsq : ∑ x ∈ T, hit G T x * hit G T x = 0 :=
      sum_eq_zero fun x hx => by rw [hT_indep x hx, mul_zero]
    have hWsq : ∑ y ∈ W, hit G T y * hit G T y = 32 * (F.card : ℤ) ^ 2 := by
      rw [sum_congr rfl fun y hy => by rw [hW_hit y hy], sum_const, nsmul_eq_mul, hW_card]
      ring
    rw [hTsq, hWsq, hT_mass0, hTcard] at hmom
    push_cast at hmom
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
  have hR2_card : (R₂.card : ℤ) = 12 * (F.card : ℤ) := by
    have h1 : ∑ y ∈ R, hit G T y = ∑ y ∈ R₂, (2 : ℤ) := by
      rw [sum_filter]
      refine sum_congr rfl fun y hy => ?_
      rcases hR_02 y hy with h' | h' <;> simp [h']
    rw [hR_sum, sum_const, nsmul_eq_mul] at h1
    linarith
  have hR2_le : R₂.card ≤ R.card := card_le_card (filter_subset _ _)
  have hcard_univ : T.card + W.card + R.card = 99 := by
    have := congrArg Finset.card huTWR
    rw [card_union_of_disjoint hdTWR, card_union_of_disjoint hWT_disj, card_univ, h.card] at this
    exact this
  omega

section Duality

open scoped Classical

noncomputable def constOnFaces (U : Finset (Face G)) : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {u | ∀ K ∈ comps U, ∀ x ∈ K, ∀ y ∈ K, u x = u y}
  add_mem' := fun hu hv K hK x hx y hy => by
    simp only [Pi.add_apply, hu K hK x hx y hy, hv K hK x hx y hy]
  zero_mem' := fun _ _ _ _ _ _ => rfl
  smul_mem' := fun c _ hu K hK x hx y hy => by
    simp only [Pi.smul_apply, hu K hK x hx y hy]

lemma indicator_mem_constOnFaces {U : Finset (Face G)} {S : Finset V}
    (hS : ∀ K ∈ comps U, K ⊆ S ∨ Disjoint K S) : indicator S ∈ constOnFaces U := by
  intro K hK x hx y hy
  rcases hS K hK with hsub | hd
  · simp [indicator, hsub hx, hsub hy]
  · simp [indicator, disjoint_left.mp hd hx, disjoint_left.mp hd hy]

lemma constOnFaces_finrank (h : G.IsSRGWith 99 14 1 2) (U : Finset (Face G)) :
    Module.finrank (ZMod 2) (constOnFaces U) + (vertexUnion U).card = 99 + (comps U).card := by
  let R : Finset V := univ \ vertexUnion U
  have hrep : ∀ K : comps U, ∃ x : V, x ∈ K.val := fun K =>
    card_pos.mp (by have := (comp_card_ge_three K.property).1; omega)
  let rep (K : comps U) : V := Classical.choose (hrep K)
  have hrep_mem : ∀ K : comps U, rep K ∈ K.val := fun K => Classical.choose_spec (hrep K)
  let toFun : constOnFaces U →ₗ[ZMod 2] (comps U → ZMod 2) × (R → ZMod 2) :=
    { toFun := fun u => (fun K => u.val (rep K), fun v => u.val v.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let invFun : (comps U → ZMod 2) × (R → ZMod 2) → constOnFaces U := fun p =>
    ⟨fun x => if hx : x ∈ vertexUnion U then p.1 ⟨comp U x, mem_image_of_mem _ hx⟩
              else p.2 ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩,
     fun K hK x hx y hy => by
       obtain ⟨v, _, rfl⟩ := mem_image.mp hK
       have hxU : x ∈ vertexUnion U := (mem_filter.mp hx).1
       have hyU : y ∈ vertexUnion U := (mem_filter.mp hy).1
       simp only [dite_eq_left hxU, dite_eq_left hyU]
       exact congrArg p.1 (Subtype.ext ((comp_eq_of_mem hx).trans (comp_eq_of_mem hy).symm))⟩
  let eqv : constOnFaces U ≃ₗ[ZMod 2] (comps U → ZMod 2) × (R → ZMod 2) :=
    { toLinearMap := toFun
      invFun := invFun
      left_inv := fun u => by
        apply Subtype.ext
        funext x
        simp only [toFun, invFun]
        by_cases hx : x ∈ vertexUnion U
        · simp only [dite_eq_left hx]
          exact u.property (comp U x) (mem_image_of_mem _ hx)
            (rep ⟨comp U x, mem_image_of_mem _ hx⟩) (hrep_mem _) x (mem_comp_self hx)
        · simp only [dite_eq_right hx]
      right_inv := fun p => by
        apply Prod.ext
        · funext K
          have hm : rep K ∈ K.val := hrep_mem K
          obtain ⟨v, _, hKv⟩ := mem_image.mp K.property
          have hrU : rep K ∈ vertexUnion U := by rw [← hKv] at hm; exact (mem_filter.mp hm).1
          have hceq : comp U (rep K) = K.val := by
            rw [← hKv] at hm ⊢; exact comp_eq_of_mem hm
          simp only [toFun, invFun, dite_eq_left hrU]
          exact congrArg p.1 (Subtype.ext hceq)
        · funext v
          have hv : v.val ∉ vertexUnion U := (mem_sdiff.mp v.property).2
          simp only [toFun, invFun, dite_eq_right hv] }
  have hfr : Module.finrank (ZMod 2) (constOnFaces U) = (comps U).card + R.card := by
    rw [eqv.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe, Fintype.card_coe]
  have hR : R.card + (vertexUnion U).card = 99 := by
    have := card_sdiff_add_card_eq_card (subset_univ (vertexUnion U))
    rw [card_univ, h.card] at this
    exact this
  omega

lemma dual_dim_ineq (h : G.IsSRGWith 99 14 1 2) (U : Finset (Face G))
    (W : Submodule (ZMod 2) (V → ZMod 2))
    (hW : ∀ S ∈ pairsIn U, binaryOp G *ᵥ indicator S ∈ W) :
    Module.finrank (ZMod 2)
      (LinearMap.range ((adjOp G).mulVecLin.comp (constOnFaces U).subtype)) +
      ((vertexUnion U).card - (comps U).card) ≤
    Module.finrank (ZMod 2) W + 54 := by
  let Z := LinearMap.ker (adjOp G).mulVecLin
  have hZdim : 45 ≤ Module.finrank (ZMod 2) Z := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (adjOp G).mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, h.card] at hrn
    change (adjOp G).rank + Module.finrank (ZMod 2) Z = 99 at hrn
    have h54 := adjOp_rank_le_54 h
    omega
  let Φ : Z →ₗ[ZMod 2] Module.Dual (ZMod 2) W :=
    { toFun := fun z =>
        { toFun := fun w => dotProduct z.val w.val
          map_add' := fun w₁ w₂ => dotProduct_add z.val w₁.val w₂.val
          map_smul' := fun c w => dotProduct_smul c z.val w.val }
      map_add' := fun z₁ z₂ => by
        ext w; exact add_dotProduct z₁.val z₂.val w.val
      map_smul' := fun c z => by
        ext w; exact smul_dotProduct c z.val w.val }
  let ψ := (adjOp G).mulVecLin.comp (constOnFaces U).subtype
  have hker_in_const : ∀ z ∈ LinearMap.ker Φ, z.val ∈ constOnFaces U := by
    intro z hz K hK x hx y hy
    by_cases hxy : x = y
    · rw [hxy]
    have hpair_mem : ({x, y} : Finset V) ∈ pairsIn U := by
      refine mem_biUnion.mpr ⟨K, hK, mem_powersetCard.mpr ⟨?_, card_pair hxy⟩⟩
      intro v hv
      rcases mem_insert.mp hv with rfl | hv'
      · exact hx
      · rw [mem_singleton.mp hv']; exact hy
    have hw : binaryOp G *ᵥ indicator {x, y} ∈ W := hW {x, y} hpair_mem
    have hdot0 : dotProduct z.val (binaryOp G *ᵥ indicator {x, y}) = 0 := by
      have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hz) ⟨_, hw⟩
      simpa [Φ] using h0
    have hbin_z : binaryOp G *ᵥ z.val = z.val := by
      have hz0 : adjOp G *ᵥ z.val = 0 := LinearMap.mem_ker.mp z.property
      rw [binaryOp_eq_adjOp_sub_one, sub_mulVec, one_mulVec, hz0, zero_sub]
      funext i
      simp only [Pi.neg_apply]
      have f : ∀ a : ZMod 2, -a = a := by decide
      exact f _
    have hdot_eq : dotProduct z.val (binaryOp G *ᵥ indicator {x, y}) = z.val x + z.val y := by
      rw [dotProduct_mulVec, ← binaryOp_transpose, vecMul_transpose, hbin_z]
      unfold dotProduct indicator
      have hterm : ∀ v : V, z.val v * (if v ∈ ({x, y} : Finset V) then (1 : ZMod 2) else 0) =
          if v ∈ ({x, y} : Finset V) then z.val v else 0 := fun v => by
        by_cases hv : v ∈ ({x, y} : Finset V) <;> simp [hv]
      simp_rw [hterm, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_pair hxy]
    rw [hdot_eq] at hdot0
    have f : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact f _ _ hdot0
  let emb : LinearMap.ker Φ →ₗ[ZMod 2] LinearMap.ker ψ :=
    { toFun := fun z => ⟨⟨z.val.val, hker_in_const z.val z.property⟩, z.val.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun u : LinearMap.ker ψ => u.val.val) hab))
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker Φ) ≤
      Module.finrank (ZMod 2) (LinearMap.ker ψ) :=
    LinearMap.finrank_le_finrank_of_injective hemb_inj
  have hrnΦ := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ Module.finrank (ZMod 2) W := by
    calc Module.finrank (ZMod 2) (LinearMap.range Φ)
        ≤ Module.finrank (ZMod 2) (Module.Dual (ZMod 2) W) := Submodule.finrank_le _
      _ = Module.finrank (ZMod 2) W := Subspace.dual_finrank_eq
  have hrnψ := LinearMap.finrank_range_add_finrank_ker ψ
  have hE := constOnFaces_finrank h U
  have hk_le_n : (comps U).card ≤ (vertexUnion U).card := by
    rw [← sum_comps_card]
    calc (comps U).card = ∑ _K ∈ comps U, 1 := by simp
      _ ≤ ∑ K ∈ comps U, K.card := sum_le_sum fun K hK => by have := (comp_card_ge_three hK).1; omega
  change Module.finrank (ZMod 2) (LinearMap.range ψ) + ((vertexUnion U).card - (comps U).card) ≤
      Module.finrank (ZMod 2) W + 54
  omega

lemma dual_range_count (h : G.IsSRGWith 99 14 1 2) (U : Finset (Face G)) :
    let r := 99 - (vertexUnion U).card
    let c₃ := ((comps U).filter fun K => K.card = 3).card
    4 * (1 + r + r.choose 2 + r.choose 3 + c₃ + c₃ * r) + r.choose 4 ≤
      4 * 2 ^ Module.finrank (ZMod 2)
        (LinearMap.range ((adjOp G).mulVecLin.comp (constOnFaces U).subtype)) := by
  intro r c₃
  let ψ := (adjOp G).mulVecLin.comp (constOnFaces U).subtype
  let R : Finset V := univ \ vertexUnion U
  have hR_card : R.card = r := by
    have := card_sdiff_add_card_eq_card (subset_univ (vertexUnion U))
    rw [card_univ, h.card] at this
    change R.card + (vertexUnion U).card = 99 at this
    omega
  have hR_disj : ∀ K ∈ comps U, Disjoint K R := by
    intro K hK
    rw [disjoint_left]
    intro x hxK hxR
    have hxU : x ∈ vertexUnion U := by
      rw [← comps_biUnion_eq]; exact mem_biUnion.mpr ⟨K, hK, hxK⟩
    exact (mem_sdiff.mp hxR).2 hxU
  let C₃ : Finset (Finset V) := (comps U).filter fun K => K.card = 3
  let S₀ : Finset (Finset V) := {∅}
  let S₁ : Finset (Finset V) := R.powersetCard 1
  let S₂ : Finset (Finset V) := R.powersetCard 2
  let S₃R : Finset (Finset V) := R.powersetCard 3
  let S₄T : Finset (Finset V) := (C₃ ×ˢ R).image fun p => insert p.2 p.1
  let S₄R : Finset (Finset V) := R.powersetCard 4
  have hS4T_card : S₄T.card = c₃ * r := by
    rw [← hR_card, show c₃ = C₃.card from rfl, ← card_product]
    refine card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
    obtain ⟨hK₁, hv₁⟩ := mem_product.mp hp₁
    obtain ⟨hK₂, hv₂⟩ := mem_product.mp hp₂
    have hK₁c : p₁.1 ∈ comps U := (mem_filter.mp hK₁).1
    have hK₂c : p₂.1 ∈ comps U := (mem_filter.mp hK₂).1
    have hL : p₁.1 = p₂.1 := by
      have h1 := congrArg (· ∩ vertexUnion U) heq
      have hsub1 : p₁.1 ⊆ vertexUnion U := by
        rw [← comps_biUnion_eq]; intro z hz; exact mem_biUnion.mpr ⟨p₁.1, hK₁c, hz⟩
      have hsub2 : p₂.1 ⊆ vertexUnion U := by
        rw [← comps_biUnion_eq]; intro z hz; exact mem_biUnion.mpr ⟨p₂.1, hK₂c, hz⟩
      have hv1not : p₁.2 ∉ vertexUnion U := (mem_sdiff.mp hv₁).2
      have hv2not : p₂.2 ∉ vertexUnion U := (mem_sdiff.mp hv₂).2
      have hi1 : insert p₁.2 p₁.1 ∩ vertexUnion U = p₁.1 := by
        ext z; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hz, hzU⟩ => hz.resolve_left (fun e => hv1not (e ▸ hzU)),
          fun hz => ⟨Or.inr hz, hsub1 hz⟩⟩
      have hi2 : insert p₂.2 p₂.1 ∩ vertexUnion U = p₂.1 := by
        ext z; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hz, hzU⟩ => hz.resolve_left (fun e => hv2not (e ▸ hzU)),
          fun hz => ⟨Or.inr hz, hsub2 hz⟩⟩
      rw [hi1, hi2] at h1
      exact h1
    have hR' : p₁.2 = p₂.2 := by
      have h1 := congrArg (· ∩ R) heq
      have hi1 : insert p₁.2 p₁.1 ∩ R = {p₁.2} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hz, hzR⟩ => hz.resolve_right (fun h' => disjoint_left.mp (hR_disj p₁.1 hK₁c) h' hzR),
          fun hz => ⟨Or.inl hz, hz ▸ hv₁⟩⟩
      have hi2 : insert p₂.2 p₂.1 ∩ R = {p₂.2} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hz, hzR⟩ => hz.resolve_right (fun h' => disjoint_left.mp (hR_disj p₂.1 hK₂c) h' hzR),
          fun hz => ⟨Or.inl hz, hz ▸ hv₂⟩⟩
      rw [hi1, hi2] at h1
      exact singleton_injective h1
    exact Prod.ext hL hR'
  have hS_inj_props : ∀ S ∈ ((((S₀ ∪ S₁) ∪ S₂) ∪ S₃R) ∪ C₃) ∪ S₄T,
      indicator S ∈ constOnFaces U ∧ S.card ≤ 4 ∧ (S.card = 4 → 0 < mass G S S) := by
    intro S hS
    have hRsub_const : ∀ A : Finset V, A ⊆ R → indicator A ∈ constOnFaces U := fun A hA =>
      indicator_mem_constOnFaces fun K hK => Or.inr ((hR_disj K hK).mono_right hA)
    rcases mem_union.mp hS with h0123c | h4t
    · rcases mem_union.mp h0123c with h0123 | hc3
      · rcases mem_union.mp h0123 with h012 | h3r
        · rcases mem_union.mp h012 with h01 | h2
          · rcases mem_union.mp h01 with h0 | h1
            · rw [mem_singleton.mp h0]
              exact ⟨hRsub_const ∅ (empty_subset R), by simp, by simp⟩
            · obtain ⟨hsub, hc⟩ := mem_powersetCard.mp h1
              exact ⟨hRsub_const S hsub, by omega, by omega⟩
          · obtain ⟨hsub, hc⟩ := mem_powersetCard.mp h2
            exact ⟨hRsub_const S hsub, by omega, by omega⟩
        · obtain ⟨hsub, hc⟩ := mem_powersetCard.mp h3r
          exact ⟨hRsub_const S hsub, by omega, by omega⟩
      · obtain ⟨hKc, hK3⟩ := mem_filter.mp hc3
        refine ⟨indicator_mem_constOnFaces fun K' hK' => ?_, by omega, by omega⟩
        by_cases hEq : K' = S
        · exact Or.inl (hEq ▸ Subset.refl S)
        · exact Or.inr (comps_pairwiseDisjoint U hK' hKc hEq)
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h4t
      rcases p with ⟨K, v⟩
      dsimp only
      obtain ⟨hK3m, hvR⟩ := mem_product.mp hp
      dsimp only at hK3m hvR
      obtain ⟨hKc, hK3⟩ := mem_filter.mp hK3m
      have hvnotK : v ∉ K := fun hvK => disjoint_left.mp (hR_disj K hKc) hvK hvR
      have hc4 : (insert v K).card = 4 := by rw [card_insert_of_notMem hvnotK, hK3]
      have hconst : indicator (insert v K) ∈ constOnFaces U := by
        refine indicator_mem_constOnFaces fun K' hK' => ?_
        by_cases hEq : K' = K
        · exact Or.inl (hEq ▸ subset_insert v K)
        · refine Or.inr (disjoint_left.mpr fun z hzK' hzi => ?_)
          rcases mem_insert.mp hzi with rfl | hzK
          · exact disjoint_left.mp (hR_disj K' hK') hzK' hvR
          · exact disjoint_left.mp (comps_pairwiseDisjoint U hK' hKc hEq) hzK' hzK
      have hmass_pos : 0 < mass G (insert v K) (insert v K) := by
        have h6 : 6 ≤ mass G K K := by
          have h1 := (comp_card_ge_three hKc).2
          have h2 := facesIn_mass_lower h (U := U) (K := K)
          omega
        have hle : mass G K K ≤ mass G (insert v K) (insert v K) := by
          unfold mass
          calc ∑ x ∈ K, hit G K x ≤ ∑ x ∈ K, hit G (insert v K) x :=
                sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_insert v K)
                  fun z _ _ => by unfold edge; split <;> norm_num
            _ ≤ ∑ x ∈ insert v K, hit G (insert v K) x :=
                sum_le_sum_of_subset_of_nonneg (subset_insert v K) fun x _ _ => hit_nonneg _ x
        omega
      exact ⟨hconst, by omega, fun _ => hmass_pos⟩
  let Sinj : Finset (Finset V) := ((((S₀ ∪ S₁) ∪ S₂) ∪ S₃R) ∪ C₃) ∪ S₄T
  have hSinj_card : Sinj.card = 1 + r + r.choose 2 + r.choose 3 + c₃ + c₃ * r := by
    have hc_of : ∀ S ∈ S₀, S.card = 0 := fun S hS => by rw [mem_singleton.mp hS, card_empty]
    have hdisj_card : ∀ (A B : Finset (Finset V)) (n : ℕ),
        (∀ S ∈ A, S.card < n) → (∀ S ∈ B, S.card = n) → Disjoint A B := fun A B n hA hB =>
      disjoint_left.mpr fun S hSA hSB => by have := hA S hSA; have := hB S hSB; omega
    have d01 : Disjoint S₀ S₁ := hdisj_card S₀ S₁ 1 (fun S hS => by rw [hc_of S hS]; decide)
      (fun S hS => (mem_powersetCard.mp hS).2)
    have d01_2 : Disjoint (S₀ ∪ S₁) S₂ := hdisj_card _ S₂ 2 (fun S hS => by
      rcases mem_union.mp hS with h0 | h1
      · rw [hc_of S h0]; decide
      · rw [(mem_powersetCard.mp h1).2]; decide) (fun S hS => (mem_powersetCard.mp hS).2)
    have d012_3 : Disjoint ((S₀ ∪ S₁) ∪ S₂) S₃R := hdisj_card _ S₃R 3 (fun S hS => by
      rcases mem_union.mp hS with h01 | h2
      · rcases mem_union.mp h01 with h0 | h1
        · rw [hc_of S h0]; decide
        · rw [(mem_powersetCard.mp h1).2]; decide
      · rw [(mem_powersetCard.mp h2).2]; decide) (fun S hS => (mem_powersetCard.mp hS).2)
    have d3_c3 : Disjoint (((S₀ ∪ S₁) ∪ S₂) ∪ S₃R) C₃ := by
      rw [disjoint_left]
      intro S hA hB
      obtain ⟨hSc, hS3⟩ := mem_filter.mp hB
      obtain ⟨x, hxS⟩ := card_pos.mp (by omega : 0 < S.card)
      have hSR : S ⊆ R := by
        rcases mem_union.mp hA with h012 | h3
        · rcases mem_union.mp h012 with h01 | h2
          · rcases mem_union.mp h01 with h0 | h1
            · rw [mem_singleton.mp h0]; exact empty_subset R
            · exact (mem_powersetCard.mp h1).1
          · exact (mem_powersetCard.mp h2).1
        · exact (mem_powersetCard.mp h3).1
      exact disjoint_left.mp (hR_disj S hSc) hxS (hSR hxS)
    have d_4t : Disjoint ((((S₀ ∪ S₁) ∪ S₂) ∪ S₃R) ∪ C₃) S₄T := hdisj_card _ S₄T 4 (fun S hS => by
      rcases mem_union.mp hS with h0123 | hc3
      · rcases mem_union.mp h0123 with h012 | h3
        · rcases mem_union.mp h012 with h01 | h2
          · rcases mem_union.mp h01 with h0 | h1
            · rw [hc_of S h0]; decide
            · rw [(mem_powersetCard.mp h1).2]; decide
          · rw [(mem_powersetCard.mp h2).2]; decide
        · rw [(mem_powersetCard.mp h3).2]; decide
      · rw [(mem_filter.mp hc3).2]; decide) (fun S hS => by
        obtain ⟨⟨K, v⟩, hp, rfl⟩ := mem_image.mp hS
        obtain ⟨hK3m, hvR⟩ := mem_product.mp hp
        have hvnotK : v ∉ K := fun hvK => disjoint_left.mp (hR_disj K (mem_filter.mp hK3m).1) hvK hvR
        rw [card_insert_of_notMem hvnotK, (mem_filter.mp hK3m).2])
    rw [card_union_of_disjoint d_4t, card_union_of_disjoint d3_c3, card_union_of_disjoint d012_3,
      card_union_of_disjoint d01_2, card_union_of_disjoint d01, card_singleton, card_powersetCard,
      card_powersetCard, card_powersetCard, hR_card, Nat.choose_one_right, hS4T_card]
  let f : Finset V → (V → ZMod 2) := fun S => adjOp G *ᵥ indicator S
  let Iinj : Finset (V → ZMod 2) := Sinj.image f
  let Iout : Finset (V → ZMod 2) := S₄R.image f
  have hIinj_card : Iinj.card = Sinj.card := by
    refine card_image_of_injOn fun A hA B hB heq => ?_
    by_contra hne
    obtain ⟨_, hA4, hApos⟩ := hS_inj_props A hA
    obtain ⟨_, hB4, _⟩ := hS_inj_props B hB
    have hc := adj_weight_le_four_collision h hA4 hB4 hne heq
    have := hApos hc.1
    omega
  have hIdisj : Disjoint Iinj Iout := by
    rw [disjoint_left]
    intro w hw1 hw2
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hw1
    obtain ⟨B, hB, hfb⟩ := mem_image.mp hw2
    obtain ⟨_, hA4, hApos⟩ := hS_inj_props A hA
    obtain ⟨hBR, hB4⟩ := mem_powersetCard.mp hB
    have hne : A ≠ B := by
      intro e
      subst e
      have hpos := hApos hB4
      have hno : ∀ S ∈ Sinj, S.card = 4 → S ∈ S₄T := by
        intro S hS hS4
        rcases mem_union.mp hS with hrest | h4t
        · exfalso
          rcases mem_union.mp hrest with h0123 | hc3
          · rcases mem_union.mp h0123 with h012 | h3
            · rcases mem_union.mp h012 with h01 | h2
              · rcases mem_union.mp h01 with h0 | h1
                · rw [mem_singleton.mp h0] at hS4; simp at hS4
                · have := (mem_powersetCard.mp h1).2; omega
              · have := (mem_powersetCard.mp h2).2; omega
            · have := (mem_powersetCard.mp h3).2; omega
          · have := (mem_filter.mp hc3).2; omega
        · exact h4t
      obtain ⟨p, hp, hEqK⟩ := mem_image.mp (hno A hA hB4)
      rcases p with ⟨K, v⟩
      dsimp only at hEqK
      obtain ⟨hK3m, _⟩ := mem_product.mp hp
      dsimp only at hK3m
      obtain ⟨hKc, hK3⟩ := mem_filter.mp hK3m
      obtain ⟨x, hxK⟩ := card_pos.mp (by omega : 0 < K.card)
      have hxA : x ∈ A := hEqK ▸ mem_insert_of_mem hxK
      exact disjoint_left.mp (hR_disj K hKc) hxK (hBR hxA)
    have hc := adj_weight_le_four_collision h hA4 hB4.le hne hfb.symm
    have := hApos hc.1
    omega
  have hIout_card : r.choose 4 ≤ 4 * Iout.card := by
    have hS4R : S₄R.card = r.choose 4 := by rw [card_powersetCard, hR_card]
    rw [← hS4R]
    have hfib : S₄R.card = ∑ w ∈ Iout, (S₄R.filter fun S => f S = w).card := by
      rw [← card_biUnion]
      · congr 1
        ext S
        simp only [mem_biUnion, mem_filter, Iout, mem_image]
        exact ⟨fun hS => ⟨f S, ⟨S, hS, rfl⟩, hS, rfl⟩, fun ⟨_, _, hS, _⟩ => hS⟩
      · intro w₁ _ w₂ _ hne
        change Disjoint _ _
        rw [disjoint_left]
        intro S h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hfib]
    calc ∑ w ∈ Iout, (S₄R.filter fun S => f S = w).card
        ≤ ∑ _w ∈ Iout, 4 := sum_le_sum fun w _ =>
          adj_fiber_card_le_four h _ (fun S hS => (mem_powersetCard.mp (mem_filter.mp hS).1).2) w
            (fun S hS => (mem_filter.mp hS).2)
      _ = 4 * Iout.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsub_range : ∀ w ∈ Iinj ∪ Iout, w ∈ LinearMap.range ψ := by
    intro w hw
    rcases mem_union.mp hw with h1 | h2
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp h1
      exact ⟨⟨indicator A, (hS_inj_props A hA).1⟩, rfl⟩
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp h2
      have hconst : indicator B ∈ constOnFaces U :=
        indicator_mem_constOnFaces fun K hK => Or.inr ((hR_disj K hK).mono_right (mem_powersetCard.mp hB).1)
      exact ⟨⟨indicator B, hconst⟩, rfl⟩
  have hcard_le : (Iinj ∪ Iout).card ≤ Fintype.card (LinearMap.range ψ) := by
    let emb : ↥(Iinj ∪ Iout) → LinearMap.range ψ := fun w => ⟨w.val, hsub_range w.val w.property⟩
    have hinj : Function.Injective emb := fun a b e =>
      Subtype.ext (congrArg (fun x : LinearMap.range ψ => x.val) e)
    have hle := Fintype.card_le_of_injective emb hinj
    rwa [Fintype.card_coe] at hle
  have hpow : Fintype.card (LinearMap.range ψ) = 2 ^ Module.finrank (ZMod 2) (LinearMap.range ψ) := by
    have e := (Module.finBasis (ZMod 2) (LinearMap.range ψ)).equivFun.toEquiv
    rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [card_union_of_disjoint hIdisj, hIinj_card, hSinj_card, hpow] at hcard_le
  change 4 * (1 + r + r.choose 2 + r.choose 3 + c₃ + c₃ * r) + r.choose 4 ≤
      4 * 2 ^ Module.finrank (ZMod 2) (LinearMap.range ψ)
  omega

lemma dual_poly_19 {r : ℕ} (hr : 19 ≤ r) :
    8192 < 4 * (1 + r + r.choose 2 + r.choose 3) + r.choose 4 := by
  have h2 : (19 : ℕ).choose 2 ≤ r.choose 2 := Nat.choose_le_choose 2 hr
  have h3 : (19 : ℕ).choose 3 ≤ r.choose 3 := Nat.choose_le_choose 3 hr
  have h4 : (19 : ℕ).choose 4 ≤ r.choose 4 := Nat.choose_le_choose 4 hr
  have c2 : (19 : ℕ).choose 2 = 171 := by decide
  have c3 : (19 : ℕ).choose 3 = 969 := by decide
  have c4 : (19 : ℕ).choose 4 = 3876 := by decide
  omega

lemma dual_poly_23 {r : ℕ} (hr : 23 ≤ r) :
    16384 < 4 * (1 + r + r.choose 2 + r.choose 3) + r.choose 4 := by
  have h2 : (23 : ℕ).choose 2 ≤ r.choose 2 := Nat.choose_le_choose 2 hr
  have h3 : (23 : ℕ).choose 3 ≤ r.choose 3 := Nat.choose_le_choose 3 hr
  have h4 : (23 : ℕ).choose 4 ≤ r.choose 4 := Nat.choose_le_choose 4 hr
  have c2 : (23 : ℕ).choose 2 = 253 := by decide
  have c3 : (23 : ℕ).choose 3 = 1771 := by decide
  have c4 : (23 : ℕ).choose 4 = 8855 := by decide
  omega

theorem dual_rank_ge_twelve (h : G.IsSRGWith 99 14 1 2) (U : Finset (Face G))
    (hU : U.card = 27) (hnk : 53 ≤ (vertexUnion U).card - (comps U).card)
    (W : Submodule (ZMod 2) (V → ZMod 2))
    (hW : ∀ S ∈ pairsIn U, binaryOp G *ᵥ indicator S ∈ W) :
    12 ≤ Module.finrank (ZMod 2) W := by
  let ψ := (adjOp G).mulVecLin.comp (constOnFaces U).subtype
  have hdim := dual_dim_ineq h U W hW
  have hcnt := dual_range_count h U
  dsimp only at hcnt
  change Module.finrank (ZMod 2) (LinearMap.range ψ) + ((vertexUnion U).card - (comps U).card) ≤
      Module.finrank (ZMod 2) W + 54 at hdim
  change 4 * (1 + (99 - (vertexUnion U).card) + (99 - (vertexUnion U).card).choose 2 +
      (99 - (vertexUnion U).card).choose 3 + ((comps U).filter fun K => K.card = 3).card +
      ((comps U).filter fun K => K.card = 3).card * (99 - (vertexUnion U).card)) +
      (99 - (vertexUnion U).card).choose 4 ≤
      4 * 2 ^ Module.finrank (ZMod 2) (LinearMap.range ψ) at hcnt
  have hsum_le : (vertexUnion U).card ≤ 2 * U.card + (comps U).card := by
    rw [← sum_comps_card, ← sum_facesIn_card, mul_sum]
    calc ∑ K ∈ comps U, K.card ≤ ∑ K ∈ comps U, (2 * (facesIn U K).card + 1) :=
          sum_le_sum fun K hK => comp_card_le_two_mul_faces_add_one hK
      _ = ∑ K ∈ comps U, 2 * (facesIn U K).card + ∑ _K ∈ comps U, 1 := sum_add_distrib
      _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
  have hnk_le : (vertexUnion U).card - (comps U).card ≤ 54 := by omega
  have hn_le81 : (vertexUnion U).card ≤ 81 := by
    calc (vertexUnion U).card = (U.biUnion fun L => L.val).card := rfl
      _ ≤ ∑ L ∈ U, L.val.card := card_biUnion_le
      _ = 3 * U.card := by
          rw [sum_congr rfl fun L _ => (triangle_face L).card_eq, sum_const, smul_eq_mul, mul_comm]
      _ = 81 := by rw [hU]
  have hr_ge18 : 18 ≤ 99 - (vertexUnion U).card := by omega
  have hcases : (vertexUnion U).card - (comps U).card = 54 ∨
      (vertexUnion U).card - (comps U).card = 53 := by omega
  rcases hcases with h54 | h53
  · have hψ12 : 12 ≤ Module.finrank (ZMod 2) (LinearMap.range ψ) := by
      have hgt : 8192 < 4 * 2 ^ Module.finrank (ZMod 2) (LinearMap.range ψ) := by
        by_cases hr19 : 19 ≤ 99 - (vertexUnion U).card
        · have hp := dual_poly_19 hr19
          omega
        · have hr18 : 99 - (vertexUnion U).card = 18 := by omega
          have hn81 : (vertexUnion U).card = 81 := by omega
          have hk27 : (comps U).card = 27 := by omega
          have hall3 : ∀ K ∈ comps U, K.card = 3 := by
            intro K hK
            have hsum0 : ∑ C ∈ comps U, (C.card - 3) = 0 := by
              have h1 : ∑ C ∈ comps U, (C.card - 3) + 3 * (comps U).card = (vertexUnion U).card := by
                have hadd : ∑ C ∈ comps U, ((C.card - 3) + 3) = ∑ C ∈ comps U, C.card :=
                  sum_congr rfl fun C hC => Nat.sub_add_cancel (comp_card_ge_three hC).1
                rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_comps_card] at hadd
                exact hadd
              omega
            have h0 := (sum_eq_zero_iff.mp hsum0) K hK
            have h3 := (comp_card_ge_three hK).1
            omega
          have hc3 : ((comps U).filter fun K => K.card = 3).card = 27 := by
            rw [filter_eq_self.mpr hall3, hk27]
          rw [hr18, hc3] at hcnt
          have c2 : (18 : ℕ).choose 2 = 153 := by decide
          have c3 : (18 : ℕ).choose 3 = 816 := by decide
          have c4 : (18 : ℕ).choose 4 = 3060 := by decide
          omega
      by_contra hlt
      have hle11 : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ 11 := by omega
      have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hle11
      omega
    omega
  · have hdef : ∑ K ∈ comps U, (2 * (facesIn U K).card + 1 - K.card) = 1 := by
      have h1 : ∑ K ∈ comps U, (2 * (facesIn U K).card + 1 - K.card) + (vertexUnion U).card =
          2 * U.card + (comps U).card := by
        have hadd : ∑ K ∈ comps U, ((2 * (facesIn U K).card + 1 - K.card) + K.card) =
            ∑ K ∈ comps U, (2 * (facesIn U K).card + 1) :=
          sum_congr rfl fun K hK => Nat.sub_add_cancel (comp_card_le_two_mul_faces_add_one hK)
        rw [sum_add_distrib, sum_comps_card, sum_add_distrib, ← mul_sum, sum_facesIn_card,
          sum_const, smul_eq_mul, mul_one] at hadd
        exact hadd
      omega
    have hex1 : ∃ K₁ ∈ comps U, 2 * (facesIn U K₁).card + 1 - K₁.card = 1 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ K ∈ comps U, 2 * (facesIn U K).card + 1 - K.card = 0 := by
        intro K hK
        have hle := single_le_sum (f := fun C => 2 * (facesIn U C).card + 1 - C.card)
          (fun _ _ => Nat.zero_le _) hK
        have hne1 := hnone K hK
        omega
      rw [sum_eq_zero h0] at hdef
      omega
    obtain ⟨K₁, hK₁, hK₁def⟩ := hex1
    have hK₁eq : K₁.card = 2 * (facesIn U K₁).card := by
      have hle := comp_card_le_two_mul_faces_add_one hK₁
      omega
    have ht1_ge4 : 4 ≤ (facesIn U K₁).card := by
      have h3 := (comp_card_ge_three hK₁).1
      have hne4 := comp_card_ne_four h hK₁
      have hne6 := comp_card_ne_six h hK₁
      omega
    have hrest_faces : ∑ K ∈ (comps U).erase K₁, (facesIn U K).card = 27 - (facesIn U K₁).card := by
      have hsum := sum_facesIn_card U
      rw [← add_sum_erase _ _ hK₁, hU] at hsum
      omega
    have hk_le24 : (comps U).card ≤ 24 := by
      have h1 : (comps U).card - 1 ≤ ∑ K ∈ (comps U).erase K₁, (facesIn U K).card := by
        calc (comps U).card - 1 = ((comps U).erase K₁).card := (card_erase_of_mem hK₁).symm
          _ = ∑ _K ∈ (comps U).erase K₁, 1 := by simp
          _ ≤ ∑ K ∈ (comps U).erase K₁, (facesIn U K).card :=
              sum_le_sum fun K hK => (comp_card_ge_three (mem_of_mem_erase hK)).2
      omega
    have hr_ge22 : 22 ≤ 99 - (vertexUnion U).card := by omega
    have hψ13 : 13 ≤ Module.finrank (ZMod 2) (LinearMap.range ψ) := by
      have hgt : 16384 < 4 * 2 ^ Module.finrank (ZMod 2) (LinearMap.range ψ) := by
        by_cases hr23 : 23 ≤ 99 - (vertexUnion U).card
        · have hp := dual_poly_23 hr23
          omega
        · have hr22 : 99 - (vertexUnion U).card = 22 := by omega
          have hk24 : (comps U).card = 24 := by omega
          have ht1_4 : (facesIn U K₁).card = 4 := by
            have h1 : 23 ≤ ∑ K ∈ (comps U).erase K₁, (facesIn U K).card := by
              calc 23 = ((comps U).erase K₁).card := by rw [card_erase_of_mem hK₁, hk24]
                _ = ∑ _K ∈ (comps U).erase K₁, 1 := by simp
                _ ≤ ∑ K ∈ (comps U).erase K₁, (facesIn U K).card :=
                    sum_le_sum fun K hK => (comp_card_ge_three (mem_of_mem_erase hK)).2
            omega
          have hrest_t1 : ∀ K ∈ (comps U).erase K₁, (facesIn U K).card = 1 := by
            intro K hKe
            have hsum0 : ∑ C ∈ (comps U).erase K₁, ((facesIn U C).card - 1) = 0 := by
              have hadd : ∑ C ∈ (comps U).erase K₁, (((facesIn U C).card - 1) + 1) =
                  ∑ C ∈ (comps U).erase K₁, (facesIn U C).card :=
                sum_congr rfl fun C hC =>
                  Nat.sub_add_cancel (comp_card_ge_three (mem_of_mem_erase hC)).2
              rw [sum_add_distrib, sum_const, card_erase_of_mem hK₁, hk24, smul_eq_mul, mul_one,
                hrest_faces, ht1_4] at hadd
              omega
            have h0 := (sum_eq_zero_iff.mp hsum0) K hKe
            have h1 := (comp_card_ge_three (mem_of_mem_erase hKe)).2
            omega
          have hrest_def0 : ∀ K ∈ (comps U).erase K₁, 2 * (facesIn U K).card + 1 - K.card = 0 := by
            intro K hKe
            rw [← add_sum_erase _ _ hK₁, hK₁def] at hdef
            have hsum0 : ∑ C ∈ (comps U).erase K₁, (2 * (facesIn U C).card + 1 - C.card) = 0 := by
              omega
            exact (sum_eq_zero_iff.mp hsum0) K hKe
          have hsub_c3 : (comps U).erase K₁ ⊆ (comps U).filter fun K => K.card = 3 := by
            intro K hKe
            refine mem_filter.mpr ⟨mem_of_mem_erase hKe, ?_⟩
            have ht1 := hrest_t1 K hKe
            have hd0 := hrest_def0 K hKe
            have hle := comp_card_le_two_mul_faces_add_one (mem_of_mem_erase hKe)
            omega
          have hc3_ge23 : 23 ≤ ((comps U).filter fun K => K.card = 3).card := by
            have := card_le_card hsub_c3
            rw [card_erase_of_mem hK₁, hk24] at this
            exact this
          rw [hr22] at hcnt
          have c2 : (22 : ℕ).choose 2 = 231 := by decide
          have c3 : (22 : ℕ).choose 3 = 1540 := by decide
          have c4 : (22 : ℕ).choose 4 = 7315 := by decide
          omega
      by_contra hlt
      have hle12 : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ 12 := by omega
      have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hle12
      omega
    omega

end Duality

end Conway99.Transport
