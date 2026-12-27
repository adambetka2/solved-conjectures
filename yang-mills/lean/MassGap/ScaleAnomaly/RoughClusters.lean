module

public import MassGap.ScaleAnomaly.RoughPlaquettes
public import MassGap.PlaquetteDecay.Anisotropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Filter MeasureTheory Topology
open YMMassGap YMMassGap.Strings YMMassGap.PlaquetteDecay
open YMMassGap.WeakCoupling.RoughSpots
open YMMassGap.MasterAssembly.SU2SchwingerDyson YMMassGap.QuantumRigidity.DobrushinParamagneticShift

namespace YMMassGap.ScaleAnomaly

section RoughClusters

variable {L T : ℕ} [NeZero L] [NeZero T]

def otherDir (μ : Fin 4) (k : Fin 3) : Fin 4 := μ.succAbove k

lemma otherDir_ne (μ : Fin 4) (k : Fin 3) : μ ≠ otherDir μ k := (Fin.succAbove_ne μ k).symm

lemma exists_otherDir {μ ν : Fin 4} (h : μ ≠ ν) : ∃ k, otherDir μ k = ν :=
  Fin.exists_succAbove_eq h.symm

def coplaq (e : Link4 L T) (i : Bool × Fin 3) : Plaq4 L T :=
  (if i.1 then backSite4 e.1 (otherDir e.2 i.2) else e.1, plane e.2 (otherDir e.2 i.2) (otherDir_ne _ _))

def plaqEdges (a : Plaq4 L T) : Finset (Link4 L T) :=
  Finset.univ.filter fun e => ∃ i, coplaq e i = a

def adjacent (a : Plaq4 L T) : Finset (Plaq4 L T) :=
  ((plaqEdges a).biUnion fun e => Finset.univ.image (coplaq e)).erase a

lemma plaqEdges_plane (x : Site4 L T) {μ ν : Fin 4} (h : μ ≠ ν) :
    plaqEdges (x, plane μ ν h) ⊆ {(x, μ), (stepSite4 x μ, ν), (stepSite4 x ν, μ), (x, ν)} := by
  rintro ⟨y, κ⟩ he
  obtain ⟨⟨b, k⟩, hi⟩ := (Finset.mem_filter.mp he).2
  have h1 : (if b then backSite4 y (otherDir κ k) else y) = x := congrArg Prod.fst hi
  have h2 : s(κ, otherDir κ k) = s(μ, ν) := congrArg (fun p => (p.2 : PlaneIdx).1) hi
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> cases b
  · left; exact Prod.ext h1 h3
  · right; right; left
    refine Prod.ext ?_ h3
    rw [← h1, ← h4]
    exact (stepSite4_backSite4 _ _).symm
  · right; right; right; exact Prod.ext h1 h3
  · right; left
    refine Prod.ext ?_ h3
    rw [← h1, ← h4]
    exact (stepSite4_backSite4 _ _).symm

lemma card_plaqEdges_le (a : Plaq4 L T) : (plaqEdges a).card ≤ 4 := by
  obtain ⟨x, e⟩ := a
  induction e using planeIdx_cases with
  | _ μ ν h => exact (Finset.card_le_card (plaqEdges_plane x h)).trans Finset.card_le_four

lemma card_adjacent_le (a : Plaq4 L T) : (adjacent a).card ≤ 20 := by
  have hsub : adjacent a ⊆ (plaqEdges a).biUnion fun e => (Finset.univ.image (coplaq e)).erase a := by
    intro b hb
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨e, he, hbe⟩ := Finset.mem_biUnion.mp hb
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_erase.mpr ⟨hne, hbe⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have h5 : ∀ e ∈ plaqEdges a, ((Finset.univ.image (coplaq e)).erase a).card ≤ 5 := by
    intro e he
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp he).2
    rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)]
    have h6 : (Finset.univ.image (coplaq e)).card ≤ 6 :=
      Finset.card_image_le.trans (by simp [Finset.card_univ])
    omega
  refine (Finset.sum_le_card_nsmul _ _ _ h5).trans ?_
  rw [smul_eq_mul]
  have := card_plaqEdges_le a
  omega

def roughChain (η : ℝ) (n : ℕ) (a : Plaq4 L T) : Set (Config4 L T) :=
  {U | ∃ l ∈ chains adjacent n a, (a :: l).Nodup ∧ ∀ b ∈ a :: l, U ∈ roughSet η b}

variable (K : ℕ) (hK : 2 ≤ K) [NeZero (2 * K)] {β : ℝ} (hβ : 0 ≤ β)

theorem rough_chain_of_rate {η r : ℝ} (hr : 0 ≤ r)
    (rare : ∀ A : Finset (Plaq4 (2 * K) (2 * K)),
      (wilsonMeasure4 (2 * K) (2 * K) β).real (⋂ a ∈ A, roughSet η a) ≤ r ^ A.card)
    (n : ℕ) (a : Plaq4 (2 * K) (2 * K)) :
    (wilsonMeasure4 (2 * K) (2 * K) β).real (roughChain η n a) ≤ r * (20 * r) ^ n := by
  classical
  let μ := wilsonMeasure4 (2 * K) (2 * K) β
  let Ls := (chains (adjacent (L := 2 * K) (T := 2 * K)) n a).filter fun l => (a :: l).Nodup
  have hsub : roughChain η n a ⊆ ⋃ l ∈ Ls, ⋂ b ∈ (a :: l).toFinset, roughSet η b := by
    rintro U ⟨l, hl, hnd, hr⟩
    refine Set.mem_iUnion₂.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hnd⟩, Set.mem_iInter₂.mpr fun b hb => ?_⟩
    exact hr b (List.mem_toFinset.mp hb)
  calc μ.real (roughChain η n a) ≤ μ.real (⋃ l ∈ Ls, ⋂ b ∈ (a :: l).toFinset, roughSet η b) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ l ∈ Ls, μ.real (⋂ b ∈ (a :: l).toFinset, roughSet η b) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ Ls, r ^ (n + 1) := by
        refine Finset.sum_le_sum fun l hl => ?_
        obtain ⟨hmem, hnd⟩ := Finset.mem_filter.mp hl
        have hcard : (a :: l).toFinset.card = n + 1 := by
          rw [List.toFinset_card_of_nodup hnd, List.length_cons, length_of_mem_chains hmem]
        exact (rare _).trans_eq (by rw [hcard])
    _ = Ls.card * r ^ (n + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 20 ^ n * r ^ (n + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr _)
        exact_mod_cast (Finset.card_filter_le _ _).trans (card_chains_le card_adjacent_le n a)
    _ = _ := by rw [mul_pow, pow_succ]; ring

include hK hβ

theorem wilson4D_large_field_chain {η : ℝ} (hη : 0 ≤ η) (hx : 63 / 10 ≤ β * η) (n : ℕ)
    (a : Plaq4 (2 * K) (2 * K)) :
    (wilsonMeasure4 (2 * K) (2 * K) β).real (roughChain η n a) ≤
      (1 + 4 * (β * η)) * Real.exp (-(β * η)) * (20 * ((1 + 4 * (β * η)) * Real.exp (-(β * η)))) ^ n ∧
      20 * ((1 + 4 * (β * η)) * Real.exp (-(β * η))) < 1 := by
  refine ⟨rough_chain_of_rate K (by positivity) (wilson4D_large_field_rare K hK hβ hη) n a, ?_⟩
  set x := β * η
  have h1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (540 : ℝ) ≤ Real.exp (63 / 10) := by
    have h3 : Real.exp (63 / 10) = Real.exp 1 ^ 6 * Real.exp (3 / 10) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    have h4 : (1345 / 1000 : ℝ) ≤ Real.exp (3 / 10) := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10)
      linarith
    rw [h3]
    calc (540 : ℝ) ≤ (2718 / 1000) ^ 6 * (1345 / 1000) := by norm_num
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 6) h4 (by norm_num) (by positivity)
  have h5 : 20 * (1 + 4 * x) < Real.exp x := by
    have h6 := Real.add_one_le_exp (x - 63 / 10)
    have h7 : Real.exp x = Real.exp (63 / 10) * Real.exp (x - 63 / 10) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h7]
    calc 20 * (1 + 4 * x) < 540 * (x - 63 / 10 + 1) := by linarith
      _ ≤ Real.exp (63 / 10) * Real.exp (x - 63 / 10) :=
        mul_le_mul h2 h6 (by linarith) (Real.exp_pos _).le
  rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  exact h5

theorem wilson4D_rough_chain_decay (hβ3 : 3 ≤ β) (n : ℕ) (a : Plaq4 (2 * K) (2 * K)) :
    (wilsonMeasure4 (2 * K) (2 * K) β).real (roughChain (3 / 2) n a) ≤
      Real.exp (-β) * (20 * Real.exp (-β)) ^ n ∧ 20 * Real.exp (-β) < 1 := by
  have hrate : roughRate β (3 / 2) ≤ Real.exp (-β) :=
    (min_le_left _ _).trans_eq (by congr 1; ring)
  refine ⟨rough_chain_of_rate K (Real.exp_pos _).le (fun A => ?_) n a, ?_⟩
  · exact (wilson4D_rough_rare K hK hβ (by norm_num) A).trans
      (pow_le_pow_left₀ (roughRate_pos _ _).le hrate _)
  · have h1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (20 : ℝ) < Real.exp β := by
      calc (20 : ℝ) < (2718 / 1000) ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
        _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ Real.exp β := Real.exp_le_exp.mpr hβ3
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact h2

end RoughClusters

section RoughThresholds

lemma shc_ge_series {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ∑ k ∈ Finset.range n, y ^ (2 * k) / ((2 * k + 1).factorial : ℝ) ≤ shc y := by
  have h : ∑ k ∈ Finset.range n, y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) ≤ Real.sinh y :=
    ((Real.hasSum_sinh y).summable.sum_le_tsum _ fun k _ => by positivity).trans_eq (Real.hasSum_sinh y).tsum_eq
  unfold shc
  rw [ite_eq_right hy.ne', le_div_iff₀ hy, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun k _ => le_of_eq ?_) h
  rw [pow_succ]; ring

lemma shc_ge_of_series {y₀ y t : ℝ} (n : ℕ) (h0 : 0 < y₀) (hy : y₀ ≤ y)
    (h : t ≤ ∑ k ∈ Finset.range n, y₀ ^ (2 * k) / ((2 * k + 1).factorial : ℝ)) : t ≤ shc y :=
  (h.trans (shc_ge_series h0 n)).trans (shc_mono h0.le hy)

theorem roughRate_thresholds {β : ℝ} :
    (Real.log 10 ≤ β → roughRate β (3 / 2) ≤ 1 / 10) ∧
    (34 / 25 ≤ β → roughRate β 1 ≤ 3 / 4) ∧
    (437 / 100 ≤ β → roughRate β 1 ≤ 1 / 9) ∧
    (8 ≤ β → roughRate β 1 ≤ 1 / 180) ∧
    (1023 / 100 ≤ β → roughRate β (3 / 2) ≤ 1 / 300000) := by
  have hone : ∀ {β₀ t : ℝ} (n : ℕ), 0 < β₀ → 0 < t →
      t ≤ ∑ k ∈ Finset.range n, β₀ ^ (2 * k) / ((2 * k + 1).factorial : ℝ) → β₀ ≤ β → roughRate β 1 ≤ 1 / t := by
    intro β₀ t n h0 ht hs hβ
    refine (min_le_right _ _).trans ?_
    unfold classRate
    rw [show β * 1 * (1 - 1) = 0 by ring, show β * 1 * (2 - 1) = β by ring, Real.exp_zero]
    exact one_div_le_one_div_of_le ht (shc_ge_of_series n h0 hβ hs)
  refine ⟨fun hβ => ?_, fun hβ => ?_, fun hβ => ?_, fun hβ => ?_, fun hβ => ?_⟩
  · refine (min_le_left _ _).trans ?_
    have h10 : (1 / 10 : ℝ) = Real.exp (-Real.log 10) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [show -(2 * β * (3 / 2 - 1)) = -β by ring, h10]
    exact Real.exp_le_exp.mpr (neg_le_neg hβ)
  · have h := hone (t := 4 / 3) 4 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) hβ
    linarith [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num]
  · exact hone (t := 9) 8 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) hβ
  · exact hone (t := 180) 10 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) hβ
  · refine (min_le_right _ _).trans ?_
    unfold classRate
    have hy : (6138 / 800 : ℝ) ≤ β * (3 / 2) * (2 - 3 / 2) := by linarith
    have hs : (1399 / 10 : ℝ) ≤ shc (β * (3 / 2) * (2 - 3 / 2)) :=
      shc_ge_of_series 12 (by norm_num) hy (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have he : (2146 : ℝ) ≤ Real.exp (β * (3 / 2) * (1 / 2)) := by
      have h1 : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (1958 / 1000 : ℝ) ≤ Real.exp (6725 / 10000) := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6725 / 10000) 6
        refine le_trans ?_ this
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have h3 : Real.exp 1 ^ 7 * Real.exp (6725 / 10000) = Real.exp (76725 / 10000) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
      calc (2146 : ℝ) ≤ (27182 / 10000) ^ 7 * (1958 / 1000) := by norm_num
        _ ≤ Real.exp 1 ^ 7 * Real.exp (6725 / 10000) :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 7) h2 (by norm_num) (by positivity)
        _ = Real.exp (76725 / 10000) := h3
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    rw [show β * (3 / 2) * (1 - 3 / 2) = -(β * (3 / 2) * (1 / 2)) by ring, Real.exp_neg,
      div_le_iff₀ (shc_pos _), inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul he hs (by norm_num) (Real.exp_pos _).le]

theorem wilson4D_rough_thresholds (K : ℕ) (hK : 2 ≤ K) [NeZero (2 * K)] {β : ℝ}
    (A : Finset (Plaq4 (2 * K) (2 * K))) :
    (Real.log 10 ≤ β → (wilsonMeasure4 (2 * K) (2 * K) β).real (⋂ a ∈ A, roughSet (3 / 2) a) ≤
      (1 / 10 : ℝ) ^ A.card) ∧
    (34 / 25 ≤ β → (wilsonMeasure4 (2 * K) (2 * K) β).real (⋂ a ∈ A, roughSet 1 a) ≤ (3 / 4 : ℝ) ^ A.card) ∧
    (437 / 100 ≤ β → (wilsonMeasure4 (2 * K) (2 * K) β).real (⋂ a ∈ A, roughSet 1 a) ≤ (1 / 9 : ℝ) ^ A.card) ∧
    (8 ≤ β → (wilsonMeasure4 (2 * K) (2 * K) β).real (⋂ a ∈ A, roughSet 1 a) ≤ (1 / 180 : ℝ) ^ A.card) ∧
    (1023 / 100 ≤ β → (wilsonMeasure4 (2 * K) (2 * K) β).real (⋂ a ∈ A, roughSet (3 / 2) a) ≤
      (1 / 300000 : ℝ) ^ A.card) := by
  have h := roughRate_thresholds (β := β)
  have go : ∀ {η t : ℝ}, 0 ≤ β → 0 ≤ η → roughRate β η ≤ t →
      (wilsonMeasure4 (2 * K) (2 * K) β).real (⋂ a ∈ A, roughSet η a) ≤ t ^ A.card := fun hβ hη ht =>
    (wilson4D_rough_rare K hK hβ hη A).trans (pow_le_pow_left₀ (roughRate_pos _ _).le ht _)
  exact ⟨fun hβ => go ((Real.log_nonneg (by norm_num)).trans hβ) (by norm_num) (h.1 hβ),
    fun hβ => go (by linarith) (by norm_num) (h.2.1 hβ), fun hβ => go (by linarith) (by norm_num) (h.2.2.1 hβ),
    fun hβ => go (by linarith) (by norm_num) (h.2.2.2.1 hβ), fun hβ => go (by linarith) (by norm_num) (h.2.2.2.2 hβ)⟩

end RoughThresholds

section MeanPlaquette

lemma class_integral_conj (β : ℝ) (k W : SU2) :
    ∫ h : SU2, Real.exp (β * SU2.normTrace (h * k * h⁻¹ * W)) ∂su2Haar =
      classFn β (Real.arccos (SU2.normTrace k)) (SU2.normTrace W) := by
  obtain ⟨g, hg⟩ := exists_torus_conj k
  have hb := abs_le.mp (SU2.abs_normTrace_le_one k)
  have ht : torus (SU2.normTrace k) (√(1 - SU2.normTrace k ^ 2))
      (by rw [Real.sq_sqrt (by nlinarith)]; ring) = rotPath 0 (Real.arccos (SU2.normTrace k)) := by
    apply Subtype.ext; funext i
    simp only [torus, rotPath, Real.cos_arccos hb.1 hb.2, Real.sin_arccos]
    fin_cases i <;> simp
  rw [← class_integral]
  have hright := integral_su2Haar_mul_right g (fun h => Real.exp (β * SU2.normTrace
    (h * rotPath 0 (Real.arccos (SU2.normTrace k)) * h⁻¹ * W)))
  rw [← hright]
  congr 1; funext h
  congr 3
  conv_lhs => rw [hg, ht]
  group

lemma integral_class_haar (β : ℝ) (W : SU2) :
    ∫ k : SU2, classFn β (Real.arccos (SU2.normTrace k)) (SU2.normTrace W) ∂su2Haar = c0 β := by
  simp_rw [← class_integral_conj β _ W]
  have hc : Continuous (Function.uncurry fun k h : SU2 => Real.exp (β * SU2.normTrace (h * k * h⁻¹ * W))) :=
    Real.continuous_exp.comp (continuous_const.mul (SU2.continuous_normTrace.comp
      (((continuous_snd.mul continuous_fst).mul continuous_snd.inv).mul continuous_const)))
  rw [integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)]
  have hin : ∀ h : SU2, ∫ k : SU2, Real.exp (β * SU2.normTrace (h * k * h⁻¹ * W)) ∂su2Haar = c0 β := by
    intro h
    have h1 := integral_su2Haar_mul_right (h⁻¹ * W * h) (fun k => Real.exp (β * SU2.normTrace k))
    unfold c0
    rw [← h1]
    congr 1; funext k
    rw [SU2.normTrace_mul_comm k, show h * k * h⁻¹ * W = h * (k * h⁻¹ * W) by group,
      SU2.normTrace_mul_comm h, SU2.normTrace_mul_comm (h⁻¹ * W * h)]
    congr 3; group
  simp_rw [hin]
  simp

lemma integral_integral_le_one {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y] [FirstCountableTopology Y] [LocallyCompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : X → Y → ℝ} (hF : Continuous (Function.uncurry F))
    (h : ∀ y, ∫ x, F x y ∂μ ≤ 1) : ∫ x, ∫ y, F x y ∂ν ∂μ ≤ 1 := by
  rw [integral_integral_swap_of_hasCompactSupport hF (HasCompactSupport.of_compactSpace _)]
  have hc : Continuous fun y => ∫ x in Set.univ, F x y ∂μ :=
    continuous_parametric_integral_of_continuous (f := fun y x => F x y)
      (hF.comp (continuous_snd.prodMk continuous_fst)) isCompact_univ
  rw [Measure.restrict_univ] at hc
  have hint : Integrable (fun y => ∫ x, F x y ∂μ) ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := integral_mono hint (integrable_const (1 : ℝ)) h
  simpa using h1

lemma expect_exp_neg_le (K : ℕ) (hK : 2 ≤ K) [NeZero (2 * K)] {β : ℝ} (hβ : 0 ≤ β)
    (a : Plaq4 (2 * K) (2 * K)) :
    ∫ U, Real.exp (-(β * plaqTrace a U)) ∂wilsonMeasure4 (2 * K) (2 * K) β ≤ (c0 β)⁻¹ := by
  let P := wilsonMeasure4 (2 * K) (2 * K) β
  let F : Config4 (2 * K) (2 * K) → SU2 → ℝ := fun U k =>
    classFactor β (Real.arccos (SU2.normTrace k)) (plaqTrace a U)
  have hin : ∀ U, ∫ k, F U k ∂su2Haar = Real.exp (-(β * plaqTrace a U)) * c0 β := fun U => by
    obtain ⟨W, hW⟩ : ∃ W : SU2, plaqTrace a U = SU2.normTrace W := by
      obtain ⟨x, e⟩ := a
      induction e using planeIdx_cases with
      | _ μ ν h => exact ⟨_, plaqTrace_plane x h U⟩
    simp only [F, classFactor]
    rw [integral_const_mul, hW, integral_class_haar]
  have hs : Continuous fun p : Config4 (2 * K) (2 * K) × SU2 => plaqTrace a p.1 :=
    (continuous_plaqTrace a).comp continuous_fst
  have hφ : Continuous fun p : Config4 (2 * K) (2 * K) × SU2 => Real.arccos (SU2.normTrace p.2) :=
    Real.continuous_arccos.comp (SU2.continuous_normTrace.comp continuous_snd)
  have hcont : Continuous (Function.uncurry F) :=
    (Real.continuous_exp.comp (continuous_const.mul hs).neg).mul
      ((Real.continuous_exp.comp ((continuous_const.mul (Real.continuous_cos.comp hφ)).mul hs)).mul
        (continuous_shc.comp ((continuous_const.mul (Real.continuous_sin.comp hφ)).mul
          (continuous_const.sub (hs.pow 2)).sqrt)))
  have hle : ∀ k : SU2, ∫ U, F U k ∂P ≤ 1 := fun k => by
    have h := wilson4D_class_moment K hK hβ {a} fun _ => Real.arccos (SU2.normTrace k)
    rw [← integral_wilsonMeasure4] at h
    simpa only [Finset.prod_singleton] using h
  have htotal := integral_integral_le_one (μ := P) (ν := su2Haar) hcont hle
  rw [integral_congr_ae (ae_of_all _ hin), integral_mul_const] at htotal
  rw [← one_div, le_div_iff₀ (c0_pos β)]
  exact htotal

theorem wilson4D_mean_plaquette_ge (K : ℕ) (hK : 2 ≤ K) [NeZero (2 * K)] {β : ℝ} (hβ : 0 ≤ β)
    (a : Plaq4 (2 * K) (2 * K)) :
    Real.log (c0 β) ≤ β * wilsonExpect4 (2 * K) (2 * K) β (plaqTrace a) := by
  let P := wilsonMeasure4 (2 * K) (2 * K) β
  let m : ℝ := ∫ U, plaqTrace a U ∂P
  have hb : ∀ {f : Config4 (2 * K) (2 * K) → ℝ}, Continuous f → Integrable f P := fun {f} hf => by
    obtain ⟨C, hC⟩ := exists_bound hf
    exact integrable_wilsonMeasure4 β hf.measurable hC
  have hc := continuous_plaqTrace (L := 2 * K) (T := 2 * K) a
  have h1 : ∫ U, Real.exp (-(β * plaqTrace a U)) ∂P ≤ (c0 β)⁻¹ := expect_exp_neg_le K hK hβ a
  have h2 : Real.exp (-(β * m)) ≤ ∫ U, Real.exp (-(β * plaqTrace a U)) ∂P := by
    have hpt : ∀ U, Real.exp (-(β * m)) * (1 + β * m) - Real.exp (-(β * m)) * β * plaqTrace a U ≤
        Real.exp (-(β * plaqTrace a U)) := fun U => by
      have h3 := Real.add_one_le_exp (β * m - β * plaqTrace a U)
      calc Real.exp (-(β * m)) * (1 + β * m) - Real.exp (-(β * m)) * β * plaqTrace a U
          = Real.exp (-(β * m)) * (β * m - β * plaqTrace a U + 1) := by ring
        _ ≤ Real.exp (-(β * m)) * Real.exp (β * m - β * plaqTrace a U) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have h4 := integral_mono (μ := P) ((integrable_const _).sub ((hb hc).const_mul _))
      (hb (Real.continuous_exp.comp (continuous_const.mul hc).neg)) hpt
    refine le_trans (le_of_eq ?_) h4
    change _ = ∫ U, (Real.exp (-(β * m)) * (1 + β * m) - Real.exp (-(β * m)) * β * plaqTrace a U) ∂P
    have h7 : ∫ U, Real.exp (-(β * m)) * β * plaqTrace a U ∂P = Real.exp (-(β * m)) * β * m :=
      integral_const_mul _ _
    rw [integral_sub (integrable_const _) ((hb hc).const_mul _), h7]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have h5 := Real.log_le_log (Real.exp_pos _) (h2.trans h1)
  rw [Real.log_exp, Real.log_inv] at h5
  have h6 : wilsonExpect4 (2 * K) (2 * K) β (plaqTrace a) = m := (integral_wilsonMeasure4 β _).symm
  rw [h6]
  linarith

end MeanPlaquette

end YMMassGap.ScaleAnomaly
