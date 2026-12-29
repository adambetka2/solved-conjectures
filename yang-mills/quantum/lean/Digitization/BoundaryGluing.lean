module

public import MassGap.QuantumRigidity.SUNHaar
public import MassGap.QuantumRigidity.SUNCap
public import MassGap.QuantumRigidity.SUNPacket
public import MassGap.QuantumRigidity.SUNDimension
public import Digitization.HardWall
public import Digitization.GaugeCoordinates
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Finset Real Matrix
open YMMassGap.SUNRigidity
open Digitization.HardWall
open Digitization.GaugeCoordinates

namespace Digitization.BoundaryGluing

section PatchBoundaryCounting

def lowerFaceVertices (ℓ : ℕ) : Finset (Fin ℓ × Fin ℓ × Fin ℓ) :=
  Finset.univ.filter fun p => p.1.val = 0 ∨ p.2.1.val = 0 ∨ p.2.2.val = 0

theorem card_lowerFaceVertices {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (lowerFaceVertices ℓ).card = 3 * ℓ ^ 2 - 3 * ℓ + 1 := by
  let interior : Finset (Fin ℓ × Fin ℓ × Fin ℓ) :=
    Finset.univ.filter fun p => p.1.val ≠ 0 ∧ p.2.1.val ≠ 0 ∧ p.2.2.val ≠ 0
  have hdisj : Disjoint (lowerFaceVertices ℓ) interior := by
    dsimp [lowerFaceVertices, interior]
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; tauto
  have hunion : lowerFaceVertices ℓ ∪ interior = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      lowerFaceVertices, interior]
    by_cases h1 : p.1.val = 0
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : p.2.1.val = 0
      · exact Or.inl (Or.inr (Or.inl h2))
      · by_cases h3 : p.2.2.val = 0
        · exact Or.inl (Or.inr (Or.inr h3))
        · exact Or.inr ⟨h1, h2, h3⟩
  have hsum : (lowerFaceVertices ℓ).card + interior.card = ℓ ^ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    simp [pow_three]
  have hint_card : interior.card = (ℓ - 1) ^ 3 := by
    let e : (Fin (ℓ - 1) × Fin (ℓ - 1) × Fin (ℓ - 1)) ≃ {p : Fin ℓ × Fin ℓ × Fin ℓ // p ∈ interior} :=
      { toFun := fun q => ⟨(⟨q.1.val + 1, by omega⟩, ⟨q.2.1.val + 1, by omega⟩, ⟨q.2.2.val + 1, by omega⟩), by
          simp [interior]⟩
        invFun := fun p =>
          (⟨p.1.1.val - 1, by have := (Finset.mem_filter.mp p.2).2.1; omega⟩,
           ⟨p.1.2.1.val - 1, by have := (Finset.mem_filter.mp p.2).2.2.1; omega⟩,
           ⟨p.1.2.2.val - 1, by have := (Finset.mem_filter.mp p.2).2.2.2; omega⟩)
        left_inv := fun q => by ext <;> simp
        right_inv := fun p => by
          have h := (Finset.mem_filter.mp p.2).2
          ext <;> dsimp <;> omega }
    have hc := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hc
    rw [← hc]; ring
  have hexp : ℓ ^ 3 = (ℓ - 1) ^ 3 + (3 * ℓ ^ 2 - 3 * ℓ + 1) := by
    have h1 : ℓ = (ℓ - 1) + 1 := (Nat.sub_add_cancel hℓ).symm
    zify [hℓ]
    have hge : 3 * ℓ ≤ 3 * ℓ ^ 2 := by nlinarith
    zify [hge]
    ring
  omega

theorem patch_boundary_frame_count {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((lowerFaceVertices ℓ).card + 3 * ℓ ^ 2) - 1 = 6 * ℓ ^ 2 - 3 * ℓ := by
  rw [card_lowerFaceVertices hℓ]
  have hge : 3 * ℓ ≤ 3 * ℓ ^ 2 := by nlinarith
  omega

theorem total_boundary_frames_identity {L ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hdvd : ℓ ∣ L) :
    let M : ℝ := 3 * (L : ℝ) ^ 3
    let numPatches : ℝ := ((L / ℓ : ℕ) : ℝ) ^ 3
    let framesPerPatch : ℝ := ((6 * ℓ ^ 2 - 3 * ℓ : ℕ) : ℝ)
    numPatches * framesPerPatch = (2 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2) * M := by
  intro M numPatches framesPerPatch
  obtain ⟨k, rfl⟩ := hdvd
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hdiv : (ℓ * k) / ℓ = k := Nat.mul_div_cancel_left k (by omega)
  have hge : 3 * ℓ ≤ 6 * ℓ ^ 2 := by nlinarith
  dsimp [M, numPatches, framesPerPatch]
  rw [hdiv, Nat.cast_sub hge]
  push_cast
  field_simp [hℓ_pos.ne']
  ring

end PatchBoundaryCounting

section BoundaryCompatibleRank

theorem sun_disjoint_ball_packing (N : ℕ) [Fact (2 ≤ N)] :
    ∃ c : ℝ, 0 < c ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 / 8 →
        ∃ (K : ℕ) (pts : Fin K → SUN N),
          c * r ^ (-((N ^ 2 - 1 : ℕ) : ℝ)) ≤ (K : ℝ) ∧
          Pairwise fun i j => Disjoint (matrixBall (pts i) r) (matrixBall (pts j) r) := by
  obtain ⟨Ccap0, hCcap0_nn, hCcap0⟩ := sunHaar_matrixCap_le N
  let Ccap : ℝ := Ccap0 + 1
  have hCcap_pos : 0 < Ccap := by dsimp [Ccap]; linarith
  have hCcap : ∀ r : ℝ, 0 < r → (sunHaar N).real (matrixCap N r) ≤ Ccap * r ^ (N ^ 2 - 1) :=
    fun r hr => (hCcap0 r hr).trans (mul_le_mul_of_nonneg_right (by dsimp [Ccap]; linarith) (by positivity))
  let d : ℕ := N ^ 2 - 1
  refine ⟨(Ccap * 2 ^ d)⁻¹, by positivity, ?_⟩
  intro r hr0 _hr1
  have hcap_pos : 0 < (sunHaar N).real (matrixCap N r) :=
    ENNReal.toReal_pos (matrixCap_pos hr0).ne' (measure_ne_top _ _)
  have hfin_bound : ∀ (S : Finset (SUN N)),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 * r ≤ ‖u.val - v.val‖) →
      (S.card : ℝ) * (sunHaar N).real (matrixCap N r) ≤ 1 := by
    intro S hsep
    have hdisj : Set.PairwiseDisjoint (S : Set (SUN N)) (fun a => matrixBall a r) := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_left]
      intro u hua hub
      have h1 : ‖u.val - a.val‖ < r := hua
      have h2 : ‖u.val - b.val‖ < r := hub
      have h3 : ‖a.val - b.val‖ ≤ ‖a.val - u.val‖ + ‖u.val - b.val‖ := by
        have hsp : a.val - b.val = (a.val - u.val) + (u.val - b.val) := by abel
        rw [hsp]; exact norm_add_le _ _
      rw [norm_sub_rev a.val u.val] at h3
      have h4 := hsep a ha b hb hab
      linarith
    have hmeas : ∀ a ∈ S, MeasurableSet (matrixBall a r) := fun a _ =>
      (isOpen_lt (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
    have hsum_enn : ∑ a ∈ S, sunHaar N (matrixBall a r) ≤ 1 := by
      rw [← measure_biUnion_finset hdisj hmeas]
      exact (measure_mono (Set.subset_univ _)).trans (by simp)
    have hsum_real : ∑ a ∈ S, (sunHaar N).real (matrixBall a r) ≤ 1 := by
      have hne : ∀ a ∈ S, sunHaar N (matrixBall a r) ≠ ⊤ := fun a _ => measure_ne_top _ _
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hsum_enn
      rw [ENNReal.toReal_sum hne, ENNReal.toReal_one] at h1
      exact h1
    have hball : ∀ a ∈ S, (sunHaar N).real (matrixBall a r) = (sunHaar N).real (matrixCap N r) :=
      fun a _ => by simp [Measure.real, matrixBall_measure]
    rw [Finset.sum_congr rfl hball, Finset.sum_const, nsmul_eq_mul] at hsum_real
    exact hsum_real
  let M : ℕ := Nat.floor ((sunHaar N).real (matrixCap N r))⁻¹ + 1
  have hcard_le : ∀ (S : Finset (SUN N)),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 * r ≤ ‖u.val - v.val‖) → S.card ≤ M := by
    intro S hsep
    have h1 := hfin_bound S hsep
    have h2 : (S.card : ℝ) ≤ ((sunHaar N).real (matrixCap N r))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hcap_pos]; exact h1
    have h3 : (S.card : ℝ) < (M : ℝ) := by
      dsimp [M]; push_cast
      linarith [Nat.lt_floor_add_one ((sunHaar N).real (matrixCap N r))⁻¹]
    exact Nat.le_of_lt (by exact_mod_cast h3)
  let P : ℕ → Prop := fun k => ∃ S : Finset (SUN N), S.card = k ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 * r ≤ ‖u.val - v.val‖
  have hP0 : P 0 := ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hmax : ∃ k ≤ M, P k ∧ ∀ j, P j → j ≤ k := by
    classical
    let s := (Finset.range (M + 1)).filter P
    have hne : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M), hP0⟩⟩
    refine ⟨s.max' hne, ?_, ?_, ?_⟩
    · have hm := Finset.mem_filter.mp (Finset.max'_mem s hne)
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
    · exact (Finset.mem_filter.mp (Finset.max'_mem s hne)).2
    · intro j hj
      obtain ⟨S, rfl, hsep⟩ := hj
      have hjle := hcard_le S hsep
      exact Finset.le_max' s S.card (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), ⟨S, rfl, hsep⟩⟩)
  obtain ⟨K, _, ⟨S, hScard, hSsep⟩, hSmax⟩ := hmax
  have hcover : (Set.univ : Set (SUN N)) ⊆ ⋃ a ∈ S, matrixBall a (2 * r) := by
    intro u _
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hu_not : u ∉ S := fun hu => by
      have h1 := hnot u hu
      apply h1
      change ‖u.val - u.val‖ < 2 * r
      rw [sub_self, norm_zero]; positivity
    have hsep' : ∀ x ∈ insert u S, ∀ y ∈ insert u S, x ≠ y → 2 * r ≤ ‖x.val - y.val‖ := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxS <;> rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact absurd rfl hxy
      · have h1 := hnot y hyS
        change ¬ (‖x.val - y.val‖ < 2 * r) at h1
        exact not_lt.mp h1
      · have h1 := hnot x hxS
        change ¬ (‖y.val - x.val‖ < 2 * r) at h1
        rw [norm_sub_rev]; exact not_lt.mp h1
      · exact hSsep x hxS y hyS hxy
    have hle := hSmax (insert u S).card ⟨insert u S, rfl, hsep'⟩
    rw [Finset.card_insert_of_notMem hu_not, hScard] at hle
    omega
  have hmeas_cov : (1 : ℝ) ≤ (K : ℝ) * (sunHaar N).real (matrixCap N (2 * r)) := by
    have h1 : sunHaar N Set.univ ≤ ∑ a ∈ S, sunHaar N (matrixBall a (2 * r)) :=
      (measure_mono hcover).trans (measure_biUnion_finset_le S _)
    have h2 : (1 : ℝ) ≤ ∑ a ∈ S, (sunHaar N).real (matrixBall a (2 * r)) := by
      have hne : ∀ a ∈ S, sunHaar N (matrixBall a (2 * r)) ≠ ⊤ := fun a _ => measure_ne_top _ _
      have htr := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun a ha => (hne a ha).lt_top).ne h1
      rw [MeasureTheory.measure_univ, ENNReal.toReal_one, ENNReal.toReal_sum hne] at htr
      exact htr
    have hball : ∀ a ∈ S, (sunHaar N).real (matrixBall a (2 * r)) = (sunHaar N).real (matrixCap N (2 * r)) :=
      fun a _ => by simp [Measure.real, matrixBall_measure]
    rw [Finset.sum_congr rfl hball, Finset.sum_const, nsmul_eq_mul, hScard] at h2
    exact h2
  have hcap2r : (sunHaar N).real (matrixCap N (2 * r)) ≤ Ccap * (2 * r) ^ d :=
    hCcap (2 * r) (by linarith)
  have hK_ge : (Ccap * 2 ^ d)⁻¹ * r ^ (-(d : ℝ)) ≤ (K : ℝ) := by
    have hprod : (1 : ℝ) ≤ (K : ℝ) * (Ccap * 2 ^ d * r ^ d) := by
      calc
        (1 : ℝ) ≤ (K : ℝ) * (sunHaar N).real (matrixCap N (2 * r)) := hmeas_cov
        _ ≤ (K : ℝ) * (Ccap * (2 * r) ^ d) := mul_le_mul_of_nonneg_left hcap2r (Nat.cast_nonneg _)
        _ = (K : ℝ) * (Ccap * 2 ^ d * r ^ d) := by rw [mul_pow]; ring
    have hpos : 0 < Ccap * 2 ^ d * r ^ d := by positivity
    have hdiv : (Ccap * 2 ^ d * r ^ d)⁻¹ ≤ (K : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hpos]; linarith
    have hrpow : (Ccap * 2 ^ d)⁻¹ * r ^ (-(d : ℝ)) = (Ccap * 2 ^ d * r ^ d)⁻¹ := by
      rw [Real.rpow_neg hr0.le, Real.rpow_natCast, ← mul_inv]
    rwa [hrpow]
  let eqv : Fin K ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  refine ⟨K, fun i => (eqv i).1, hK_ge, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro u hui huj
  have hne : (eqv i).1 ≠ (eqv j).1 := fun h => hij (eqv.injective (Subtype.ext h))
  have hsep := hSsep (eqv i).1 (eqv i).2 (eqv j).1 (eqv j).2 hne
  have h1 : ‖u.val - (eqv i).1.val‖ < r := hui
  have h2 : ‖u.val - (eqv j).1.val‖ < r := huj
  have h3 : ‖(eqv i).1.val - (eqv j).1.val‖ ≤ ‖(eqv i).1.val - u.val‖ + ‖u.val - (eqv j).1.val‖ := by
    have hsp : (eqv i).1.val - (eqv j).1.val = ((eqv i).1.val - u.val) + (u.val - (eqv j).1.val) := by abel
    rw [hsp]; exact norm_add_le _ _
  rw [norm_sub_rev (eqv i).1.val u.val] at h3
  linarith

theorem boundary_patch_rank_upper (N b : ℕ) (_hN : 2 ≤ N)
    (g Cf Dch : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) (hCf : 0 ≤ Cf) (hDch : 0 ≤ Dch)
    (frameDim : ℕ) (hfd : (frameDim : ℝ) ≤ (1 + Real.sqrt 2 * (Cf / g)) ^ (N ^ 2 - 1)) :
    let d : ℕ := N ^ 2 - 1
    Dch * (frameDim : ℝ) ^ (b - 1) ≤
      (Dch * (1 + Real.sqrt 2 * Cf) ^ ((b - 1) * d)) * g ^ (-(((b - 1) * d : ℕ) : ℝ)) := by
  intro d
  have h1 : 1 + Real.sqrt 2 * (Cf / g) ≤ (1 + Real.sqrt 2 * Cf) / g := by
    rw [add_div, mul_div_assoc]
    have hge : 1 ≤ 1 / g := by rw [one_le_div hg0]; exact hg1
    linarith
  have hfd2 : (frameDim : ℝ) ≤ ((1 + Real.sqrt 2 * Cf) / g) ^ d :=
    hfd.trans (pow_le_pow_left₀ (by positivity) h1 d)
  have hpow : (frameDim : ℝ) ^ (b - 1) ≤ (((1 + Real.sqrt 2 * Cf) / g) ^ d) ^ (b - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hfd2 (b - 1)
  have hrew : (((1 + Real.sqrt 2 * Cf) / g) ^ d) ^ (b - 1) =
      (1 + Real.sqrt 2 * Cf) ^ ((b - 1) * d) * g ^ (-(((b - 1) * d : ℕ) : ℝ)) := by
    rw [← pow_mul, mul_comm d (b - 1), div_pow, div_eq_mul_inv, Real.rpow_neg hg0.le, Real.rpow_natCast]
  rw [hrew] at hpow
  calc
    Dch * (frameDim : ℝ) ^ (b - 1)
        ≤ Dch * ((1 + Real.sqrt 2 * Cf) ^ ((b - 1) * d) * g ^ (-(((b - 1) * d : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hpow hDch
    _ = (Dch * (1 + Real.sqrt 2 * Cf) ^ ((b - 1) * d)) * g ^ (-(((b - 1) * d : ℕ) : ℝ)) := by ring

theorem boundary_patch_rank_lower (N b : ℕ) [Fact (2 ≤ N)] :
    ∃ c : ℝ, 0 < c ∧
      ∀ g : ℝ, 0 < g → g ≤ 1 / 8 →
        ∃ (K : ℕ) (pts : Fin K → (Fin (b - 1) → SUN N)),
          c * g ^ (-(((b - 1) * (N ^ 2 - 1) : ℕ) : ℝ)) ≤ (K : ℝ) ∧
          Pairwise fun i j =>
            Disjoint {x : Fin (b - 1) → SUN N | ∀ k, x k ∈ matrixBall (pts i k) g}
                     {x : Fin (b - 1) → SUN N | ∀ k, x k ∈ matrixBall (pts j k) g} := by
  obtain ⟨c0, hc0_pos, hpack⟩ := sun_disjoint_ball_packing N
  refine ⟨c0 ^ (b - 1), pow_pos hc0_pos (b - 1), ?_⟩
  intro g hg0 hg1
  obtain ⟨K0, pts0, hK0, hdisj0⟩ := hpack g hg0 hg1
  let e : Fin (K0 ^ (b - 1)) ≃ (Fin (b - 1) → Fin K0) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨K0 ^ (b - 1), fun i k => pts0 (e i k), ?_, ?_⟩
  · have hpow := pow_le_pow_left₀ (by positivity) hK0 (b - 1)
    rw [mul_pow, ← Real.rpow_natCast (g ^ _), ← Real.rpow_mul hg0.le] at hpow
    have hexp : -((N ^ 2 - 1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) = -(((b - 1) * (N ^ 2 - 1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp] at hpow
    simpa [Nat.cast_pow] using hpow
  · intro i j hij
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    have hex : ∃ k : Fin (b - 1), e i k ≠ e j k := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨k, hk⟩ := hex
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.mp (hdisj0 hk) (hxi k) (hxj k)

end BoundaryCompatibleRank

section CrossingPlaquetteAndTranslation

theorem crossing_plaquette_weighted_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W W0 Px : E →L[ℂ] E) (C : ℝ) (_hC : 0 ≤ C)
    (hcomm : Px.comp W0 = W0.comp Px)
    (hdiff : ∀ v : E, ‖(W - W0) v‖ ≤ C * ‖v‖) (f : E) :
    ‖W ((1 - Px) f)‖ ≤ ‖(1 - Px) (W0 f)‖ + C * ‖(1 - Px) f‖ := by
  have hsp : W ((1 - Px) f) = (1 - Px) (W0 f) + (W - W0) ((1 - Px) f) := by
    have h1 : W0 ((1 - Px) f) = (1 - Px) (W0 f) := by
      change W0 (f - Px f) = W0 f - Px (W0 f)
      rw [map_sub]
      congr 1
      exact (congrArg (fun T : E →L[ℂ] E => T f) hcomm).symm
    rw [← h1]
    change W ((1 - Px) f) = W0 ((1 - Px) f) + (W ((1 - Px) f) - W0 ((1 - Px) f))
    abel
  rw [hsp]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (hdiff _))

theorem weighted_translation_commutator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W τ : E →L[ℂ] E) (f : E) :
    W (f - τ f) = (1 - τ) (W f) + (τ.comp W - W.comp τ) f := by
  change W (f - τ f) = (W f - τ (W f)) + (τ (W f) - W (τ f))
  rw [map_sub]
  abel

theorem weighted_translation_commutator_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W τ : E →L[ℂ] E) (f : E) :
    ‖W (f - τ f)‖ ≤ ‖(1 - τ) (W f)‖ + ‖(τ.comp W - W.comp τ) f‖ := by
  rw [weighted_translation_commutator W τ f]
  exact norm_add_le _ _

end CrossingPlaquetteAndTranslation

section CentralKernelAndMonomialDimension

theorem sun_conjTranspose_eq_adjugate {N : ℕ} (U : SUN N) :
    U.valᴴ = U.val.adjugate := by
  have h1 : U.val * U.val.adjugate = 1 := by
    rw [Matrix.mul_adjugate, determinant_eq U, one_smul]
  have h2 : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property.1
  calc
    U.valᴴ = U.valᴴ * (U.val * U.val.adjugate) := by rw [h1, mul_one]
    _ = (U.valᴴ * U.val) * U.val.adjugate := (mul_assoc _ _ _).symm
    _ = U.val.adjugate := by rw [h2, one_mul]

def entryMatrix (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

def detPoly (N : ℕ) : MvPolynomial (Fin N × Fin N) ℂ :=
  (entryMatrix N).det

def traceEntryPoly (N : ℕ) : MvPolynomial (Fin N × Fin N) ℂ :=
  MvPolynomial.C ((1 / (2 * (N : ℝ)) : ℝ) : ℂ) *
    ∑ i : Fin N, (entryMatrix N i i + (entryMatrix N).adjugate i i)

theorem eval_traceEntryPoly {N : ℕ} (hN : 1 ≤ N) (U : SUN N) :
    MvPolynomial.eval (fun p : Fin N × Fin N => U.val p.1 p.2) (traceEntryPoly N) =
      (normTrace U : ℂ) := by
  have heval_mat : (MvPolynomial.eval fun p : Fin N × Fin N => U.val p.1 p.2).mapMatrix (entryMatrix N) = U.val := by
    ext i j; simp [entryMatrix]
  have heval_adj : ∀ i : Fin N,
      MvPolynomial.eval (fun p : Fin N × Fin N => U.val p.1 p.2) ((entryMatrix N).adjugate i i) =
      U.val.adjugate i i := by
    intro i
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i i)
      ((RingHom.map_adjugate (MvPolynomial.eval fun p : Fin N × Fin N => U.val p.1 p.2) (entryMatrix N)).symm)
    rw [heval_mat] at h
    exact h.symm
  dsimp [traceEntryPoly]
  rw [map_mul, MvPolynomial.eval_C, map_sum]
  have hsum : ∑ i : Fin N, MvPolynomial.eval (fun p : Fin N × Fin N => U.val p.1 p.2)
      (entryMatrix N i i + (entryMatrix N).adjugate i i) =
      U.val.trace + U.valᴴ.trace := by
    rw [sun_conjTranspose_eq_adjugate U, Matrix.trace, Matrix.trace, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.diag_apply, Matrix.diag_apply, map_add, heval_adj i]
    simp [entryMatrix]
  rw [hsum, Matrix.trace_conjTranspose, Complex.star_def, Complex.add_conj]
  unfold normTrace
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  push_cast
  field_simp [hN_ne]

theorem geom_sum_kernel_bounds (m : ℕ) (t : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    let z : ℂ := ⟨t, Real.sqrt (1 - t ^ 2)⟩
    ‖z‖ = 1 ∧
    ‖z - 1‖ = Real.sqrt (2 * (1 - t)) ∧
    ‖∑ j ∈ Finset.range m, z ^ j‖ ≤ (m : ℝ) ∧
    (t < 1 → ‖∑ j ∈ Finset.range m, z ^ j‖ ≤ 2 / Real.sqrt (2 * (1 - t))) ∧
    ((m : ℝ) * Real.sqrt (2 * (1 - t)) ≤ 1 → (m : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range m, z ^ j‖) := by
  intro z
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [z]
      rw [← sq, ← sq, Real.sq_sqrt h1t]; ring
    nlinarith [norm_nonneg z]
  have hz_sub : ‖z - 1‖ = Real.sqrt (2 * (1 - t)) := by
    have hsq : ‖z - 1‖ ^ 2 = 2 * (1 - t) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (z - 1).re = t - 1 := by simp [z]
      have him : (z - 1).im = Real.sqrt (1 - t ^ 2) := by simp [z]
      rw [hre, him, ← sq, ← sq, Real.sq_sqrt h1t]; ring
    rw [← Real.sqrt_sq (norm_nonneg (z - 1)), hsq]
  refine ⟨hz_norm, hz_sub, ?_, ?_, ?_⟩
  · calc
      ‖∑ j ∈ Finset.range m, z ^ j‖ ≤ ∑ j ∈ Finset.range m, ‖z ^ j‖ := norm_sum_le _ _
      _ = ∑ _j ∈ Finset.range m, (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro j _; rw [norm_pow, hz_norm, one_pow]
      _ = (m : ℝ) := by simp
  · intro hlt
    have hne : z ≠ 1 := by
      intro heq
      have hre := congrArg Complex.re heq
      dsimp [z] at hre; linarith
    have hgeom : (∑ j ∈ Finset.range m, z ^ j) * (z - 1) = z ^ m - 1 := geom_sum_mul z m
    have hsub_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hnum : ‖z ^ m - 1‖ ≤ 2 := by
      calc
        ‖z ^ m - 1‖ ≤ ‖z ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, hz_norm, one_pow, norm_one]
        _ = 2 := by norm_num
    have hprod : ‖∑ j ∈ Finset.range m, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]; exact hnum
    rw [hz_sub] at hprod hsub_pos
    exact (le_div_iff₀ hsub_pos).mpr hprod
  · intro hsmall
    have hpow_diff : ∀ j : ℕ, ‖z ^ j - 1‖ ≤ (j : ℝ) * ‖z - 1‖ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hsp : z ^ (j + 1) - 1 = z ^ j * (z - 1) + (z ^ j - 1) := by ring
        rw [hsp]
        calc
          ‖z ^ j * (z - 1) + (z ^ j - 1)‖ ≤ ‖z ^ j * (z - 1)‖ + ‖z ^ j - 1‖ := norm_add_le _ _
          _ = ‖z - 1‖ + ‖z ^ j - 1‖ := by rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul]
          _ ≤ ‖z - 1‖ + (j : ℝ) * ‖z - 1‖ := by linarith
          _ = ((j + 1 : ℕ) : ℝ) * ‖z - 1‖ := by push_cast; ring
    have hre_ge (j : ℕ) (hj : j < m) : 1 / 2 ≤ (z ^ j).re := by
      have h1 : |1 - (z ^ j).re| ≤ ‖z ^ j - 1‖ := by
        have hre : (1 - z ^ j).re = 1 - (z ^ j).re := by simp
        rw [← hre, norm_sub_rev]
        exact Complex.abs_re_le_norm (1 - z ^ j)
      have hjr : (j : ℝ) ≤ (m : ℝ) / 2 ∨ (m : ℝ) / 2 < (j : ℝ) := le_or_gt _ _
      have h2 : ‖z ^ j - 1‖ ≤ ((m - 1 : ℕ) : ℝ) * ‖z - 1‖ := by
        refine (hpow_diff j).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact_mod_cast (by omega : j ≤ m - 1)
      have h3 : ‖z ^ j - 1‖ ≤ 1 := by
        rw [hz_sub] at h2
        have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        exact h2.trans ((mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)).trans hsmall)
      have hcos : 1 - (z ^ j).re = ‖z ^ j - 1‖ ^ 2 / 2 := by
        have hsq : ‖z ^ j - 1‖ ^ 2 = 2 - 2 * (z ^ j).re := by
          have hzjm : ‖z ^ j‖ = 1 := by rw [norm_pow, hz_norm, one_pow]
          have h1 := Complex.sq_norm (z ^ j - 1)
          have h2 := Complex.sq_norm (z ^ j)
          rw [Complex.normSq_apply] at h1 h2
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h1
          rw [hzjm, one_pow] at h2
          nlinarith
        linarith
      have hsq1 : ‖z ^ j - 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z ^ j - 1)]
      linarith
    have hre_sum : (m : ℝ) / 2 ≤ (∑ j ∈ Finset.range m, z ^ j).re := by
      rw [Complex.re_sum]
      calc
        (m : ℝ) / 2 = ∑ _j ∈ Finset.range m, (1 / 2 : ℝ) := by
          simp [div_eq_mul_inv]
        _ ≤ ∑ j ∈ Finset.range m, (z ^ j).re :=
          Finset.sum_le_sum fun j hj => hre_ge j (Finset.mem_range.mp hj)
    exact hre_sum.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))

theorem geom_sum_norm_sq_is_poly (m : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧
      ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
        ‖∑ j ∈ Finset.range m, (⟨t, Real.sqrt (1 - t ^ 2)⟩ : ℂ) ^ j‖ ^ 2 = p.eval t := by
  have hcheb : ∀ r : ℕ, ∃ q : Polynomial ℝ, q.natDegree ≤ r ∧
      ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
        ((⟨t, Real.sqrt (1 - t ^ 2)⟩ : ℂ) ^ r).re = q.eval t := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      match r with
      | 0 => exact ⟨1, by simp, fun t _ _ => by simp⟩
      | 1 => exact ⟨Polynomial.X, by simp, fun t _ _ => by simp⟩
      | k + 2 =>
        obtain ⟨q1, hd1, hq1⟩ := ih (k + 1) (by omega)
        obtain ⟨q0, hd0, hq0⟩ := ih k (by omega)
        refine ⟨2 * Polynomial.X * q1 - q0, ?_, ?_⟩
        · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by omega))
          have hmul1 : (2 * Polynomial.X * q1).natDegree ≤ (2 * Polynomial.X).natDegree + q1.natDegree :=
            Polynomial.natDegree_mul_le
          have h2X : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
            have := Polynomial.natDegree_C_mul_le (2 : ℝ) (Polynomial.X : Polynomial ℝ)
            simp
          omega
        · intro t ht0 ht1
          let z : ℂ := ⟨t, Real.sqrt (1 - t ^ 2)⟩
          have hz_sq : z ^ 2 = ((2 * t : ℝ) : ℂ) * z - 1 := by
            have h1t : 0 ≤ 1 - t * t := by nlinarith
            apply Complex.ext <;> dsimp [z] <;> simp [sq]
            · rw [Real.mul_self_sqrt h1t]; ring
            · ring
          have hrec : z ^ (k + 2) = ((2 * t : ℝ) : ℂ) * z ^ (k + 1) - z ^ k := by
            calc
              z ^ (k + 2) = z ^ 2 * z ^ k := by ring
              _ = (((2 * t : ℝ) : ℂ) * z - 1) * z ^ k := by rw [hz_sq]
              _ = ((2 * t : ℝ) : ℂ) * z ^ (k + 1) - z ^ k := by ring
          have hre : (z ^ (k + 2)).re = 2 * t * (z ^ (k + 1)).re - (z ^ k).re := by
            rw [hrec, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rw [hre, hq1 t ht0 ht1, hq0 t ht0 ht1]
          simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  choose q hqd hq using hcheb
  refine ⟨∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, q (if l ≤ j then j - l else l - j), ?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun l hl => ?_)
    have hjm := Finset.mem_range.mp hj
    have hlm := Finset.mem_range.mp hl
    have hle := hqd (if l ≤ j then j - l else l - j)
    dsimp only [Function.comp_apply]
    split_ifs at hle ⊢ <;> omega
  · intro t ht0 ht1
    let z : ℂ := ⟨t, Real.sqrt (1 - t ^ 2)⟩
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
    have hz_norm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]; rw [← sq, ← sq, Real.sq_sqrt h1t]; ring
      nlinarith [norm_nonneg z]
    have hmul_conj : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hz_norm, Complex.ofReal_one, one_pow]
    have hsq : ‖∑ j ∈ Finset.range m, z ^ j‖ ^ 2 =
        ((∑ j ∈ Finset.range m, z ^ j) * star (∑ l ∈ Finset.range m, z ^ l)).re := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
        Polynomial.eval t (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval t (f i) :=
      fun s f => map_sum (Polynomial.evalRingHom t) f s
    rw [hsq, star_sum, Finset.sum_mul, heval_sum]
    simp_rw [Finset.mul_sum, Complex.re_sum, heval_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro l _
    rw [star_pow]
    by_cases hlj : l ≤ j
    · simp only [hlj, ↓reduceIte]
      rw [← hq (j - l) t ht0 ht1]
      have hpow : z ^ j * (star z) ^ l = z ^ (j - l) := by
        have hjl : j = (j - l) + l := (Nat.sub_add_cancel hlj).symm
        conv_lhs => rw [hjl, pow_add, mul_assoc, ← mul_pow, hmul_conj, one_pow, mul_one]
      rw [hpow]
    · simp only [hlj, ↓reduceIte]
      rw [← hq (l - j) t ht0 ht1]
      have hjl : j ≤ l := by omega
      have hpow : z ^ j * (star z) ^ l = star (z ^ (l - j)) := by
        have hl : l = j + (l - j) := (Nat.add_sub_cancel' hjl).symm
        conv_lhs => rw [hl, pow_add, ← mul_assoc, ← mul_pow, hmul_conj, one_pow, one_mul, ← star_pow]
      rw [hpow, Complex.star_def, Complex.conj_re]

private theorem card_sum_le_eq_choose : ∀ (k m : ℕ),
    Fintype.card {f : Fin k → Fin (m + 1) // ∑ i : Fin k, (f i : ℕ) ≤ m} = Nat.choose (m + k) k
  | 0, m => by
    simp only [Nat.choose_zero_right]
    have : Unique {f : Fin 0 → Fin (m + 1) // ∑ i : Fin 0, (f i : ℕ) ≤ m} :=
      ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun ⟨f, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    exact Fintype.card_unique
  | k + 1, m => by
    let e : {f : Fin (k + 1) → Fin (m + 1) // ∑ i : Fin (k + 1), (f i : ℕ) ≤ m} ≃
        Σ a : Fin (m + 1), {g : Fin k → Fin (m - a.val + 1) // ∑ i : Fin k, (g i : ℕ) ≤ m - a.val} :=
      { toFun := fun ⟨f, hf⟩ =>
          have hsplit : (f 0 : ℕ) + ∑ i : Fin k, (f i.succ : ℕ) ≤ m := by
            rwa [Fin.sum_univ_succ] at hf
          ⟨f 0,
           ⟨fun i => ⟨(f i.succ : ℕ), by
              have hi : (f i.succ : ℕ) ≤ ∑ j : Fin k, (f j.succ : ℕ) :=
                Finset.single_le_sum (f := fun j : Fin k => (f j.succ : ℕ))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega⟩, by
            change ∑ i : Fin k, (f i.succ : ℕ) ≤ m - (f 0 : ℕ)
            omega⟩⟩
        invFun := fun ⟨a, ⟨g, hg⟩⟩ =>
          ⟨Fin.cons a (fun i => ⟨(g i : ℕ), by have := (g i).2; omega⟩), by
            rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
            have ha := a.2
            omega⟩
        left_inv := fun ⟨f, hf⟩ => by
          apply Subtype.ext; funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun ⟨a, ⟨g, hg⟩⟩ => by
          apply Sigma.ext
          · apply Fin.ext; simp
          · apply heq_of_eq; apply Subtype.ext; funext i; apply Fin.ext; simp }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [card_sum_le_eq_choose k]
    have hsum : ∀ n : ℕ, ∑ a : Fin (n + 1), Nat.choose (n - a.val + k) k = Nat.choose (n + (k + 1)) (k + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
        rw [show n + 1 + (k + 1) = (n + (k + 1)) + 1 by omega, Nat.choose_succ_succ,
          show n + 1 + k = n + (k + 1) by omega, add_comm]
    exact hsum m

theorem finrank_restrictTotalDegree_eq {σ : Type*} [Fintype σ] [DecidableEq σ] (m : ℕ) :
    Module.finrank ℂ (MvPolynomial.restrictTotalDegree σ ℂ m) =
      Nat.choose (m + Fintype.card σ) (Fintype.card σ) := by
  let S : Set (σ →₀ ℕ) := {s | s.sum (fun _ k => k) ≤ m}
  have hS_fin : S.Finite := by
    let e : (σ →₀ ℕ) ≃ (σ → ℕ) := Finsupp.equivFunOnFinite
    have hsub : e '' S ⊆ Set.pi Set.univ fun _ => Set.Iic m := by
      rintro _ ⟨s, hs, rfl⟩ i _
      have hi : s i ≤ s.sum (fun _ k => k) := by
        by_cases h0 : s i = 0
        · rw [h0]; exact Nat.zero_le _
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
      exact hi.trans hs
    have hfin_pi : (Set.pi Set.univ fun _ : σ => Set.Iic m).Finite :=
      Set.Finite.pi fun _ => Set.finite_Iic m
    exact (hfin_pi.subset hsub).of_finite_image e.injective.injOn
  let _ : Fintype S := hS_fin.fintype
  have hfinrank : Module.finrank ℂ (MvPolynomial.restrictTotalDegree σ ℂ m) = Fintype.card S :=
    Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℂ S)
  rw [hfinrank]
  let eqvσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let eS : S ≃ {f : Fin (Fintype.card σ) → Fin (m + 1) // ∑ i : Fin (Fintype.card σ), (f i : ℕ) ≤ m} :=
    { toFun := fun ⟨s, hs⟩ =>
        have hsum_eq : ∑ i : Fin (Fintype.card σ), s (eqvσ.symm i) = s.sum (fun _ k => k) := by
          rw [Fintype.sum_equiv eqvσ.symm _ (fun a => s a) (fun _ => rfl)]
          exact (Finsupp.sum_fintype s (fun _ k => k) (fun _ => rfl)).symm
        ⟨fun i => ⟨s (eqvσ.symm i), by
          have hi : s (eqvσ.symm i) ≤ ∑ j : Fin (Fintype.card σ), s (eqvσ.symm j) :=
            Finset.single_le_sum (f := fun j : Fin (Fintype.card σ) => s (eqvσ.symm j))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have hsm : s.sum (fun _ k => k) ≤ m := hs
          omega⟩, by
          change ∑ i : Fin (Fintype.card σ), s (eqvσ.symm i) ≤ m
          rw [hsum_eq]; exact hs⟩
      invFun := fun ⟨f, hf⟩ => ⟨Finsupp.equivFunOnFinite.symm (fun a => (f (eqvσ a) : ℕ)), by
        change (Finsupp.equivFunOnFinite.symm (fun a => (f (eqvσ a) : ℕ))).sum (fun _ k => k) ≤ m
        rw [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl)]
        have hcoe : ∀ a : σ, (Finsupp.equivFunOnFinite.symm (fun b => (f (eqvσ b) : ℕ))) a = (f (eqvσ a) : ℕ) :=
          fun _ => rfl
        simp_rw [hcoe]
        rw [Fintype.sum_equiv eqvσ _ (fun i => (f i : ℕ)) (fun _ => rfl)]
        exact hf⟩
      left_inv := fun ⟨s, _⟩ => by
        apply Subtype.ext; ext a
        change (s (eqvσ.symm (eqvσ a))) = s a
        simp
      right_inv := fun ⟨f, _⟩ => by
        apply Subtype.ext; funext i; apply Fin.ext
        change (f (eqvσ (eqvσ.symm i)) : ℕ) = (f i : ℕ)
        simp }
  rw [Fintype.card_congr eS, card_sum_le_eq_choose]

theorem detPoly_totalDegree_le (N : ℕ) : (detPoly N).totalDegree ≤ N := by
  have hsum_deg : ∀ (s : Finset (Equiv.Perm (Fin N)))
      (f : Equiv.Perm (Fin N) → MvPolynomial (Fin N × Fin N) ℂ),
      (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)
  dsimp [detPoly]
  rw [Matrix.det_apply]
  refine (hsum_deg _ _).trans (Finset.sup_le fun σ _ => ?_)
  have h1 : (Equiv.Perm.sign σ • ∏ i : Fin N, entryMatrix N (σ i) i).totalDegree ≤
      (∏ i : Fin N, entryMatrix N (σ i) i).totalDegree := by
    rw [Units.smul_def, zsmul_eq_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h0 : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin N × Fin N) ℂ).totalDegree = 0 := by
      rw [← map_intCast (MvPolynomial.C (σ := Fin N × Fin N) (R := ℂ)), MvPolynomial.totalDegree_C]
    omega
  have hprod_deg : ∀ (s : Finset (Fin N)) (f : Fin N → MvPolynomial (Fin N × Fin N) ℂ),
      (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.totalDegree_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
  refine h1.trans ((hprod_deg Finset.univ (fun i => entryMatrix N (σ i) i)).trans_eq ?_)
  calc
    ∑ i : Fin N, (entryMatrix N (σ i) i).totalDegree
        = ∑ _i : Fin N, 1 := by
      apply Finset.sum_congr rfl; intro i _; simp [entryMatrix, MvPolynomial.totalDegree_X]
    _ = N := by simp

theorem detPoly_sub_one_ne_zero (N : ℕ) (hN : 1 ≤ N) :
    detPoly N - 1 ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin N × Fin N => (0 : ℂ))) h0
  rw [map_sub, map_one, map_zero] at hev
  have hdet0 : MvPolynomial.eval (fun _ : Fin N × Fin N => (0 : ℂ)) (detPoly N) = 0 := by
    dsimp [detPoly]
    rw [RingHom.map_det]
    have hm : (MvPolynomial.eval fun _ : Fin N × Fin N => (0 : ℂ)).mapMatrix (entryMatrix N) = 0 := by
      ext i j; simp [entryMatrix]
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    rw [hm, Matrix.det_zero]
  rw [hdet0, zero_sub] at hev
  norm_num at hev

theorem sun_poly_restriction_dim_le (N n : ℕ) (hN : 1 ≤ N) :
    let restr : MvPolynomial.restrictTotalDegree (Fin N × Fin N) ℂ n →ₗ[ℂ] (SUN N → ℂ) :=
      { toFun := fun p U => MvPolynomial.eval (fun idx : Fin N × Fin N => U.val idx.1 idx.2) p.1
        map_add' := fun p q => by funext U; simp
        map_smul' := fun c p => by funext U; simp }
    (N ≤ n → Module.finrank ℂ (LinearMap.range restr) ≤
      Nat.choose (n + N ^ 2) (N ^ 2) - Nat.choose (n - N + N ^ 2) (N ^ 2)) ∧
    (Module.finrank ℂ (LinearMap.range restr) : ℝ) ≤
      (N : ℝ) * ((n + N ^ 2 : ℕ) : ℝ) ^ (N ^ 2 - 1) := by
  intro restr
  have hrn := LinearMap.finrank_range_add_finrank_ker restr
  have hdom : Module.finrank ℂ (MvPolynomial.restrictTotalDegree (Fin N × Fin N) ℂ n) =
      Nat.choose (n + N ^ 2) (N ^ 2) := by
    rw [finrank_restrictTotalDegree_eq, Fintype.card_prod, Fintype.card_fin, sq]
  have hfirst : N ≤ n → Module.finrank ℂ (LinearMap.range restr) ≤
      Nat.choose (n + N ^ 2) (N ^ 2) - Nat.choose (n - N + N ^ 2) (N ^ 2) := by
    intro hle
    have hdeg_det1 : (detPoly N - 1).totalDegree ≤ N := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (detPoly_totalDegree_le N) ?_)
      simp [MvPolynomial.totalDegree_one]
    let φ : MvPolynomial.restrictTotalDegree (Fin N × Fin N) ℂ (n - N) →ₗ[ℂ]
        LinearMap.ker restr :=
      { toFun := fun q => ⟨⟨(detPoly N - 1) * q.1, by
          rw [MvPolynomial.mem_restrictTotalDegree]
          have hq := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.2
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)⟩, by
          rw [LinearMap.mem_ker]
          funext U
          change MvPolynomial.eval (fun idx : Fin N × Fin N => U.val idx.1 idx.2)
            ((detPoly N - 1) * q.1) = 0
          rw [map_mul, map_sub, map_one]
          have hdetU : MvPolynomial.eval (fun idx : Fin N × Fin N => U.val idx.1 idx.2) (detPoly N) = 1 := by
            dsimp [detPoly]
            rw [RingHom.map_det]
            have hm : (MvPolynomial.eval fun idx : Fin N × Fin N => U.val idx.1 idx.2).mapMatrix (entryMatrix N) = U.val := by
              ext i j; simp [entryMatrix]
            rw [hm, determinant_eq U]
          rw [hdetU, sub_self, zero_mul]⟩
        map_add' := fun p q => by apply Subtype.ext; apply Subtype.ext; dsimp; ring
        map_smul' := fun c p => by
          apply Subtype.ext; apply Subtype.ext; dsimp
          rw [mul_smul_comm] }
    have hinj : Function.Injective φ := by
      intro p q hpq
      have hval : (detPoly N - 1) * p.1 = (detPoly N - 1) * q.1 :=
        congrArg (fun x => x.1.1) hpq
      exact Subtype.ext (mul_left_cancel₀ (detPoly_sub_one_ne_zero N hN) hval)
    have hle_rank := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_restrictTotalDegree_eq, Fintype.card_prod, Fintype.card_fin, ← sq] at hle_rank
    omega
  have hchoose_le_pow_nat : ∀ a b : ℕ, Nat.choose a b ≤ a ^ b := fun a b => by
    have h1 : ((Nat.choose a b : ℕ) : ℝ) ≤ ((a ^ b : ℕ) : ℝ) := by
      have hdiv := Nat.choose_le_pow_div (α := ℝ) b a
      have hfac : (1 : ℝ) ≤ (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
      have hle := hdiv.trans (div_le_self (by positivity) hfac)
      simpa [Nat.cast_pow] using hle
    exact_mod_cast h1
  have hchoose_diff : ∀ k m a : ℕ, 1 ≤ k →
      Nat.choose (m + a + k) k - Nat.choose (m + k) k ≤ a * (m + a + k) ^ (k - 1) := by
    intro k m a hk
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep : Nat.choose (m + (a + 1) + k) k - Nat.choose (m + a + k) k =
          Nat.choose (m + a + k) (k - 1) := by
        have h1 : m + (a + 1) + k = (m + a + k) + 1 := by omega
        have h2 : (k - 1).succ = k := Nat.succ_pred_eq_of_pos hk
        conv_lhs => rw [h1, ← h2, Nat.choose_succ_succ, h2]
        omega
      have hmon : Nat.choose (m + k) k ≤ Nat.choose (m + a + k) k :=
        Nat.choose_le_choose k (by omega)
      have hcb : Nat.choose (m + a + k) (k - 1) ≤ (m + (a + 1) + k) ^ (k - 1) :=
        (hchoose_le_pow_nat _ _).trans (Nat.pow_le_pow_left (by omega) _)
      have hpow_mon : a * (m + a + k) ^ (k - 1) ≤ a * (m + (a + 1) + k) ^ (k - 1) :=
        Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) _)
      have htele : Nat.choose (m + (a + 1) + k) k - Nat.choose (m + k) k =
          (Nat.choose (m + (a + 1) + k) k - Nat.choose (m + a + k) k) +
          (Nat.choose (m + a + k) k - Nat.choose (m + k) k) := by
        have hm2 : Nat.choose (m + a + k) k ≤ Nat.choose (m + (a + 1) + k) k :=
          Nat.choose_le_choose k (by omega)
        omega
      rw [htele, hstep, Nat.succ_mul]
      omega
  refine ⟨hfirst, ?_⟩
  have hN2_pos : 1 ≤ N ^ 2 := by nlinarith
  have hnat : Module.finrank ℂ (LinearMap.range restr) ≤ N * (n + N ^ 2) ^ (N ^ 2 - 1) := by
    by_cases hle : N ≤ n
    · have h1 := hchoose_diff (N ^ 2) (n - N) N hN2_pos
      have hadd : n - N + N = n := Nat.sub_add_cancel hle
      rw [hadd] at h1
      exact (hfirst hle).trans h1
    · have hlt : n < N := not_le.mp hle
      have hrg : Module.finrank ℂ (LinearMap.range restr) ≤ Nat.choose (n + N ^ 2) (N ^ 2) := by
        omega
      have hsym : Nat.choose (n + N ^ 2) (N ^ 2) = Nat.choose (n + N ^ 2) n := by
        have h := Nat.choose_symm (Nat.le_add_left (N ^ 2) n)
        simpa [Nat.add_sub_cancel] using h.symm
      have hpow1 : Nat.choose (n + N ^ 2) n ≤ (n + N ^ 2) ^ n := hchoose_le_pow_nat _ _
      have hn_le : n ≤ N ^ 2 - 1 := by
        have hNle : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_self N
        omega
      have hpow2 : (n + N ^ 2) ^ n ≤ (n + N ^ 2) ^ (N ^ 2 - 1) :=
        Nat.pow_le_pow_right (by omega) hn_le
      have hpow3 : (n + N ^ 2) ^ (N ^ 2 - 1) ≤ N * (n + N ^ 2) ^ (N ^ 2 - 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      rw [hsym] at hrg
      exact hrg.trans (hpow1.trans (hpow2.trans hpow3))
  exact_mod_cast hnat

theorem annular_first_moment_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (d k : ℕ) (c1 c2 C1 C2 : ℝ)
    (hk : d + 3 ≤ 2 * k)
    (hc1 : 0 < c1) (hC1 : 0 < C1) (hC2 : 0 < C2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (r J : α → ℝ),
        1 ≤ m →
        (∀ x, 0 ≤ r x) → (∀ x, 0 ≤ J x) →
        c1 * (m : ℝ) ^ (2 * k - d) ≤ ∫ x, J x ∂μ →
        (∀ n : ℕ, (∫ x in {x | (n : ℝ) / (m : ℝ) ≤ r x ∧ r x < ((n + 1 : ℕ) : ℝ) / (m : ℝ)},
          r x * J x ∂μ) ≤
          (C1 * C2 * (max 1 c2) ^ (2 * k)) * (m : ℝ) ^ (2 * k - d - 1) *
            (if n = 0 then (1 : ℝ) else ((n + 1 : ℕ) : ℝ) ^ (d + 1) / (n : ℝ) ^ (2 * k))) →
        (∫ x, r x * J x ∂μ ≤
          ∑' n : ℕ, ∫ x in {x | (n : ℝ) / (m : ℝ) ≤ r x ∧ r x < ((n + 1 : ℕ) : ℝ) / (m : ℝ)},
            r x * J x ∂μ) →
        (∫ x, r x * J x ∂μ) / (∫ x, J x ∂μ) ≤ C / (m : ℝ) := by
  let f : ℕ → ℝ := fun n => if n = 0 then (1 : ℝ) else ((n + 1 : ℕ) : ℝ) ^ (d + 1) / (n : ℝ) ^ (2 * k)
  have hsumm : Summable f := by
    have htail : Summable (fun n : ℕ => (2 : ℝ) ^ (d + 1) * ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _)
    refine Summable.of_nonneg_of_le (fun n => by dsimp [f]; split_ifs <;> positivity) ?_
      (htail.add (summable_of_ne_finset_zero (s := {0}) (f := fun n => if n = 0 then (1 : ℝ) else 0)
        fun n hn => ite_eq_right (Finset.notMem_singleton.mp hn)))
    intro n
    dsimp [f]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        push_cast; have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        linarith
      have hnum : ((n + 1 : ℕ) : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 1) * (n : ℝ) ^ (d + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hn1 (d + 1)
      have hden : (n : ℝ) ^ (d + 1) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * k) := by
        rw [← pow_add]
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        exact pow_le_pow_right₀ h1 (by omega)
      rw [div_le_iff₀ (pow_pos hn_pos (2 * k))]
      calc
        ((n + 1 : ℕ) : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 1) * (n : ℝ) ^ (d + 1) := hnum
        _ = (2 : ℝ) ^ (d + 1) * ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) ^ (d + 1) * (n : ℝ) ^ 2) := by
          field_simp [hn_pos.ne']
        _ ≤ (2 : ℝ) ^ (d + 1) * ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ (2 * k) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  let A := C1 * C2 * (max 1 c2) ^ (2 * k)
  have hA_pos : 0 < A := by
    have : 0 < max 1 c2 := lt_of_lt_of_le zero_lt_one (le_max_left 1 c2)
    positivity
  have htsum_pos : 0 < ∑' n : ℕ, f n := by
    have h0 : f 0 = 1 := by simp [f]
    have hle := hsumm.le_tsum 0 (fun n _ => by dsimp [f]; split_ifs <;> positivity)
    linarith
  refine ⟨(A * ∑' n : ℕ, f n) / c1, by positivity, ?_⟩
  intro m r J hm hr_nn hJ_nn hZ_lb hAnn hSum_rJ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hZ_pos : 0 < ∫ x, J x ∂μ := lt_of_lt_of_le (by positivity) hZ_lb
  have hnum_le : ∫ x, r x * J x ∂μ ≤ A * (m : ℝ) ^ (2 * k - d - 1) * (∑' n : ℕ, f n) := by
    have htsum_eq : ∑' n : ℕ, A * (m : ℝ) ^ (2 * k - d - 1) * f n =
        A * (m : ℝ) ^ (2 * k - d - 1) * (∑' n : ℕ, f n) := tsum_mul_left
    rw [← htsum_eq]
    refine hSum_rJ.trans (Summable.tsum_le_tsum hAnn ?_ (hsumm.mul_left _))
    refine Summable.of_nonneg_of_le
      (fun n => MeasureTheory.integral_nonneg fun x => mul_nonneg (hr_nn x) (hJ_nn x))
      hAnn (hsumm.mul_left _)
  have hpow_ratio : (m : ℝ) ^ (2 * k - d - 1) / (m : ℝ) ^ (2 * k - d) = 1 / (m : ℝ) := by
    have h1 : 2 * k - d = (2 * k - d - 1) + 1 := by omega
    conv_lhs => arg 2; rw [h1, pow_succ]
    field_simp [hm_pos.ne']
  calc
    (∫ x, r x * J x ∂μ) / (∫ x, J x ∂μ)
        ≤ (A * (m : ℝ) ^ (2 * k - d - 1) * ∑' n : ℕ, f n) / (c1 * (m : ℝ) ^ (2 * k - d)) :=
      div_le_div₀ (by positivity) hnum_le (by positivity) hZ_lb
    _ = ((A * ∑' n : ℕ, f n) / c1) * ((m : ℝ) ^ (2 * k - d - 1) / (m : ℝ) ^ (2 * k - d)) := by ring
    _ = ((A * ∑' n : ℕ, f n) / c1) / (m : ℝ) := by rw [hpow_ratio]; ring

end CentralKernelAndMonomialDimension

section GlobalMemoryAndReadouts

theorem glued_global_qubit_bound (N L ℓ : ℕ) (_hN : 2 ≤ N) (hℓ : 1 ≤ ℓ) (hdvd : ℓ ∣ L)
    (g E T ε Cf Cc : ℝ) (hg0 : 0 < g) (_hg1 : g ≤ 1)
    (hE : 0 ≤ E) (hT : 0 ≤ T) (hε : 0 < ε) (hCf : 1 ≤ Cf) (hCc : 1 ≤ Cc)
    (pF pC : ℕ) :
    let d : ℕ := N ^ 2 - 1
    let M : ℝ := 3 * (L : ℝ) ^ 3
    let X : ℝ := 2 + M + E + T + ε⁻¹
    let numFrames : ℝ := ((L / ℓ : ℕ) : ℝ) ^ 3 * ((6 * ℓ ^ 2 - 3 * ℓ : ℕ) : ℝ)
    let frameRank : ℝ := Cf * (X ^ pF / g) ^ d
    let chordRank : ℝ := Cc * X ^ pC
    let Q : ℝ := numFrames * Real.logb 2 frameRank + M * Real.logb 2 chordRank
    Q ≤ (d : ℝ) * (2 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2) * M * Real.logb 2 (1 / g) +
        (2 * (Real.logb 2 Cf + Real.logb 2 Cc + ((d * pF + pC : ℕ) : ℝ))) * M * Real.logb 2 X := by
  intro d M X numFrames frameRank chordRank Q
  have hframes : numFrames = (2 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2) * M :=
    total_boundary_frames_identity hℓ hdvd
  have hX_ge2 : 2 ≤ X := by
    dsimp [X, M]
    have hrest : 0 ≤ 3 * (L : ℝ) ^ 3 + E + T + ε⁻¹ := by positivity
    linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_ge1 : 1 ≤ Real.logb 2 X := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hX_ge2
  have hfrac_le2 : 2 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2 ≤ 2 := by
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have h1 : 2 / (ℓ : ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have h2 : 0 ≤ 1 / (ℓ : ℝ) ^ 2 := by positivity
    linarith
  have hfrac_nn : 0 ≤ 2 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2 := by
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
    rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hℓ_pos) hℓ_pos]
    nlinarith
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hlog_frame : Real.logb 2 frameRank =
      Real.logb 2 Cf + (d : ℝ) * (pF : ℝ) * Real.logb 2 X + (d : ℝ) * Real.logb 2 (1 / g) := by
    dsimp [frameRank]
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      show X ^ pF / g = X ^ pF * (1 / g) by ring,
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
    ring
  have hlog_chord : Real.logb 2 chordRank = Real.logb 2 Cc + (pC : ℝ) * Real.logb 2 X := by
    dsimp [chordRank]
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
  have hlogCf_nn : 0 ≤ Real.logb 2 Cf := Real.logb_nonneg (by norm_num) hCf
  have hlogCc_nn : 0 ≤ Real.logb 2 Cc := Real.logb_nonneg (by norm_num) hCc
  dsimp [Q]
  rw [hframes, hlog_frame, hlog_chord]
  have h1 : (2 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2) * M * (Real.logb 2 Cf + (d : ℝ) * (pF : ℝ) * Real.logb 2 X) ≤
      2 * M * (Real.logb 2 Cf + (d : ℝ) * (pF : ℝ)) * Real.logb 2 X := by
    have hstep1 : Real.logb 2 Cf + (d : ℝ) * (pF : ℝ) * Real.logb 2 X ≤
        (Real.logb 2 Cf + (d : ℝ) * (pF : ℝ)) * Real.logb 2 X := by
      have : Real.logb 2 Cf ≤ Real.logb 2 Cf * Real.logb 2 X :=
        le_mul_of_one_le_right hlogCf_nn hlogX_ge1
      linarith
    have hstep2 : (2 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2) * M ≤ 2 * M :=
      mul_le_mul_of_nonneg_right hfrac_le2 hM_nn
    calc
      (2 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2) * M * (Real.logb 2 Cf + (d : ℝ) * (pF : ℝ) * Real.logb 2 X)
          ≤ (2 * M) * ((Real.logb 2 Cf + (d : ℝ) * (pF : ℝ)) * Real.logb 2 X) :=
        mul_le_mul hstep2 hstep1 (by positivity) (by positivity)
      _ = 2 * M * (Real.logb 2 Cf + (d : ℝ) * (pF : ℝ)) * Real.logb 2 X := by ring
  have h2 : M * (Real.logb 2 Cc + (pC : ℝ) * Real.logb 2 X) ≤
      2 * M * (Real.logb 2 Cc + (pC : ℝ)) * Real.logb 2 X := by
    have hstep1 : Real.logb 2 Cc + (pC : ℝ) * Real.logb 2 X ≤
        (Real.logb 2 Cc + (pC : ℝ)) * Real.logb 2 X := by
      have : Real.logb 2 Cc ≤ Real.logb 2 Cc * Real.logb 2 X :=
        le_mul_of_one_le_right hlogCc_nn hlogX_ge1
      linarith
    have hstep2 : M * ((Real.logb 2 Cc + (pC : ℝ)) * Real.logb 2 X) ≤
        2 * M * (Real.logb 2 Cc + (pC : ℝ)) * Real.logb 2 X := by
      have : 0 ≤ M * (Real.logb 2 Cc + (pC : ℝ)) * Real.logb 2 X := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left hstep1 hM_nn).trans hstep2
  push_cast
  linarith

theorem clipped_observable_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q Qclip : H →L[ℂ] H) (L0 B : ℝ) (hL0 : 0 < L0) (_hB : 0 ≤ B) (ψ : H)
    (hclip : L0 * ‖(Q - Qclip) ψ‖ ≤ ‖Q (Q ψ)‖)
    (hQ2 : ‖Q (Q ψ)‖ ≤ B) :
    ‖(Q - Qclip) ψ‖ ≤ B / L0 := by
  exact (le_div_iff₀ hL0).mpr (by rw [mul_comm]; exact hclip.trans hQ2)

theorem enlarged_window_tail_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P_high H1 : H →L[ℂ] H) (E' B : ℝ) (hE' : 0 ≤ E') (v : H)
    (hmarkov : (1 + E') * ‖P_high v‖ ≤ ‖H1 v‖)
    (hB : ‖H1 v‖ ≤ B) :
    ‖P_high v‖ ≤ B / (1 + E') := by
  have hpos : 0 < 1 + E' := by linarith
  exact (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hmarkov.trans hB)

theorem two_time_readout_approx {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u1 u2 v1 v2 : H) (M1 M2 ε1 ε2 : ℝ)
    (hM1 : ‖u1‖ ≤ M1) (hM2 : ‖v2‖ ≤ M2)
    (hε1 : ‖u1 - v1‖ ≤ ε1) (hε2 : ‖u2 - v2‖ ≤ ε2) :
    ‖@inner ℂ H _ u1 u2 - @inner ℂ H _ v1 v2‖ ≤ M1 * ε2 + M2 * ε1 := by
  have hsp : @inner ℂ H _ u1 u2 - @inner ℂ H _ v1 v2 =
      @inner ℂ H _ u1 (u2 - v2) + @inner ℂ H _ (u1 - v1) v2 := by
    rw [inner_sub_right, inner_sub_left]; ring
  rw [hsp]
  have h1 : ‖@inner ℂ H _ u1 (u2 - v2)‖ ≤ ‖u1‖ * ‖u2 - v2‖ := norm_inner_le_norm _ _
  have h2 : ‖@inner ℂ H _ (u1 - v1) v2‖ ≤ ‖u1 - v1‖ * ‖v2‖ := norm_inner_le_norm _ _
  have hm1 : ‖u1‖ * ‖u2 - v2‖ ≤ M1 * ε2 :=
    mul_le_mul hM1 hε2 (norm_nonneg _) ((norm_nonneg u1).trans hM1)
  have hm2 : ‖u1 - v1‖ * ‖v2‖ ≤ M2 * ε1 := by
    rw [mul_comm M2 ε1]
    exact mul_le_mul hε1 hM2 (norm_nonneg _) ((norm_nonneg (u1 - v1)).trans hε1)
  exact (norm_add_le _ _).trans (add_le_add (h1.trans hm1) (h2.trans hm2))

end GlobalMemoryAndReadouts

end Digitization.BoundaryGluing
