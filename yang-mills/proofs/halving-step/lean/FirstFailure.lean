module

public import SquareGap

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology
open YMMassGap YMMassGap.VolumeGap Results.YMPlaquetteGap

namespace Results.YMFirstFailure

def Small (β : ℝ) : Prop := ∃ t : ℕ, 3 ≤ t ∧ rectDefect t β ≤ 1 / 1000

theorem defect_improve {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (ht : 3 ≤ t) (h : rectDefect t β ≤ 1 / 1000) :
    rectDefect (4 * t) β ≤ 97 / 100000 := by
  let H := wilsonTori 1 (by decide) β hβ
  have p := (ThermalBridge.partition H ht).1.trans h
  obtain ⟨_, q⟩ := H.box.iterate ht p 2
  have n := H.box.nonneg ht
  have u : (784 * Gromov.Quantum.Thermal.seed H.thermal t) ^ (2 ^ 2 : ℕ) ≤ (784 / 1000) ^ (2 ^ 2 : ℕ) :=
    pow_le_pow_left₀ (by positivity) (by linarith only [p]) _
  have w := (ThermalBridge.partition H (t := 4 * t) (by omega)).2
  rw [show (2 ^ 2 : ℕ) * t = 4 * t by ring] at q
  norm_num at u q
  change ThermalBridge.defect (wilsonLogRect 1 β) (4 * t) ≤ _
  linarith only [q, u, w]

theorem small_nearby {β : ℝ} (hβ : 0 ≤ β) (h : Small β) : ∀ᶠ b in 𝓝 β, Small b := by
  obtain ⟨t, ht, hd⟩ := h
  have : NeZero (4 * t) := ⟨by omega⟩
  have hc : ContinuousAt (rectDefect (4 * t)) β := (rectDefect_deriv (4 * t) β).continuousAt
  have hlt : rectDefect (4 * t) β < 1 / 1000 := (defect_improve hβ ht hd).trans_lt (by norm_num)
  exact (hc.eventually (gt_mem_nhds hlt)).mono fun b hb => ⟨4 * t, by omega, le_of_lt hb⟩

theorem small_of_le {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3 / 5) : Small β :=
  defect_of_near_cube hβ (Results.YMSquareBound.near_cube h)

theorem small_or_first_failure : (∀ β, 0 ≤ β → Small β) ∨
    ∃ c : ℝ, 3 / 5 < c ∧ (∀ β, 0 ≤ β → β < c → Small β) ∧ ∀ t : ℕ, 3 ≤ t → 1 / 1000 < rectDefect t c := by
  by_cases h : ∀ β, 0 ≤ β → Small β
  · exact Or.inl h
  right
  push Not at h
  let S : Set ℝ := {β | 0 ≤ β ∧ ¬ Small β}
  have hne : S.Nonempty := h
  have hbdd : BddBelow S := ⟨0, fun β hβ => hβ.1⟩
  have hc0 : 0 ≤ sInf S := le_csInf hne fun β hβ => hβ.1
  have hcS : ¬ Small (sInf S) := fun hs => by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (small_nearby hc0 hs)
    obtain ⟨b, hb, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) hε)
    refine hb.2 (hball ?_)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [csInf_le hbdd hb]
  refine ⟨sInf S, ?_, fun β h0 hlt => ?_, fun t ht => ?_⟩
  · by_contra hle
    exact hcS (small_of_le hc0 (not_lt.mp hle))
  · by_contra hs
    exact absurd (csInf_le hbdd (show β ∈ S from ⟨h0, hs⟩)) (not_le.mpr hlt)
  · by_contra hle
    exact hcS ⟨t, ht, not_lt.mp hle⟩

theorem gap_of_small {β a_time : ℝ} (hβ : 0 ≤ β) (ha : 0 < a_time) (h : Small β) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m := by
  obtain ⟨t, ht, hdef⟩ := h
  have tpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  exact ⟨3 * t, by omega, Real.log (125 / 98) / ((t : ℝ) * a_time),
    div_pos (Real.log_pos (by norm_num)) (mul_pos tpos ha),
    fun n hn => wilson_transferGap_of_defect ht hn hβ ha hdef⟩

theorem exists_range_beyond : ∃ B : ℝ, 3 / 5 < B ∧ ∀ β, 0 ≤ β → β ≤ B → Small β := by
  rcases small_or_first_failure with h | ⟨c, hc, h, _⟩
  · exact ⟨1, by norm_num, fun β h0 _ => h β h0⟩
  · exact ⟨(3 / 5 + c) / 2, by linarith, fun β h0 hb => h β h0 (by linarith)⟩

end Results.YMFirstFailure
