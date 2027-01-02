module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology
namespace Digitization.Capacity

def replica (q : ℕ → ℝ) (j : ℕ) : ℝ := 2 * q j - q (j+1)

def ReplicaInversion : Prop :=
  ∀ q : ℕ → ℝ, (∀ j, 0 ≤ q j) → Antitone q →
    (∀ j, q j ≤ replica q j) ∧
    (∀ J : ℕ, q 0 = (∑ j ∈ Finset.range J, (1/2 : ℝ)^(j+1) * replica q j) +
      (1/2 : ℝ)^J * q J) ∧
    HasSum (fun j => (1/2 : ℝ)^(j+1) * replica q j) (q 0)

def ReplicaTransfer : Prop :=
  ∀ (q : ℕ → ℕ → ℝ) (C r : ℝ), (∀ n j, 0 ≤ q n j) → (∀ n, Antitone (q n)) →
    0 ≤ r → r ≤ 1 →
    (∀ j, Tendsto (fun n => replica (q n) j) atTop (𝓝 (C * r^j))) →
    Tendsto (fun n => q n 0) atTop (𝓝 (C / (2-r)))

theorem replica_inversion : ReplicaInversion := by
  intro q hq hanti
  have hr (j : ℕ) : q j ≤ replica q j := by
    unfold replica
    linarith [hanti (Nat.le_succ j)]
  have he (J : ℕ) : q 0 = (∑ j ∈ Finset.range J, (1/2 : ℝ)^(j+1) * replica q j) +
      (1/2 : ℝ)^J * q J := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, pow_succ, replica]
      linarith
  refine ⟨hr, he, (hasSum_iff_tendsto_nat_of_nonneg
    (fun j => mul_nonneg (by positivity) ((hq j).trans (hr j))) _).mpr ?_⟩
  have ht : Tendsto (fun J => (1/2 : ℝ)^J * q J) atTop (𝓝 0) := by
    have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const (q 0)
    rw [zero_mul] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun j => mul_nonneg (by positivity) (hq j))
      (fun j => mul_le_mul_of_nonneg_left (hanti (Nat.zero_le j)) (by positivity))
  have hl := (tendsto_const_nhds (x := q 0)).sub ht
  rw [sub_zero] at hl
  exact hl.congr fun J => sub_eq_of_eq_add (he J)

theorem replica_transfer : ReplicaTransfer := by
  intro q C r hq hanti hr hr1 hl
  let f := fun n j => (1/2 : ℝ)^(j+1) * replica (q n) j
  let g := fun j : ℕ => (1/2 : ℝ)^(j+1) * (C * r^j)
  have he (n) := replica_inversion (q n) (hq n) (hanti n)
  have hb : ∀ᶠ n in atTop, ∀ j, ‖f n j‖ ≤ (1/2 : ℝ)^j * (C+1) := by
    filter_upwards [(hl 0).eventually_lt_const (show C * r^0 < C+1 by simp)] with n hn
    intro j
    have hpos := (hq n j).trans ((he n).1 j)
    have hbound : replica (q n) j ≤ 2 * (C+1) := by
      have h := hn.le
      have h0 := ((he n).1 0).trans h
      unfold replica
      linarith [hq n (j+1), hanti n (Nat.zero_le j)]
    unfold f
    rw [Real.norm_of_nonneg (by positivity), pow_succ]
    linarith [mul_le_mul_of_nonneg_left hbound (show 0 ≤ (1/2 : ℝ)^j by positivity)]
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := g)
    (hasSum_geometric_two.summable.mul_right (C+1))
    (fun j => (hl j).const_mul ((1/2 : ℝ)^(j+1))) hb
  have hg : ∑' j, g j = C / (2-r) := by
    have h : g = fun j : ℕ => (r/2)^j * (C/2) := by
      funext j
      unfold g
      rw [pow_succ, div_pow, div_pow, one_pow]
      ring
    rw [h, ((hasSum_geometric_of_lt_one (by positivity : 0 ≤ r/2)
      (by linarith)).mul_right (C/2)).tsum_eq]
    field_simp [show 2-r ≠ 0 by linarith, show 1-r/2 ≠ 0 by linarith]
  rw [hg] at ht
  exact ht.congr fun n => (he n).2.2.tsum_eq

end Digitization.Capacity
