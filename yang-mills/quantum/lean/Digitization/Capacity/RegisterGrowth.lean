module

public import Digitization.Capacity.SpectralRegister
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology
namespace Digitization.Capacity

def feasible {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) (E ε : ℝ) : Set ℕ :=
  {m | ∃ (ι : Type) (_ : Fintype ι) (K : ι → H →ₗ[ℂ] H), Register K m ∧ Accurate A K E ε}

def RegisterGrowth : Prop :=
  ∀ (H : ℕ → Type) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    [∀ n, FiniteDimensional ℂ (H n)] (κ : ℕ → Type) [∀ n, Fintype (κ n)]
    (b : ∀ n, OrthonormalBasis (κ n) ℂ (H n)) (A : ∀ n, H n →ₗ[ℂ] H n)
    (e : ∀ n, κ n → ℝ) (o : ∀ n, κ n),
    (∀ n, e n (o n) = 0) → (∀ n i, 0 ≤ e n i) →
    (∀ n i, A n (b n i) = (e n i : ℂ) • b n i) →
    ∀ (E : ℕ → ℝ) (ε α C : ℝ), (∀ n, 0 < E n) → Tendsto E atTop atTop →
    0 < ε → ε < 1 → 0 < α → 0 < C →
    (∀ p : ℝ, threshold ε ≤ p → p < 1 →
      Tendsto (fun n => Real.log (countBelow (e n) (E n / p)) / (E n / p) ^ α) atTop (𝓝 C)) →
    ∃ m : ℕ → ℕ, (∀ n, IsLeast (feasible (A n) (E n) ε) (m n)) ∧
      Tendsto (fun n => (Real.log (m n) / Real.log 2) / (E n / threshold ε) ^ α)
        atTop (𝓝 (C / Real.log 2))

private lemma rescaled_count {E : ℕ → ℝ} {D : ℕ → ℕ} {p q α C : ℝ}
    (hE : ∀ n, 0 < E n) (hp : 0 < p) (hq : 0 < q)
    (hl : Tendsto (fun n => Real.log (D n) / (E n / p) ^ α) atTop (𝓝 C)) :
    Tendsto (fun n => Real.log (D n) / (E n / q) ^ α) atTop (𝓝 (C * (q / p) ^ α)) := by
  refine (hl.mul_const ((q / p) ^ α)).congr (fun n => ?_)
  rw [Real.div_rpow (hE n).le hp.le, Real.div_rpow hq.le hp.le, Real.div_rpow (hE n).le hq.le]
  have h : p ^ α ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  simp only [div_eq_mul_inv]
  field_simp

private lemma register_limit (D : ℝ → ℕ → ℕ) (E : ℕ → ℝ) (m : ℕ → ℕ)
    (q α C : ℝ) (hE : ∀ n, 0 < E n) (htop : Tendsto E atTop atTop)
    (hq : 0 < q) (hq1 : q < 1) (ha : 0 < α) (hC : 0 < C)
    (hl : ∀ p : ℝ, q ≤ p → p < 1 →
      Tendsto (fun n => Real.log (D p n) / (E n / p) ^ α) atTop (𝓝 C))
    (hu : ∀ n, m n ≤ D q n)
    (hb : ∀ p : ℝ, q < p → p < 1 → ∃ c : ℝ, 0 < c ∧
      ∀ n, ((D p n - 1 : ℕ) : ℝ) * c ≤ m n) :
    Tendsto (fun n => Real.log (m n) / (E n / q) ^ α) atTop (𝓝 C) := by
  have hpos (n) : 0 < (E n / q) ^ α := Real.rpow_pos_of_pos (div_pos (hE n) hq) _
  have hg : Tendsto (fun n => (E n / q) ^ α) atTop atTop :=
    (tendsto_rpow_atTop ha).comp (htop.atTop_div_const hq)
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro l hlC
    have hc : ContinuousAt (fun p : ℝ => C * (q / p) ^ α) q :=
      continuousAt_const.mul ((continuousAt_const.div continuousAt_id hq.ne').rpow_const (.inr ha.le))
    have ht : Tendsto (fun p : ℝ => C * (q / p) ^ α) (𝓝[>] q) (𝓝 C) := by
      simpa [div_self hq.ne'] using (hc.continuousWithinAt (s := Set.Ioi q)).tendsto
    obtain ⟨p, ⟨hqp, hp1⟩, hpl⟩ :=
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hq1)).and (ht.eventually_const_lt hlC)).exists
    have hp := hq.trans hqp
    obtain ⟨c, hc0, hbound⟩ := hb p hqp hp1
    have hd := rescaled_count hE hp hq (hl p hqp.le hp1)
    have hlim := hd.add (hg.const_div_atTop (Real.log (c / 2)))
    rw [add_zero] at hlim
    have hCp : 0 < C * (q / p) ^ α := by positivity
    filter_upwards [hlim.eventually_const_lt hpl, hd.eventually_const_lt hCp] with n hn hn'
    have hlog : 0 < Real.log (D p n) := (div_pos_iff_of_pos_right (hpos n)).mp hn'
    have hd1 := (Real.log_pos_iff (Nat.cast_nonneg _)).mp hlog
    have hdn : 1 < D p n := by exact_mod_cast hd1
    have hm : (D p n : ℝ) * (c / 2) ≤ m n := by
      refine le_trans ?_ (hbound n)
      rw [Nat.cast_sub hdn.le, Nat.cast_one]
      have h2 : (2 : ℝ) ≤ D p n := by exact_mod_cast hdn
      nlinarith
    refine hn.trans_le ?_
    rw [← add_div, ← Real.log_mul (by linarith : (D p n : ℝ) ≠ 0) (by positivity)]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hm) (hpos n).le
  · intro u hCu
    filter_upwards [(hl q le_rfl hq1).eventually_lt_const hCu] with n hn
    by_cases hz : m n = 0
    · simpa [hz] using hC.trans hCu
    refine lt_of_le_of_lt ?_ hn
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hu n)) (hpos n).le

theorem register_growth : RegisterGrowth := by
  classical
  intro H _ _ _ κ _ b A e o ho he hA E ε α C hE ht hε hε1 ha hC hl
  obtain ⟨hq, hq1, _⟩ := threshold_spec hε hε1
  let D := fun p n => countBelow (e n) (E n / p)
  let m := fun n => sInf (feasible (A n) (E n) ε)
  have hs (n) := spectral_register (b n) (A n) (e n) (o n) (ho n) (he n) (hA n)
    (E n) ε (hE n) hε hε1
  have hu (n) : D (threshold ε) n ∈ feasible (A n) (E n) ε := (hs n).1
  have hm (n) : IsLeast (feasible (A n) (E n) ε) (m n) :=
    ⟨Nat.sInf_mem ⟨_, hu n⟩, fun _ h => Nat.sInf_le h⟩
  refine ⟨m, hm, ?_⟩
  have hb (p : ℝ) (hp : threshold ε < p) (hp1 : p < 1) :
      ∃ c : ℝ, 0 < c ∧ ∀ n, ((D p n - 1 : ℕ) : ℝ) * c ≤ m n := by
    have hpos := hq.trans hp
    have hd := sub_pos.mpr (above_threshold hε hε1 hp hp1)
    refine ⟨((loss p - ε) / (p + Real.sqrt (p * (1 - p)))) ^ 2, by positivity, ?_⟩
    intro n
    obtain ⟨ι, hi, K, hr, hacc⟩ := (hm n).1
    exact (hs n).2 K hr hacc p hp hp1
  have h := register_limit D E m (threshold ε) α C hE ht hq hq1 ha hC hl
    (fun n => (hm n).2 (hu n)) hb
  exact (h.div_const (Real.log 2)).congr fun n => div_right_comm _ _ _

end Digitization.Capacity
