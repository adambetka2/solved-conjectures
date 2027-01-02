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

def SmallErrorGrowth : Prop :=
  ∀ (H : ℕ → Type) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    [∀ n, FiniteDimensional ℂ (H n)] (κ : ℕ → Type) [∀ n, Fintype (κ n)]
    (b : ∀ n, OrthonormalBasis (κ n) ℂ (H n)) (A : ∀ n, H n →ₗ[ℂ] H n)
    (e : ∀ n, κ n → ℝ) (o : ∀ n, κ n),
    (∀ n, e n (o n) = 0) → (∀ n i, 0 ≤ e n i) →
    (∀ n i, A n (b n i) = (e n i : ℂ) • b n i) →
    ∀ (E ε : ℕ → ℝ) (α : ℝ), (∀ n, 0 < E n) → (∀ n, 0 < ε n) →
    (∀ n, ε n < 1) → Tendsto ε atTop (𝓝 0) →
    let L := fun (c : ℝ) (n : ℕ) => Real.log (countBelow (e n) (c * (E n / ε n ^ 2)))
    Tendsto (L 1) atTop atTop →
    (∀ c : ℝ, 0 < c → Tendsto (fun n => L c n / L 1 n) atTop (𝓝 (c ^ α))) →
    ∃ m : ℕ → ℕ, (∀ n, IsLeast (feasible (A n) (E n) (ε n)) (m n)) ∧
      Tendsto (fun n => Real.log (m n) / L 1 n) atTop (𝓝 1)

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

private lemma tail_factor {ε c k : ℝ} (he : 0 < ε) (hc : 0 < c) (hk : 0 < k)
    (hk1 : k < 1) (h : c < k^2 * (1 - ε^2 / c)) :
    (1-k)^2 ≤ (max 0 (1 - ε / Real.sqrt (ε^2/c * (1 - ε^2/c))))^2 := by
  have hp := div_pos (pow_pos he 2) hc
  have hu : 0 < 1 - ε^2 / c := pos_of_mul_pos_right (hc.trans h) (sq_nonneg _)
  have hs := Real.sqrt_pos.mpr (mul_pos hp hu)
  apply pow_le_pow_left₀ (sub_nonneg.mpr hk1.le) _ 2
  apply le_max_of_le_right
  apply sub_le_sub_left
  apply (div_le_iff₀ hs).mpr
  apply le_of_sq_le_sq _ (mul_nonneg hk.le hs.le)
  rw [mul_pow, Real.sq_sqrt (mul_pos hp hu).le]
  have hw := mul_le_mul_of_nonneg_left h.le hp.le
  rw [div_mul_cancel₀ _ hc.ne'] at hw
  linarith

theorem small_error_growth : SmallErrorGrowth := by
  classical
  intro H _ _ _ κ _ b A e o ho he hA E ε α hE hε hε1 ht L hg hl
  let m := fun n => sInf (feasible (A n) (E n) (ε n))
  have hu (n) : countBelow (e n) (E n / threshold (ε n)) ∈ feasible (A n) (E n) (ε n) :=
    (spectral_register (b n) (A n) (e n) (o n) (ho n) (he n) (hA n)
      (E n) (ε n) (hE n) (hε n) (hε1 n)).1
  have hm (n) : IsLeast (feasible (A n) (E n) (ε n)) (m n) :=
    ⟨Nat.sInf_mem ⟨_, hu n⟩, fun _ h => Nat.sInf_le h⟩
  refine ⟨m, hm, ?_⟩
  have hc : ContinuousAt (fun c : ℝ => c ^ α) 1 :=
    continuousAt_id.rpow_const (.inl one_ne_zero)
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro l hl1
    have hc' : Tendsto (fun c : ℝ => c ^ α) (𝓝[<] 1) (𝓝 1) := by
      simpa using (hc.continuousWithinAt (s := Set.Iio 1)).tendsto
    obtain ⟨c, ⟨hc0, hc1⟩, hcl⟩ :=
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).and (hc'.eventually_const_lt hl1)).exists
    let k := Real.sqrt ((1+c)/2)
    have hk : 0 < k := Real.sqrt_pos.mpr (by linarith)
    have hk2 : k^2 = (1+c)/2 := Real.sq_sqrt (by linarith)
    have hk1 : k < 1 := by nlinarith
    have hp : Tendsto (fun n => ε n ^ 2 / c) atTop (𝓝 0) := by
      simpa using (ht.pow 2).div_const c
    have hw : Tendsto (fun n => k^2 * (1 - ε n ^ 2 / c)) atTop (𝓝 (k^2)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hp).const_mul (k^2)
    have hlim := (hl c hc0).add (hg.const_div_atTop (Real.log ((1-k)^2/2)))
    rw [add_zero] at hlim
    filter_upwards [hg.eventually (eventually_gt_atTop 0), hlim.eventually_const_lt hcl,
      (hl c hc0).eventually_const_lt (Real.rpow_pos_of_pos hc0 α),
      hp.eventually_lt_const zero_lt_one, hw.eventually_const_lt (show c < k^2 by linarith)]
      with n hpos hn hlog hp1 hkn
    let D := countBelow (e n) (c * (E n / ε n ^ 2))
    have hd : (1 : ℝ) < D := (Real.log_pos_iff (Nat.cast_nonneg _)).mp
      ((div_pos_iff_of_pos_right hpos).mp hlog)
    obtain ⟨ι, hi, K, hr, hacc⟩ := (hm n).1
    have hb := coherent_tail (b n) (A n) (e n) (o n) (ho n) (hA n) K (E n) (ε n)
      (ε n ^ 2 / c) (hE n).le (hε n).le (div_pos (pow_pos (hε n) 2) hc0) hp1 hr hacc
    rw [div_div_eq_mul_div, mul_comm (E n) c, mul_div_assoc] at hb
    have hm' : (D : ℝ) * ((1-k)^2/2) ≤ m n := by
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left
        (tail_factor (hε n) hc0 hk hk1 hkn) (Nat.cast_nonneg _)).trans hb)
      have hd' : 1 < D := by exact_mod_cast hd
      change _ ≤ ((D - 1 : ℕ) : ℝ) * _
      rw [Nat.cast_sub hd'.le, Nat.cast_one]
      have h2 : (2 : ℝ) ≤ D := by exact_mod_cast hd'
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (1-k))]
    refine hn.trans_le ?_
    have hdk : 0 < (D : ℝ) := by linarith
    have hpk : 0 < 1-k := by linarith
    change Real.log D / L 1 n + _ ≤ _
    rw [← add_div, ← Real.log_mul hdk.ne' (by positivity)]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hm') hpos.le
  · intro u hu1
    have hc' : Tendsto (fun c : ℝ => c ^ α) (𝓝[>] 1) (𝓝 1) := by
      simpa using (hc.continuousWithinAt (s := Set.Ioi 1)).tendsto
    obtain ⟨c, h1c, hcu⟩ :=
      ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hc'.eventually_lt_const hu1)).exists
    change 1 < c at h1c
    have hc0 := zero_lt_one.trans h1c
    have ht' : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hε⟩
    have hth : Tendsto (fun n => threshold (ε n) / ε n ^ 2) atTop (𝓝 1) :=
      (show Tendsto _ _ _ from threshold_limit).comp ht'
    filter_upwards [hg.eventually (eventually_gt_atTop 0),
      (hl c hc0).eventually_lt_const hcu,
      hth.eventually_const_lt ((div_lt_iff₀ hc0).mpr (by simpa using h1c) : 1 / c < 1)]
      with n hpos hn hthn
    by_cases hz : m n = 0
    · simpa [hz] using zero_lt_one.trans hu1
    have hcut : E n / threshold (ε n) ≤ c * (E n / ε n ^ 2) := by
      have ht0 := (threshold_spec (hε n) (hε1 n)).1
      have hd := (div_lt_div_iff₀ hc0 (pow_pos (hε n) 2)).mp hthn
      rw [← mul_div_assoc]
      exact (div_le_div_iff₀ ht0 (pow_pos (hε n) 2)).mpr
        (by linarith [mul_lt_mul_of_pos_left hd (hE n)])
    have hm' : m n ≤ countBelow (e n) (c * (E n / ε n ^ 2)) := by
      refine ((hm n).2 (hu n)).trans (Finset.card_le_card ?_)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hcut⟩
    refine lt_of_le_of_lt ?_ hn
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hm')) hpos.le

end Digitization.Capacity
