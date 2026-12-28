module

public import Gromov.CurvedNonlinear.Tools.SimpleSystem
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.MvPowerSeries.Restricted
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.RingTheory.NoetherNormalization

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPowerSeries IsLocalRing Filter
open scoped Classical Topology

variable {ι K : Type} [NormedField K] [IsUltrametricDist K]

abbrev disc (K : Type) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  (NormedField.valuation (K := K)).valuationSubring

abbrev discSeries (ι K : Type) [NormedField K] [IsUltrametricDist K] :=
  Restricted (disc K) (1 : ι → ℝ)

def seriesCoeff (f : discSeries ι K) (a : ι →₀ ℕ) := coeff a f.val

lemma disc_mem {x : K} : x ∈ disc K ↔ ‖x‖ ≤ 1 := Iff.rfl

lemma disc_le (x : disc K) : ‖x‖ ≤ 1 := disc_mem.mp x.property

lemma disc_small (x : disc K) : residue (disc K) x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_eq_zero_iff,(disc K).valuation_lt_one_iff]
  have h := NormedField.valuation.isEquiv_valuation_valuationSubring (K := K)
  rw [← map_one (disc K).valuation,← h.lt_iff_lt,map_one]
  rfl

lemma disc_norm_mul (x y : disc K) : ‖x*y‖ = ‖x‖ * ‖y‖ := norm_mul (x:K) (y:K)
lemma disc_norm_pow (x : disc K) (m : ℕ) : ‖x^m‖ = ‖x‖^m := norm_pow (x:K) m

lemma restricted_one {f : MvPowerSeries ι (disc K)} :
    IsRestricted (1 : ι → ℝ) f ↔ Tendsto (fun a => ‖coeff a f‖) cofinite (𝓝 0) := by
  simp [IsRestricted,Finsupp.prod]

lemma coeff_small (f : discSeries ι K) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a in cofinite, ‖seriesCoeff f a‖ < r :=
  (restricted_one.mp f.property).eventually (gt_mem_nhds hr)

lemma series_ext {f g : discSeries ι K} (h : ∀ a, seriesCoeff f a = seriesCoeff g a) : f = g := by
  apply Subtype.ext
  exact MvPowerSeries.ext h

lemma disc_complete [CompleteSpace K] : CompleteSpace (disc K) := by
  change CompleteSpace (↥(disc K : Set K))
  exact completeSpace_coe_iff_isComplete.mpr (show IsClosed (disc K : Set K) from
    show IsClosed {x : K | ‖x‖ ≤ 1} from isClosed_le continuous_norm continuous_const).isComplete

lemma make_series (b : (ι →₀ ℕ) → disc K) (h : ∀ r : ℝ, 0 < r →
    ∀ᶠ a in cofinite, ‖b a‖ < r) : ∃ f : discSeries ι K, ∀ a, seriesCoeff f a = b a := by
  refine ⟨⟨b,restricted_one.mpr ?_⟩,fun _ => rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h ε hε] with a ha
  rw [Real.dist_eq,sub_zero,abs_norm]
  exact ha

lemma disc_series_sum {c : disc K} (hc : ‖c‖ < 1) (u : ℕ → discSeries ι K) :
    ∃ f : discSeries ι K, ∀ a, seriesCoeff f a = ∑' i, c^i * seriesCoeff (u i) a := by
  apply make_series
  intro r hr
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hr) hc
  have hh : ∀ᶠ a in cofinite, ∀ i ∈ Finset.range n, ‖seriesCoeff (u i) a‖ < r/2 :=
    (eventually_all_finite (Finset.range n).finite_toSet).mpr fun i _ =>
      coeff_small _ (half_pos hr)
  filter_upwards [hh] with a ha
  apply lt_of_le_of_lt _ (half_lt_self hr)
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro i
  rw [disc_norm_mul,disc_norm_pow]
  by_cases hi : i < n
  · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc.le)).trans
      (ha i (Finset.mem_range.mpr hi)).le
  exact (mul_le_of_le_one_right (by positivity) (disc_le _)).trans
    ((pow_le_pow_of_le_one (norm_nonneg _) hc.le (le_of_not_gt hi)).trans hn.le)

def constDisc (ι : Type) : disc K →+* discSeries ι K := Restricted.C 1

theorem series_rec [CompleteSpace K] {c : disc K} (hc : ‖c‖ < 1) (u : ℕ → discSeries ι K) :
    ∃ g : ℕ → discSeries ι K, ∀ i, g i = u i + constDisc ι c * g (i+1) := by
  let _ : CompleteSpace (disc K) := disc_complete
  choose g hg using fun i => disc_series_sum hc (fun j => u (i+j))
  have hs (i : ℕ) (a : ι →₀ ℕ) : Summable (fun j : ℕ => c^j * seriesCoeff (u (i+j)) a) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg c) hc) fun j => ?_
    rw [disc_norm_mul,disc_norm_pow]
    exact mul_le_of_le_one_right (by positivity) (disc_le _)
  refine ⟨g,fun i => series_ext fun a => ?_⟩
  change seriesCoeff (g i) a = coeff a ((u i).val + MvPowerSeries.C c * (g (i+1)).val)
  rw [map_add,coeff_C_mul,hg]
  change _ = seriesCoeff (u i) a + c * seriesCoeff (g (i+1)) a
  rw [hg,(hs i a).tsum_eq_zero_add,← (hs (i+1) a).tsum_mul_left]
  rw [pow_zero,one_mul,add_zero]
  congr 1
  apply tsum_congr
  intro j
  rw [pow_succ',mul_assoc,show i + (j+1) = i+1+j by omega]

lemma series_coeff_scale (c : disc K) (f : discSeries ι K) (a) :
    seriesCoeff (constDisc ι c * f) a = c * seriesCoeff f a := coeff_C_mul _ _ _

lemma series_separated {c : disc K} (hc : ‖c‖ < 1)
    {f : discSeries ι K} (h : ∀ n : ℕ, (constDisc ι c)^n ∣ f) : f = 0 := by
  apply series_ext
  intro a
  change seriesCoeff f a = 0
  by_contra hn
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hn) hc
  obtain ⟨g,hg⟩ := h k
  rw [hg,← map_pow,series_coeff_scale,disc_norm_mul,disc_norm_pow] at hk
  exact hk.not_ge (mul_le_of_le_one_right (by positivity) (disc_le _))

lemma series_zero_tail {c : disc K} (hc : ‖c‖ < 1)
    (u : ℕ → discSeries ι K) (h : ∀ n, u n = constDisc ι c * u (n+1)) :
    u 0 = 0 := by
  apply series_separated hc
  intro n
  refine ⟨u n,?_⟩
  induction n with
  | zero => rw [pow_zero,one_mul]
  | succ n ih => rw [ih,h n,pow_succ,mul_assoc]

lemma series_unit [CompleteSpace K] {c : disc K} (hc : ‖c‖ < 1) (f : discSeries ι K) :
    IsUnit (1 - constDisc ι c * f) := by
  obtain ⟨g,hg⟩ := series_rec hc (fun i => f^i)
  have he : g 1 = f * g 0 := by
    apply sub_eq_zero.mp
    refine series_zero_tail hc (fun n => g (n+1) - f * g n) ?_
    intro n
    conv_lhs => rw [hg (n+1),hg n,pow_succ]
    ring
  refine isUnit_iff_exists_inv.mpr ⟨g 0,?_⟩
  have hh := hg 0
  rw [he,pow_zero] at hh
  linear_combination hh

end Gromov.CurvedNonlinear.Characteristic.Simple
end
