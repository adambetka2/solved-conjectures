module

public import Gromov.CurvedNonlinear.Tools.SeriesDisc

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPowerSeries IsLocalRing Filter
open scoped Classical Topology

variable {ι K : Type} [NormedField K] [IsUltrametricDist K]

lemma disc_dvd {a b : disc K} (h : ‖b‖ ≤ ‖a‖) : a ∣ b := by
  by_cases ha : a = 0
  · rw [ha,norm_zero,norm_le_zero_iff] at h
    rw [h];exact dvd_zero _
  have hn : (a : K) ≠ 0 := Subtype.coe_ne_coe.mpr ha
  have he : (b:K) / a ∈ disc K := by
    rw [disc_mem,norm_div,div_le_one (norm_pos_iff.mpr hn)]
    exact h
  exact ⟨⟨_,he⟩,Subtype.ext (mul_div_cancel₀ _ hn).symm⟩

lemma series_dvd {f : discSeries ι K} {c : disc K} (hc : c ≠ 0)
    (h : ∀ a, ‖seriesCoeff f a‖ ≤ ‖c‖) : constDisc ι c ∣ f := by
  choose b hb using fun a => disc_dvd (h a)
  have he (r : ℝ) (hr : 0 < r) : ∀ᶠ a in cofinite, ‖b a‖ < r := by
    have hh := norm_pos_iff.mpr hc
    filter_upwards [coeff_small f (mul_pos hh hr)] with a ha
    rwa [hb,disc_norm_mul,mul_lt_mul_iff_right₀ hh] at ha
  obtain ⟨g,hg⟩ := make_series b he
  exact ⟨g,series_ext fun a => by rw [series_coeff_scale,hg,hb]⟩

lemma series_peak {f : discSeries ι K} (hf : f ≠ 0) :
    ∃ a, seriesCoeff f a ≠ 0 ∧ ∀ b, ‖seriesCoeff f b‖ ≤ ‖seriesCoeff f a‖ := by
  obtain ⟨i,hi⟩ : ∃ i, seriesCoeff f i ≠ 0 := by
    by_contra! h
    exact hf (series_ext h)
  let S := (eventually_cofinite.mp (coeff_small f (norm_pos_iff.mpr hi))).toFinset
  have hh (j) : j ∈ S ↔ ‖seriesCoeff f i‖ ≤ ‖seriesCoeff f j‖ := by
    simp [S]
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image S (fun j => ‖seriesCoeff f j‖)
    ⟨i,(hh i).mpr le_rfl⟩
  refine ⟨a,norm_pos_iff.mp ((norm_pos_iff.mpr hi).trans_le ((hh _).mp ha)),fun b => ?_⟩
  by_cases h : b ∈ S
  · exact hm b h
  exact (not_le.mp (mt (hh b).mpr h)).le.trans ((hh _).mp ha)

lemma series_normalize {f : discSeries ι K} (hf : f ≠ 0) :
    ∃ (c : disc K) (g : discSeries ι K), c ≠ 0 ∧ f = constDisc ι c * g ∧
      ∃ i, seriesCoeff g i = 1 := by
  obtain ⟨i,hi,he⟩ := series_peak hf
  obtain ⟨g,hg⟩ := series_dvd hi he
  refine ⟨_,g,hi,hg,i,mul_left_cancel₀ hi ?_⟩
  rw [← series_coeff_scale,← hg,mul_one]

def discPoly : MvPolynomial ι (disc K) →+* discSeries ι K := MvPolynomial.toRestricted 1

lemma poly_approx (f : discSeries ι K) {c : disc K} (hc : c ≠ 0) :
    ∃ P : MvPolynomial ι (disc K), constDisc ι c ∣ f - discPoly P := by
  let S := (eventually_cofinite.mp (coeff_small f (norm_pos_iff.mpr hc))).toFinset
  let P := ∑ a ∈ S, MvPolynomial.monomial a (seriesCoeff f a)
  refine ⟨P,series_dvd hc fun a => ?_⟩
  have hh : seriesCoeff (f - discPoly P) a = seriesCoeff f a - P.coeff a := by
    change coeff a (f.val - (P : MvPowerSeries ι (disc K))) = _
    rw [map_sub,MvPolynomial.coeff_coe];rfl
  rw [hh]
  by_cases ha : a ∈ S
  · simp [P,MvPolynomial.coeff_monomial,ha]
  simp only [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,Finset.sum_ite_eq,
    ha,ite_false,sub_zero]
  have hw : ¬¬‖seriesCoeff f a‖ < ‖c‖ := by simpa only [S, Set.Finite.mem_toFinset,Set.mem_ofPred] using ha
  exact (not_not.mp hw).le

lemma series_coeff_poly (P : MvPolynomial ι (disc K)) (a) :
    seriesCoeff (discPoly P) a = P.coeff a := rfl

lemma poly_divide {P : MvPolynomial ι (disc K)} {c : disc K}
    (h : constDisc ι c ∣ discPoly P) : MvPolynomial.C c ∣ P := by
  obtain ⟨f,hf⟩ := h
  let Q := ∑ a ∈ P.support, MvPolynomial.monomial a (seriesCoeff f a)
  refine ⟨Q,?_⟩
  ext a
  rw [MvPolynomial.coeff_C_mul]
  by_cases ha : a ∈ P.support
  · have hh := congrArg (fun g => seriesCoeff g a) hf
    simp only [series_coeff_poly,series_coeff_scale] at hh
    simp [Q,MvPolynomial.coeff_monomial,ha,hh]
  simp [Q,MvPolynomial.coeff_monomial,ha,MvPolynomial.notMem_support_iff.mp ha]

lemma discPoly_C (c : disc K) :
    discPoly (MvPolynomial.C c) = constDisc ι c := MvPolynomial.toRestricted_C _ _

def axis (K : Type) [NormedField K] [IsUltrametricDist K] (i : ι) : discSeries ι K :=
  Restricted.X _ 1 i

lemma discPoly_X (i : ι) : discPoly (MvPolynomial.X i) = axis K i :=
  MvPolynomial.toRestricted_X _ _

lemma discPoly_eq : discPoly (ι := ι) (K := K) =
    MvPolynomial.eval₂Hom (constDisc ι) (axis K) := by
  apply MvPolynomial.ringHom_ext
  · intro x; rw [MvPolynomial.eval₂Hom_C,discPoly_C]
  intro i; rw [MvPolynomial.eval₂Hom_X',discPoly_X]

lemma series_expand {c : disc K} (hc : c ≠ 0) (f : discSeries ι K) :
    ∃ (P : ℕ → MvPolynomial ι (disc K)) (g : ℕ → discSeries ι K),
      g 0 = f ∧ ∀ n, g n = discPoly (P n) + constDisc ι c * g (n+1) := by
  choose p q he using fun x : discSeries ι K => poly_approx x hc
  refine ⟨fun n => p (q^[n] f),fun n => q^[n] f,rfl,fun n => ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply',← he,add_sub_cancel]

lemma series_approximation {A : Type} [CommRing A] (C : disc K →+* A)
    (b : ι → A) {c : disc K} {u : ℕ → A} {P : ℕ → MvPolynomial ι (disc K)}
    (h : ∀ i, u i = MvPolynomial.eval₂Hom C b (P i) + C c * u (i+1)) (n : ℕ) :
    u 0 - MvPolynomial.eval₂Hom C b
      (∑ i ∈ Finset.range n, MvPolynomial.C c ^ i * P i) = (C c)^n * u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,map_add,← sub_sub,ih,map_mul,map_pow,MvPolynomial.eval₂Hom_C]
    rw [h n,mul_add,add_sub_cancel_left,pow_succ,mul_assoc]

end Gromov.CurvedNonlinear.Characteristic.Simple
end
