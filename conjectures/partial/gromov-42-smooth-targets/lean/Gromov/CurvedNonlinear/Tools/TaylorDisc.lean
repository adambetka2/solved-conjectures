module

public import Gromov.CurvedNonlinear.Tools.DiscDifferential
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Data.Finsupp.Weight

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPowerSeries IsLocalRing Filter
open scoped Classical Topology

variable {ι K : Type} [NormedField K] [IsUltrametricDist K]
variable {R : Type} [CommRing R] [Algebra ℚ R] [Fintype ι]
    {D : ι → Derivation ℚ R R} {p : R →+* K} {c : disc K}

omit [Fintype ι] in
lemma scale_coeff {A : Type} [CommRing A] (c : A) (f : MvPowerSeries ι A) (a : ι →₀ ℕ) :
    coeff a (rescale (fun _ => c) f) = c ^ a.degree * coeff a f := by
  rw [coeff_rescale,Finsupp.degree_apply,Finsupp.prod,Finset.prod_pow_eq_pow_sum]

lemma rescale_restricted (hs : ‖c‖ < 1) (f : MvPowerSeries ι (disc K)) :
    IsRestricted 1 (rescale (fun _ => c) f) := by
  apply restricted_one.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε hs
  have hh : ∀ᶠ a : ι →₀ ℕ in cofinite, n ≤ a.degree :=
    eventually_cofinite.mpr ((Finsupp.finite_of_degree_lt n).subset fun _ h => not_le.mp h)
  filter_upwards [hh] with a ha
  rw [Real.dist_eq,sub_zero,abs_norm,scale_coeff,disc_norm_mul,disc_norm_pow]
  exact ((mul_le_of_le_one_right (by positivity) (disc_le _)).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hs.le ha)).trans_lt hn

def discFormal : discSeries ι K →+* MvPowerSeries ι K :=
  (MvPowerSeries.map (disc K).toSubring.subtype).comp (IsRestricted.subring 1).subtype

omit [Fintype ι] in
lemma discFormal_coeff (f : discSeries ι K) (a) :
    coeff a (discFormal f) = seriesCoeff f a := rfl

omit [Fintype ι] in
lemma discFormal_injective : Function.Injective (discFormal (ι := ι) (K := K)) :=
  fun _ _ h => series_ext fun a => Subtype.ext (congrArg (coeff a) h)

omit [Fintype ι] in
lemma discFormal_deriv (i : ι) (f : discSeries ι K) :
    discFormal (discDeriv i f) = pderiv i (discFormal f) := by
  ext a
  change (disc K).toSubring.subtype (coeff a (pderiv i f.val)) = _
  rw [coeff_pderiv,coeff_pderiv,map_mul,map_add,map_natCast,map_one];rfl

omit [Fintype ι] in
lemma discFormal_const (c : disc K) :
    discFormal (constDisc ι c) = MvPowerSeries.C (c : K) := by
  change MvPowerSeries.map (disc K).toSubring.subtype (MvPowerSeries.C c) = _
  rw [map_C];rfl

omit [Fintype ι] in
lemma rescale_deriv {A : Type} [CommRing A] (c : A) (i : ι) (f : MvPowerSeries ι A) :
    pderiv i (rescale (fun _ => c) f) =
      MvPowerSeries.C c * rescale (fun _ => c) (pderiv i f) := by
  ext a
  rw [coeff_pderiv,scale_coeff,coeff_C_mul,scale_coeff,coeff_pderiv,map_add,Finsupp.degree_single,
    pow_succ',mul_assoc,mul_assoc]

variable [CharZero K]

omit [IsUltrametricDist K] in
lemma rational_taylor (hd : Commutes D) (p : R →+* K) (f : R) (a : ι →₀ ℕ) :
    coeff a (Slice.taylor hd p f) =
      p (Slice.iter D a f * algebraMap ℚ R (Slice.fact a : ℚ)⁻¹) := by
  rw [Slice.coeff_taylor,map_mul,← RingHom.comp_apply,
    RingHom.ext_rat (p.comp (algebraMap ℚ R)) (algebraMap ℚ K),map_inv₀,map_natCast,div_eq_mul_inv]

def onDisc (hd : Commutes D) (p : R →+* K) (c : disc K)
    (u : R →+* discSeries ι K) :=
  ∀ f, discFormal (u f) = rescale (fun _ => (c:K)) (Slice.taylor hd p f)

variable {hd : Commutes D} {u : R →+* discSeries ι K}

theorem disc_taylor (hd : Commutes D) (hp : ∀ a, p a ∈ disc K) (hs : ‖c‖ < 1) :
    ∃ u, onDisc hd p c u := by
  let e := (MvPowerSeries.rescale fun _ : ι => (c:K)).comp (Slice.taylor hd p)
  have he (f) : ∃ U : discSeries ι K, discFormal U = e f := by
    let Y := Slice.taylor hd p f
    have hh (a) : coeff a Y ∈ (disc K).toSubring := by
      unfold Y
      rw [rational_taylor]; exact hp _
    let B : MvPowerSeries ι (disc K) := Y.toSubring _ hh
    refine ⟨⟨_,rescale_restricted hs B⟩,?_⟩
    ext a
    change (disc K).subtype (coeff a (rescale (fun _ => c) B)) =
      coeff a (rescale (fun _ => (c:K)) Y)
    rw [scale_coeff,scale_coeff,map_mul,map_pow];rfl
  choose v hv using he
  exact ⟨{ toFun := v
           map_one' := discFormal_injective (by rw [hv,map_one,map_one])
           map_zero' := discFormal_injective (by rw [hv,map_zero,map_zero])
           map_add' := fun a b => discFormal_injective (by rw [hv,map_add,map_add,hv,hv])
           map_mul' := fun a b => discFormal_injective (by rw [hv,map_mul,map_mul,hv,hv]) },hv⟩

lemma onDisc.diff (h : onDisc hd p c u) (f : R) (i : ι) :
    discDeriv i (u f) = constDisc ι c * u (D i f) := by
  apply discFormal_injective
  rw [discFormal_deriv,h,map_mul,discFormal_const,h,rescale_deriv,Slice.taylor_shift]

lemma onDisc.coeff (h : onDisc hd p c u) (f : R) (a : ι →₀ ℕ) :
    (seriesCoeff (u f) a : K) = (c:K)^a.degree * p
      (Slice.iter D a f * algebraMap ℚ R (Slice.fact a : ℚ)⁻¹) := by
  rw [← discFormal_coeff,h,scale_coeff,rational_taylor]

lemma onDisc.center (h : onDisc hd p c u) (f : R) :
    constantCoeff (discFormal (u f)) = p f := by
  rw [h,← coeff_zero_eq_constantCoeff_apply,scale_coeff,map_zero,pow_zero,one_mul,
    coeff_zero_eq_constantCoeff_apply,Slice.taylor_const]

lemma onDisc.perturb (h : onDisc hd p c u) (hc : c ≠ 0) (f : R) {a : disc K} (ha : p f = a) :
    constDisc ι c ∣ u f - constDisc ι a := by
  refine series_dvd hc fun b => ?_
  change ‖(seriesCoeff (u f - constDisc ι a) b : K)‖ ≤ ‖(c:K)‖
  rw [← discFormal_coeff,map_sub,discFormal_const,map_sub]
  by_cases hb : b = 0
  · rw [hb,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,h.center,
      constantCoeff_C,ha,sub_self,norm_zero]
    exact norm_nonneg _
  rw [MvPowerSeries.coeff_C,ite_eq_right hb,sub_zero,h,scale_coeff,norm_mul,norm_pow]
  have hp (x : R) : ‖p x‖ ≤ 1 := by
    rw [← h.center,← coeff_zero_eq_constantCoeff_apply,discFormal_coeff]
    exact disc_le _
  rw [rational_taylor]
  exact (mul_le_of_le_one_right (by positivity) (hp _)).trans
    (pow_le_of_le_one (norm_nonneg _) (disc_le _) ((Finsupp.degree_eq_zero_iff b).not.mpr hb))

end Gromov.CurvedNonlinear.Characteristic.Simple
end
