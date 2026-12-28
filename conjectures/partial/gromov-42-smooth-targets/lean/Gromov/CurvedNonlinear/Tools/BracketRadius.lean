module

public import Gromov.CurvedNonlinear.Tools.BracketNorm

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open MvPowerSeries IsLocalRing Filter
open scoped Classical Topology

variable {ι K : Type} [NormedField K] [IsUltrametricDist K]
variable {R : Type} [CommRing R] [Algebra ℚ R] [Fintype ι]
    {D : ι → Derivation ℚ R R} {p : R →+* K} {c : disc K}
variable {Q : Ideal R} {b : ι → R} {h : R} {u : R →+* discSeries ι K}
    {L : Type} [Field L] {ψ : discSeries ι K →+* L}
variable {κ : Type} [Fintype κ] {l r : κ → ι} {W : ValuationSubring L}
    {P : Ideal R} {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

structure bracketRadius (D : ι → Derivation ℚ R R) (l r : κ → ι) (Q P : Ideal R)
    (v : Valuation R Γ) (t : Γ) : Prop where
  positive : 0 < t
  small : t < 1
  bounded : ∀ a, v a ≤ 1
  external : ∀ a, a ∉ P → v a = 1
  kernel : Q ≤ v.supp
  bracket : ∀ f g, t * v (skew D l r f g) ≤ max (v f) (v g)

omit [Fintype ι] [Fintype κ] in
lemma unit_constant (hv : ∀ f, ψ f ∈ W) {a : disc K} (ha : ‖a‖ = 1) :
    W.valuation (ψ (constDisc ι a)) = 1 := by
  let e := (ψ.codRestrict W.toSubring hv).comp (constDisc ι)
  have he : IsUnit a := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(a:K)⁻¹,?_⟩,?_⟩
    · rw [disc_mem,norm_inv,show ‖(a:K)‖ = 1 from ha,inv_one]
    exact Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.mp
      (show ‖(a:K)‖ ≠ 0 from ha ▸ one_ne_zero)))
  exact (W.valuation_eq_one_iff _).mp (he.map e)

variable [CharZero K] {hd : Commutes D}

omit [Fintype κ] in
lemma external_unit (h : onDisc hd p c u) (hp : ∀ x, p x ∈ disc K)
    (hc : c ≠ 0) (hv : ∀ f, ψ f ∈ W) (hs : W.valuation (ψ (constDisc ι c)) < 1)
    {a : R} (ha : ‖p a‖ = 1) : W.valuation (ψ (u a)) = 1 := by
  let b : disc K := ⟨_,hp a⟩
  have he := unit_constant hv (a := b) ha
  obtain ⟨g,hg⟩ := h.perturb hc a (a := b) rfl
  have hh : W.valuation (ψ (u a) - ψ (constDisc ι b)) < 1 := by
    rw [← map_sub,hg,map_mul,map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff _).mpr (hv _))) hs
  have hu := W.valuation.map_sub (ψ (u a)) (ψ (u a) - ψ (constDisc ι b))
  rw [sub_sub_cancel,he] at hu
  exact le_antisymm ((W.valuation_le_one_iff _).mpr (hv _))
    ((le_max_iff.mp hu).resolve_right hh.not_ge)

omit [Fintype κ] in
lemma small_value (h : onDisc hd p c u) (hp : ∀ x, p x ∈ disc K)
    (hc : c ≠ 0) (hv : ∀ f, ψ f ∈ W) {a : R} (ha : ‖p a‖ ≤ ‖c‖) :
    W.valuation (ψ (u a)) ≤ W.valuation (ψ (constDisc ι c)) := by
  let b : disc K := ⟨_,hp a⟩
  have hdiv : constDisc ι c ∣ u a := by
    have hh := dvd_add (h.perturb hc a (a := b) rfl)
      (map_dvd (constDisc ι) (disc_dvd (a := c) (b := b) ha))
    simpa using hh
  obtain ⟨g,hg⟩ := hdiv
  rw [hg,map_mul,map_mul]
  exact mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff _).mpr (hv _))

def universalTaylor (D : ι → Derivation ℚ R R) (f : R) : MvPowerSeries ι R :=
  fun a => Slice.iter D a f * algebraMap ℚ R (Slice.fact a : ℚ)⁻¹

def discMap (a : R →+* disc K) (hs : ‖c‖ < 1) :
    MvPowerSeries ι R →+* discSeries ι K :=
  ((MvPowerSeries.rescale fun _ : ι => c).comp (MvPowerSeries.map a)).codRestrict
    (IsRestricted.subring 1) (fun _ => rescale_restricted hs _)

omit [Fintype κ] [CharZero K] [Algebra ℚ R] in
lemma discMap_coeff (a : R →+* disc K) (hs : ‖c‖ < 1)
    (F : MvPowerSeries ι R) (n) :
    seriesCoeff (discMap a hs F) n = c^n.degree * a (coeff n F) := by
  change coeff n (rescale (fun _ => c) (MvPowerSeries.map a F)) = _
  rw [scale_coeff,coeff_map]

omit [Fintype κ] in
lemma onDisc.evaluate (h : onDisc hd p c u) (hp : ∀ f, p f ∈ disc K)
    (hs : ‖c‖ < 1) (f : R) :
    discMap (p.codRestrict (disc K).toSubring hp) hs (universalTaylor D f) = u f := by
  apply series_ext
  intro n
  apply Subtype.ext
  rw [discMap_coeff,h.coeff]
  push_cast
  rfl

omit [Fintype κ] [CharZero K] [Algebra ℚ R] in
lemma discMap_dvd (a : R →+* disc K) (hs : ‖c‖ < 1) (hc : c ≠ 0)
    (F : MvPowerSeries ι R) (m : ℕ)
    (he : ∀ n : ι →₀ ℕ, n.degree < m → ‖a (coeff n F)‖ ≤ ‖c‖^m) :
    constDisc ι c ^ m ∣ discMap a hs F := by
  rw [← map_pow]
  apply series_dvd (pow_ne_zero _ hc)
  intro n
  rw [discMap_coeff,disc_norm_mul,disc_norm_pow,disc_norm_pow]
  by_cases hn : n.degree < m
  · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs.le)).trans
      (he n hn)
  exact (mul_le_of_le_one_right (by positivity) (disc_le _)).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hs.le (not_lt.mp hn))

end Gromov.CurvedNonlinear.Characteristic.Simple
end
