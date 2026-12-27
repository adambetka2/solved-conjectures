module

public import Gromov.CurvedNonlinear.Tools.RelationDescent
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential.Relations

open Gromov.Curved Gromov.Curved.Conormal Gromov.Curved.Descent

variable {ι κ δ R S : Type} [Fintype ι] [CommRing R] [CommRing S]

open MvPolynomial

variable {σ τ ν K : Type} [Field K]

abbrev series (ν σ K : Type) [Field K] := MvPolynomial ν (MvPowerSeries σ K)

abbrev specialize (ν σ K : Type) [Field K] :
    series ν σ K →+* MvPolynomial ν K := MvPolynomial.map MvPowerSeries.constantCoeff

def erase (e : τ ↪ σ) : series ν σ K →+* series ν τ K :=
  MvPolynomial.map (MvPowerSeries.killCompl e).toRingHom

lemma erase_surjective (e : τ ↪ σ) :
    Function.Surjective (erase (ν := ν) (K := K) e) := by
  let := Filter.tendstoCofinite_of_injective e.injective
  apply MvPolynomial.map_surjective
  exact fun f => ⟨MvPowerSeries.rename e f,MvPowerSeries.killCompl_rename_app f⟩

lemma specialize_erase (e : τ ↪ σ) :
    (specialize ν τ K).comp (erase e) = specialize ν σ K := by
  apply RingHom.ext
  intro f
  rw [RingHom.comp_apply,specialize,erase,MvPolynomial.map_map]
  have h : (MvPowerSeries.constantCoeff (σ := τ) (R := K)).comp
      (MvPowerSeries.killCompl e).toRingHom = MvPowerSeries.constantCoeff := by
    apply RingHom.ext
    intro x
    change MvPowerSeries.constantCoeff (MvPowerSeries.killCompl e x) = _
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff,MvPowerSeries.coeff_killCompl,
      Finsupp.embDomain_zero,MvPowerSeries.coeff_zero_eq_constantCoeff]
  rw [h]

lemma erase_dvd (e : τ ↪ σ) {i : σ} (he : ∀ j, j ≠ i → j ∈ Set.range e)
    (f : series ν σ K) (hf : erase e f = 0) : C (MvPowerSeries.X i) ∣ f := by
  rw [C_dvd_iff_dvd_coeff]
  intro a
  rw [MvPowerSeries.X_dvd_iff]
  intro m hm
  have hh : m ∈ Set.range (Finsupp.embDomain e) := by
    rw [Finsupp.mem_range_embDomain_iff]
    intro j hj
    exact he j (fun h => Finsupp.mem_support_iff.mp hj (h.symm ▸ hm))
  obtain ⟨l,rfl⟩ := hh
  have hc : MvPowerSeries.killCompl e (f.coeff a) = 0 := by
    have hu := congrArg (fun y => y.coeff a) hf
    rw [erase,coeff_map] at hu
    exact hu
  rw [← MvPowerSeries.coeff_killCompl,hc,map_zero]

lemma empty_series [IsEmpty σ] :
    Function.Injective (specialize ν σ K) := by
  apply MvPolynomial.map_injective
  intro x y he
  ext m
  have hm : m = 0 := by ext i; exact isEmptyElim i
  rw [hm,MvPowerSeries.coeff_zero_eq_constantCoeff,he]

lemma change_comp {α β T : Type} [CommRing T] (f : R →+* S) (g : S →+* T)
    (A : α → β → R) :
    change g (change f A) = change (g.comp f) A := rfl

theorem exactAt_congr {A : ι → κ → R} {B : δ → ι → R} {I J : Ideal R}
    {hi : I.IsPrime} {hj : J.IsPrime} (he : I = J) (h : exactAt A B hi) :
    exactAt A B hj := by
  subst J
  exact h

theorem power_series {σ : Type} [Fintype σ] [Finite ν]
    {A : ι → κ → series ν σ K} {B : δ → ι → series ν σ K}
    {J : Ideal (MvPolynomial ν K)} (hJ : J.IsPrime)
    (hb : ∀ i, B i ∈ kernel A)
    (h : exactAt (change (specialize ν σ K) A) (change (specialize ν σ K) B) hJ) :
    exactAt A B (hJ.comap (specialize ν σ K)) := by
  classical
  have : IsNoetherianRing (MvPowerSeries σ K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (series ν σ K) := MvPolynomial.isNoetherianRing
  have : IsDomain (series ν σ K) := NoZeroDivisors.to_isDomain _
  rcases isEmpty_or_nonempty σ with hempty|hne
  · have hs : Function.Surjective (specialize ν σ K) :=
      MvPolynomial.map_surjective _ (fun x => ⟨_,MvPowerSeries.constantCoeff_C x⟩)
    refine descend_principal _ hs hJ hb 0 (map_zero _) ?_ h
    intro x hx
    rw [empty_series (hx.trans (map_zero _).symm)]
  obtain ⟨i⟩ := hne
  let τ := {j : σ // j ≠ i}
  let e : τ ↪ σ := ⟨Subtype.val,Subtype.val_injective⟩
  have he : i ∉ Set.range e := fun ⟨j,hj⟩ => j.property hj
  have ha : erase (ν := ν) (K := K) e (C (MvPowerSeries.X i)) = 0 := by
    rw [erase,map_C]
    change C (MvPowerSeries.killCompl e (MvPowerSeries.X i)) = 0
    rw [MvPowerSeries.killCompl_X_eq_zero he,map_zero]
  have hs : exactAt (change (erase e) A) (change (erase e) B)
      (hJ.comap (specialize ν τ K)) := by
    refine power_series (σ := τ) (A := change (erase e) A) (B := change (erase e) B) hJ ?_ ?_
    · intro j
      exact kernel_change (A := A) (erase (ν := ν) (K := K) e) (hb j)
    rw [change_comp,change_comp,specialize_erase]
    exact h
  have hu := descend_principal (A := A) (B := B) (erase (ν := ν) (K := K) e) (erase_surjective e) (hJ.comap (specialize ν τ K))
    hb (C (MvPowerSeries.X i)) ha (erase_dvd e (fun j hj => ⟨⟨j,hj⟩,rfl⟩)) hs
  have heq : Ideal.comap (erase e) (Ideal.comap (specialize ν τ K) J) =
      Ideal.comap (specialize ν σ K) J := by rw [Ideal.comap_comap,specialize_erase]
  exact exactAt_congr heq hu
termination_by Fintype.card σ
decreasing_by classical exact Fintype.card_subtype_lt (x := i) (fun h => h rfl)

end Gromov.Differential.Relations
end
