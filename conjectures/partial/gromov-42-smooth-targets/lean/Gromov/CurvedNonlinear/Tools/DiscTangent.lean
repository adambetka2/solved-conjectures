module

public import Gromov.CurvedNonlinear.Tools.DiscDifferential

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPowerSeries IsLocalRing Filter
open scoped Classical Topology

variable {ι K : Type} [NormedField K] [IsUltrametricDist K]
variable {κ : Type} {c : disc K} {y : κ → discSeries ι K}
variable {I : Ideal (discSeries ι K)}
variable {S : discSeries κ K →+* discSeries ι K}
    {J : Type} [Fintype J] {z : J → discSeries ι K}
variable {L : Type} [Field L] {ψ : discSeries ι K →+* L} {W : ValuationSubring L}

variable [Fintype ι] [IsAlgClosed L] [CharZero L]

def discTangent (ψ : discSeries ι K →+* L) (v : ι → L) :=
  ∀ f, ψ f = 0 → ∑ i, ψ (discDeriv i f) * v i = 0

def discBound (ψ : discSeries ι K →+* L) (W : ValuationSubring L) :=
  ∀ v, discTangent ψ v → (∀ i, v i ∈ W) → ∀ f,
    W.valuation (∑ i, ψ (discDeriv i f) * v i) ≤ W.valuation (ψ f)

omit [Fintype J] [IsAlgClosed L] in
lemma discTangent.derivation (r : ℚ →+* disc K) {v : ι → L} (ht : discTangent ψ v) :
    ∃ T : Derivation ℚ L L, ∀ f, T (ψ f) = ∑ i, ψ (discDeriv i f) * v i := by
  let _ := ((constDisc ι).comp r).toAlgebra
  let φ : discSeries ι K →ₐ[ℚ] L := { ψ with
    commutes' := fun c => DFunLike.congr_fun
      (RingHom.ext_rat (ψ.comp (algebraMap ℚ _)) (algebraMap ℚ L)) c }
  let d (f : discSeries ι K) := ∑ i, ψ (discDeriv i f) * v i
  have ha (a b) : d (a+b) = d a + d b := by simp [d,discDeriv_add,add_mul,Finset.sum_add_distrib]
  have hm (a b) : d (a*b) = φ a * d b + φ b * d a := by
    change _ = ψ a * d b + ψ b * d a
    simp [d,discDeriv_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have hb (a : ℚ) : d (algebraMap ℚ _ a) = 0 := by
    change d (constDisc ι (r a)) = 0
    simp only [d,discDeriv_const,map_zero,zero_mul,Finset.sum_const_zero]
  exact Extension.extend φ d ha hm hb ht

omit [Fintype ι] [Fintype J] [IsAlgClosed L] [CharZero L] in
lemma discPoint.integers (r : ℚ →+* disc K) (hp : discPoint ψ S W) :
    unramifiedIntegers W.valuation := by
  intro n
  let g := (ψ.comp (constDisc ι)).comp r
  let u := g.codRestrict W.toSubring (fun a => hp.1 _)
  have he := (W.valuation_eq_one_iff _).mp ((isUnit_iff_ne_zero.mpr
    (by positivity : (n:ℚ)+1 ≠ 0)).map u)
  change W.valuation (g _) = 1 at he
  simpa only [map_add,map_natCast,map_one] using he

omit [Fintype J] in
theorem disc_smoothing [CompleteSpace K] (r : ℚ →+* disc K) (ψ : discSeries ι K →+* L)
    (hc : c ≠ 0) (hs : ‖c‖ < 1) :
    ∃ W : ValuationSubring L, (∀ f, ψ f ∈ W) ∧
      (∀ a : disc K, ‖a‖ < 1 → W.valuation (ψ (constDisc ι a)) < 1) ∧ discBound ψ W := by
  obtain ⟨κ,hκ,y,S,W,hS,hp,hi⟩ := disc_normalization ψ hc hs
  refine ⟨W,hp.1,hp.2.1,fun v hv hw f => ?_⟩
  obtain ⟨T,ht⟩ := hv.derivation r
  have hh (j) : T (ψ (y j)) ∈ W := by
    rw [ht]
    exact W.toSubring.sum_mem fun i _ => W.toSubring.mul_mem (hp.1 _) (hw i)
  rw [← ht]
  exact hp.algebraic hS hi hc hs (hp.integers r) ht hh f

end Gromov.CurvedNonlinear.Characteristic.Simple
end
