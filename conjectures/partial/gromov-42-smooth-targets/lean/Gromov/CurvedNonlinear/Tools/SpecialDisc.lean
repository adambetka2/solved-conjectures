module

public import Gromov.CurvedNonlinear.Tools.SeriesPrecision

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

def smallDisc (ι K : Type) [NormedField K] [IsUltrametricDist K] : Ideal (discSeries ι K) where
  carrier := {f | ∃ d : disc K, ‖d‖ < 1 ∧ constDisc ι d ∣ f}
  zero_mem' := ⟨0,by simp,dvd_zero _⟩
  add_mem' := by
    rintro a b ⟨d,hd,ha⟩ ⟨e,he,hb⟩
    rcases le_total ‖d‖ ‖e‖ with h|h
    · exact ⟨e,he,dvd_add ((map_dvd _ (disc_dvd h)).trans ha) hb⟩
    exact ⟨d,hd,dvd_add ha ((map_dvd _ (disc_dvd h)).trans hb)⟩
  smul_mem' := by
    rintro a b ⟨d,hd,hb⟩
    exact ⟨d,hd,dvd_mul_of_dvd_right hb a⟩

abbrev specialDisc (I : Ideal (discSeries ι K)) :=
  discSeries ι K ⧸ (I ⊔ smallDisc ι K)

def discProjection (I : Ideal (discSeries ι K)) : discSeries ι K →+* specialDisc I :=
  Ideal.Quotient.mk _

lemma projection_onto (I : Ideal (discSeries ι K)) :
    Function.Surjective (discProjection I) := Ideal.Quotient.mk_surjective

lemma projection_const (I : Ideal (discSeries ι K)) (h : ‖c‖ < 1) :
    discProjection I (constDisc ι c) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right ⟨c,h,dvd_refl _⟩)

lemma special_nontrivial [CompleteSpace K] (hI : I ≠ ⊤) : Nontrivial (specialDisc I) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro hh
  obtain ⟨u,hu,v,⟨d,hd,z,rfl⟩,he⟩ := Submodule.mem_sup.mp
    (show (1 : discSeries ι K) ∈ I ⊔ smallDisc ι K by rw [hh]; trivial)
  exact hI (Ideal.eq_top_of_isUnit_mem _ hu
    (by rw [eq_sub_of_add_eq he]; exact series_unit hd z))

def discGround (I : Ideal (discSeries ι K)) : ResidueField (disc K) →+* specialDisc I :=
  Ideal.Quotient.lift _ ((discProjection I).comp (constDisc ι))
    (fun x hx => projection_const I ((disc_small x).mp ((residue_eq_zero_iff _).mpr hx)))

lemma disc_ground (I : Ideal (discSeries ι K)) (c : disc K) :
    discProjection I (constDisc ι c) = discGround I (residue (disc K) c) := rfl

lemma projection_eval (I : Ideal (discSeries ι K)) (y : κ → discSeries ι K)
    (P : MvPolynomial κ (disc K)) :
    discProjection I (MvPolynomial.eval₂Hom (constDisc ι) y P) =
    MvPolynomial.eval₂Hom (discGround I) (discProjection I ∘ y)
      (MvPolynomial.map (residue (disc K)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂Hom_C,MvPolynomial.map_C,MvPolynomial.eval₂Hom_C,disc_ground]
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X P i hp =>
    rw [map_mul,MvPolynomial.eval₂Hom_X',map_mul,hp,map_mul,MvPolynomial.map_X,map_mul,
      MvPolynomial.eval₂Hom_X'];rfl

lemma projection_approx (I : Ideal (discSeries ι K)) (hc : c ≠ 0) (hs : ‖c‖ < 1)
    (x : specialDisc I) :
    ∃ P : MvPolynomial ι (ResidueField (disc K)),
      MvPolynomial.eval₂Hom (discGround I) (discProjection I ∘ axis K) P = x := by
  obtain ⟨f,rfl⟩ := projection_onto I x
  obtain ⟨P,Q,h⟩ := poly_approx f hc
  refine ⟨MvPolynomial.map (residue (disc K)) P,?_⟩
  rw [← projection_eval,← discPoly_eq,eq_comm,← sub_eq_zero,← map_sub,h,map_mul,
    projection_const I hs,zero_mul]

lemma finite_generators {A B : Type} [CommRing A] [CommRing B]
    {φ : A →+* B} (h : φ.Finite) :
    ∃ (L : Type) (_ : Fintype L) (v : L → B), ∀ b : B, ∃ d : L → A, b = ∑ j, φ (d j) * v j := by
  let _ := φ.toAlgebra
  have : Module.Finite A B := h
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  refine ⟨s,inferInstance,Subtype.val,fun b => ?_⟩
  have hh : b ∈ Submodule.span A (Set.range (Subtype.val : ↥s → B)) := by
    rw [Subtype.range_coe,hs];trivial
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hh
  exact ⟨d,hd.symm⟩

def freeResidues (I : Ideal (discSeries ι K)) (y : κ → discSeries ι K) :=
  Function.Injective (MvPolynomial.eval₂Hom (discGround I) (discProjection I ∘ y))

def generatesResidues {J : Type} [Fintype J] (I : Ideal (discSeries ι K))
    (y : κ → discSeries ι K) (z : J → discSeries ι K) :=
  ∀ f : discSeries ι K, ∃ d : J → MvPolynomial κ (disc K),
    discProjection I f = discProjection I (∑ j, MvPolynomial.eval₂Hom (constDisc ι) y (d j) * z j)

theorem normalize_residues [Finite ι] [CompleteSpace K] (hI : I ≠ ⊤)
    (hc : c ≠ 0) (hs : ‖c‖ < 1) :
    ∃ (κ J : Type) (_ : Fintype κ) (_ : Fintype J) (y : κ → discSeries ι K)
      (z : J → discSeries ι K), freeResidues I y ∧ generatesResidues I y z := by
  let k := ResidueField (disc K)
  let _ : Algebra k (specialDisc I) := (discGround I).toAlgebra
  have := special_nontrivial hI
  have : Algebra.FiniteType k (specialDisc I) :=
    Algebra.FiniteType.of_surjective (MvPolynomial.aeval (R := k) (discProjection I ∘ axis K))
      (projection_approx I hc hs)
  obtain ⟨s,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg k (specialDisc I)
  obtain ⟨J,hJ,v,hv⟩ := finite_generators (φ := g.toRingHom) hf
  choose z hz using fun j => projection_onto I (v j)
  choose y hy using fun i => projection_onto I (g (MvPolynomial.X i))
  have he : g.toRingHom = MvPolynomial.eval₂Hom (discGround I) (discProjection I ∘ y) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C]
      exact g.commutes a
    intro i
    rw [MvPolynomial.eval₂Hom_X']
    exact (hy i).symm
  refine ⟨Fin s,J,inferInstance,hJ,y,z,?_,fun f => ?_⟩
  · rw [freeResidues,← he]; exact hg
  obtain ⟨d,hd⟩ := hv (discProjection I f)
  choose b hb using fun j => MvPolynomial.map_surjective _ (residue_surjective (R := disc K)) (d j)
  refine ⟨b,?_⟩
  simp only [map_sum,map_mul,projection_eval,hb,hz,← he]
  exact hd

end Gromov.CurvedNonlinear.Characteristic.Simple
end
