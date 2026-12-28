module

public import Gromov.CurvedNonlinear.Tools.VerticalSpan

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPolynomial IsLocalRing
open scoped Classical

variable {ι R L A : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
    [Field L] [CommRing A] {D : ι → Derivation ℚ R R}

def closedAt (D : ι → Derivation ℚ R R) (q : R →+* A) (z : ι → A) :=
  ∀ F G, eval₂Hom q z F = 0 → eval₂Hom q z G = 0 → eval₂Hom q z (poisson D F G) = 0

def contact (B : ι → ι → A) (a b : ι → A) :=
  ∑ i, a i * ∑ j, b j * B i j

lemma symmetric_span {S : Set (ι → L)} {B : ι → ι → L}
    (h : ∀ a ∈ S, ∀ b ∈ S, contact B a b = contact B b a)
    {a b : ι → L} (ha : a ∈ Submodule.span L S) (hb : b ∈ Submodule.span L S) :
    contact B a b = contact B b a := by
  have hh (T U : Set (ι → L))
      (hs : ∀ x ∈ T, ∀ y ∈ U, contact B x y = contact B y x) :
      ∀ x ∈ T, ∀ y ∈ Submodule.span L U, contact B x y = contact B y x := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hs x hx y hy
    | zero => simp [contact]
    | add y z _ _ h₁ h₂ =>
      simp only [contact,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib] at *
      rw [h₁,h₂]
    | smul a y _ hy =>
      simp only [contact,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum] at hy ⊢
      simp only [mul_left_comm _ a,← Finset.mul_sum,hy]
  exact hh _ S (fun x hx y hy => (hh S S h _ hy _ hx).symm) a ha b hb

variable {q : R →+* L} {z : ι → L} [CharZero L] {T : ι → Derivation ℚ L L}

lemma contact_gradient (h : ∀ i x, T i (q x) = q (D i x)) (F G : MvPolynomial ι R)
    (hg : eval₂Hom q z G = 0) :
    (∑ i, fiberGradient q z F i * eval₂Hom q z (dx (D i) G)) =
      -contact (fun i j => T i (z j)) (fiberGradient q z F) (fiberGradient q z G) := by
  unfold contact
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := at_field (h i) z G
  rw [hg,map_zero] at he
  rw [eq_neg_of_add_eq_zero_left he.symm,mul_neg]
  rfl

theorem fiber_contact (h : ∀ i x, T i (q x) = q (D i x)) (hc : closedAt D q z)
    {a b} (ha : a ∈ fiberRows q z) (hb : b ∈ fiberRows q z) :
    contact (fun i j => T i (z j)) a b = contact (fun i j => T i (z j)) b a := by
  apply symmetric_span _ ha hb
  rintro _ ⟨F,hF,rfl⟩ _ ⟨G,hG,rfl⟩
  have hh := hc F G hF hG
  simp only [poisson,map_sum,map_sub,map_mul,Finset.sum_sub_distrib,sub_eq_zero] at hh
  exact neg_injective ((contact_gradient h F G hG).symm.trans
    (hh.trans (contact_gradient h G F hF)))

omit [CharZero L] in
lemma residue_contact {K : Type} [Field K] (p : R →+* K) (x : ι → K) (B : ι → ι → K)
    (he : ∀ F, eval₂Hom p x F = 0 → ∀ i, eval₂Hom p x (dx (D i) F) +
      (∑ j, fiberGradient p x F j * B i j) = 0)
    (hs : ∀ F G, eval₂Hom p x F = 0 → eval₂Hom p x G = 0 →
      contact B (fiberGradient p x F) (fiberGradient p x G) =
      contact B (fiberGradient p x G) (fiberGradient p x F)) :
    closedAt D p x := by
  intro F G hF hG
  have hh (P Q) (hQ : eval₂Hom p x Q = 0) :
      (∑ i, fiberGradient p x P i * eval₂Hom p x (dx (D i) Q)) =
      -contact B (fiberGradient p x P) (fiberGradient p x Q) := by
    unfold contact
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq_neg_of_add_eq_zero_left (he Q hQ i),mul_neg]
  simp only [poisson,map_sum,map_sub,map_mul,Finset.sum_sub_distrib,sub_eq_zero]
  exact (hh F G hG).trans (by rw [hs F G hF hG];exact (hh G F hF).symm)

omit [CharZero L] in
lemma mapped_contact (u : A →+* L) (B : ι → ι → A) (a b : ι → A) :
    u (contact B a b) = contact (fun i j => u (B i j)) (u ∘ a) (u ∘ b) := by
  simp [contact]

omit [CharZero L] in
lemma lift_contact {S : Set (ι → L)} (W : ValuationSubring L) (B : ι → ι → W)
    (h : ∀ a ∈ S, ∀ b ∈ S, contact (fun i j => (B i j : L)) a b =
      contact (fun i j => (B i j : L)) b a)
    {a b : ι → ResidueField W}
    (ha : ∃ v : ι → W, (fun i => (v i : L)) ∈ S ∧ residue W ∘ v = a)
    (hb : ∃ v : ι → W, (fun i => (v i : L)) ∈ S ∧ residue W ∘ v = b) :
    contact (fun i j => residue W (B i j)) a b =
      contact (fun i j => residue W (B i j)) b a := by
  obtain ⟨v,hv,rfl⟩ := ha
  obtain ⟨u,hu,rfl⟩ := hb
  have hh : contact B v u = contact B u v := by
    apply Subtype.ext
    change W.toSubring.subtype _ = W.toSubring.subtype _
    rw [mapped_contact,mapped_contact]
    exact h _ hv _ hu
  rw [← mapped_contact,← mapped_contact,hh]

end Gromov.CurvedNonlinear.Characteristic.Simple
end
