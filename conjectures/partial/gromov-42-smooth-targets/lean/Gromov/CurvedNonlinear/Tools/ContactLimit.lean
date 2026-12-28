module

public import Gromov.CurvedNonlinear.Tools.ContactForm
public import Gromov.CurvedNonlinear.Tools.GaussDerivation
public import Gromov.CurvedNonlinear.Tools.GradientLift
public import Gromov.CurvedNonlinear.Tools.RadialParameter

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPolynomial IsLocalRing
open scoped Classical

variable {F L ι : Type} [Field F] [Field L] [Algebra F L] {V : ValuationSubring F}
    {W : ValuationSubring L} {z : ι → L}
variable {R κ : Type} [CommRing R] [Algebra ℚ R] [CharZero L] {p : R →+* F}
    {w : κ → L} {T : Derivation ℚ L L}
variable [Fintype κ] [Fintype ι] {δ : κ → Derivation ℚ L L}
    {u : R →+* W} {x : ι → W} {P : MvPolynomial ι R}
variable {D : ι → Derivation ℚ R R} [CharZero F] {E : ι → Derivation ℚ F F} [IsAlgClosed L]

omit [Fintype κ] [Fintype ι] [CharZero F] [CharZero L] [IsAlgClosed L] [Algebra ℚ R] in
lemma algebraic_eval (ha : ∀ i, IsAlgebraic (IntermediateField.adjoin F (Set.range w)) (z i))
    (p : R →+* F) (P : MvPolynomial ι R) :
    IsAlgebraic (IntermediateField.adjoin F (Set.range w))
      (eval₂Hom ((algebraMap F L).comp p) z P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂Hom_C]
    exact isAlgebraic_algebraMap (R := IntermediateField.adjoin F (Set.range w))
      (algebraMap F _ (p a))
  | add P Q hp hq => rw [map_add]; exact hp.add hq
  | mul_X P i hp => rw [map_mul,eval₂Hom_X']; exact hp.mul (ha i)

theorem gauss_contact (hu : W.toSubring.subtype.comp u = (algebraMap F L).comp p)
    (hx : ∀ i, (x i : L) = z i) (hg : gaussPoint V w W)
    (hf : Slice.Fractions p)
    (ha : ∀ i, IsAlgebraic (IntermediateField.adjoin F (Set.range w)) (z i))
    (hl : ∀ j, linearEntry V z (w j)) (hi : AlgebraicIndependent F w)
    (hv : unramifiedIntegers V.valuation)
    (hd : ∀ i a, E i (p a) = p (D i a)) (hm : ∀ i a, V.valuation (E i a) ≤ V.valuation a)
    (hc : closedAt D ((algebraMap F L).comp p) z) :
    closedAt D ((residue W).comp u) (fun i => residue W (x i)) := by
  let q := (algebraMap F L).comp p
  choose T hT hw using fun i => horizontal_extension hi (E i)
  choose δ hδ hδ' using vertical_extension hi
  have he (i a) : T i (q a) = q (D i a) := by simp only [q,RingHom.comp_apply,hT,hd]
  have hi' := hg.over.integers hv
  have ht (i) (a : L) (h : IsAlgebraic (IntermediateField.adjoin F (Set.range w)) a) :
      W.valuation (T i a) ≤ W.valuation a :=
    hg.extension_diff hi' (fun b => by rw [hT]; exact hg.over.value_bound (hm i b))
      (fun j => by rw [hw]; exact W.zero_mem) h
  have ht' (i) (a : L) (h : IsAlgebraic (IntermediateField.adjoin F (Set.range w)) a) :
      W.valuation (δ i a) ≤ W.valuation a :=
    hg.extension_diff hi' (fun b => by rw [hδ,map_zero]; exact zero_le)
      (fun j => by rw [hδ'];split;exact W.one_mem;exact W.zero_mem) h
  have hB (i j) : T i (z j) ∈ W := by
    rw [← W.valuation_le_one_iff]
    apply (ht i _ (ha j)).trans
    rw [← hx]; exact (W.valuation_le_one_iff _).mpr (x j).property
  let B (i j) : W := ⟨_,hB i j⟩
  let r := (residue W).comp u
  let y (i) := residue W (x i)
  have hs (A) (hA : eval₂Hom r y A = 0) : W.valuation (eval₂Hom q z A) < 1 := by
    have hh := (residue_eval W u x A).mp hA
    rw [hu,funext hx] at hh
    exact hh
  have hG (A) (hA : eval₂Hom r y A = 0) : ∃ a : ι → W,
      (fun i => (a i : L)) ∈ fiberRows q z ∧ residue W ∘ a = fiberGradient r y A :=
    correct_gradient hu hx hg.over hf ha hl hδ hδ'
      (fun k => (ht' k _ (algebraic_eval ha p A)).trans_lt (hs A hA))
  refine residue_contact r y (fun i j => residue W (B i j)) ?_ ?_
  · intro A hA i
    exact residue_chain hu hx (he i) (b := B i) (fun j => rfl)
      ((ht i _ (algebraic_eval ha p A)).trans_lt (hs A hA))
  intro A B' hA hB'
  exact lift_contact (S := fiberRows q z) W B
    (fun _ ha _ hb => fiber_contact he hc ha hb) (hG A hA) (hG B' hB')

omit [Fintype κ] [CharZero F] [IsAlgClosed L] [CharZero L] in
lemma rational_units (hp : ∀ a, p a ∈ V) : unramifiedIntegers V.valuation := by
  let f := p.codRestrict V.toSubring hp
  intro n
  have hh : IsUnit ((n:R)+1) := by
    simpa only [map_add,map_natCast,map_one] using
      (isUnit_iff_ne_zero.mpr (by positivity : (n:ℚ)+1 ≠ 0)).map (algebraMap ℚ R)
  have he := (V.valuation_eq_one_iff _).mp (hh.map f)
  change V.valuation (p _) = 1 at he
  simpa only [map_add,map_natCast,map_one] using he

omit [Fintype κ] [CharZero F] [IsAlgClosed L] [CharZero L] in
lemma unit_entry {y : L} (h : linearEntry V z y) (ho : overRing V W)
    (hx : ∀ i, (x i : L) = z i) (hy : W.valuation y = 1) :
    ∃ i, residue W (x i) ≠ 0 := by
  by_contra! hz
  obtain ⟨c,hc,rfl⟩ := h
  let b (i) : W := ⟨_,(ho _).mpr (hc i)⟩
  let d := ∑ i, b i * x i
  have he : residue W d = 0 := by simp [d,hz]
  rw [residue_eq_zero_iff,W.valuation_lt_one_iff] at he
  have hh (i) : W.toSubring.subtype (b i) = algebraMap F L (c i) := rfl
  have hh' (i) : W.toSubring.subtype (x i) = z i := hx i
  change W.valuation (W.toSubring.subtype d) < 1 at he
  simp only [d,map_sum,map_mul,hh,hh',hy,lt_self_iff_false] at he

omit [Fintype κ] in
theorem specialize_cone (hf : Slice.Fractions p)
    (hp : ∀ a, p a ∈ V) (hd : ∀ i a, E i (p a) = p (D i a))
    (hm : ∀ i a, V.valuation (E i a) ≤ V.valuation a)
    (hc : closedAt D ((algebraMap F L).comp p) z)
    (hz : conical F z) (hne : ∃ i, z i ≠ 0) :
    ∃ (K : Type) (_ : Field K) (r : R →+* K) (y : ι → K),
      (∀ a, r a = 0 ↔ V.valuation (p a) < 1) ∧ (∃ i, y i ≠ 0) ∧ closedAt D r y ∧
      RingHom.ker (eval₂Hom ((algebraMap F L).comp p) z) ≤ RingHom.ker (eval₂Hom r y) := by
  have hv := rational_units hp
  obtain ⟨κ,hκ,hκ',w,hi,hl,ha,ho⟩ := normalize_conical hv hz hne
  obtain ⟨W,hg⟩ := gauss_point V hi
  have ht := ho W hg.over fun j => (W.valuation_le_one_iff _).mp (hg.unit j).le
  let x (i) : W := ⟨_,ht i⟩
  let q := (algebraMap F L).comp p
  let u := q.codRestrict W.toSubring (fun a => (hg.over _).mpr (hp a))
  have hu : W.toSubring.subtype.comp u = q := rfl
  have hx (i) : (x i : L) = z i := rfl
  obtain ⟨j⟩ := hκ'
  refine ⟨ResidueField W,inferInstance,(residue W).comp u,fun i => residue W (x i),?_,
    unit_entry (hl j) hg.over hx (hg.unit _),
    gauss_contact hu hx hg hf ha hl hi hv hd hm hc,?_⟩
  · intro a
    rw [RingHom.comp_apply,residue_eq_zero_iff,W.valuation_lt_one_iff]
    exact hg.over.lt (p a)
  intro P hP
  rw [RingHom.mem_ker,residue_eval,hu,funext hx]
  rw [show eval₂Hom q z P = 0 from hP,map_zero]
  exact zero_lt_one

end Gromov.CurvedNonlinear.Characteristic.Simple
end
