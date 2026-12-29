module

public import CliffordTorus.JetExtension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus.Ordered

open Gromov Gromov.Jets Gromov.Universal Gromov.Curved.Conormal MvPolynomial

abbrev Enlarged (A : Type) := MvPolynomial ((Fin 7 ⊕ A) × MI 3) ℝ

variable {A : Type}

def includeJets (A : Type) : Base →+* Enlarged A :=
  (rename (R := ℝ) (fun v => (Sum.inl v.1,v.2))).toRingHom

def forget (z : A × MI 3 → Base) : Enlarged A →+* Base :=
  eval₂Hom C (fun v => Sum.elim (fun k => X (k,v.2)) (fun k => z (k,v.2)) v.1)

theorem retract (z : A × MI 3 → Base) (x : Base) :
    forget z (includeJets A x) = x := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [includeJets,forget]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | mul_X x v hx =>
    rw [map_mul,map_mul,hx]
    simp [includeJets,forget]

def shift (A : Type) (i : Axis) : Derivation ℝ (Enlarged A) (Enlarged A) :=
  MvPolynomial.mkDerivation ℝ (fun v => X (v.1,v.2 + unitMI i))

def differentials (A : Type) (i : Axis) : Derivation ℚ (Enlarged A) (Enlarged A) :=
  (shift A i).restrictScalars ℚ

theorem shift_variable (i : Axis) (k : Fin 7 ⊕ A) (a : MI 3) :
    shift A i (X (k,a)) = X (k,a + unitMI i) := mkDerivation_X _ _ _

theorem shift_commutes (A : Type) : Commutes (differentials A) := by
  intro i j f
  change shift A i (shift A j f) = shift A j (shift A i f)
  induction f using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul_X x v hx =>
    rcases v with ⟨k,a⟩
    simp only [Derivation.leibniz,smul_eq_mul,shift_variable,add_right_comm a,map_add,hx]
    ring

theorem include_differential (A : Type) (i : Axis) (x : Base) :
    differentials A i (includeJets A x) = includeJets A (rationalTotal 7 i x) := by
  change shift A i (includeJets A x) = includeJets A (total 7 i x)
  induction x using MvPolynomial.induction_on with
  | C a => simp [includeJets,shift,total]
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul_X x v hx =>
    rcases v with ⟨k,a⟩
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hx,total_X]
    simp [includeJets,shift_variable]

def frameAt (z : A × MI 3 → Base) (P : Ideal Base) :=
  FlatFrame (differentials A) (P.comap (forget z)) (fun k i => includeJets A (first k i))
    (fun k i j => includeJets A (second k i j))

theorem jet_regular (z : A × MI 3 → Base) {P : Ideal Base} (hp : P.IsPrime)
    (frame : frameAt z P) (hlive : ∃ b ∈ ideal 3 7, ¬ stays (rationalTotal 7) P b) :
    ∃ b ∈ ideal 3 7, b ∉ P :=
  universal_multiplier (includeJets A) (differentials A) (include_differential A)
    (forget z) (retract z) (shift_commutes A) hp frame hlive

end CliffordTorus.Ordered
end
