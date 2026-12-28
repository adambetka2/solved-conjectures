module

public import Mathlib.RingTheory.Derivation.Lie
public import Gromov.CurvedNonlinear.Tools.ContactLimit
public import Gromov.CurvedNonlinear.Tools.IntegralObserver

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Matrix
open scoped Classical

variable {n q d : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {W : Submodule (Pol n q) (Row n q)}
    {E : Fin n → Derivation ℚ K K} {D : Fin n → Derivation ℚ L L}

omit [CharZero K] [CharZero L] in
lemma span_column (S : Submodule K (Column d K)) (h : ∀ i, Pi.single i 1 ∈ S) :
    S = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  have hx : x = ∑ i, x i • Pi.single i (1 : K) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hx]
  exact S.sum_mem fun i _ => S.smul_mem _ (h i)

omit [CharZero K] [CharZero L] in
lemma span_column_map {ι : Type} {v : ι → Column d K}
    (hv : Submodule.span K (Set.range v) = ⊤) (r : K →+* L) :
    Submodule.span L (Set.range fun i => r ∘ v i) = ⊤ := by
  let S := Submodule.span L (Set.range fun i => r ∘ v i)
  have he (x : Column d K) (hx : x ∈ Submodule.span K (Set.range v)) : r ∘ x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,rfl⟩ := h
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [show r ∘ (0 : Column d K) = 0 by ext; simp]; exact S.zero_mem
    | add x y _ _ hx hy =>
      rw [show r ∘ (x+y) = r ∘ x + r ∘ y by ext; simp]
      exact S.add_mem hx hy
    | smul a x _ hx =>
      rw [show r ∘ (a • x) = r a • (r ∘ x) by ext; simp]
      exact S.smul_mem _ hx
  apply span_column
  intro i
  have hh := he (Pi.single i 1) (by rw [hv]; exact Submodule.mem_top)
  rw [show r ∘ (Pi.single i 1 : Column d K) = Pi.single i 1 by
    ext; simp [Pi.single_apply,apply_ite r]] at hh
  exact hh

def RowFrame.extend (B : RowFrame p E W d) (r : K →+* L)
    (h : ∀ i x, D i (r x) = r (E i x)) :
    RowFrame (r.comp p) D W d where
  Y := {
    toFun w := r ∘ B.Y w
    map_zero' := by ext;simp
    map_add' := by intro x y;ext;simp }
  A i := (B.A i).map r
  scale := by intro a w;ext;simp [B.scale]
  zero := by intro w hw;ext;simp [B.zero w hw]
  full := span_column_map (v := B.term) B.full r
  conn := by
    intro i w
    ext j
    simp [B.conn,columnD,h,mulVec,dotProduct]

lemma algebraic_commute [Algebra K L] [Algebra.IsAlgebraic K L] (hc : Commutes E)
    (hd : ∀ i x, D i (algebraMap K L x) = algebraMap K L (E i x)) :
    Commutes D := by
  intro i j x
  apply sub_eq_zero.mp
  rw [← Derivation.commutator_apply]
  apply derivative_zero _ (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  intro b
  rw [Derivation.commutator_apply,hd,hd,hd,hd,hc i j,sub_self]

theorem closed_frame {J : Ideal (Pol n q)} {V : ValuationSubring K}
    (hc : hasCenter p V J) (he : Commutes E)
    (hd : ∀ i a, E i (p a) = p (horizontal q i a))
    (hv : ∀ i x, V.valuation (E i x) ≤ V.valuation x)
    (B : RowFrame p E W d) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : IsAlgClosed F)
      (u : Pol n q →+* F) (T : Fin n → Derivation ℚ F F) (U : ValuationSubring F),
      hasCenter u U J ∧ Commutes T ∧ (∀ i a, T i (u a) = u (horizontal q i a)) ∧
        (∀ i x, U.valuation (T i x) ≤ U.valuation x) ∧ Nonempty (RowFrame u T W d) := by
  let F := AlgebraicClosure K
  let r := algebraMap K F
  have ha : AlgebraicIndependent K (fun _ : Empty => (0:F)) :=
    algebraicIndependent_empty_type
  obtain ⟨U,hU⟩ := gauss_point V ha
  have ho := hU.over
  choose T hT using fun i => Conormal.extend (p := r) (E i) (fun x hx => by
    rw [(map_eq_zero_iff r r.injective).mp hx,map_zero,map_zero])
  have hu : hasCenter (r.comp p) U J := ⟨fun a => (ho _).mpr (hc.1 a),
    fun a => (hc.2 a).trans (ho.lt _).symm⟩
  refine ⟨F,inferInstance,inferInstance,inferInstance,r.comp p,T,U,hu,
    algebraic_commute he hT,fun i a => ?_,fun i x => ?_,⟨B.extend r hT⟩⟩
  · rw [RingHom.comp_apply,hT,hd];rfl
  apply algebraic_bound (rational_units hu.1) _ (Algebra.IsIntegral.isIntegral (R := K) x)
  intro a
  rw [show algebraMap K F = r from rfl,hT]
  exact ho.value_bound (hv i a)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
