module

public import Gromov.CurvedNonlinear.Tools.AxisDefect

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

variable {L : Type} [Field L] [CharZero L] (j : K →+* L)
    (η : Fin n → L) (i : Fin n)

def restrictAxis (i : Fin n) : coeffRing n K →+* PowerSeries L :=
  Slice.taylor (D := fun _ : Unit => shift i) (fun _ _ _ => rfl)
    (j.comp MvPowerSeries.constantCoeff)

def view : symbols n K →+* PowerSeries L :=
  eval₂Hom (restrictAxis j i) (PowerSeries.C ∘ η)

lemma view_const (f : symbols n K) :
    PowerSeries.constantCoeff (view j η i f) = point j η f := by
  have he : PowerSeries.constantCoeff.comp (view j η i) = point j η := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,view,eval₂Hom_C,point,eval₂Hom_C]
      exact Slice.taylor_const _ _ _
    intro a
    simp [view,point]
  exact DFunLike.congr_fun he f

lemma view_transfer (p : Pol n q →+* K) :
    (view j η i).comp (transfer p) = expandAxis (j.comp p) η i := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,transfer,map_C,view,eval₂Hom_C]
    let d := fun _ : Unit => (shift i : Derivation ℚ (coeffRing n K) (coeffRing n K))
    have he (k : ℕ) (b : Pol n q) :
        (diffAxis q i)^[k] (C b) = C ((horizontal q i)^[k] b) := by
      induction k generalizing b with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply,diffAxis,dx_C,ih]
    have hh (k : ℕ) (b : Pol n q) :
        Slice.iter d (Finsupp.single () k) (expand p b) = expand p ((horizontal q i)^[k] b) := by
      have hd : Commutes d := fun _ _ _ => rfl
      induction k generalizing b with
      | zero => rw [Finsupp.single_zero,Slice.iter_zero hd]; rfl
      | succ k ih =>
        rw [Finsupp.single_add,Slice.iter_step hd,show d () = shift i from rfl,shift_expand,
          ih,Function.iterate_succ_apply]
    apply PowerSeries.ext
    intro k
    rw [axis_coeff,he,eval₂Hom_C]
    change j (MvPowerSeries.constantCoeff (Slice.iter d (Finsupp.single () k) (expand p a))) /
      (Slice.fact (Finsupp.single () k) : L) = _
    rw [hh,expand,Slice.pull,Slice.base_const]
    simp [Slice.fact]
  intro a
  rw [RingHom.comp_apply,transfer,map_X,view,eval₂Hom_X',Function.comp_apply]
  apply PowerSeries.ext
  intro k
  rw [axis_coeff,PowerSeries.coeff_C]
  cases k with
  | zero => simp
  | succ k =>
    have hh (m : ℕ) : (diffAxis q i)^[m] 0 = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply,diffAxis,dx_zero,ih]
    rw [Function.iterate_succ_apply,diffAxis,dx_X,hh,map_zero,zero_div,ite_eq_right (by omega)]

lemma view_scale {G : symbols n K} {d : ℕ} (hg : G.IsHomogeneous d) (z : L) :
    view j (z • η) i G = (PowerSeries.C z)^d * view j η i G := by
  have he : PowerSeries.C ∘ (z • η) = PowerSeries.C z • (PowerSeries.C ∘ η) := by
    funext a
    simp
  have hh := (hg.map (restrictAxis j i)).eval_smul (PowerSeries.C z) (PowerSeries.C ∘ η)
  rw [← he,eval_map,eval_map] at hh
  exact hh

end Gromov.CurvedNonlinear.Characteristic.Flow
end
