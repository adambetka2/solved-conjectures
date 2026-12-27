module

public import Gromov.Curved.GradedCore
public import Gromov.Curved.Descent

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential

open Gromov.Curved Gromov.Curved.Conormal Gromov.Curved.Descent

variable {ι R : Type} {W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]
    {D : ι → Derivation ℚ R R} {δ : ι → W →+ W} {J : Ideal R} {U : Submodule R W}

def constants (δ : ι → W →+ W) (U : Submodule R W) : Submodule R W :=
  Submodule.span R {v | v ∈ U ∧ ∀ i, δ i v = 0}

omit [Algebra ℚ R] in
theorem constants_le (δ : ι → W →+ W) (U : Submodule R W) : constants δ U ≤ U :=
  Submodule.span_le.mpr fun _ h => h.1

theorem constants_stable
    (rule : ∀ i a x, δ i (a • x) = D i a • x + a • δ i x)
    (U : Submodule R W) : System D δ (constants δ U) := by
  refine ⟨rule,fun i v hv => ?_⟩
  induction hv using Submodule.span_induction with
  | mem u hu => rw [hu.2 i]; exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x hx ih =>
    rw [rule]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ ih)

theorem scalar_test (H : System D δ U) (hj : J.IsPrime) {e : W}
    (he : e ∉ sat U hj) (hz : ∀ i, δ i e = 0) {a : R} (ha : a • e ∈ sat U hj) :
    a ∈ core D J := by
  intro l
  induction l generalizing a with
  | nil => exact Classical.byContradiction fun ht => he (cancel_sat hj ht ha)
  | cons i l ih =>
    apply ih
    have hh := (H.saturate hj).closed i _ ha
    rwa [H.product,hz,smul_zero,add_zero] at hh

theorem outside_span (rule : ∀ i a x, δ i (a • x) = D i a • x + a • δ i x)
    (hj : J.IsPrime) {e : W} (he : e ∉ sat U hj) (hz : ∀ i, δ i e = 0)
    {a : R} (ha : a ∉ core D J) :
    a • e ∉ sat (constants δ U) hj := by
  intro hh
  apply ha
  apply scalar_test (constants_stable rule U) hj _ hz hh
  rintro ⟨t,ht,hu⟩
  exact he ⟨t,ht,constants_le δ U hu⟩

theorem variation_witness (rule : ∀ i a x, δ i (a • x) = D i a • x + a • δ i x)
    (hj : J.IsPrime) {e : W} (he : e ∉ sat U hj) (hz : ∀ i, δ i e = 0)
    {a : R} (ha : a ∉ core D J) (hu : a • e ∈ U) :
    ∃ i v, v ∈ U ∧ δ i v ∉ sat U hj := by
  by_contra! h
  have H : System D δ (sat U hj) := by
    refine ⟨rule,?_⟩
    rintro i x ⟨t,ht,hm⟩
    have hx : x ∈ sat U hj := ⟨t,ht,hm⟩
    have hg := h i _ hm
    rw [rule] at hg
    exact cancel_sat hj ht (((sat U hj).add_mem_iff_right ((sat U hj).smul_mem _ hx)).mp hg)
  apply ha
  apply scalar_test H hj _ hz (le_sat _ hj (le_sat _ hj hu))
  rintro ⟨t,ht,hm⟩
  exact he (cancel_sat hj ht hm)

end Gromov.Differential
end
