module

public import MassGap.QuantumRigidity.GaugeVacuum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
open scoped BigOperators ENNReal
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N n r k v : ℕ} [Fact (2 ≤ N)]

instance physicalSector_complete {M : LocalModel N n r k} (L : PlaquetteGeometry M v) :
    CompleteSpace (physicalSector L) := by
  have : IsClosed (physicalSector L : Set (WaveHilbert N (n+1))) := physicalSector_closed L
  exact IsClosed.completeSpace_coe

theorem physical_resolvent_mem (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) (x : WaveHilbert N (n+1)) (hx : x ∈ physicalSector L) :
    fullShiftResolvent M κ J hκ x ∈ physicalSector L := by
  intro g
  rw [← gauge_resolvent M L κ J hκ hJ g x,hx g]

theorem physical_resolvent_mem_iff (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) (x : WaveHilbert N (n+1)) :
    fullShiftResolvent M κ J hκ x ∈ physicalSector L ↔ x ∈ physicalSector L := by
  refine ⟨?_,physical_resolvent_mem M L κ J hκ hJ x⟩
  intro hx g
  apply fullShiftResolvent_inj M κ J hκ
  rw [gauge_resolvent M L κ J hκ hJ g x,hx g]

def physicalResolvent (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) : physicalSector L →L[ℝ] physicalSector L :=
  (fullShiftResolvent M κ J hκ).restrict (physical_resolvent_mem M L κ J hκ hJ)

theorem physicalResolvent_val (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) (x : physicalSector L) :
    (physicalResolvent M L κ J hκ hJ x).val = fullShiftResolvent M κ J hκ x.val := rfl

theorem physicalResolvent_inj (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) :
    Function.Injective (physicalResolvent M L κ J hκ hJ) := by
  intro x y he
  exact Subtype.ext (fullShiftResolvent_inj M κ J hκ (congrArg Subtype.val he))

theorem physicalResolvent_symmetric (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) (x y : physicalSector L) :
    inner ℝ (physicalResolvent M L κ J hκ hJ x) y = inner ℝ x (physicalResolvent M L κ J hκ hJ y) :=
  by
    change inner ℝ (fullShiftResolvent M κ J hκ x.val) y.val = inner ℝ x.val (fullShiftResolvent M κ J hκ y.val)
    exact formResolvent_symmetric _ _ _ _ _ _

theorem physicalResolvent_compact (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) :
    IsCompactOperator (physicalResolvent M L κ J hκ hJ) := by
  have h : IsCompactOperator (fullShiftResolvent M κ J hκ).toLinearMap := fullShiftResolvent_compact M κ J hκ
  exact h.restrict (physical_resolvent_mem M L κ J hκ hJ) (physicalSector_closed L)

def physicalHamiltonian (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) : physicalSector L →ₗ.[ℝ] physicalSector L :=
  inverseShift (physicalResolvent M L κ J hκ hJ) (physicalResolvent_inj M L κ J hκ hJ) κ

theorem physicalHamiltonian_selfAdjoint (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) : IsSelfAdjoint (physicalHamiltonian M L κ J hκ hJ) :=
  inverseShift_selfAdjoint _ _ _ (physicalResolvent_symmetric M L κ J hκ hJ)

theorem physicalHamiltonian_closed (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) : (physicalHamiltonian M L κ J hκ hJ).IsClosed :=
  (physicalHamiltonian_selfAdjoint M L κ J hκ hJ).isClosed

theorem physicalDomain_iff (M : LocalModel N n r k) (L : PlaquetteGeometry M v) (κ J : ℝ)
    (hκ : 0 < κ) (hJ : 0 ≤ J) (x : physicalSector L) :
    x ∈ (physicalHamiltonian M L κ J hκ hJ).domain ↔ x.val ∈ (fullHamiltonian M κ J hκ).domain := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z.val,congrArg Subtype.val hz⟩
  · rintro ⟨z,hz⟩
    have hzP : z ∈ physicalSector L := (physical_resolvent_mem_iff M L κ J hκ hJ z).mp (hz ▸ x.property)
    exact ⟨⟨z,hzP⟩,Subtype.ext hz⟩

def physicalDomainLift (M : LocalModel N n r k) (L : PlaquetteGeometry M v) (κ J : ℝ)
    (hκ : 0 < κ) (hJ : 0 ≤ J) (x : (physicalHamiltonian M L κ J hκ hJ).domain) :
    (fullHamiltonian M κ J hκ).domain :=
  ⟨x.val.val,(physicalDomain_iff M L κ J hκ hJ x.val).mp x.property⟩

theorem physicalHamiltonian_apply (M : LocalModel N n r k) (L : PlaquetteGeometry M v) (κ J : ℝ)
    (hκ : 0 < κ) (hJ : 0 ≤ J) (x : (physicalHamiltonian M L κ J hκ hJ).domain) :
    (physicalHamiltonian M L κ J hκ hJ x).val =
      fullHamiltonian M κ J hκ (physicalDomainLift M L κ J hκ hJ x) := by
  obtain ⟨z,hz⟩ := x.property
  have hx : x = inverseShift_arg (physicalResolvent M L κ J hκ hJ)
      (physicalResolvent_inj M L κ J hκ hJ) κ z := Subtype.ext hz.symm
  have hh : physicalDomainLift M L κ J hκ hJ x = Harg M κ J hκ z.val := Subtype.ext (congrArg (fun w : physicalSector L => w.val) hz.symm)
  rw [hh,hx]
  change (inverseShift (physicalResolvent M L κ J hκ hJ) (physicalResolvent_inj M L κ J hκ hJ) κ
    (inverseShift_arg _ _ _ z)).val =
    inverseShift (fullShiftResolvent M κ J hκ) (fullShiftResolvent_inj M κ J hκ) κ
      (inverseShift_arg _ _ _ z.val)
  rw [inverseShift_apply,inverseShift_apply]
  rfl

theorem physicalHamiltonian_ground (M : LocalModel N n r k) (L : PlaquetteGeometry M v) (κ J : ℝ)
    (hκ : 0 < κ) (hJ : 0 ≤ J) :
    ∃ x : (physicalHamiltonian M L κ J hκ hJ).domain, ‖x.val‖=1 ∧
      physicalHamiltonian M L κ J hκ hJ x = fullBottom M κ J • x.val := by
  obtain ⟨z,hz,hP,hE⟩ := physical_ground_eigen M L κ J hκ hJ
  let x : physicalSector L := ⟨z.val,hP⟩
  have hx : x ∈ (physicalHamiltonian M L κ J hκ hJ).domain :=
    (physicalDomain_iff M L κ J hκ hJ x).mpr z.property
  refine ⟨⟨x,hx⟩,hz,?_⟩
  apply Subtype.ext
  rw [physicalHamiltonian_apply]
  exact hE

end SUNRigidity
end YMMassGap
