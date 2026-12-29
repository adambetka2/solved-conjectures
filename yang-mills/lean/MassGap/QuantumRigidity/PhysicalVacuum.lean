module

public import MassGap.QuantumRigidity.PhysicalHamiltonian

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

theorem gaugeWave_abs {M : LocalModel N n r k} (L : PlaquetteGeometry M v)
    (g : Fin v → SUN N) (x : WaveHilbert N (n+1)) :
    gaugeWave L g (absWave x) = absWave (gaugeWave L g x) := by
  apply Lp.ext
  let T := linkTransform (gaugeLeft L g) (gaugeRight L g)
  let hT := linkTransform_preserving (gaugeLeft L g) (gaugeRight L g)
  have h1 := Lp.coeFn_compMeasurePreserving (absWave x) hT
  have h2 := hT.quasiMeasurePreserving.ae_eq_comp (absWave_ae x)
  have h3 := Lp.coeFn_compMeasurePreserving x hT
  have h4 := absWave_ae (gaugeWave L g x)
  filter_upwards [h1,h2,h3,h4] with u ha hb hc hd
  change (Lp.compMeasurePreserving T hT (absWave x)) u = absWave (gaugeWave L g x) u
  rw [ha,hd]
  change absWave x (T u) = |(Lp.compMeasurePreserving T hT x) u|
  rw [hc]
  exact hb

theorem physicalAbs_mem {M : LocalModel N n r k} (L : PlaquetteGeometry M v)
    (x : WaveHilbert N (n+1)) (hx : x ∈ physicalSector L) : absWave x ∈ physicalSector L := by
  intro g
  rw [gaugeWave_abs L g,hx g]

theorem physical_nonnegative_ground_eigen (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) :
    ∃ x : (fullHamiltonian M κ J hκ).domain, ‖x.val‖=1 ∧
      x.val ∈ physicalSector L ∧ fullHamiltonian M κ J hκ x = fullBottom M κ J • x.val ∧
      (∀ᵐ u ∂restHaar N (n+1), 0 ≤ x.val u) := by
  obtain ⟨x,hx,hP,hE⟩ := physical_ground_eigen M L κ J hκ hJ
  obtain ⟨z,hz⟩ := x.property
  have harg : x = Harg M κ J hκ z := Subtype.ext hz.symm
  let w := weakSolve graphInclusion (potentialInclusion M J) κ hκ z
  have hw : graphInclusion w = x.val := hz
  have hwNorm : ‖graphInclusion w‖=1 := hw ▸ hx
  have hwE : fullClosedForm M κ J w w = groundEnergy M κ J hκ := by
    have hh := fullClosedForm_resolvent M κ J hκ z w
    change fullClosedForm M κ J w w = inner ℝ (fullHamiltonian M κ J hκ (Harg M κ J hκ z)) (graphInclusion w) at hh
    rw [← harg,hw,hE,real_inner_smul_left,real_inner_self_eq_norm_sq,hx,one_pow,mul_one] at hh
    rw [groundEnergy_eq_fullBottom M κ J hκ hJ]
    exact hh
  obtain ⟨y,hy,hyNorm,hyE⟩ := closedMinimizer_abs M κ J hκ hJ w hwNorm hwE
  obtain ⟨a,ha,haE⟩ := closedMinimizer_eigen M κ J hκ hJ y hyNorm hyE
  have hAbs : a.val = absWave x.val := by rw [ha,hy,hw]
  refine ⟨a,ha ▸ hyNorm,?_,haE,?_⟩
  · rw [hAbs]; exact physicalAbs_mem L _ hP
  · rw [hAbs]
    filter_upwards [absWave_ae x.val] with u hu
    rw [hu]
    exact abs_nonneg _

theorem physical_nonnegative_vacuum (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) :
    ∃ x : (physicalHamiltonian M L κ J hκ hJ).domain, ‖x.val‖=1 ∧
      physicalHamiltonian M L κ J hκ hJ x = fullBottom M κ J • x.val ∧
      (∀ᵐ u ∂restHaar N (n+1), 0 ≤ x.val.val u) := by
  obtain ⟨z,hz,hP,hE,hpos⟩ := physical_nonnegative_ground_eigen M L κ J hκ hJ
  let x : physicalSector L := ⟨z.val,hP⟩
  have hx : x ∈ (physicalHamiltonian M L κ J hκ hJ).domain :=
    (physicalDomain_iff M L κ J hκ hJ x).mpr z.property
  refine ⟨⟨x,hx⟩,hz,?_,hpos⟩
  apply Subtype.ext
  rw [physicalHamiltonian_apply]
  exact hE

end SUNRigidity
end YMMassGap
