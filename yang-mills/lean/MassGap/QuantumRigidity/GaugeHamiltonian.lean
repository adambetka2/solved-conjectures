module

public import MassGap.QuantumRigidity.PlaquetteGeometry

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

def gaugeGraph {M : LocalModel N n r k} (L : PlaquetteGeometry M v) (g : Fin v → SUN N) :
    closedGraph N (n+1) →L[ℝ] closedGraph N (n+1) :=
  closedTransform (by have h : 2 ≤ N := Fact.out; omega) (gaugeLeft L g) (gaugeRight L g)

theorem gaugeGraph_wave {M : LocalModel N n r k} (L : PlaquetteGeometry M v) (g : Fin v → SUN N)
    (x : closedGraph N (n+1)) :
    graphInclusion (gaugeGraph L g x) = gaugeWave L g (graphInclusion x) :=
  closedTransform_wave _ _ _ _

theorem gaugeGraph_inverse {M : LocalModel N n r k} (L : PlaquetteGeometry M v) (g : Fin v → SUN N)
    (x : closedGraph N (n+1)) : gaugeGraph L g⁻¹ (gaugeGraph L g x) = x := by
  apply graphInclusion_injective
  rw [gaugeGraph_wave,gaugeGraph_wave,gaugeWave_inverse]

theorem gaugeGraph_form_core (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hJ : 0 ≤ J) (g : Fin v → SUN N) (f : RestState N (n+1)) :
    fullClosedForm M κ J (gaugeGraph L g (coreInclusion f)) (gaugeGraph L g (coreInclusion f)) =
      fullClosedForm M κ J (coreInclusion f) (coreInclusion f) := by
  unfold gaugeGraph
  rw [closedTransform_core, fullClosedForm_rest_core M κ J hJ, fullClosedForm_rest_core M κ J hJ,
    transformState_axisEnergy]
  congr 1
  have heq : (fun x : RestCfg N (n+1) => fullPotential M J x *
      ((transformState (by have h : 2 ≤ N := Fact.out; omega) (gaugeLeft L g) (gaugeRight L g) f).wave x)^2) =
      fun x => fullPotential M J (gaugeConfig L g x) * (f.wave (gaugeConfig L g x))^2 := by
    funext x
    change fullPotential M J x*(f.wave (gaugeConfig L g x))^2 =
      fullPotential M J (gaugeConfig L g x)*(f.wave (gaugeConfig L g x))^2
    rw [fullPotential_gauge M L J g x]
  rw [heq]
  exact linkTransform_integral (gaugeLeft L g) (gaugeRight L g)
    (fun x => fullPotential M J x*(f.wave x)^2)

theorem gaugeGraph_form (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hJ : 0 ≤ J) (g : Fin v → SUN N) (x : closedGraph N (n+1)) :
    fullClosedForm M κ J (gaugeGraph L g x) (gaugeGraph L g x) =
      fullClosedForm M κ J x x := by
  apply (coreInclusion_dense (N := N) (n := n)).induction_on
    (p := fun y => fullClosedForm M κ J (gaugeGraph L g y) (gaugeGraph L g y) =
      fullClosedForm M κ J y y) x
  · exact isClosed_eq ((fullClosedForm_cont M κ J).comp (gaugeGraph L g).continuous) (fullClosedForm_cont M κ J)
  · exact gaugeGraph_form_core M L κ J hJ g

theorem gaugeGraph_shifted_diag (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hJ : 0 ≤ J) (g : Fin v → SUN N) (x : closedGraph N (n+1)) :
    shiftedBilin (potentialInclusion M J) κ (gaugeGraph L g x) (gaugeGraph L g x) =
      shiftedBilin (potentialInclusion M J) κ x x := by
  have h := gaugeGraph_form M L κ J hJ g x
  unfold fullClosedForm at h
  rw [gaugeGraph_wave,(gaugeWave L g).inner_map_map] at h
  linarith

theorem shifted_diag_add {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (q : G →L[ℝ] H) (κ : ℝ) (x y : G) :
    shiftedBilin q κ (x+y) (x+y) = shiftedBilin q κ x x +
      2*shiftedBilin q κ x y+shiftedBilin q κ y y := by
  have hmap := map_add (shiftedBilin q κ) x y
  rw [hmap]
  change shiftedBilin q κ x (x+y) + shiftedBilin q κ y (x+y) = _
  rw [map_add (shiftedBilin q κ x),map_add (shiftedBilin q κ y),shiftedBilin_symm q κ y x]
  ring

theorem gaugeGraph_shifted (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hJ : 0 ≤ J) (g : Fin v → SUN N) (x y : closedGraph N (n+1)) :
    shiftedBilin (potentialInclusion M J) κ (gaugeGraph L g x) (gaugeGraph L g y) =
      shiftedBilin (potentialInclusion M J) κ x y := by
  have h := gaugeGraph_shifted_diag M L κ J hJ g (x+y)
  rw [map_add,shifted_diag_add,shifted_diag_add,
    gaugeGraph_shifted_diag M L κ J hJ g x,gaugeGraph_shifted_diag M L κ J hJ g y] at h
  linarith

theorem gauge_weakSolve (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) (g : Fin v → SUN N) (z : WaveHilbert N (n+1)) :
    gaugeGraph L g (weakSolve graphInclusion (potentialInclusion M J) κ hκ z) =
      weakSolve graphInclusion (potentialInclusion M J) κ hκ (gaugeWave L g z) := by
  apply (formEquiv (potentialInclusion M J) κ hκ).injective
  apply ext_inner_right ℝ
  intro w
  have hp := (shiftedBilin_coercive (potentialInclusion M J) hκ).continuousLinearEquivOfBilin_apply
  change inner ℝ (formEquiv (potentialInclusion M J) κ hκ
      (gaugeGraph L g (weakSolve graphInclusion (potentialInclusion M J) κ hκ z))) w =
    inner ℝ (formEquiv (potentialInclusion M J) κ hκ
      (weakSolve graphInclusion (potentialInclusion M J) κ hκ (gaugeWave L g z))) w
  unfold formEquiv
  rw [hp,hp]
  let w0 := gaugeGraph L g⁻¹ w
  have hw : gaugeGraph L g w0 = w := by
    have hh := gaugeGraph_inverse L g⁻¹ w
    simpa only [inv_inv,w0] using hh
  calc
    _ = shiftedBilin (potentialInclusion M J) κ
      (gaugeGraph L g (weakSolve graphInclusion (potentialInclusion M J) κ hκ z)) (gaugeGraph L g w0) := by rw [hw]
    _ = shiftedBilin (potentialInclusion M J) κ (weakSolve graphInclusion (potentialInclusion M J) κ hκ z) w0 :=
      gaugeGraph_shifted M L κ J hJ g _ _
    _ = inner ℝ z (graphInclusion w0) := weakSolve_spec _ _ _ _ _ _
    _ = inner ℝ (gaugeWave L g z) (gaugeWave L g (graphInclusion w0)) :=
      ((gaugeWave L g).inner_map_map _ _).symm
    _ = inner ℝ (gaugeWave L g z) (graphInclusion w) := by rw [← gaugeGraph_wave,hw]
    _ = _ := (weakSolve_spec _ _ _ _ _ _).symm

theorem gauge_resolvent (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) (g : Fin v → SUN N) (z : WaveHilbert N (n+1)) :
    fullShiftResolvent M κ J hκ (gaugeWave L g z) =
      gaugeWave L g (fullShiftResolvent M κ J hκ z) := by
  change graphInclusion (weakSolve graphInclusion (potentialInclusion M J) κ hκ (gaugeWave L g z)) =
    gaugeWave L g (graphInclusion (weakSolve graphInclusion (potentialInclusion M J) κ hκ z))
  rw [← gauge_weakSolve M L κ J hκ hJ,gaugeGraph_wave]

end SUNRigidity
end YMMassGap
