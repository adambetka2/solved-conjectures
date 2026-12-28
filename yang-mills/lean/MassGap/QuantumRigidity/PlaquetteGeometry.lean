module

public import MassGap.QuantumRigidity.GaugeGraph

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
variable {N n r k v : ℕ}

def orientedStart (s t : Fin (n+1) → Fin v) (a : SignedLink n) : Fin v :=
  if a.inverse then t a.link.succ else s a.link.succ

def orientedEnd (s t : Fin (n+1) → Fin v) (a : SignedLink n) : Fin v :=
  if a.inverse then s a.link.succ else t a.link.succ

structure PlaquetteGeometry (M : LocalModel N n r k) (v : ℕ) where
  src : Fin (n+1) → Fin v
  dst : Fin (n+1) → Fin v
  restCycle : ∀ p : Fin r,
    orientedEnd src dst (M.rest p 0) = orientedStart src dst (M.rest p 1) ∧
    orientedEnd src dst (M.rest p 1) = orientedStart src dst (M.rest p 2) ∧
    orientedEnd src dst (M.rest p 2) = orientedStart src dst (M.rest p 3) ∧
    orientedEnd src dst (M.rest p 3) = orientedStart src dst (M.rest p 0)
  incidentCycle : ∀ p : Fin k,
    orientedEnd src dst (M.staple p 0) = orientedStart src dst (M.staple p 1) ∧
    orientedEnd src dst (M.staple p 1) = orientedStart src dst (M.staple p 2) ∧
    orientedEnd src dst (M.staple p 2) = src 0 ∧
    dst 0 = orientedStart src dst (M.staple p 0)

def gaugeLeft {M : LocalModel N n r k} (L : PlaquetteGeometry M v) (g : Fin v → SUN N) :
    RestCfg N (n+1) := fun e => g (L.src e)

def gaugeRight {M : LocalModel N n r k} (L : PlaquetteGeometry M v) (g : Fin v → SUN N) :
    RestCfg N (n+1) := fun e => (g (L.dst e))⁻¹

def gaugeConfig {M : LocalModel N n r k} (L : PlaquetteGeometry M v) (g : Fin v → SUN N) :
    RestCfg N (n+1) → RestCfg N (n+1) :=
  linkTransform (gaugeLeft L g) (gaugeRight L g)

def gaugeWave {M : LocalModel N n r k} (L : PlaquetteGeometry M v) (g : Fin v → SUN N) :
    WaveHilbert N (n+1) →ₗᵢ[ℝ] WaveHilbert N (n+1) :=
  waveTransform (gaugeLeft L g) (gaugeRight L g)

theorem gaugeWave_inverse {M : LocalModel N n r k} (L : PlaquetteGeometry M v) (g : Fin v → SUN N)
    (x : WaveHilbert N (n+1)) : gaugeWave L g⁻¹ (gaugeWave L g x) = x := by
  have ha : gaugeLeft L g⁻¹ = (gaugeLeft L g)⁻¹ := rfl
  have hb : gaugeRight L g⁻¹ = (gaugeRight L g)⁻¹ := rfl
  unfold gaugeWave
  rw [ha,hb,waveTransform_inverse]

theorem signedEval_gauge (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (g : Fin v → SUN N) (x : RestCfg N (n+1)) (a : SignedLink n) :
    a.eval (splitCfg (gaugeConfig L g x)).2 =
      g (orientedStart L.src L.dst a) * a.eval (splitCfg x).2 * (g (orientedEnd L.src L.dst a))⁻¹ := by
  cases h : a.inverse <;>
    simp [SignedLink.eval,h,orientedStart,orientedEnd,splitCfg,gaugeConfig,linkTransform,gaugeLeft,gaugeRight] ; group

theorem gauge_restHol (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (g : Fin v → SUN N) (x : RestCfg N (n+1)) (p : Fin r) :
    M.restHol p (splitCfg (gaugeConfig L g x)).2 =
      g (orientedStart L.src L.dst (M.rest p 0)) * M.restHol p (splitCfg x).2 *
        (g (orientedStart L.src L.dst (M.rest p 0)))⁻¹ := by
  obtain ⟨h0,h1,h2,h3⟩ := L.restCycle p
  unfold LocalModel.restHol
  simp_rw [signedEval_gauge M L g x,h0,h1,h2,h3]
  group

theorem gauge_incHol (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (g : Fin v → SUN N) (x : RestCfg N (n+1)) (p : Fin k) :
    M.stapleHol p (splitCfg (gaugeConfig L g x)).2 * (splitCfg (gaugeConfig L g x)).1 =
      g (orientedStart L.src L.dst (M.staple p 0)) *
        (M.stapleHol p (splitCfg x).2 * (splitCfg x).1) *
        (g (orientedStart L.src L.dst (M.staple p 0)))⁻¹ := by
  obtain ⟨h0,h1,h2,h3⟩ := L.incidentCycle p
  have he : (splitCfg (gaugeConfig L g x)).1 = g (L.src 0)*(splitCfg x).1*(g (L.dst 0))⁻¹ := rfl
  unfold LocalModel.stapleHol
  rw [he]
  simp_rw [signedEval_gauge M L g x,h0,h1,h2,h3]
  group

theorem normTrace_conjugate [Fact (2 ≤ N)] (a u : SUN N) : normTrace (a*u*a⁻¹) = normTrace u := by
  rw [normTrace_mul_comm (a*u) a⁻¹,← mul_assoc,inv_mul_cancel,one_mul]

theorem fullPotential_gauge [Fact (2 ≤ N)] (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (J : ℝ) (g : Fin v → SUN N) (x : RestCfg N (n+1)) :
    fullPotential M J (gaugeConfig L g x) = fullPotential M J x := by
  unfold fullPotential LocalModel.restPotential LocalModel.incPotential
  simp_rw [gauge_restHol M L g x, gauge_incHol M L g x,normTrace_conjugate]

end SUNRigidity
end YMMassGap
