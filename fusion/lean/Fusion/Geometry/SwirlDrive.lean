module

public import Fusion.Geometry.ElectricRig
public import Fusion.Geometry.BentDomain
public import Fusion.Geometry.AxialLimit
public import Fusion.Transport.FastRange

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Rig

open Set Real Transport Island

variable {T : Rig} {e β ω σ : ℝ} {F : Flux T.c} {P : Camera T.c}

theorem matched (hr : T.ready) :
    T.D.bendMatch T.S T.E.B.A T.E.B.Z T.E.B.u T.c := hr.2.2.2.2.2.2.2.2

theorem radii (hr : T.ready) : T.c.R = T.D.P.R ∧ T.c.Q = T.D.C.Q :=
  ⟨(matched hr).2.1,(matched hr).2.2.1⟩

theorem guide (hr : T.ready) : T.E.θ = T.D.coefficient T.S := by
  rw [Drive.θ,Magnet.inverseGuide,hr.2.2.2.1,hr.2.2.2.2.2.1]
  rfl

theorem admissible (hr : T.ready) : Island.admissible T.c T.E.B.k T.E.θ := by
  rw [guide hr]
  exact Hardware.admissible_bend hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.2.1
    hr.2.2.2.2.2.2.2.1 (matched hr)

theorem survey_valid (hr : T.ready) : (Survey.mk T.E.B T.E.B 0).valid T.S T.K := by
  obtain ⟨_,_,_,_,hk,hm,hs,hu,_⟩ := hr
  exact ⟨hk,rfl,hm,hm,hs,hu,hs,hu,le_rfl⟩

theorem electric_swirl (hr : T.ready) (he : |e| = 1) (β ω : ℝ) :
    T.drift e β ω = swirl T.c T.E.B.k T.E.θ e β ω ∧
    Island.transverse (T.drift e β ω-crossed T.c T.E.B.k T.E.θ (e*ω)) 0 := by
  let a := T.E.scale * T.E.metric
  let f : ℝ → ℝ := fun t => -(β/a)*t
  have ha : 0 < a := by
    have := T.E.length
    have := T.E.gradient
    have := T.E.capacity
    have := T.E.conduction
    unfold a Drive.scale Drive.metric
    positivity
  have h := admissible hr
  have hd : T.E.valid T.c := ⟨h.1,h.2.1⟩
  have hf (x : ℝ) : HasDerivAt f (-(β/a)) x := by
    simpa [f] using (hasDerivAt_id' x).const_mul (-(β/a))
  obtain ⟨h₁,h₂⟩ := (electric_drivers T.E T.c e hd he).1 (ω/a) f
    (fun x => (hf x).differentiableAt)
  have he' : T.E.scale*T.E.metric*(ω/a) = ω := mul_div_cancel₀ _ ha.ne'
  rw [he'] at h₁
  refine ⟨?_,h₁⟩
  funext z
  have h₃ := (h₂ z).1
  have hb : T.E.scale*T.E.metric*(-(β/a)) = -β := by rw [mul_neg,mul_div_cancel₀ _ ha.ne']
  rw [he',(hf _).deriv,hb] at h₃
  exact h₃.trans (by unfold swirl; dsimp only; congr 1 <;> ring)

end Fusion.Geometry.Rig
