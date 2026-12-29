module

public import Fusion.Geometry.ReversalBench
public import Fusion.Transport.FastFlow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set MeasureTheory Transport Island

def Drive.mixed (E : Drive) (β ω : ℝ) : ElectricField :=
  E.planar (ω/(E.scale*E.metric)) (fun t => -(β/(E.scale*E.metric))*t)

structure Rig where
  D : Hardware
  S : Section
  K : ℝ
  V : ℝ
  E : Drive
  c : Cell

namespace Rig

variable (T : Rig)

def ready : Prop :=
  T.D.bendFits T.S T.K ∧ T.D.legFits T.S T.K T.V ∧
  T.D.planeError T.S T.K T.V < T.D.planeDistance T.S ∧ T.E.ℓ = T.D.ℓ ∧
  T.E.B.k ∈ Ioc 0 T.K ∧ T.E.B.m = T.S.M ∧ T.S.state T.S.M T.E.B.A T.E.B.Z ∧
  |T.E.B.u| ≤ T.S.I ∧ T.D.bendMatch T.S T.E.B.A T.E.B.Z T.E.B.u T.c

def drift (e β ω : ℝ) : Flow T.c := T.E.flow T.c e (T.E.mixed β ω)

def runs (e β ω : ℝ) (F : Flux T.c) : Prop :=
  F.movingSteady T.E.B.k T.E.θ (T.drift e β ω)

def exactFace (σ : ℝ) (F : Flux T.c) (μ : Landing T.c) : Prop :=
  T.D.lands T.V T.E.B σ F μ ∧ ∀ᵐ z ∂(μ : Measure (Segment T.c.Q × ℝ)),
    T.E.B.register T.D.C.D T.D.P.R σ z.2 = z.1.val

def exactCamera (F : Flux T.c) (P : Camera T.c) : Prop :=
  P.survey = ⟨T.E.B,T.E.B,0⟩ ∧ P.read = (fun _ => id) ∧
    T.exactFace 1 F P.up ∧ T.exactFace (-1) F P.down

def pooled (J : Detector) (B Ω : ℝ) (q : J.Counts) : Prop :=
  (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
  (∀ e β ω, |e| = 1 → B ≤ β → |ω| ≤ Ω →
    (∃ F P, T.runs e β ω F ∧ T.exactCamera F P) ∧
    ∀ F P, T.runs e β ω F → T.exactCamera F P → P.report T.D T.S T.K T.V J F true q) ∧
  ∀ β, B ≤ β → ∀ g : ℝ → J.Counts → J.Counts → ℝ,
    ∃ ω, |ω| = Ω ∧ Ω ≤ |g β q q - ω|

end Rig

def ElectricRigTarget : Prop :=
  ∀ T : Rig, T.ready →
    (∀ e β ω, |e| = 1 → 0 ≤ β →
      let v := T.drift e β ω
      v = swirl T.c T.E.B.k T.E.θ e β ω ∧
      Island.transverse (v-crossed T.c T.E.B.k T.E.θ (e*ω)) 0 ∧
      Continuous v ∧ limited v (β+|ω|) ∧ ∃ F, T.runs e β ω F) ∧
    ∀ F : Flux T.c, (∃ P, T.exactCamera F P) ∧
      ∀ P, T.exactCamera F P → ∀ J : Detector, T.D.P.R*T.D.labelError T.V ≤ J.δ →
        P.calibrated T.D T.S T.K T.V J F ∧ P.counts T.D T.K T.V J F true = F.idealBins J

def PooledTarget : Prop :=
  (∀ T : Rig, T.ready → 0 < T.c.w → ∀ Ω, 0 ≤ Ω →
    ∀ J : Detector, J.A = T.c.R*T.c.Q → T.D.P.R*T.D.labelError T.V ≤ J.δ → 0 < J.ε →
      ∃ B, 0 < B ∧ ∃ q, T.pooled J B Ω q) ∧
  ∀ (H : Bench) (E : Drive) (c : Cell), H.ready → H.setting E.B → E.ℓ = H.ℓ →
    H.matched E.B c → ∀ Ω, 0 ≤ Ω →
      let T : Rig := ⟨H.device,H.station,H.K,8,E,c⟩
      ∃ B, 0 < B ∧ ∃ q, T.pooled H.meter B Ω q ∧ H.signal q q = 0 ∧
        ∀ e β ω, |e| = 1 → B ≤ β → |ω| ≤ Ω → ∀ F, T.runs e β ω F →
          H.report E.B (T.drift e β ω) F q

end Fusion.Geometry
