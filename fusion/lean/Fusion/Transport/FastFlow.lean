module

public import Fusion.Transport.Shear
public import Fusion.Transport.EdgeMass
public import Fusion.Geometry.Detector

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set Classical

variable {S : Cell}

def Island.swirl (S : Cell) (k θ e β ω : ℝ) : Flow S := fun z =>
  let t := e*√(Geometry.heightSq k z.1 z.2)*strength k θ z.1 z.2
  (t*(β*z.1.val+ω*z.2.val),t*(ω*z.1.val-β*z.2.val))

def Flux.turns (F : Flux S) (k θ e β ω Ω : ℝ) : Prop :=
  |e| = 1 ∧ 0 ≤ β ∧ |ω| ≤ Ω ∧ F.movingSteady k θ (swirl S k θ e β ω)

def Flux.idealBins (F : Flux S) (J : Detector) : J.Counts :=
  fun i => F.output (fun z => if J.index (z.1*z.2) = i then 1 else 0)

def Flux.onLabels (F : Flux S) (E : Set ℝ) : ℝ :=
  F.output (fun z => if z.1*z.2 ∈ E then 1 else 0)

def Flux.leader (F : Flux S) (e : ℝ) : ℝ :=
  if e = 1 then load F.plus else load F.high

def Flux.perFace (F G : Flux S) (ε : ℝ) : Prop :=
  ∀ E : Set ℝ, MeasurableSet E → OrdConnected E →
    |trace F.plus (fun y => if S.R*y ∈ E then 1 else 0) -
      trace G.plus (fun y => if S.R*y ∈ E then 1 else 0)| ≤ ε ∧
    |trace F.minus (fun y => if -S.R*y ∈ E then 1 else 0) -
      trace G.minus (fun y => if -S.R*y ∈ E then 1 else 0)| ≤ ε ∧
    |trace F.high (fun x => if S.Q*x ∈ E then 1 else 0) -
      trace G.high (fun x => if S.Q*x ∈ E then 1 else 0)| ≤ ε ∧
    |trace F.low (fun x => if -S.Q*x ∈ E then 1 else 0) -
      trace G.low (fun x => if -S.Q*x ∈ E then 1 else 0)| ≤ ε

def FastFlowTarget : Prop :=
  ∀ (S : Cell) (k θ e β ω : ℝ), Island.admissible S k θ → |e| = 1 → 0 ≤ β →
    let v := swirl S k θ e β ω
    Continuous v ∧ limited v (β+|ω|) ∧ ∃ F : Flux S, F.movingSteady k θ v

def FastRangeTarget : Prop :=
  ∀ R Q Θ Ω aMax : ℝ, 0 < R → 0 < Q → 0 ≤ Θ → 0 ≤ Ω → 0 < aMax →
    ∃ C : ℝ, 0 < C ∧
    ∀ (S : Cell) (F G : Flux S) (k θ d e β ω e' β' ω' : ℝ),
      S.R = R → S.Q = Q → S.a ≤ aMax → Island.admissible S k θ → θ ≤ Θ →
      0 < d → d ≤ R*Q → F.turns k θ e β ω Ω → G.turns k θ e' β' ω' Ω →
      C ≤ β*d^2 → C ≤ β'*d^2 →
      ∀ E : Set ℝ, MeasurableSet E → OrdConnected E →
        let D := |F.onLabels E-G.onLabels E|
        (0 < S.m → S.m ≤ 1 → ∀ q h : ℝ, 1 ≤ q → 1 ≤ S.m*q^2 → 0 < h →
          coversWidth S (√d) h → D ≤ 768*q*h) ∧
        (∀ u, 0 < S.w → 0 < u → (∀ x, |x-S.d| ≤ S.w+S.b → u ≤ |deriv (sampleLabel S k) x|) →
          D ≤ 1536*d/(u*S.w)) ∧
        (0 < S.m → S.m ≤ 1 → 0 < S.w → 0 < S.p → outsideRoot S k →
          D ≤ 192*d/(S.m*S.b*S.w))

def CommonReportTarget : Prop :=
  ∀ (S : Cell) (k θ Ω : ℝ) (J : Detector), Island.admissible S k θ →
    0 < S.m → S.m ≤ 1 → 0 < S.w → 0 ≤ Ω → J.A = S.R*S.Q → 0 < J.ε →
    ∃ B : ℝ, 0 < B ∧ ∃ q : J.Counts, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      ∀ e β ω : ℝ, |e| = 1 → B ≤ β → |ω| ≤ Ω → ∀ F : Flux S,
        F.movingSteady k θ (swirl S k θ e β ω) → J.distance q (F.idealBins J) ≤ J.ε

def DominantFaceTarget : Prop :=
  ∀ R Q Θ Ω aMax l : ℝ, 0 < R → 0 < Q → 0 ≤ Θ → 0 ≤ Ω → 0 < aMax → 0 < l →
    ∃ C : ℝ, 0 < C ∧
    ∀ (S : Cell) (F : Flux S) (k θ e β ω : ℝ),
      S.R = R → S.Q = Q → S.a ≤ aMax → Island.admissible S k θ → θ ≤ Θ → S.insidePad k l →
      F.turns k θ e β ω Ω → β*F.weighted ≤ C ∧ β*(1-F.leader e) ≤ C

def SeparateReportTarget : Prop :=
  ∀ R Q Θ Ω aMax l m₀ w₀ ε : ℝ, 0 < R → 0 < Q → 0 ≤ Θ → 0 ≤ Ω → 0 < aMax →
    0 < l → 0 < m₀ → 0 < w₀ → 0 < ε →
    ∃ B : ℝ, 0 < B ∧
    ∀ (S : Cell) (F G : Flux S) (k θ e β ω β' ω' : ℝ),
      S.R = R → S.Q = Q → S.a ≤ aMax → Island.admissible S k θ → θ ≤ Θ → S.insidePad k l →
      m₀ ≤ S.m → S.m ≤ 1 → w₀ ≤ S.w → F.turns k θ e β ω Ω → G.turns k θ e β' ω' Ω →
      B ≤ β → B ≤ β' → F.perFace G ε

end Fusion.Transport
