module

public import Fusion.Geometry.Flight
public import Fusion.Transport.StreamBarrier
public import Fusion.Transport.DriftInverse
public import Fusion.Transport.DriftSpread
public import Fusion.Transport.PlateRate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open CellTest MeasureTheory

namespace Flight

structure DriveRange where
  e : ℝ
  β : ℝ
  ω : ℝ
  ν : ℝ
  ζ : ℝ

variable {c : Cell}

def potential (R : ℝ) : Test := fun z => (R^2-z.1^2)*(1+z.2^2/R^2)/2

def axes (e : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := if e = 1 then z else z.swap

def reach (c : Cell) (e : ℝ) : ℝ := if e = 1 then c.R else c.Q

def receiver (c : Cell) (e : ℝ) : Test := potential (reach c e) ∘ axes e

def charge (c : Cell) (k e : ℝ) : ℝ := bentInput c k (fun x y => receiver c e (x,y))

def crossLoss (F : Flux c) (e : ℝ) : ℝ :=
  if e = 1 then F.escape else load F.plus + load F.minus

def backLoss (F : Flux c) (e : ℝ) : ℝ := if e = 1 then load F.minus else load F.low

def occupation (F : Flux c) (k θ : ℝ) : ℝ := bulk F k θ (fun z => z.1^2+z.2^2)

def shearCap (c : Cell) (k θ : ℝ) : ℝ :=
  min ((k^2+2*θ)*c.diameterSq) (k^2*c.diameterSq+1/2)

namespace DriveRange

variable (d : DriveRange)

def valid : Prop := |d.e| = 1 ∧ 0 ≤ d.β ∧ 0 ≤ d.ν ∧ 0 ≤ d.ζ

def fits (k θ : ℝ) (v : Flow c) : Prop :=
  ∀ z, ∃ b w, |b-d.β| ≤ d.ν ∧ |w-d.ω| ≤ d.ζ ∧ v z = swirl c k θ d.e b w z

def net : ℝ := |d.ω| + d.ζ

def floorRate (c : Cell) (k θ : ℝ) : ℝ := (d.β-d.ν)*c.minimumGain k θ

def cost (c : Cell) (k θ : ℝ) : ℝ :=
  max 2 (k^2*c.a^2+shearCap c k θ) + spreadCost c k d.net/(reach c d.e)^2

def response (F : Flux c) (k θ : ℝ) : Prop :=
  let T := F.weighted
  let G := occupation F k θ
  let O := F.output (receiver c d.e)
  let D := charge c k d.e
  let Δ := F.labelMoment - c.labelInput k
  let Γ := d.cost c k θ
  let h := k^2*c.a^2
  let L := c.diameterSq * crossLoss F d.e / 2
  0 ≤ O ∧ O ≤ L ∧ c.minimumGain k θ*T ≤ G ∧ G ≤ T ∧
  |d.β*G-(D-O)| ≤ d.ν*G+Γ*T ∧
  -(d.ζ*G) ≤ d.e*d.ω*G-Δ ∧ d.e*d.ω*G-Δ ≤ d.ζ*G+4*h*T ∧
  |d.β*Δ-d.e*d.ω*D| ≤ |d.ω| *(O+d.ν*G+Γ*T)+d.β*(d.ζ*G+4*h*T) ∧
  (Γ < d.floorRate c k θ →
    (D-L)/(d.β+d.ν+Γ) ≤ T ∧ T ≤ D/(d.floorRate c k θ-Γ))

end DriveRange
end Flight

open Flight

def DirectResponseTarget : Prop :=
  ∀ (c : Cell) (k θ : ℝ), Island.admissible c k θ →
    charge c k 1 = sensitivity c k id ∧
    ∀ d : DriveRange, d.valid →
      d.fits k θ (swirl c k θ d.e d.β d.ω) ∧
      ∀ v : Flow c, d.fits k θ v →
        (Continuous v → ∃ F : Flux c, F.movingSteady k θ v) ∧
        ∀ F : Flux c, F.movingSteady k θ v → d.response F k θ

end Fusion.Geometry
