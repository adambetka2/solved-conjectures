module

public import Fusion.Geometry.DirectResponse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open CellTest MeasureTheory

namespace Flight

structure Margins where
  α : ℝ
  l : ℝ
  r : ℝ
  Y : ℝ
  n : ℕ
  m : ℕ

namespace Margins

variable (M : Margins) (c : Cell) (d : DriveRange) (k θ : ℝ)

def valid : Prop :=
  0 < M.α ∧ M.α ≤ M.l ∧ 0 < M.r ∧ 0 ≤ M.Y ∧ 1 ≤ M.n ∧ 4 ≤ M.m ∧ Even M.m

def fed : Prop :=
  ∀ x, |x-c.d| ≤ c.w+c.b →
    let z := axes d.e (bentX k x (c.sourceY x),bentY k x (c.sourceY x))
    M.l ≤ z.1 ∧ |z.2| ≤ M.Y

def force (c : Cell) (d : DriveRange) (k q : ℝ) : ℝ :=
  d.net*q + k^2*c.a^2*(c.R+c.Q)

def ready : Prop :=
  (M.n:ℝ)+shearCap c k θ+(M.n+1:ℝ)*c.a^2/M.α^2+force c d k (sideWidth c d.e)/M.α ≤
    d.floorRate c k θ ∧
  (M.m:ℝ)+shearCap c k θ+(M.m-1:ℝ)*c.a^2/M.r^2+force c d k (reach c d.e)/M.r ≤
    d.floorRate c k θ

def back : ℝ := 3*(M.α/M.l)^M.n

def side (T : ℝ) : ℝ :=
  let q := sideWidth c d.e
  (M.Y/q)^M.m + (M.m:ℝ)/q^M.m * M.r^(M.m-4) *
    (force c d k (reach c d.e)*M.r+(M.m-1:ℝ)*c.a^2)*T

end Margins
end Flight

open Flight

def PlateCaptureTarget : Prop :=
  ∀ (c : Cell) (k θ : ℝ), Island.admissible c k θ →
    ∀ d : DriveRange, d.valid → ∀ v : Flow c, d.fits k θ v →
    ∀ (M : Margins), M.valid → M.fed c d k → M.ready c d k θ →
    ∀ F : Flux c, F.movingSteady k θ v →
      backLoss F d.e ≤ M.back ∧ crossLoss F d.e ≤ M.side c d k F.weighted ∧
      1-F.leader d.e ≤ M.back + M.side c d k F.weighted

end Fusion.Geometry
