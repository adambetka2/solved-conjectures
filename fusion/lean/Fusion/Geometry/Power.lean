module

public import Fusion.Geometry.Layout
public import Fusion.Transport.Boundary

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

structure Pulse where
  p : ℕ
  a₀ : ℝ
  R : ℝ
  b : ℝ
  w : ℝ
  layer_pos : 0 < a₀
  span : 0 < R
  width : 0 < b
  thickness : 0 ≤ w

namespace Pulse

variable (P : Pulse) (S : Section)

def cap : ℝ := P.R - P.w - P.b

def fits : Prop := S.extreme S.M + S.I ≤ P.cap

def signed (t d : ℝ) : ℝ := Transport.thick P.p (layer P.a₀ t) P.R P.b P.w d

def loss (m A Z u : ℝ) : ℝ := |P.signed m (S.demand m A Z - u)|

def allowance (τ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if P.w = 0 then Transport.radius P.p (layer P.a₀ t) P.R P.b P.cap (τ t)
  else Transport.thickRadius P.p (layer P.a₀ t) P.R P.b P.w P.cap (τ t)

def measured (σ H : ℝ) (τ : ℝ → ℝ) : Prop :=
  ∃ (x h : ℝ) (policy : ℝ → ℝ), h ∈ Icc 0 H ∧ S.admissible policy ∧
    ∀ m A Z e : ℝ, S.state m A Z → |e| ≤ σ →
      P.loss S m A Z (policy (Section.reading x h m A e)) ≤ τ |m|

def sensorSafe {i j : ℕ} (X : Bank i) (Y : Bank j) (τ : ℝ → ℝ) : Prop :=
  ∃ policy, S.admissible policy ∧ ∀ v m A Z, S.compatible X Y v m A Z → P.loss S m A Z (policy v) ≤ τ |m|

def mountable (B : Access) (τ : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (x y : Fin n → ℝ), (∀ i, |x i| ≤ B.J ∧ y i ∈ Icc 0 B.H) ∧
    P.sensorSafe S (B.sensors x y) silent τ

def full : Set ℝ :=
  {z | ∃ policy : ℝ → ℝ → ℝ → ℝ, (∀ m A Z, |policy m A Z| ≤ S.I) ∧
    ∀ m A Z, S.state m A Z → P.loss S m A Z (policy m A Z) ≤ z}

def observed (σ h : ℝ) : Set ℝ :=
  {z | ∃ (x : ℝ) (policy : ℝ → ℝ), S.admissible policy ∧
    ∀ m A Z e : ℝ, S.state m A Z → |e| ≤ σ →
      P.loss S m A Z (policy (Section.reading x h m A e)) ≤ z}

def fixed : Set ℝ :=
  {z | ∃ u : ℝ, |u| ≤ S.I ∧ ∀ m A Z, S.state m A Z → P.loss S m A Z u ≤ z}

def worst (r : ℝ → ℝ) : ℝ :=
  sSup ((fun t => |P.signed t (r t)|) '' Icc 0 S.M)

def informed : ℝ := P.worst S (fun t => max 0 (S.extreme t - S.I))

def one (σ h : ℝ) : ℝ := P.worst S (S.radius σ h)

def blind : ℝ := P.worst S S.extreme

def scale (E : ℝ) : ℝ := |Transport.thick P.p P.a₀ P.R P.b P.w E|

def ratio (S : Section) : ℝ := √(1 + S.M ^ 2)

def band (σ H h E : ℝ) : Prop :=
  h ∈ Icc 0 H ∧ S.admissible S.command ∧
  (∀ m A Z e, S.state m A Z → |e| ≤ σ →
    P.loss S m A Z (S.command (Section.reading 0 h m A e)) ≤ ratio S * P.scale E) ∧
  (∀ x k : ℝ, k ∈ Icc 0 H → ∀ policy : ℝ → ℝ, S.admissible policy →
    ∃ m A Z e : ℝ, S.state m A Z ∧ |e| ≤ σ ∧
      P.scale E / ratio S ≤ P.loss S m A Z (policy (Section.reading x k m A e)))

end Pulse

def InverseTarget : Prop :=
  ∀ (P : Pulse) (S : Section), P.fits S → ∀ τ : ℝ → ℝ, (∀ t ∈ Icc 0 S.M, 0 ≤ τ t) →
    (∀ σ H : ℝ, 0 ≤ σ → 0 ≤ H → S.wide σ H →
      (P.measured S σ H τ ↔ S.positionTest σ H (P.allowance τ))) ∧
    (∀ (i j : ℕ) (X : Bank i) (Y : Bank j),
      P.sensorSafe S X Y τ ↔ S.arrayTest X Y (P.allowance τ)) ∧
    (∀ B : Access, B.total ≤ S.F → (P.mountable S B τ ↔ B.cornerTest S (P.allowance τ)))

def ValueTarget : Prop :=
  ∀ (P : Pulse) (S : Section), P.fits S →
    IsLeast (P.full S) (P.informed S) ∧ IsLeast (P.fixed S) (P.blind S) ∧
    (S.extreme S.M ≤ S.I → P.informed S = 0) ∧
    ∀ (σ H h : ℝ), 0 ≤ σ → 0 ≤ H → S.wide σ H → h ∈ Icc 0 H →
      IsLeast (P.observed S σ h) (P.one S σ h) ∧
      P.informed S ≤ P.one S σ h ∧ P.one S σ h ≤ P.blind S

def LayerTarget : Prop :=
  ∀ (p : ℕ) (a a' R b w d q : ℝ), 0 < a → a ≤ a' → a' ≤ q * a →
    0 < R → 0 < b → 0 ≤ w →
      |Transport.thick p a R b w d| / q ≤ |Transport.thick p a' R b w d| ∧
      |Transport.thick p a' R b w d| ≤ q * |Transport.thick p a R b w d|

def PremiumTarget : Prop :=
  ∀ (P : Pulse) (S : Section) (σ H h E : ℝ), P.fits S → 0 ≤ σ → 0 ≤ E →
    S.fitted σ H h E → P.band S σ H h E ∧
    (S.extreme S.M ≤ S.I →
      P.informed S = 0 ∧ P.observed S σ h ≠ ∅ ∧
      P.scale E / Pulse.ratio S ≤ sInf (P.observed S σ h) - P.informed S ∧
      sInf (P.observed S σ h) - P.informed S ≤ Pulse.ratio S * P.scale E)

end Fusion.Geometry
