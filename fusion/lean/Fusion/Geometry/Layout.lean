module

public import Fusion.Geometry.Array
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

structure Access where
  J : ℝ
  H : ℝ
  C : ℝ
  N : ℝ
  width : 0 ≤ J
  height : 0 ≤ H
  shared : 0 ≤ C
  localNoise : 0 ≤ N

def silent : Bank 0 where
  x _ := 0
  y _ := 0
  noise _ := 0
  bias := 0
  noise_nonneg _ := le_rfl
  bias_nonneg := le_rfl

namespace Access

variable (B : Access)

def total : ℝ := B.C + B.N

def sensors {n : ℕ} (x y : Fin n → ℝ) : Bank n where
  x := x
  y := y
  noise _ := B.N
  bias := B.C
  noise_nonneg _ := B.localNoise
  bias_nonneg := B.shared

def corners : Bank 4 :=
  B.sensors ![-B.J, B.J, -B.J, B.J] ![0, 0, B.H, B.H]

def endpoints : Bank 2 := B.sensors ![0, 0] ![0, B.H]

def covers (S : Section) (W : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (x y : Fin n → ℝ), (∀ i, |x i| ≤ B.J ∧ y i ∈ Icc 0 B.H) ∧
    ∃ π, S.controls (B.sensors x y) silent W π

def along (m k : ℝ) : ℝ := B.H * (shear m - shear k)

def across (m k : ℝ) : ℝ := B.J * |axial m - axial k|

def cornerTest (S : Section) (W : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 S.M, S.extreme t - S.I ≤ W t) ∧
  ∀ m k : ℝ, -S.M ≤ k → k ≤ m → m ≤ S.M → B.along m k + 2 * B.across m k ≤ 4 * B.N →
    2 * B.total - B.along m k - B.across m k + S.L * (m - k) +
      S.T * (|m| + |k|) ≤ W |m| + W |k|

def cutoff (S : Section) : ℝ :=
  Set.projIcc 0 S.M S.nonneg ((4 * B.N - (S.L - S.T) * S.M) / (S.L + S.T))

def railTest (S : Section) : Prop :=
  (B.N = 0 ∧ 0 < B.H) ∨
    (0 < B.N ∧ (S.L - S.T) * (1 + S.M ^ 2) ^ 2 ≤ 2 * B.H * (1 - S.M ^ 2) ∧
      (S.L - S.T) * S.M + (S.L + S.T) * B.cutoff S ≤ B.H * (shear S.M + shear (B.cutoff S)))

end Access

def LayoutTarget : Prop :=
  ∀ (S : Section) (B : Access), B.total ≤ S.F → ∀ W : ℝ → ℝ,
    (B.covers S W ↔ B.cornerTest S W) ∧
    (B.cornerTest S W →
      S.controls B.corners silent W (S.steering B.corners silent W)) ∧
    (B.J = 0 → B.cornerTest S W →
      S.controls B.endpoints silent W (S.steering B.endpoints silent W))

def BaselineTarget : Prop :=
  ∀ (S : Section) (B : Access), B.total ≤ S.F → B.J = 0 → 0 < S.M →
    S.F + S.L * S.M ≤ S.I + B.total →
    (∀ E : ℝ, B.covers S (fun _ => E) → B.total + S.T * S.M ≤ E) ∧
    (B.covers S (fun _ => B.total + S.T * S.M) ↔ B.railTest S)

end Fusion.Geometry
