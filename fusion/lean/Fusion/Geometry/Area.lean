module

public import Fusion.Geometry.Gap

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Plate

variable (C : Plate)

def base (R : ℝ) : ℝ := (C.Q - C.η) * (R + C.δ)

def start (K a : ℝ) : ℝ := K + a * C.η + C.δ

def radical (R K a : ℝ) : ℝ := C.start K a ^ 2 + 4 * a * C.base R

def rootHeight (R K a : ℝ) : ℝ :=
  C.η + 2 * C.base R / (C.start K a + Real.sqrt (C.radical R K a))

def requirement (R m N Z s t : ℝ) : ℝ :=
  t * (m * (s * C.D) - m * N + Z) + C.rootHeight R (C.plane m N Z s) (s * m * t)

end Plate

def Section.extremal (S : Section) (m N Z s t : ℝ) : Prop :=
  |m| = S.M ∧ |N| = S.F + S.I ∧ |Z| = S.T ∧ |s| = 1 ∧ |t| = 1

def Limits.face (B : Limits) (H b : ℝ) (hH : 0 < H) (hb : 0 < b) : Limits :=
  {B with area := 2 * H * b, target := by positivity}

namespace Hardware

variable (D : Hardware) (S : Section) (B : Limits) (J : Access)

def critical : ℝ := min S.M ((D.C.Q + 2 * S.T) / (2 * (D.C.D + (S.F + S.I))))

def entry : Prop :=
  let v := D.critical S
  D.P.R + (S.F + S.I) + (D.C.Q + 2 * S.T) * v <
    D.C.D + (D.C.D + (S.F + S.I)) * v ^ 2

def edges : Set ℝ :=
  {z | ∃ m N Z s t, S.extremal m N Z s t ∧ z = D.C.requirement D.P.R m N Z s t}

def leastWindow : ℝ := sSup (D.edges S)

def window (b : ℝ) (hb : 0 < b) : Hardware :=
  {D with C := {D.C with B := b, window := hb}}

def minimumPanel (H z τ e : ℝ) : ℝ :=
  max (D.leastWindow S)
    (B.power * ((1 + z) / 2 + e + B.redistribution) / (2 * H * B.peakAverage * (1 - τ)))

def panels (H : ℝ) (hH : 0 < H) (r z x s τ e : ℝ) : Set ℝ :=
  {b | ∃ hb : 0 < b, (D.window b hb).clear S ∧
    (D.window b hb).gapTest S (B.face H b hH hb) J r z x s τ e}

end Hardware

def AreaTarget : Prop :=
  ∀ (D : Hardware) (S : Section),
    (D.clear S ↔ D.entry S ∧ D.leastWindow S ≤ D.C.B) ∧
    (D.entry S ↔ ∃ b : ℝ, ∃ hb : 0 < b, (D.window b hb).clear S) ∧
    (D.entry S →
      IsGreatest (D.edges S) (D.leastWindow S) ∧
      D.C.η + S.T + S.M * (D.C.D + (S.F + S.I)) < D.leastWindow S ∧
      IsLeast {b | ∃ hb : 0 < b, (D.window b hb).clear S} (D.leastWindow S) ∧
      ∀ m N Z s t, S.extremal m N Z s t →
        let K := D.C.plane m N Z s
        let a := s * m * t
        0 < D.C.radical D.P.R K a ∧ 0 < D.C.start K a + Real.sqrt (D.C.radical D.P.R K a) ∧
          D.C.rootHeight D.P.R K a ∈ Ioo D.C.η D.C.Q) ∧
    ∀ (B : Limits) (J : Access) (H r z x s τ e : ℝ) (hH : 0 < H), τ ∈ Ioo 0 1 →
      S.ready J r →
      let b := D.minimumPanel S B H z τ e
      let F := D.panels S B J H hH r z x s τ e
      (F.Nonempty ↔ D.entry S ∧ ∃ hb : 0 < b, (D.window b hb).gapTest S
        (B.face H b hH hb) J r z x s τ e) ∧
      (F.Nonempty → IsLeast F b) ∧
      (D.box S → D.tracks S e → ∀ w ∈ F, ∀ hw : 0 < w,
        (D.window w hw).gap S (B.face H w hH hw) J τ)

end Fusion.Geometry
