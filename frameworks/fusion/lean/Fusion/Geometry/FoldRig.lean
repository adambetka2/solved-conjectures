module

public import Fusion.Geometry.LeastWidth
public import Fusion.Geometry.ScanValue
public import Fusion.Geometry.WindowHardware

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open MeasureTheory Probe Imaging

structure Optic where
  H : Bench
  k : ℝ
  b : ℝ
  w : ℝ
  Δ : ℝ
  G : ℝ
  C : ℝ
  κ : ℝ
  size : H.ready
  bend : k ∈ Ioc 0 H.K
  arm : 0 < b
  smear : 0 ≤ w
  narrow : w+b ≤ H.R/128
  clear : 0 < Δ
  precise : Δ ≤ H.R/200000
  gradient : 0 < G
  capacity : 0 < C
  conduction : 0 < κ

namespace Optic

variable (O : Optic)

def W := O.w+O.b

def L := 5*O.W/4

def lo := 31*O.H.R/80

def hi := 41*O.H.R/80

def focus := 3/5*sin (3*O.k*O.H.R/2)/(2*O.k)

def station : Section :=
  let R := O.H.R
  have h : 0 < R := O.H.span
  ⟨R/8,1/4,R/2,R/100,R/8,by positivity,by norm_num,by norm_num,by positivity,
    by positivity,by positivity⟩

def device : Hardware :=
  let R := O.H.R
  have h : 0 < R := O.H.span
  have hd : O.Δ < R := by unfold R; linarith only [O.precise,O.H.span]
  ⟨⟨O.H.p,O.H.a₀,R,O.b,O.w,O.H.width,h,O.arm,O.smear⟩,
    ⟨3*R,3*R,R,O.Δ,O.Δ,by positivity,by positivity,O.clear.le,O.clear.le,hd⟩,
    O.H.ℓ,O.H.guide,hd⟩

def current (j : ℝ) := (21*O.H.R/80-j)/2

def field (j : ℝ) : Magnet := ⟨O.k,1/4,19*O.H.R/40,0,O.current j⟩

def drive (j : ℝ) : Drive :=
  ⟨O.field j,O.H.ℓ,O.G,O.C,O.κ,O.H.guide,O.gradient,O.capacity,O.conduction⟩

def matched (j : ℝ) (c : Cell) :=
  O.device.bendMatch O.station (19*O.H.R/40) 0 (O.current j) c

def rig (j : ℝ) (c : Cell) : Rig := ⟨O.device,O.station,O.H.K,8,O.drive j,c⟩

def bounds (R Ω : ℝ) (h : 0 < R) (hΩ : 0 ≤ Ω) : FlightBox :=
  ⟨R,R,1/(40*R^2),Ω,R/100,R/16,h,h,by positivity,hΩ,by positivity,by positivity⟩

def box (Ω : ℝ) (hΩ : 0 ≤ Ω) := bounds O.H.R Ω O.H.span hΩ

def mounted (c : Cell) (A : Mount) := A.c = c ∧ A.k = O.k

def aperture (j : ℝ) (c : Cell) :=
  (j = O.focus →
    deriv (sampleLabel c O.k) c.d = 0 ∧
    feed c O.k (sampleLabel c O.k c.d-O.W^2/2) (O.W^2/2) ∧
    (2*O.b ≤ O.w → 0 < c.w ∧ 2*(c.b+|c.d-c.d|) ≤ c.w)) ∧
  (j = O.lo →
    ∀ x, |x-c.d| ≤ c.w+c.b → O.H.R/64 ≤ deriv (sampleLabel c O.k) x)

def surveyed (j : ℝ) (P : Survey) :=
  P.actual = O.field j ∧ P.valid O.station O.H.K ∧ P.tolerance ≤ O.Δ ∧
    |P.model.A-(O.field j).A| ≤ O.Δ ∧ |P.model.Z-(O.field j).Z| ≤ O.Δ ∧
    |P.model.u-(O.field j).u| ≤ O.Δ

def metered (j : ℝ) {c : Cell} (F : Flux c) (P : Camera c) :=
  O.surveyed j P.survey ∧ O.device.lands 8 (O.field j) 1 F P.up ∧
    O.device.lands 8 (O.field j) (-1) F P.down ∧
    ∀ σ, |σ| = 1 → Measurable (P.read σ) ∧ ∀ y, |P.read σ y-y| ≤ P.survey.tolerance

def charge := 40*O.H.R*O.Δ

def precision (j : ℝ) (c : Cell) :=
  ∀ F : Flux c, F.total = 1 →
    (∃ P, O.metered j F P) ∧
    ∀ P, O.metered j F P →
      calibrated (O.rig j c) F P O.charge ∧ unit (Imaging.image (O.rig j c) F P) ∧
      ∀ ε : ℝ, 0 ≤ ε → ∀ D, unit D → near D (Imaging.image (O.rig j c) F P) ε 0 →
        near D (ideal F) ε O.charge

def operative (j : ℝ) (c : Cell) :=
  (O.rig j c).ready ∧
  (∀ Ω hΩ, (O.box Ω hΩ).contains c O.k (O.drive j).θ) ∧
  c.d = (3*O.H.R/4+j)/2 ∧ c.c = (3*O.H.R/4-j)/2 ∧
  recovery (O.rig j c) = 1/O.H.R ∧ (∃ A, O.mounted c A) ∧
  O.aperture j c ∧ O.precision j c

end Optic

def FoldRigTarget : Prop :=
  (∀ R : ℝ, ∀ p : ℕ, 0 < R → ∃ H : Bench, H.R = R ∧ H.p = p ∧ H.ready) ∧
  ∀ O : Optic, O.focus ∈ Icc O.lo O.hi ∧ ∀ j ∈ Icc O.lo O.hi,
    (∃ c, O.matched j c) ∧ ∀ c, O.matched j c → O.operative j c

end Fusion.Geometry
