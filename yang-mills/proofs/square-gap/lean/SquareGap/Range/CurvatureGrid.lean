module

public import SquareGap.Range.LinkBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

namespace Results.YMSquareBound.Range
namespace Grid

def up (s : ℚ) : ℚ := (s ^ 2 + 240 * s + 5760) / (24 * (s ^ 2 + 80 * s + 960))

def down (s : ℚ) : ℚ := 16 * (s + 30) / (s ^ 2 + 144 * s + 1920)

def sharp (s : ℚ) : ℚ :=
  (s ^ 4 + 7680 * s ^ 2 + 460800 * s + 11059200) / (2304 * (s ^ 2 + 80 * s + 960) ^ 2)

def flat (s : ℚ) : ℚ :=
  (76800 + 1920 * s + 32 * s ^ 2 - s ^ 3) / (4 * (s ^ 2 + 144 * s + 1920) ^ 2)

lemma cast_up (s : ℚ) : (up s : ℝ) = highMean s := by unfold up highMean; push_cast; rfl

lemma cast_down (s : ℚ) : (down s : ℝ) = lowMean s := by unfold down lowMean; push_cast; rfl

lemma cast_sharp (s : ℚ) : (sharp s : ℝ) = upperCurve s := by unfold sharp upperCurve; push_cast; rfl

lemma cast_flat (s : ℚ) : (flat s : ℝ) = lowerCurve s := by unfold flat lowerCurve; push_cast; rfl

def localCurve (b l : ℚ) (i : Fin 65) : Prop :=
  let x : ℚ := i.val / 20
  let y := x + 1/20
  l * ((2 * sharp (x^2) + sharp ((max (x-b) 0)^2))/3) ≤ flat ((2 * (y^2+b^2) + (y+b)^2)/3)

instance (b l : ℚ) (i : Fin 65) : Decidable (localCurve b l i) := by
  unfold localCurve
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
lemma local_first : ∀ i, localCurve (13/20) (77/100) i := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
lemma local_second : ∀ i, localCurve (2/5) (21/25) i := by decide +kernel

lemma interval {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 13/4) :
    ∃ i : Fin 65, i.val / (20 : ℝ) ≤ r ∧ r ≤ i.val / (20 : ℝ) + 1/20 := by
  by_cases a : r = 13/4
  · exact ⟨64, by norm_num [a], by norm_num [a]⟩
  let k := ⌊20 * r⌋₊
  have p : (k : ℝ) ≤ 20 * r := Nat.floor_le (by positivity)
  have q : 20 * r < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have f : (k : ℝ) < 65 := by linarith [lt_of_le_of_ne hh a]
  refine ⟨⟨k,by exact_mod_cast f⟩, ?_, ?_⟩ <;> dsimp only <;> linarith

lemma curve_bound {r b : ℝ} {B l : ℚ} (h : ∀ i, localCurve B l i)
    (hb : 0 ≤ b) (hbB : b ≤ B) (hB : (B : ℝ) ≤ 1) (hl : 0 ≤ (l : ℝ))
    (hr : 0 ≤ r) (hR : r ≤ 13/4) :
    l * averageCurve (r^2 + b^2) ((r-b)^2) ≤ lowerCurve ((2 * (r^2+b^2) + (r+b)^2)/3) := by
  obtain ⟨i,p,q⟩ := interval hr hR
  have a := h i
  unfold localCurve at a
  dsimp only at a
  have e := Rat.cast_le (K := ℝ) |>.mpr a
  push_cast [cast_sharp,cast_flat] at e
  let x := (i.val : ℝ) / 20
  let y := x + 1/20
  have x0 : 0 ≤ x := by unfold x; positivity
  have xy : x ≤ y := by unfold y; linarith
  have y4 : y ≤ 4 := by unfold y; change x ≤ r at p; linarith
  have B0 := hb.trans hbB
  have b1 := hbB.trans hB
  have Q (t : ℝ) (u : t ≤ 5) (v : -5 ≤ t) : t^2 ≤ 25 := by nlinarith
  have a1 : x^2 ≤ r^2+b^2 := (pow_le_pow_left₀ x0 p 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  have a2 : (max (x-B) 0)^2 ≤ (r-b)^2 := by
    rw [← sq_abs (r-b)]
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le ((sub_le_sub p hbB).trans (le_abs_self _)) (abs_nonneg _)
  have a3 : r^2+b^2 ≤ 64 := by linarith [Q r (by linarith) (by linarith), Q b (by linarith) (by linarith)]
  have a4 : (r-b)^2 ≤ 64 := by linarith [Q (r-b) (by linarith) (by linarith)]
  have u1 := upperCurve_anti ⟨sq_nonneg _,a1.trans a3⟩ ⟨by positivity, a3⟩ a1
  have u2 := upperCurve_anti ⟨sq_nonneg _,a2.trans a4⟩ ⟨by positivity, a4⟩ a2
  have t : (2*(r^2+b^2)+(r+b)^2)/3 ≤ (2*(y^2+(B : ℝ)^2)+(y+B)^2)/3 := by
    change r ≤ y at q
    gcongr
  have w : (2*(y^2+(B : ℝ)^2)+(y+B)^2)/3 ≤ 64 := by
    have y0 := x0.trans xy
    linarith [Q y (by linarith) (by linarith),Q B (by linarith) (by linarith),Q (y+B) (by linarith) (by linarith)]
  have d := lowerCurve_anti ⟨by positivity,t.trans w⟩ ⟨by positivity,w⟩ t
  refine le_trans ?_ (e.trans d)
  apply mul_le_mul_of_nonneg_left _ hl
  change averageCurve _ _ ≤ averageCurve (x^2) ((max (x-B) 0)^2)
  unfold averageCurve
  linarith only [u1,u2]

end Grid

end Results.YMSquareBound.Range
