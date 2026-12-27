module

public import SquareGap.Range.LinkSpread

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

structure QuadraticBounds (b r L U : ℝ) : Prop where
  coupling : 0 ≤ b
  radius : r + b ≤ 6
  low : 0 ≤ L
  high : 0 ≤ U
  left : L ≤ lowerCurve ((2 * (r^2 + b^2) + (r + b) ^ 2) / 3) * (b * r) ^ 2
  right : averageCurve (r ^ 2 + b ^ 2) ((r - b) ^ 2) * (b * r) ^ 2 ≤ U

variable {b r L U : ℝ}

lemma QuadraticBounds.penalty (h : QuadraticBounds b r L U) (hr : 0 ≤ r) {z : ℝ} (hz : |z| ≤ 1) :
    let s := r ^ 2 + b ^ 2
    let loss := psiSU2 s + drop b r * z - psiSU2 (s + 2 * (b * r) * z)
    2 * L * z ^ 2 ≤ loss ∧ loss ≤ 2 * U * z ^ 2 := by
  intro s loss
  have hb := h.coupling
  have p := mul_nonneg hb hr
  have z1 := abs_le.mp hz
  have sm : 0 ≤ s := by unfold s; positivity
  rcases sm.eq_or_lt with he|hs
  · have ez : b = 0 := by unfold s at he; nlinarith
    have le := h.left
    rw [ez, zero_mul] at le
    have ll : L = 0 := le_antisymm (by simpa using le) h.low
    unfold loss drop
    rw [ll, ez]
    have := h.high
    simp
    positivity
  have a : (r - b) ^ 2 ≤ s + 2 * (b * r) * z := by
    unfold s
    linarith only [mul_le_mul_of_nonneg_left z1.1 p]
  have c : s + 2 * (b * r) * z ≤ (r + b) ^ 2 := by
    unfold s
    linarith only [mul_le_mul_of_nonneg_left z1.2 p]
  have t := tangent_bounds hs (sq_nonneg _) a c (by unfold s; linarith)
    (by linarith only [pow_le_pow_left₀ (add_nonneg hr hb) h.radius 2])
  rw [add_sub_cancel_left] at t
  unfold loss drop
  constructor
  · linarith only [t.1, mul_le_mul_of_nonneg_right h.left (sq_nonneg z)]
  · linarith only [t.2, mul_le_mul_of_nonneg_right h.right (sq_nonneg z)]

lemma normalized_dot (n w : SU2) (t : ℝ) (r : ℝ) :
    qdot n.1 (fun j => r * n.1 j + t * w.1 j) = r + t * qdot n.1 w.1 ∧
    qnormSq (fun j => r * n.1 j + t * w.1 j) = r ^ 2 + t ^ 2 + 2 * (t * r) * qdot n.1 w.1 := by
  have hn := qnormSq_su2 n
  have hw := qnormSq_su2 w
  constructor
  · have h : qdot n.1 (fun j => r * n.1 j + t * w.1 j) =
        r * qnormSq n.1 + t * qdot n.1 w.1 := by unfold qnormSq qdot; ring
    rwa [hn, mul_one] at h
  · have h : qnormSq (fun j => r * n.1 j + t * w.1 j) =
        r ^ 2 * qnormSq n.1 + t ^ 2 * qnormSq w.1 + 2 * (t * r) * qdot n.1 w.1 := by unfold qnormSq qdot; ring
    rwa [hn, hw, mul_one, mul_one] at h

variable {h : Fin 4 → Fin 4 → ℝ} {k l : Fin 4}

theorem QuadraticBounds.integral (p : QuadraticBounds b (size h k) L U) :
    ∃ (n : SU2) (c : ℝ), ∀ W : Fin 4 → SU2,
      let z := SU2.normTrace (square (Function.update W k n))
      let loss := squareAction (drop b (size h k)) h (Function.update W k n) + c - marg (squareAction b h) k W
      2 * L * z ^ 2 ≤ loss ∧ loss ≤ 2 * U * z ^ 2 := by
  obtain ⟨n, hn⟩ := exists_dir (h k)
  set r := size h k
  change h k = fun j => r * n.1 j at hn
  refine ⟨n, psiSU2 (r ^ 2 + b ^ 2) - r, fun W => ?_⟩
  let z := SU2.normTrace (square (Function.update W k n))
  have a := (normalized_dot n (staple k W) (drop b r) r).1
  have b1 := (normalized_dot n (staple k W) b r).2
  rw [← square_staple] at a b1
  have f : qdot n.1 (fun j => h k j + drop b r * (staple k W).1 j) = r + drop b r * z := by
    rw [hn]; exact a
  have g : qnormSq (fun j => h k j + b * (staple k W).1 j) = r ^ 2 + b ^ 2 + 2 * (b * r) * z := by
    rw [hn]; exact b1
  have price := p.penalty (Real.sqrt_nonneg _) (abs_trace_square (Function.update W k n))
  change 2 * L * z ^ 2 ≤ _ ∧ _ ≤ 2 * U * z ^ 2
  rw [square_update, marg_square, f, g]
  dsimp only [z] at *
  constructor <;> linarith only [price.1, price.2]

def dampedError (L U t : ℝ) : ℝ := U * (1 - 3 * lowMean (t ^ 2)) - L * (1 - 2 * L) * lowMean (t ^ 2)

theorem QuadraticBounds.second {t : ℝ} (p : QuadraticBounds b (size h k) L U)
    (hkl : k ≠ l) (hs : 2 * L ≤ 1) (ht : size h l + drop b (size h k) ≤ t)
    (hp : 0 ≤ drop b (size h k)) :
    ∃ (n : SU2) (c : ℝ), ∀ W : Fin 4 → SU2,
      |marg (marg (squareAction b h) k) l W -
        marg (squareAction (drop b (size h k)) h) l (Function.update W k n) -
          c| ≤ dampedError L U t := by
  obtain ⟨n, c, base⟩ := p.integral
  let θ := drop b (size h k)
  let a := U * (1 - 3 * lowMean (t ^ 2))
  let v := L * (1 - 2 * L) * lowMean (t ^ 2)
  refine ⟨n, c - a - v, fun W => ?_⟩
  let Y := Function.update W k n
  let w := staple l Y
  let V := h l + θ • w.1
  let X₁ := fun u : SU2 => marg (squareAction b h) k (Function.update W l u)
  let Y₁ := fun u : SU2 => squareAction θ h (Function.update Y l u)
  have f : ∀ u, Y₁ u = qdot u.1 V + outer h l Y := fun u => square_update θ h l Y u
  have g : ∀ u, 2 * L * qdot u.1 w.1 ^ 2 ≤ Y₁ u + c - X₁ u ∧
      Y₁ u + c - X₁ u ≤ 2 * U * qdot u.1 w.1 ^ 2 := by
    intro u
    have e := base (Function.update W l u)
    have eq : Function.update (Function.update W l u) k n = Function.update Y l u :=
      Function.update_comm hkl.symm u n W
    rw [eq, square_staple] at e
    exact e
  have sizeV : √(qnormSq V) ≤ t := by
    apply le_trans _ ht
    calc qnorm V ≤ qnorm (h l) + qnorm (θ • w.1) := qnorm_add_le _ _
      _ = size h l + θ := by rw [qnorm_smul, qnorm_su2, mul_one, abs_of_nonneg hp]; rfl
  have estimate := shift_field (X := X₁) (Y := Y₁) (continuous_slice _ _ _) (continuous_slice _ _ _)
    w V p.low p.high hs sizeV f g
  let m₁ := marg (marg (squareAction b h) k) l W
  let m₂ := marg (squareAction θ h) l Y
  have mid : c - 2 * a ≤ m₁ - m₂ ∧ m₁ - m₂ ≤ c - 2 * v := by
    have e₁ : 2 * a = 2 * U * (1 - 3 * lowMean (t ^ 2)) := by unfold a; ring
    have e₂ : 2 * v = 2 * L * (1 - 2 * L) * lowMean (t ^ 2) := by unfold v; ring
    rw [e₁, e₂]; exact estimate
  change |m₁ - m₂ - (c - a - v)| ≤ a - v
  rw [abs_le]
  constructor <;> linarith only [mid.1, mid.2]

end Results.YMSquareBound.Range
