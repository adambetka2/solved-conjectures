module

public import Conway99.StarSharp

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "ℓ" => loads V

lemma sides_around (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (fun x u y v => if w : circuit G x u y v then sideMeets w else 0) =
      4 * ∑ w : Walk G, met w := by
  let K (x u y v : V) : ℚ := if w : circuit G x u y v then met (Walk.of w) else 0
  have kv {x u y v : V} (w : circuit G x u y v) : K x u y v = met (Walk.of w) := dite_eq_left w
  have k : aroundSum G K = ∑ w : Walk G, met w := by
    rw [around_walks]
    exact sum_congr rfl fun w _ => kv w.2
  have r1 := around_rev (G := G) K
  have q1 := around_rot (G := G) K
  have q2 := around_rot (G := G) fun x u y v => K u y v x
  have q3 := around_rev (G := G) fun x u y v => K y v x u
  have e : aroundSum G (fun x u y v => if w : circuit G x u y v then sideMeets w else 0) =
      aroundSum G fun x u y v => K x v y u + K x u y v + K y v x u + K y u x v := by
    unfold aroundSum
    refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun v _ => ?_
    by_cases w : circuit G x u y v
    · rw [ite_eq_left w,ite_eq_left w]
      change (if w : circuit G x u y v then sideMeets w else 0) = _
      rw [dite_eq_left w]
      change _ = K x v y u + K x u y v + K y v x u + K y u x v
      rw [kv w.rev,kv w,kv w.rot.rot,kv w.rot.rot.rev]
      rfl
    · rw [ite_eq_right w,ite_eq_right w]
  rw [e,around_add,around_add,around_add]
  linarith only [r1,q1,q2,q3,k]

theorem sharp_star (h : G.IsSRGWith 99 14 1 2) :
    7224 - 82/99 * ((prismPairs G).card : ℚ) - 1/297 * (∑ w : Walk G, met w) ≤
      entryNorm (starPart G ∘ₗ sandwich G ∘ₗ signProjection G) := by
  let U (x y : V) : ℚ := 2 * ((A *ᵥ ℓ (P (Matrix.single x y 1))) ⬝ᵥ
    ℓ (Q (A * P (Matrix.single x y 1) * A)))
  let W (x y : V) : ℚ := entryPair ((starPart G ∘ₗ sandwich G ∘ₗ signProjection G)
    (Matrix.single x y 1)) ((starPart G ∘ₗ sandwich G ∘ₗ signProjection G) (Matrix.single x y 1))
  let H (x u y v : V) : ℚ := if w : circuit G x u y v then sideMeets w else 0
  have uz {x y : V} (m : y ∉ Diagonal.across G x) : U x y = 0 := by
    change 2 * _ = _
    rw [single_outside h m]
    simp
  have us : (∑ x, ∑ y ∈ Diagonal.across G x, U x y) = 47124 - 2 * ((prismPairs G).card : ℚ) := by
    rw [← near_sum h]
    exact sum_congr rfl fun x _ => sum_subset (subset_univ _) fun y _ m => uz m
  have ws : (∑ x, ∑ y ∈ Diagonal.across G x, W x y) ≤
      entryNorm (starPart G ∘ₗ sandwich G ∘ₗ signProjection G) :=
    sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => entry_nonneg _
  have t := around_mono (G := G)
    (F := fun x u y v => (41/99 * U x y + -439/297 * 1) + -1/594 * H x u y v)
    (H := fun x _ y _ => W x y) fun x u y v w => by
      have e : P (Matrix.single x y 1) = (1/4 : ℚ) • impulse x y u v := by
        rw [← impulse_projection h w]; module
      have s := star_square_sharp h w
      have k : H x u y v = sideMeets w := dite_eq_left w
      change 41/99 * (2 * ((A *ᵥ ℓ (P (Matrix.single x y 1))) ⬝ᵥ
        ℓ (Q (A * P (Matrix.single x y 1) * A)))) + -439/297 * 1 + -1/594 * H x u y v ≤
          entryPair (starPart G (sandwich G (P (Matrix.single x y 1))))
            (starPart G (sandwich G (P (Matrix.single x y 1))))
      rw [sandwich_apply,k,e]
      simp only [Matrix.mul_smul,Matrix.smul_mul,map_smul,mulVec_smul,smul_dotProduct,
        dotProduct_smul,entry_smul,entry_smul_right,smul_eq_mul]
      linarith only [s]
  rw [around_add,around_add,around_scale (41/99) fun x _ y _ => U x y,
    around_scale (-439/297) fun _ _ _ _ => 1,around_scale (-1/594) H,around_count h,
    around_diagonal h U,around_diagonal h W,us,sides_around h] at t
  linarith only [t,ws]

lemma thin_sharp (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ 31584 - 116/99 * ((prismPairs G).card : ℚ) +
      101/594 * ∑ w : Walk G, met w := by
  have a := trim_split h (sandwich G ∘ₗ P)
  linarith only [a,sandwich_tips h,tip_total_met h,sharp_star h]

end Conway99.Correspondence
