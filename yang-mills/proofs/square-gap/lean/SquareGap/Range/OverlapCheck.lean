module

public import SquareGap.Range.IntegerRows
public import SquareGap.Range.ProjectionGap
public import SquareGap.Range.RationalBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open Results.YMSquareBound.Row

namespace Results.YMSquareBound.Range
namespace Overlap

def verdict (A D : Fin 4 → Fin 4 → ℕ) (B : Fin 4 → Fin 4 → Fin 4 → ℕ) (w : Fin 4 → ℕ) (g : ℕ) : Bool :=
  force (peak₂ A) fun a => force (peak₃ B) fun b =>
  force (w 0 + w 1 + w 2 + w 3 - g) fun v =>
  force (v - (N + 3 * a)) fun d =>
  force (d * N - (N - a) * (N + 2 * b)) fun r =>
  force (d * r) fun R =>
  store₁ (fun i => w i * (r * (N + 3 * a))) fun W =>
  store₁ (fun i => w i * (v * (N - a) * N)) fun U =>
  store₂ (gain W (fun i _ => U i)) fun G =>
  store₂ (tilt D g R G) fun M =>
  store₆ (pull D g R G M) fun C =>
  store₁ (load g R G M (bill A D B w R W (fun i _ => U i))) fun K =>
  store₁ (top w R) fun t =>
  store₁ (step C K t fun _ => N) fun x =>
  store₁ (step C K t x) fun y =>
  store₁ (step C K t y) fun z =>
    Nat.ble a N && Nat.blt 0 r && fits C K t z 0 && fits C K t z 1 && fits C K t z 2 && fits C K t z 3

def propose (m : Data) : Fin 4 → ℕ :=
  let iterate := step m.C m.K m.t
  iterate (iterate (iterate fun _ => N))

lemma sound {A D : Fin 4 → Fin 4 → ℕ} {B : Fin 4 → Fin 4 → Fin 4 → ℕ} {w : Fin 4 → ℕ} {g : ℕ}
    (wt : ∀ i, w i ≤ N) (sA : ∀ i j, A i j = A j i) (sD : ∀ i j, D i j = D j i)
    (sB : ∀ i j k, B i j k = B j i k) (test : verdict A D B w g = true) :
    ∃ P, Valid P (fun i j => unitRate (A i j)) (fun i j => unitRate (D i j))
      (fun i j l => unitRate (B i j (last i j l))) (fun i => unitRate (w i)) (unitRate g) := by
  let a := peak₂ A
  let b := peak₃ B
  let v := w 0 + w 1 + w 2 + w 3 - g
  let d := v - (N + 3 * a)
  let r := d * N - (N - a) * (N + 2 * b)
  let m : Data := ⟨A, D, B, w, g, d * r, fun i => w i * (r * (N + 3 * a)), fun i => w i * (v * (N - a) * N)⟩
  let z := propose m
  unfold verdict at test
  simp only [force_eq, store₁_eq, store₂_eq, store₆_eq, Bool.and_eq_true, fits, Nat.ble_eq, Nat.blt_eq] at test
  have indicators : a ≤ N ∧ 0 < r ∧ m.Fits z := by
    obtain ⟨⟨⟨⟨⟨ha, hr⟩, t₀⟩, t₁⟩, t₂⟩, t₃⟩ := test
    refine ⟨ha, hr, ?_⟩
    intro i
    obtain rfl | rfl | rfl | rfl := four_cases i
    exacts [t₀, t₁, t₂, t₃]
  obtain ⟨ha, hr, rows⟩ := indicators
  have ready : Setup m a b v d r := by
    have d0 : 0 < d := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_sub_pos hr))
    have v0 : 0 < v := lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_sub_pos d0)
    exact ⟨ha, hr, Nat.sub_add_cancel (Nat.lt_of_sub_pos v0).le,
      Nat.sub_add_cancel (Nat.lt_of_sub_pos d0).le, Nat.sub_add_cancel (Nat.lt_of_sub_pos hr).le,
      rfl, fun _ => rfl, fun _ => rfl⟩
  exact ⟨_, ready.valid (le_peak₂ sA) (le_peak₃ sB) wt sD (fun i => step_pos _ _ _ _ i) rows⟩

variable {n : ℕ}

def check (τ : Table n) (c : Fin 4 → Fin n) : Bool :=
  store₁ (fun i => τ.s₃ (c i)) fun s =>
  store₁ (fun i => τ.p (c i)) fun p =>
  store₁ (fun i => τ.q (c i)) fun q =>
  store₁ (fun i => τ.w (c i)) fun w =>
  store₆ (τ.a c) fun A => store₆ (τ.d c) fun D =>
    verdict A D (fun i j k => p k * (s i * s j) / N ^ 2 + q k + 1) w τ.g

end Overlap
end Results.YMSquareBound.Range
