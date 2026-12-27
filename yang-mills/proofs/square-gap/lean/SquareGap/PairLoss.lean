module

public import SquareGap.FibreLoss
public import SquareGap.TwoLinks

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

namespace Results.YMSquareBound

lemma two_projections {n p q c x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (p0 : 0 ≤ p) (q0 : 0 ≤ q) (xy : x * y ≤ 1)
    (gram : ∀ s t : ℝ, 0 ≤ n - 2 * s * p - 2 * t * q + s ^ 2 * p + t ^ 2 * q + 2 * (s * t) * c)
    (hc : c ^ 2 ≤ x * y * (p * q)) : 0 ≤ 2 * (n - p - q + c) + (x * (n - p) + y * (n - q)) := by
  have a0 : 0 < 1 + x := by linarith
  have b0 : 0 < 1 + y := by linarith
  have h1 := mul_nonneg (by linarith : 0 ≤ 2 + x + y) (gram (1 / (1 + y)) (1 / (1 + x)))
  set X := y * p / (1 + y) ^ 2
  set Y := x * q / (1 + x) ^ 2
  set Z := c / ((1 + x) * (1 + y))
  have X0 : 0 ≤ X := by positivity
  have Y0 : 0 ≤ Y := by positivity
  have h2 : Z ^ 2 ≤ X * Y := by
    have e : X * Y = x * y * (p * q) / ((1 + x) * (1 + y)) ^ 2 := by simp only [X, Y]; field_simp
    rw [e, div_pow]
    exact div_le_div_of_nonneg_right hc (by positivity)
  have h3 : 2 * Z ≤ X + Y := by
    have : Z ≤ (X + Y) / 2 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (X - Y)]) (by positivity) |>.2
    linarith
  have e : 2 * (n - p - q + c) + (x * (n - p) + y * (n - q)) =
      (2 + x + y) * (n - 2 * (1 / (1 + y)) * p - 2 * (1 / (1 + x)) * q + (1 / (1 + y)) ^ 2 * p + (1 / (1 + x)) ^ 2 * q +
        2 * (1 / (1 + y) * (1 / (1 + x))) * c) + (1 - x * y) * (X + Y - 2 * Z) := by
    simp only [X, Y, Z]; field_simp; ring
  rw [e]
  exact add_nonneg h1 (mul_nonneg (by linarith) (by linarith))

lemma energy_split {E : Type*} [Fintype E] [DecidableEq E] (S : Fun E) (e : E) (F : Fun E) :
    (heatBath S).energy e F = (heatBath S).form F F - (heatBath S).form ((heatBath S).avg e F) ((heatBath S).avg e F) := by
  set B := heatBath S
  have h1 : B.form (B.avg e F) (B.avg e F) = B.form (B.avg e F) F := by rw [← B.avg_symm, B.avg_idem]
  have h2 : B.energy e F = B.form (B.rest e F) F := (B.form_rest e F F).symm
  rw [h2, h1, B.rest_apply, map_sub, LinearMap.sub_apply]

theorem pair_loss {b : ℝ} {k : Fin 2 → ℝ} (hb : 0 ≤ b) (hk : ∀ m, 0 ≤ k m) (hlt : reach b k < 1)
    {h : Fin 4 → Fin 4 → ℝ} (ι : Fin 2 ↪ Fin 4) (strong : ∀ m, k m = 0 ∨ k m + b ≤ √(qnormSq (h (ι m))))
    (V : Fin 4 → SU2) : HasLoss (fibre (squareAction b h) ι V) fun m => b * cap (k m) := fun F => by
  have link := linked_square hb hk hlt ι strong V
  set S := fibre (squareAction b h) ι V
  set B := heatBath S
  set m := B.form F B.one
  set P := B.avg 0 F
  set Q := B.avg 1 F
  let f : Obs := ⟨fun u => Q fun _ => u, Q.continuous.comp (continuous_pi fun _ => continuous_id)⟩
  let g : Obs := ⟨fun u => P fun _ => u, P.continuous.comp (continuous_pi fun _ => continuous_id)⟩
  have hf : ∀ w : Fin 2 → SU2, f (w 0) = Q w := fun w => by
    have e : (fun _ : Fin 2 => w 0) = Function.update w 1 (w 0) := by funext i; fin_cases i <;> simp
    change Q (fun _ => w 0) = Q w
    rw [e]; exact avg_update S 1 F w (w 0)
  have hg : ∀ w : Fin 2 → SU2, g (w 1) = P w := fun w => by
    have e : (fun _ : Fin 2 => w 1) = Function.update w 0 (w 1) := by funext i; fin_cases i <;> simp
    change P (fun _ => w 1) = P w
    rw [e]; exact avg_update S 0 F w (w 1)
  have main := link f g
  simp only [hf, hg] at main
  have o1 : B.form P B.one = m := by rw [B.avg_symm, B.avg_one]
  have o2 : B.form Q B.one = m := by rw [B.avg_symm, B.avg_one]
  have i1 : gibbsExpect S (fun w => Q w * P w) = B.form P Q := by rw [B.symm P Q]; rfl
  have i2 : gibbsExpect S (fun w => Q w ^ 2) = B.form Q Q := congrArg (gibbsExpect S) (funext fun w => sq _)
  have i3 : gibbsExpect S (fun w => P w ^ 2) = B.form P P := congrArg (gibbsExpect S) (funext fun w => sq _)
  have i4 : gibbsExpect S (fun w => Q w) = m := (form_one S Q).symm.trans o2
  have i5 : gibbsExpect S (fun w => P w) = m := (form_one S P).symm.trans o1
  rw [i1, i2, i3, i4, i5] at main
  have sP : B.form F P = B.form P P := by
    rw [show B.form P P = B.form F (B.avg 0 P) from B.avg_symm 0 F P]; exact congrArg (B.form F) (B.avg_idem 0 F).symm
  have sQ : B.form F Q = B.form Q Q := by
    rw [show B.form Q Q = B.form F (B.avg 1 Q) from B.avg_symm 1 F Q]; exact congrArg (B.form F) (B.avg_idem 1 F).symm
  have gram : ∀ s t : ℝ, 0 ≤ (B.form F F - m ^ 2) - 2 * s * (B.form P P - m ^ 2) - 2 * t * (B.form Q Q - m ^ 2) +
      s ^ 2 * (B.form P P - m ^ 2) + t ^ 2 * (B.form Q Q - m ^ 2) + 2 * (s * t) * (B.form P Q - m * m) := fun s t => by
    have pos := B.nonneg (F - s • P - t • Q - ((1 - s - t) * m) • B.one)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, B.form_one, B.symm B.one F,
      B.symm B.one P, B.symm B.one Q, B.symm P F, B.symm Q F, B.symm Q P, o1, o2, sP, sQ] at pos
    change 0 ≤ _ at pos
    have e : B.form F B.one = m := rfl
    rw [e] at pos
    linarith
  have var0 : ∀ G : Fun (Fin 2), B.form G B.one = m → 0 ≤ B.form G G - m ^ 2 := fun G hG => by
    have := B.sq_le G B.one
    rw [B.form_one, mul_one, hG] at this
    linarith
  have c0 := (cap_pos (k 0)).le
  have c1 := (cap_pos (k 1)).le
  have re : reach b k ^ 2 = b * cap (k 0) * (b * cap (k 1)) := by
    unfold reach; rw [← root_sq, ← root_sq]; ring
  have small : b * cap (k 0) * (b * cap (k 1)) ≤ 1 := by
    rw [← re]; exact pow_le_one₀ (reach_nonneg hb k) hlt.le
  have fin := two_projections (mul_nonneg hb c0) (mul_nonneg hb c1) (var0 P o1) (var0 Q o2) small gram (by
    rw [← re]
    calc (B.form P Q - m * m) ^ 2 ≤ _ := main
      _ = _ := by ring)
  have cross : B.form (B.rest 0 F) (B.rest 1 F) = B.form F F - B.form P P - B.form Q Q + B.form P Q := by
    simp only [HeatBath.rest_apply, map_sub, LinearMap.sub_apply]
    change B.form F F - B.form P F - (B.form F Q - B.form P Q) = _
    rw [B.symm P F, sP, sQ]; ring
  have s0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have s1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [Fin.sum_univ_two, Fin.sum_univ_two, s0, s1, sum_singleton, sum_singleton, B.symm (B.rest 1 F) (B.rest 0 F), cross,
    energy_split, energy_split]
  linarith

end Results.YMSquareBound
