module

public import PlaquetteGap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Filter
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

namespace Results.YMSquareBound

section Loss

variable {E : Type*} [Fintype E] [DecidableEq E]

def Weighted (S : Fun E) (g : ℝ) (w : E → ℝ) : Prop := ∀ F : Fun E,
  g * ((heatBath S).form F F - (heatBath S).form F (heatBath S).one ^ 2) ≤ ∑ e, w e * (heatBath S).energy e F

def HasLoss (S : Fun E) (l : E → ℝ) : Prop := ∀ F : Fun E,
  0 ≤ ∑ e, ∑ f ∈ univ.erase e, (heatBath S).form ((heatBath S).rest e F) ((heatBath S).rest f F) +
    ∑ e, l e * (heatBath S).energy e F

theorem Weighted.loss {S : Fun E} {g : ℝ} {w : E → ℝ} (h : Weighted S g w) (g0 : 0 ≤ g) :
    HasLoss S fun e => 1 - g * (2 - w e) := fun F => by
  set B := heatBath S
  set m := B.form F B.one
  have pos := B.nonneg (B.gen F - g • (F - m • B.one))
  have e1 : B.form (B.gen F) (F - m • B.one) = ∑ e, B.energy e F := by
    rw [map_sub, map_smul, B.form_gen_one, smul_zero, sub_zero, B.form_gen]; rfl
  have e2 : B.form (F - m • B.one) (F - m • B.one) = B.form F F - m ^ 2 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, B.form_one, B.symm B.one F]
    ring
  have e3 : B.form (B.gen F - g • (F - m • B.one)) (B.gen F - g • (F - m • B.one)) =
      B.form (B.gen F) (B.gen F) - 2 * g * B.form (B.gen F) (F - m • B.one) + g ^ 2 * B.form (F - m • B.one) (F - m • B.one) := by
    generalize F - m • B.one = Z
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, B.symm Z (B.gen F)]
    ring
  rw [e3, e1, e2, B.form_gen_gen] at pos
  have h1 := mul_le_mul_of_nonneg_left (h F) g0
  have e4 : ∑ e, (1 - g * (2 - w e)) * B.energy e F = ∑ e, B.energy e F - 2 * g * ∑ e, B.energy e F +
      g * ∑ e, w e * B.energy e F := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring
  rw [e4]
  nlinarith

lemma HasLoss.mono {S : Fun E} {l l' : E → ℝ} (h : HasLoss S l) (le : ∀ e, l e ≤ l' e) : HasLoss S l' := fun F =>
  (h F).trans (add_le_add le_rfl (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (le e) ((heatBath S).energy_nonneg e F)))

lemma HasLoss.shift {S S' : Fun E} {c : ℝ} {l : E → ℝ} (g : HasLoss S l) (h : ∀ U, S' U = S U + c) : HasLoss S' l :=
  fun F => by
    have cond : ∀ e, singleLinkCond S' e F = singleLinkCond S e F := fun e =>
      singleLinkCond_eq_of_diff_eq e F fun U u v => by rw [h, h]; ring
    have forms : ∀ F G : Fun E, (heatBath S').form F G = (heatBath S).form F G := fun F G => expect_shift h _
    have rest : ∀ e, (heatBath S').rest e F = (heatBath S).rest e F := fun e => by
      ext U; rw [heatBath_rest, heatBath_rest, cond]
    have := g F
    unfold HeatBath.energy at this ⊢
    simp only [rest, forms]
    exact this

lemma Weighted.gap {S : Fun E} {g : ℝ} {w : E → ℝ} (h : Weighted S g w) (w1 : ∀ e, w e ≤ 1) : HasGap S g := fun F =>
  (h F).trans (sum_le_sum fun e _ => mul_le_of_le_one_left ((heatBath S).energy_nonneg e F) (w1 e))

end Loss

section Fibres

variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]

def charge (S l F : Fun E) (e : E) : ℝ := gibbsExpect S (l * ((heatBath S).rest e F * (heatBath S).rest e F) : Fun E)

theorem loss_of_fibres (S : Fun E) (ι : I ↪ E) (l : I → Fun E) (flat : ∀ i (u : I → SU2) U, l i (Function.extend ι u U) = l i U)
    (h : ∀ U : E → SU2, HasLoss (fibre S ι U) fun i => l i U) (F : Fun E) :
    0 ≤ ∑ i, ∑ j ∈ univ.erase i, (heatBath S).form ((heatBath S).rest (ι i) F) ((heatBath S).rest (ι j) F) +
      ∑ i, charge S (l i) F (ι i) := by
  set B := heatBath S
  set G : Fun E := ∑ i, ∑ j ∈ univ.erase i, B.rest (ι i) F * B.rest (ι j) F +
    ∑ i, l i * (B.rest (ι i) F * B.rest (ι i) F)
  have one : ∀ H : Fun E, gibbsExpect S H = B.form 1 H := fun H =>
    congrArg (gibbsExpect _) (funext fun u => (one_mul _).symm)
  have mul : ∀ H K : Fun E, B.form 1 (H * K) = B.form H K := fun H K => congrArg (gibbsExpect _) (funext fun u => one_mul _)
  have expand : gibbsExpect S G = ∑ i, ∑ j ∈ univ.erase i, B.form (B.rest (ι i) F) (B.rest (ι j) F) +
      ∑ i, charge S (l i) F (ι i) := by
    unfold charge
    simp only [one, G, map_add, map_sum]
    simp only [mul]
    rfl
  rw [← expand]
  refine expect_nonneg_of_block S G (univ.map ι) fun U => ?_
  rw [block_integral ι U fun W => G W * Real.exp (S W)]
  set B' := heatBath (fibre S ι U)
  set f := fibre F ι U
  set G' : Fun I := ∑ i, ∑ j ∈ univ.erase i, B'.rest i f * B'.rest j f + ∑ i, l i U • (B'.rest i f * B'.rest i f)
  have same : ∀ u : I → SU2, G (Function.extend ι u U) = G' u := fun u => by
    simp only [G, G', add_apply, smul_apply, sum_apply, mul_apply,
      smul_eq_mul, flat]
    simp only [show ∀ i, B.rest (ι i) F (Function.extend ι u U) = B'.rest i f u from fun i => rest_fibre S F ι U i u]
  have one' : ∀ H : Fun I, gibbsExpect (fibre S ι U) H = B'.form 1 H := fun H =>
    congrArg (gibbsExpect _) (funext fun u => (one_mul _).symm)
  have mul' : ∀ H K : Fun I, B'.form 1 (H * K) = B'.form H K := fun H K =>
    congrArg (gibbsExpect _) (funext fun u => one_mul _)
  have expect : gibbsExpect (fibre S ι U) G' = ∑ i, ∑ j ∈ univ.erase i, B'.form (B'.rest i f) (B'.rest j f) +
      ∑ i, l i U * B'.energy i f := by
    rw [one']
    simp only [G', map_add, map_smul, map_sum, smul_eq_mul]
    simp only [mul']
    rfl
  have nonneg := h U f
  rw [← expect] at nonneg
  have z := gibbsPartition_pos (measurable (fibre S ι U)) (bounded (fibre S ι U))
  have : ∫ u, G (Function.extend ι u U) * Real.exp (S (Function.extend ι u U)) ∂piHaar I =
      gibbsPartition (fibre S ι U) * gibbsExpect (fibre S ι U) G' := by
    unfold gibbsExpect
    rw [← mul_assoc, mul_inv_cancel₀ z.ne', one_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => by
      change G (Function.extend ι u U) * _ = _
      rw [same]; rfl)
  rw [this]
  exact mul_nonneg z.le nonneg

end Fibres

end Results.YMSquareBound
