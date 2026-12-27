module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace

namespace Results.YMSquareBound

structure Layers (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  space : Finset (Fin 4) → Submodule ℝ H
  proj : ∀ A, (space A).HasOrthogonalProjection
  mono : ∀ {A B}, A ⊆ B → space A ≤ space B
  one : H
  norm_one : ‖one‖ = 1
  constants : space ∅ = Submodule.span ℝ {one}

namespace Layers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : Layers H)

def P (A : Finset (Fin 4)) : H →L[ℝ] H :=
  have := L.proj A
  (L.space A).starProjection

lemma P_mem (A : Finset (Fin 4)) (x : H) : L.P A x ∈ L.space A :=
  have := L.proj A
  Submodule.starProjection_apply_mem _ x

lemma P_of_mem {A : Finset (Fin 4)} {x : H} (h : x ∈ L.space A) : L.P A x = x :=
  have := L.proj A
  Submodule.starProjection_eq_self_iff.mpr h

lemma inner_P (A : Finset (Fin 4)) (x y : H) : ⟪L.P A x, y⟫ = ⟪x, L.P A y⟫ :=
  have := L.proj A
  Submodule.inner_starProjection_left_eq_right _ x y

lemma inner_rest {A : Finset (Fin 4)} {x w : H} (h : w ∈ L.space A) : ⟪x - L.P A x, w⟫ = 0 :=
  have := L.proj A
  Submodule.starProjection_inner_eq_zero x w h

lemma P_small {A B : Finset (Fin 4)} (h : A ⊆ B) (x : H) : L.P B (L.P A x) = L.P A x :=
  L.P_of_mem (L.mono h (L.P_mem A x))

lemma P_tower {A B : Finset (Fin 4)} (h : A ⊆ B) (x : H) : L.P A (L.P B x) = L.P A x := by
  refine ext_inner_right ℝ fun y => ?_
  rw [L.inner_P, L.inner_P, L.P_small h, ← L.inner_P]

lemma sq_split (A : Finset (Fin 4)) (x : H) : ‖x‖ ^ 2 = ‖L.P A x‖ ^ 2 + ‖x - L.P A x‖ ^ 2 := by
  have h : ⟪x - L.P A x, L.P A x⟫ = 0 := L.inner_rest (L.P_mem A x)
  have e : x = (x - L.P A x) + L.P A x := (sub_add_cancel _ _).symm
  conv_lhs => rw [e]
  rw [norm_add_sq_real, h]
  ring

lemma inner_P_self (A : Finset (Fin 4)) (x : H) : ⟪x, L.P A x⟫ = ‖L.P A x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L.inner_P, L.P_small (Subset.refl A)]

lemma rest_le (A : Finset (Fin 4)) (x : H) : ‖x - L.P A x‖ ≤ ‖x‖ := by
  have := L.sq_split A x
  exact abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖L.P A x‖]) (norm_nonneg _) |>.2

lemma one_mem (A : Finset (Fin 4)) : L.one ∈ L.space A :=
  L.mono (empty_subset A) (by rw [L.constants]; exact Submodule.mem_span_singleton_self _)

lemma P_empty {x : H} (h : ⟪x, L.one⟫ = 0) : L.P ∅ x = 0 := by
  have hm := L.P_mem ∅ x
  rw [L.constants, Submodule.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  have h1 : ⟪L.P ∅ x, L.one⟫ = 0 := by rw [L.inner_P, L.P_of_mem (L.one_mem ∅), h]
  rw [← hc, inner_smul_left, real_inner_self_eq_norm_sq, L.norm_one] at h1
  have : c = 0 := by simpa using h1
  rw [← hc, this, zero_smul]

def Bound (A : Finset (Fin 4)) (i j : Fin 4) (r : ℝ) : Prop :=
  ∀ u ∈ L.space (insert i A), ∀ v ∈ L.space (insert j A),
    |⟪u - L.P A u, v - L.P A v⟫| ≤ r * ‖u - L.P A u‖ * ‖v - L.P A v‖

variable {L}

lemma Bound.pair {A : Finset (Fin 4)} {i j : Fin 4} {r : ℝ} (h : L.Bound A i j r) (hr : 0 ≤ r) (x : H) :
    ⟪L.P (insert i A) x, L.P (insert j A) x⟫ ≤ ‖L.P A x‖ ^ 2 +
      r / 2 * (‖L.P (insert i A) x‖ ^ 2 + ‖L.P (insert j A) x‖ ^ 2 - 2 * ‖L.P A x‖ ^ 2) := by
  set X := L.P (insert i A) x
  set Y := L.P (insert j A) x
  have eX : L.P A X = L.P A x := L.P_tower (subset_insert i A) x
  have eY : L.P A Y = L.P A x := L.P_tower (subset_insert j A) x
  have main := h X (L.P_mem _ x) Y (L.P_mem _ x)
  rw [eX, eY] at main
  set Z := L.P A x
  have sX := L.sq_split A X
  have sY := L.sq_split A Y
  rw [eX] at sX
  rw [eY] at sY
  have hXZ : ⟪X, Z⟫ = ‖Z‖ ^ 2 := by
    have := L.inner_P_self A X; rwa [eX] at this
  have hYZ : ⟪Z, Y⟫ = ‖Z‖ ^ 2 := by
    have := L.inner_P_self A Y; rw [eY] at this; rwa [real_inner_comm]
  have e : ⟪X - Z, Y - Z⟫ = ⟪X, Y⟫ - ‖Z‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hXZ, hYZ, real_inner_self_eq_norm_sq]; ring
  have am : ‖X - Z‖ * ‖Y - Z‖ ≤ (‖X - Z‖ ^ 2 + ‖Y - Z‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖X - Z‖ - ‖Y - Z‖)]
  have := (le_abs_self _).trans main
  rw [e, mul_assoc] at this
  nlinarith [mul_le_mul_of_nonneg_left am hr]

lemma Bound.step {A : Finset (Fin 4)} {i j : Fin 4} {r : ℝ} (h : L.Bound A i j r) (hr : 0 ≤ r) {f : H}
    (hf : f ∈ L.space (insert i A)) :
    ‖L.P (insert j A) f - L.P A f‖ ≤ r * ‖f - L.P A f‖ := by
  set w := L.P (insert j A) f
  have ew : L.P A w = L.P A f := L.P_tower (subset_insert j A) f
  have main := h f hf w (L.P_mem _ f)
  rw [ew] at main
  have hmem : w - L.P A f ∈ L.space (insert j A) :=
    Submodule.sub_mem _ (L.P_mem _ f) (L.mono (subset_insert j A) (L.P_mem A f))
  have e : ⟪f - L.P A f, w - L.P A f⟫ = ‖w - L.P A f‖ ^ 2 := by
    have h0 : ⟪f - w, w - L.P A f⟫ = 0 := L.inner_rest hmem
    rw [← real_inner_self_eq_norm_sq, ← sub_eq_zero, ← inner_sub_left]
    rw [← h0]; congr 1; abel
  rw [e] at main
  have h1 := (le_abs_self _).trans main
  rcases (norm_nonneg (w - L.P A f)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hr (norm_nonneg _)
  · rw [sq] at h1
    exact le_of_mul_le_mul_right h1 h0

lemma norm_sum_four (u v w z : H) : ‖u + v + w + z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 + ‖z‖ ^ 2 +
    2 * (⟪u, v⟫ + ⟪u, w⟫ + ⟪u, z⟫ + ⟪v, w⟫ + ⟪v, z⟫ + ⟪w, z⟫) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm u v, real_inner_comm u w, real_inner_comm u z, real_inner_comm v w,
    real_inner_comm v z, real_inner_comm w z]
  ring

lemma four_le {a p01 p02 p03 p12 p13 p23 : ℝ} {g h k l : H}
    (t1 : ⟪g, h⟫ ≤ p23 + a / 2 * (‖g‖ ^ 2 + ‖h‖ ^ 2 - 2 * p23))
    (t2 : ⟪g, k⟫ ≤ p13 + a / 2 * (‖g‖ ^ 2 + ‖k‖ ^ 2 - 2 * p13))
    (t3 : ⟪g, l⟫ ≤ p12 + a / 2 * (‖g‖ ^ 2 + ‖l‖ ^ 2 - 2 * p12))
    (t4 : ⟪h, k⟫ ≤ p03 + a / 2 * (‖h‖ ^ 2 + ‖k‖ ^ 2 - 2 * p03))
    (t5 : ⟪h, l⟫ ≤ p02 + a / 2 * (‖h‖ ^ 2 + ‖l‖ ^ 2 - 2 * p02))
    (t6 : ⟪k, l⟫ ≤ p01 + a / 2 * (‖k‖ ^ 2 + ‖l‖ ^ 2 - 2 * p01)) :
    ‖g + h + k + l‖ ^ 2 ≤ (1 + 3 * a) * (‖g‖ ^ 2 + ‖h‖ ^ 2 + ‖k‖ ^ 2 + ‖l‖ ^ 2) +
      2 * (1 - a) * (p01 + p02 + p03 + p12 + p13 + p23) := by
  rw [norm_sum_four]
  linarith

lemma Bound.weaken {A : Finset (Fin 4)} {i j : Fin 4} {r t : ℝ} (h : L.Bound A i j r) (hrt : r ≤ t) :
    L.Bound A i j t := fun u hu v hv => (h u hu v hv).trans
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrt (norm_nonneg _)) (norm_nonneg _))

lemma Bound.step_sq {A : Finset (Fin 4)} {i j : Fin 4} {r : ℝ} (h : L.Bound A i j r) (hr : 0 ≤ r) {f : H}
    (hf : f ∈ L.space (insert i A)) :
    ‖L.P (insert j A) f - L.P A f‖ ^ 2 ≤ r ^ 2 * ‖f‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((h.step hr hf).trans (mul_le_mul_of_nonneg_left (L.rest_le _ _) hr)) 2

lemma grow (L : Layers H) {A B : Finset (Fin 4)} (h : A ⊆ B) (f : H) :
    ‖L.P B f‖ ^ 2 = ‖L.P A f‖ ^ 2 + ‖L.P B f - L.P A f‖ ^ 2 := by
  have := L.sq_split A (L.P B f)
  rwa [L.P_tower h] at this

lemma chain {i k l : Fin 4} {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (h0 : L.Bound ∅ i k d)
    (h1 : L.Bound {k} i l b) {f : H} (hf : f ∈ L.space {i}) (h : ⟪f, L.one⟫ = 0) :
    ‖L.P {l, k} f‖ ^ 2 ≤ (b ^ 2 + d ^ 2) * ‖f‖ ^ 2 := by
  have e0 := h0.step_sq hd (f := f) (L.mono (by simp) hf)
  have e1 := h1.step_sq hb (f := f) (L.mono (by simp) hf)
  have g0 := L.grow (empty_subset {k}) f
  have g1 := L.grow (subset_insert l {k}) f
  rw [L.P_empty h, norm_zero, sub_zero] at g0
  have : (insert k ∅ : Finset (Fin 4)) = {k} := rfl
  rw [this, L.P_empty h, sub_zero] at e0
  rw [g1]
  linarith

lemma rest_split (L : Layers H) {B : Finset (Fin 4)} {f r y : H} (hr : r ∈ L.space B) (h0 : ⟪f, y⟫ = 0) :
    ‖(r + f + y) - L.P B (r + f + y)‖ ^ 2 =
      ‖f‖ ^ 2 - ‖L.P B f‖ ^ 2 + ‖y‖ ^ 2 - ‖L.P B y‖ ^ 2 - 2 * ⟪L.P B f, y⟫ := by
  have e : (r + f + y) - L.P B (r + f + y) = (f - L.P B f) + (y - L.P B y) := by
    rw [map_add, map_add, L.P_of_mem hr]; abel
  rw [e, norm_add_sq_real]
  have h1 : ⟪f - L.P B f, y - L.P B y⟫ = -⟪L.P B f, y⟫ := by
    rw [inner_sub_right, L.inner_rest (L.P_mem B y), sub_zero, inner_sub_left, h0, zero_sub]
  rw [h1]
  have s1 := L.sq_split B f
  have s2 := L.sq_split B y
  linarith

lemma triple_pairs {b : ℝ} (hb : 0 ≤ b)
    (one : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l → L.Bound {l} i j b) {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {B : Finset (Fin 4)} (hB : B = {i, j, k}) {x : H} (hx : ∀ i : Fin 4, L.P {i} x = 0) :
    ‖L.P {i, j} x‖ ^ 2 + ‖L.P {i, k} x‖ ^ 2 + ‖L.P {j, k} x‖ ^ 2 ≤ (1 + 2 * b) * ‖L.P B x‖ ^ 2 := by
  subst hB
  set v := L.P {i, j, k} x
  have near : ∀ k l j : Fin 4, k ≠ l → k ≠ j → l ≠ j →
      ⟪L.P {k, l} x, L.P {k, j} x⟫ ≤ b / 2 * (‖L.P {k, l} x‖ ^ 2 + ‖L.P {k, j} x‖ ^ 2) := fun k l j h1 h2 h3 => by
    have h := (one l j k h3 h1.symm h2.symm).pair hb x
    rw [hx k, norm_zero] at h
    have e1 : (insert l {k} : Finset (Fin 4)) = {k, l} := pair_comm l k
    have e2 : (insert j {k} : Finset (Fin 4)) = {k, j} := pair_comm j k
    rw [e1, e2] at h
    linarith
  have n1 := near i j k hij hik hjk
  have n2 := near j i k hij.symm hjk hik
  have n3 := near k i j hik.symm hjk.symm hij
  rw [pair_comm j i] at n2
  rw [pair_comm k i, pair_comm k j] at n3
  have t1 : L.P {i, j} v = L.P {i, j} x := L.P_tower (by intro a; simp only [mem_insert, mem_singleton]; tauto) x
  have t2 : L.P {i, k} v = L.P {i, k} x := L.P_tower (by intro a; simp only [mem_insert, mem_singleton]; tauto) x
  have t3 : L.P {j, k} v = L.P {j, k} x := L.P_tower (by intro a; simp only [mem_insert, mem_singleton]; tauto) x
  have s1 := L.inner_P_self {i, j} v
  have s2 := L.inner_P_self {i, k} v
  have s3 := L.inner_P_self {j, k} v
  rw [t1] at s1
  rw [t2] at s2
  rw [t3] at s3
  set p := L.P {i, j} x
  set q := L.P {i, k} x
  set w := L.P {j, k} x
  set s := ‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖w‖ ^ 2
  have s0 : 0 ≤ s := by positivity
  have total : ⟪v, p + q + w⟫ = s := by rw [inner_add_right, inner_add_right, s1, s2, s3]
  have size : ‖p + q + w‖ ^ 2 ≤ (1 + 2 * b) * s := by
    have e : ‖p + q + w‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖w‖ ^ 2 + 2 * (⟪p, q⟫ + ⟪p, w⟫ + ⟪q, w⟫) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
      rw [real_inner_comm p q, real_inner_comm p w, real_inner_comm q w]; ring
    rw [e]; linarith
  have cs : s ^ 2 ≤ ‖v‖ ^ 2 * ‖p + q + w‖ ^ 2 := by
    rw [← total, ← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
  rcases s0.eq_or_lt with h | h
  · rw [← h]; positivity
  · have h1 : s * s ≤ ((1 + 2 * b) * ‖v‖ ^ 2) * s := by
      calc s * s = s ^ 2 := by ring
        _ ≤ ‖v‖ ^ 2 * ‖p + q + w‖ ^ 2 := cs
        _ ≤ ‖v‖ ^ 2 * ((1 + 2 * b) * s) := mul_le_mul_of_nonneg_left size (sq_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h1 h

def others (i : Fin 4) : Finset (Fin 4) := univ.erase i

def pinned (i j : Fin 4) : Finset (Fin 4) := (univ.erase i).erase j

lemma insert_pinned : ∀ {i j : Fin 4}, i ≠ j → insert j (pinned i j) = others i ∧ insert i (pinned i j) = others j ∧
    (pinned i j).card = 2 ∧ i ∉ pinned i j ∧ j ∉ pinned i j := by unfold others pinned; decide

lemma pinned_eq : ∀ {i j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → pinned i j = {k, l} := by
  unfold pinned; decide

theorem complement_energy {a b : ℝ} (ha1 : a ≤ 1) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (two : ∀ i j : Fin 4, i ≠ j → L.Bound (pinned i j) i j a)
    (one : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l → L.Bound {l} i j b)
    {x : H} (hx : ∀ i : Fin 4, L.P {i} x = 0) :
    ∑ i, ‖L.P (others i) x‖ ^ 2 ≤ (2 + 2 * a + 2 * b - 2 * a * b) * ‖x‖ ^ 2 := by
  have tri : ∀ i j : Fin 4, i ≠ j → ⟪L.P (others j) x, L.P (others i) x⟫ ≤ ‖L.P (pinned i j) x‖ ^ 2 +
        a / 2 * (‖L.P (others j) x‖ ^ 2 + ‖L.P (others i) x‖ ^ 2 - 2 * ‖L.P (pinned i j) x‖ ^ 2) := fun i j hij => by
    obtain ⟨e1, e2, -, -, -⟩ := insert_pinned hij
    rw [← e1, ← e2]
    exact (two i j hij).pair ha x
  have e0 : others 0 = {1, 2, 3} := by decide
  have e1 : others 1 = {0, 2, 3} := by decide
  have e2 : others 2 = {0, 1, 3} := by decide
  have e3 : others 3 = {0, 1, 2} := by decide
  have t01 := tri 1 0 (by decide)
  have t02 := tri 2 0 (by decide)
  have t03 := tri 3 0 (by decide)
  have t12 := tri 2 1 (by decide)
  have t13 := tri 3 1 (by decide)
  have t23 := tri 3 2 (by decide)
  rw [show pinned 1 0 = {2, 3} by decide] at t01
  rw [show pinned 2 0 = {1, 3} by decide] at t02
  rw [show pinned 3 0 = {1, 2} by decide] at t03
  rw [show pinned 2 1 = {0, 3} by decide] at t12
  rw [show pinned 3 1 = {0, 2} by decide] at t13
  rw [show pinned 3 2 = {0, 1} by decide] at t23
  have p0 := triple_pairs hb one (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide) e0 hx
  have p1 := triple_pairs hb one (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide) e1 hx
  have p2 := triple_pairs hb one (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide) e2 hx
  have p3 := triple_pairs hb one (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) e3 hx
  have self : ∀ A : Finset (Fin 4), ⟪x, L.P A x⟫ = ‖L.P A x‖ ^ 2 := fun A => L.inner_P_self A x
  rw [Fin.sum_univ_four]
  have four := four_le t01 t02 t03 t12 t13 t23
  have cs : ⟪x, L.P (others 0) x + L.P (others 1) x + L.P (others 2) x + L.P (others 3) x⟫ ^ 2 ≤
      ‖x‖ ^ 2 * ‖L.P (others 0) x + L.P (others 1) x + L.P (others 2) x + L.P (others 3) x‖ ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
  simp only [inner_add_right, self] at cs
  set T := ‖L.P (others 0) x‖ ^ 2 + ‖L.P (others 1) x‖ ^ 2 + ‖L.P (others 2) x‖ ^ 2 + ‖L.P (others 3) x‖ ^ 2
  have T0 : 0 ≤ T := by positivity
  have bound : ‖L.P (others 0) x + L.P (others 1) x + L.P (others 2) x + L.P (others 3) x‖ ^ 2 ≤
      (2 + 2 * a + 2 * b - 2 * a * b) * T := by
    have half : 2 * (‖L.P {2, 3} x‖ ^ 2 + ‖L.P {1, 3} x‖ ^ 2 + ‖L.P {1, 2} x‖ ^ 2 + ‖L.P {0, 3} x‖ ^ 2 +
        ‖L.P {0, 2} x‖ ^ 2 + ‖L.P {0, 1} x‖ ^ 2) ≤ (1 + 2 * b) * T := by simp only [T]; linarith
    refine four.trans ?_
    have := mul_le_mul_of_nonneg_left half (by linarith : 0 ≤ 1 - a)
    simp only [T] at this ⊢
    linarith
  rcases T0.eq_or_lt with h | h
  · rw [← h]
    have : 0 ≤ 2 + 2 * a + 2 * b - 2 * a * b := by nlinarith
    positivity
  · have h1 : T * T ≤ ((2 + 2 * a + 2 * b - 2 * a * b) * ‖x‖ ^ 2) * T := by
      calc T * T = T ^ 2 := by ring
        _ ≤ ‖x‖ ^ 2 * _ := cs
        _ ≤ ‖x‖ ^ 2 * ((2 + 2 * a + 2 * b - 2 * a * b) * T) := mul_le_mul_of_nonneg_left bound (sq_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h1 h

structure Pairs (L : Layers H) (a d : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop where
  a0 : ∀ i j, 0 ≤ a i j
  b0 : ∀ i j l, 0 ≤ b i j l
  d0 : ∀ i j, 0 ≤ d i j
  two : ∀ i j : Fin 4, i ≠ j → L.Bound (pinned i j) i j (a i j)
  one : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l → L.Bound {l} i j (b i j l)
  none : ∀ i j : Fin 4, i ≠ j → L.Bound ∅ i j (d i j)

lemma Pairs.weaken {a d a' d' : Fin 4 → Fin 4 → ℝ} {b b' : Fin 4 → Fin 4 → Fin 4 → ℝ} (h : L.Pairs a d b)
    (a0 : ∀ i j, 0 ≤ a' i j) (d0 : ∀ i j, 0 ≤ d' i j) (ha : ∀ i j, i ≠ j → a i j ≤ a' i j)
    (hd : ∀ i j, i ≠ j → d i j ≤ d' i j) (hb : ∀ i j l, b i j l ≤ b' i j l) : L.Pairs a' d' b' :=
  ⟨a0, fun i j l => (h.b0 i j l).trans (hb i j l), d0, fun i j hij => (h.two i j hij).weaken (ha i j hij),
    fun i j l h1 h2 h3 => (h.one i j l h1 h2 h3).weaken (hb i j l), fun i j hij => (h.none i j hij).weaken (hd i j hij)⟩

def relabel (L : Layers H) (σ : Equiv.Perm (Fin 4)) : Layers H where
  space A := L.space (A.map σ.toEmbedding)
  proj A := L.proj _
  mono h := L.mono (map_subset_map.mpr h)
  one := L.one
  norm_one := L.norm_one
  constants := by rw [map_empty, L.constants]

lemma Pairs.relabel {a d : Fin 4 → Fin 4 → ℝ} {b : Fin 4 → Fin 4 → Fin 4 → ℝ} (h : L.Pairs a d b)
    (σ : Equiv.Perm (Fin 4)) : (L.relabel σ).Pairs (fun i j => a (σ i) (σ j)) (fun i j => d (σ i) (σ j))
      fun i j l => b (σ i) (σ j) (σ l) := by
  have ne : ∀ {i j}, i ≠ j → σ i ≠ σ j := fun hij h => hij (σ.injective h)
  have ins : ∀ (i : Fin 4) (A : Finset (Fin 4)), (insert i A).map σ.toEmbedding = insert (σ i) (A.map σ.toEmbedding) :=
    fun i A => map_insert _ _ _
  have pin : ∀ i j, (pinned i j).map σ.toEmbedding = pinned (σ i) (σ j) := fun i j => by
    unfold pinned; rw [map_erase, map_erase, map_univ_equiv]; rfl
  have move : ∀ {A i j r}, L.Bound (A.map σ.toEmbedding) (σ i) (σ j) r → (L.relabel σ).Bound A i j r :=
    fun {A i j r} h u hu v hv => h u (by rw [← ins]; exact hu) v (by rw [← ins]; exact hv)
  refine ⟨fun i j => h.a0 _ _, fun i j l => h.b0 _ _ _, fun i j => h.d0 _ _, fun i j hij => move ?_,
    fun i j l h1 h2 h3 => move ?_, fun i j hij => move ?_⟩
  · rw [pin]; exact h.two _ _ (ne hij)
  · rw [map_singleton]; exact h.one _ _ _ (ne h1) (ne h2) (ne h3)
  · rw [map_empty]; exact h.none _ _ (ne hij)

def Cost (a d : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → Fin 4 → Fin 4 → ℝ) (R W : ℝ) (φ : Fin 4 → ℝ) (i : Fin 4) (K : ℝ)
    (Y : Fin 4 → ℝ) : Prop :=
  ∀ (x u z : ℝ) (y α : Fin 4 → ℝ), 0 ≤ x → (∀ m, 0 ≤ y m) → (∀ m, m ≠ i → y m ≤ d i m * x) →
    (∀ j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      u ≤ y l ^ 2 + (a i j ^ 2 + b i k l ^ 2) * x ^ 2) →
    (∀ j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      z ≤ u - (y j ^ 2 + y k ^ 2 + y l ^ 2) + 2 * (d j k * (y j * y k) + d j l * (y j * y l) + d k l * (y k * y l))) →
    (∀ j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      α j ≤ 21 / 20 * (b i k l ^ 2 * x ^ 2 - y k ^ 2 + 2 * (d k l * (y k * y l))) +
        21 * ((b j k l ^ 2 + d j l ^ 2) * y j ^ 2)) →
    R * u + W * z + ∑ j ∈ univ.erase i, φ j * α j ≤ K * x ^ 2 - ∑ m ∈ univ.erase i, Y m * y m ^ 2

structure Numbers (a d : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → Fin 4 → Fin 4 → ℝ) (A B r g : ℝ) (w K v : Fin 4 → ℝ)
    (Y μ : Fin 4 → Fin 4 → ℝ) : Prop where
  A1 : A ≤ 1
  a_le : ∀ i j, i ≠ j → a i j ≤ A
  b_le : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → b i j l ≤ B
  w0 : ∀ i, 0 ≤ w i
  w1 : ∀ i, w i ≤ 1
  r0 : 0 < r
  room : r + g + (2 + 2 * A + 2 * B - 2 * A * B) ≤ ∑ i, w i
  cost : ∀ i, Cost a d b (r * w i) (w i ^ 2 + ∑ j ∈ univ.erase i, w i * w j * a i j) (fun j => w i * w j * (1 - a i j)) i
    (K i) (Y i)
  Y0 : ∀ i j, 0 ≤ Y i j
  slope : ∀ i j, i ≠ j → 2 * (Y i j * μ i j) ≤ g * r
  v0 : ∀ i, 0 < v i
  a_symm : ∀ i j, a i j = a j i
  d_symm : ∀ i j, d i j = d j i
  row : ∀ i, ∑ j ∈ univ.erase i, (g * r - Y i j * μ i j - Y j i * μ j i) * d i j * v j ≤
    (r * (w i - g) - K i - ∑ j ∈ univ.erase i, Y j i * μ j i ^ 2) * v i

lemma Numbers.congr {a d a' d' : Fin 4 → Fin 4 → ℝ} {b b' : Fin 4 → Fin 4 → Fin 4 → ℝ} {A B r g : ℝ} {w K v : Fin 4 → ℝ}
    {Y μ : Fin 4 → Fin 4 → ℝ} (h : Numbers a d b A B r g w K v Y μ) (ha : ∀ i j, a i j = a' i j)
    (hd : ∀ i j, d i j = d' i j) (hb : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → b i j l = b' i j l) :
    Numbers a' d' b' A B r g w K v Y μ := by
  obtain rfl : a = a' := funext fun i => funext (ha i)
  obtain rfl : d = d' := funext fun i => funext (hd i)
  refine { h with b_le := fun i j l h1 h2 h3 => by rw [← hb i j l h1 h2 h3]; exact h.b_le i j l h1 h2 h3, cost := fun i => ?_ }
  intro x u z y α x0 y0 yd hU hZ hP
  refine h.cost i x u z y α x0 y0 yd (fun j k l h1 h2 h3 h4 h5 h6 => ?_) hZ fun j k l h1 h2 h3 h4 h5 h6 => ?_
  · rw [hb i k l h2 h3 h6]; exact hU j k l h1 h2 h3 h4 h5 h6
  · rw [hb i k l h2 h3 h6, hb j k l h4 h5 h6]; exact hP j k l h1 h2 h3 h4 h5 h6

lemma form_le {O : Fin 4 → Fin 4 → ℝ} {D v x : Fin 4 → ℝ} (O0 : ∀ i j, i ≠ j → 0 ≤ O i j)
    (symm : ∀ i j, O i j = O j i) (v0 : ∀ i, 0 < v i) (row : ∀ i, ∑ j ∈ univ.erase i, O i j * v j ≤ D i * v i) :
    ∑ i, ∑ j ∈ univ.erase i, O i j * (x i * x j) ≤ ∑ i, D i * x i ^ 2 := by
  have pair : ∀ i, ∀ j ∈ univ.erase i, O i j * (x i * x j) ≤
      (O i j * v j / v i * x i ^ 2 + O j i * v i / v j * x j ^ 2) / 2 := fun i j hj => by
    have hi := v0 i
    have hj' := v0 j
    have base : x i * x j ≤ (v j / v i * x i ^ 2 + v i / v j * x j ^ 2) / 2 := by
      have e : (v j / v i * x i ^ 2 + v i / v j * x j ^ 2) / 2 - x i * x j =
          (v j * x i - v i * x j) ^ 2 / (2 * (v i * v j)) := by field_simp; ring
      have : 0 ≤ (v j * x i - v i * x j) ^ 2 / (2 * (v i * v j)) := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_left base (O0 i j (ne_of_mem_erase hj).symm)).trans (le_of_eq ?_)
    rw [symm j i]; ring
  refine (sum_le_sum fun i _ => sum_le_sum (pair i)).trans ?_
  have swap : ∑ i, ∑ j ∈ univ.erase i, O j i * v i / v j * x j ^ 2 = ∑ i, ∑ j ∈ univ.erase i, O i j * v j / v i * x i ^ 2 :=
    sum_comm' fun i j => by simp only [mem_univ, mem_erase, ne_eq, and_true, true_and]; tauto
  have e : ∑ i, ∑ j ∈ univ.erase i, (O i j * v j / v i * x i ^ 2 + O j i * v i / v j * x j ^ 2) / 2 =
      ∑ i, ∑ j ∈ univ.erase i, O i j * v j / v i * x i ^ 2 := by
    simp only [← sum_div, sum_add_distrib]
    rw [swap]; ring
  rw [e]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_right (row i) (by have := v0 i; positivity : 0 ≤ x i ^ 2 / v i)
  have hi := (v0 i).ne'
  calc ∑ j ∈ univ.erase i, O i j * v j / v i * x i ^ 2 = (∑ j ∈ univ.erase i, O i j * v j) * (x i ^ 2 / v i) := by
        rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
    _ ≤ D i * v i * (x i ^ 2 / v i) := h
    _ = D i * x i ^ 2 := by field_simp

lemma scalar_gap {X V n q r s : ℝ} (n0 : 0 ≤ n) (r0 : 0 < r) (hV : V ≤ r * X) (V0 : 0 ≤ V) (hq : q ^ 2 ≤ V * n)
    (hs : r * n ≤ s) : 0 ≤ X + s - 2 * q := by
  have p0 : 0 ≤ X := by
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg r0 h]
  have hpr : q ^ 2 ≤ X * (r * n) := hq.trans ((mul_le_mul_of_nonneg_right hV n0).trans (le_of_eq (by ring)))
  have h4 : 2 * q ≤ X + r * n := by
    have : 0 ≤ r * n := mul_nonneg r0.le n0
    nlinarith [sq_nonneg (X - r * n), sq_nonneg (q - (X + r * n) / 2)]
  linarith

lemma sum_swap (f : Fin 4 → Fin 4 → ℝ) : ∑ i, ∑ j ∈ univ.erase i, f i j = ∑ i, ∑ j ∈ univ.erase i, f j i :=
  sum_comm' fun i j => by simp only [mem_univ, mem_erase, ne_eq, and_true, true_and]; tauto

lemma norm_sum_sq (u : Fin 4 → H) : ‖∑ i, u i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 + ∑ i, ∑ j ∈ univ.erase i, ⟪u i, u j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, ← add_sum_erase _ _ (mem_univ i), real_inner_self_eq_norm_sq]

lemma inner_split (L : Layers H) (C : Finset (Fin 4)) (x y : H) :
    ⟪x, y⟫ = ⟪L.P C x, L.P C y⟫ + ⟪y - L.P C y, x - L.P C x⟫ := by
  have o1 : ⟪y - L.P C y, L.P C x⟫ = 0 := L.inner_rest (L.P_mem _ _)
  have o2 : ⟪x - L.P C x, L.P C y⟫ = 0 := L.inner_rest (L.P_mem _ _)
  rw [inner_sub_left] at o2
  rw [inner_sub_right, o1, sub_zero, inner_sub_left, real_inner_comm x y, real_inner_comm x (L.P C y)]
  linarith

lemma mix_le {a c α α' R R' : ℝ} (a0 : 0 ≤ a) (h : c ≤ α * α' + a * R * R') :
    2 * c ≤ (1 - a) * (α ^ 2 + α' ^ 2) + a * ((α ^ 2 + R ^ 2) + (α' ^ 2 + R' ^ 2)) := by
  nlinarith [sq_nonneg (α - α'), mul_nonneg a0 (sq_nonneg (R - R'))]

lemma erase_three : ∀ {i j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → univ.erase i = {j, k, l} := by
  decide

theorem split_gap {a d : Fin 4 → Fin 4 → ℝ} {b : Fin 4 → Fin 4 → Fin 4 → ℝ} {A B r g : ℝ} {w K v : Fin 4 → ℝ}
    {Y μ : Fin 4 → Fin 4 → ℝ} (h : L.Pairs a d b) (num : Numbers a d b A B r g w K v Y μ) (g0 : 0 ≤ g)
    {f : Fin 4 → H} {y : H} (t : ℝ) (m : ∀ i, f i ∈ L.space {i}) (z : ∀ i, ⟪f i, L.one⟫ = 0)
    (hy : ∀ i : Fin 4, L.P {i} y = 0) {F : H} (hF : F = t • L.one + ∑ i, f i + y) :
    g * (‖F‖ ^ 2 - ⟪F, L.one⟫ ^ 2) ≤ ∑ i, w i * ‖F - L.P (others i) F‖ ^ 2 := by
  have orth : ∀ i, ⟪f i, y⟫ = 0 := fun i => by rw [← L.P_of_mem (m i), L.inner_P, hy i, inner_zero_right]
  have one_in : ∀ A : Finset (Fin 4), t • L.one ∈ L.space A := fun A => Submodule.smul_mem _ _ (L.one_mem A)
  set u : Fin 4 → H := fun i => L.P (others i) (f i)
  set p : Fin 4 → Fin 4 → H := fun i j => L.P {j} (f i)
  set q : Fin 4 → H := fun i => u i - ∑ j ∈ univ.erase i, p i j
  have each : ∀ i, ‖F - L.P (others i) F‖ ^ 2 =
      ‖f i‖ ^ 2 - ‖u i‖ ^ 2 + ‖y‖ ^ 2 - ‖L.P (others i) y‖ ^ 2 - 2 * ⟪u i, y⟫ := fun i => by
    have mem : t • L.one + ∑ j ∈ univ.erase i, f j ∈ L.space (others i) :=
      Submodule.add_mem _ (one_in _) (Submodule.sum_mem _ fun j hj =>
        L.mono (singleton_subset_iff.mpr hj) (m j))
    have := L.rest_split (B := others i) mem (orth i)
    have e : t • L.one + ∑ j ∈ univ.erase i, f j + f i + y = F := by
      rw [hF, ← sum_erase_add _ _ (mem_univ i)]; abel
    rwa [e] at this
  have A0 : 0 ≤ A := (h.a0 0 1).trans (num.a_le 0 1 (by decide))
  have B0 : 0 ≤ B := (h.b0 0 1 2).trans (num.b_le 0 1 2 (by decide) (by decide) (by decide))
  have T := complement_energy (L := L) num.A1 B0 A0 (fun i j hij => (h.two i j hij).weaken (num.a_le i j hij))
    (fun i j l h1 h2 h3 => (h.one i j l h1 h2 h3).weaken (num.b_le i j l h1 h2 h3)) hy
  have y1 : ⟪y, L.one⟫ = 0 := by
    have : L.P ∅ y = 0 := by rw [← L.P_tower (empty_subset {0}), hy 0, map_zero]
    rw [← L.P_of_mem (L.one_mem ∅), ← L.inner_P, this, inner_zero_left]
  have mean : ⟪F, L.one⟫ = t := by
    rw [hF]
    simp only [inner_add_left, inner_smul_left, sum_inner, z, y1, real_inner_self_eq_norm_sq, L.norm_one, sum_const_zero]
    simp
  have sum_y : ⟪∑ i, f i, y⟫ = 0 := by rw [sum_inner]; exact sum_eq_zero fun i _ => orth i
  have sum_one : ⟪L.one, ∑ i, f i⟫ = 0 := by
    rw [real_inner_comm, sum_inner]; exact sum_eq_zero fun i _ => z i
  have var : ‖F‖ ^ 2 - ⟪F, L.one⟫ ^ 2 = ‖∑ i, f i‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [mean, hF, norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_smul_left, inner_smul_left, sum_y,
      sum_one, real_inner_comm y L.one, y1, norm_smul, L.norm_one, mul_one, Real.norm_eq_abs, sq_abs]
    simp only [mul_zero, add_zero]; ring
  have ch : ∀ (i k l : Fin 4), i ≠ k → i ≠ l → k ≠ l → ∀ {g : H}, g ∈ L.space {i} → ⟪g, L.one⟫ = 0 →
      ‖L.P {k, l} g‖ ^ 2 ≤ (b i k l ^ 2 + d i l ^ 2) * ‖g‖ ^ 2 := fun i k l h1 h2 h3 g hg hz =>
    chain (h.b0 _ _ _) (h.d0 _ _) (h.none i l h2) (h.one i k l h1 h2 h3) hg hz
  have pm : ∀ i j, p i j ∈ L.space {j} := fun i j => L.P_mem _ _
  have pz : ∀ i j, ⟪p i j, L.one⟫ = 0 := fun i j => by
    change ⟪L.P {j} (f i), L.one⟫ = 0
    rw [L.inner_P, L.P_of_mem (L.one_mem _), z i]
  have ps : ∀ i j, i ≠ j → ‖p i j‖ ≤ d i j * ‖f i‖ := fun i j hij => by
    have := (h.none i j hij).step (h.d0 i j) (f := f i) (L.mono (by simp) (m i))
    rwa [L.P_empty (z i), sub_zero, sub_zero] at this
  have pq : ∀ i j k, j ≠ k → ⟪p i j, p i k⟫ ≤ d j k * (‖p i j‖ * ‖p i k‖) := fun i j k h3 => by
    have h4 := h.none j k h3 (p i j) (pm i j) (p i k) (pm i k)
    rw [L.P_empty (pz i j), L.P_empty (pz i k), sub_zero, sub_zero, mul_assoc] at h4
    exact (le_abs_self _).trans h4
  have self : ∀ i j (B : Finset (Fin 4)), {j} ⊆ B → ⟪L.P B (f i), p i j⟫ = ‖p i j‖ ^ 2 := fun i j B hB => by
    rw [L.inner_P, L.P_small hB, L.inner_P_self]
  have layer : ∀ i k l, i ≠ k → i ≠ l → k ≠ l →
      ‖L.P {k, l} (f i)‖ ^ 2 ≤ ‖p i l‖ ^ 2 + b i k l ^ 2 * ‖f i‖ ^ 2 := fun i k l h1 h2 h3 => by
    have h4 := (h.one i k l h1 h2 h3).step_sq (h.b0 _ _ _) (f := f i) (L.mono (by simp) (m i))
    have h5 := L.grow (subset_insert k {l}) (f i)
    change ‖L.P (insert k {l}) (f i)‖ ^ 2 ≤ _
    rw [h5]; exact add_le_add le_rfl h4
  have top : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖u i‖ ^ 2 ≤ ‖p i l‖ ^ 2 + (a i j ^ 2 + b i k l ^ 2) * ‖f i‖ ^ 2 := fun i j k l ij ik il jk jl kl => by
    obtain ⟨e1, -, -, -, -⟩ := insert_pinned ij
    have h1 := (h.two i j ij).step_sq (h.a0 _ _) (f := f i) (L.mono (by simp) (m i))
    have h2 := layer i k l ik il kl
    rw [← pinned_eq ij ik il jk jl kl] at h2
    have h3 : ‖u i‖ ^ 2 = ‖L.P (pinned i j) (f i)‖ ^ 2 + ‖L.P (insert j (pinned i j)) (f i) - L.P (pinned i j) (f i)‖ ^ 2 := by
      rw [← L.grow (subset_insert j _), e1]
    rw [h3]; linarith
  have open_q : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → q i = u i - (p i j + p i k + p i l) :=
    fun i j k l ij ik il jk jl kl => by
      simp only [q]
      rw [erase_three ij ik il jk jl kl, sum_insert (by simp [jk, jl]), sum_insert (by simp [kl]), sum_singleton, add_assoc]
  have less : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖q i‖ ^ 2 ≤ ‖u i‖ ^ 2 - (‖p i j‖ ^ 2 + ‖p i k‖ ^ 2 + ‖p i l‖ ^ 2) +
        2 * (d j k * (‖p i j‖ * ‖p i k‖) + d j l * (‖p i j‖ * ‖p i l‖) + d k l * (‖p i k‖ * ‖p i l‖)) :=
    fun i j k l ij ik il jk jl kl => by
      have i1 := self i j (others i) (singleton_subset_iff.mpr (mem_erase.mpr ⟨ij.symm, mem_univ _⟩))
      have i2 := self i k (others i) (singleton_subset_iff.mpr (mem_erase.mpr ⟨ik.symm, mem_univ _⟩))
      have i3 := self i l (others i) (singleton_subset_iff.mpr (mem_erase.mpr ⟨il.symm, mem_univ _⟩))
      have e2 : ‖q i‖ ^ 2 = ‖u i‖ ^ 2 - (‖p i j‖ ^ 2 + ‖p i k‖ ^ 2 + ‖p i l‖ ^ 2) +
          2 * (⟪p i j, p i k⟫ + ⟪p i j, p i l⟫ + ⟪p i k, p i l⟫) := by
        rw [open_q i j k l ij ik il jk jl kl, norm_sub_sq_real, inner_add_right, inner_add_right]
        change ‖u i‖ ^ 2 - 2 * (⟪L.P (others i) (f i), p i j⟫ + ⟪L.P (others i) (f i), p i k⟫ +
          ⟪L.P (others i) (f i), p i l⟫) + _ = _
        rw [i1, i2, i3, norm_add_sq_real, norm_add_sq_real, inner_add_left]; ring
      rw [e2]
      linarith [pq i j k jk, pq i j l jl, pq i k l kl]
  have qm : ∀ i, q i ∈ L.space (others i) := fun i => Submodule.sub_mem _ (L.P_mem _ _) (Submodule.sum_mem _ fun j hj =>
    L.mono (singleton_subset_iff.mpr hj) (pm i j))
  have low : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → ‖L.P (pinned i j) (q i)‖ ^ 2 ≤
      21 / 20 * (b i k l ^ 2 * ‖f i‖ ^ 2 - ‖p i k‖ ^ 2 + 2 * (d k l * (‖p i k‖ * ‖p i l‖))) +
        21 * ((b j k l ^ 2 + d j l ^ 2) * ‖p i j‖ ^ 2) := fun i j k l ij ik il jk jl kl => by
    have sub : ({k, l} : Finset (Fin 4)) ⊆ others i := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [others, ik.symm, il.symm]
    have e1 : L.P {k, l} (q i) = (L.P {k, l} (f i) - (p i k + p i l)) - L.P {k, l} (p i j) := by
      rw [open_q i j k l ij ik il jk jl kl, map_sub, map_add, map_add]
      have t1 : L.P {k, l} (u i) = L.P {k, l} (f i) := L.P_tower sub _
      have t2 : L.P {k, l} (p i k) = p i k := L.P_small (by simp) _
      have t3 : L.P {k, l} (p i l) = p i l := L.P_small (by simp) _
      rw [t1, t2, t3]; abel
    have i2 := self i k {k, l} (by simp)
    have i3 := self i l {k, l} (by simp)
    rw [pinned_eq ij ik il jk jl kl, e1]
    set X := L.P {k, l} (f i) - (p i k + p i l)
    set Z := L.P {k, l} (p i j)
    have c1 : ‖X‖ ^ 2 ≤ b i k l ^ 2 * ‖f i‖ ^ 2 - ‖p i k‖ ^ 2 + 2 * (d k l * (‖p i k‖ * ‖p i l‖)) := by
      have h3 := layer i k l ik il kl
      have h4 := pq i k l kl
      simp only [X]
      rw [norm_sub_sq_real, inner_add_right, i2, i3, norm_add_sq_real]
      linarith
    have c2 : ‖Z‖ ^ 2 ≤ (b j k l ^ 2 + d j l ^ 2) * ‖p i j‖ ^ 2 := ch j k l jk jl kl (pm i j) (pz i j)
    have c3 : ‖X - Z‖ ^ 2 ≤ 21 / 20 * ‖X‖ ^ 2 + 21 * ‖Z‖ ^ 2 := by
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le X Z) 2
      nlinarith [sq_nonneg (‖X‖ - 20 * ‖Z‖)]
    linarith
  have cr : ∀ i j, i ≠ j → 2 * ⟪q i, q j⟫ ≤ (1 - a i j) * (‖L.P (pinned i j) (q i)‖ ^ 2 + ‖L.P (pinned j i) (q j)‖ ^ 2) +
      a i j * (‖q i‖ ^ 2 + ‖q j‖ ^ 2) := fun i j hij => by
    obtain ⟨e1, e2, -, -, -⟩ := insert_pinned hij
    have comm : pinned j i = pinned i j := erase_right_comm
    rw [comm]
    set C := pinned i j
    have m1 : q i ∈ L.space (insert j C) := by rw [e1]; exact qm i
    have m2 : q j ∈ L.space (insert i C) := by rw [e2]; exact qm j
    have h1 := (le_abs_self _).trans (h.two i j hij (q j) m2 (q i) m1)
    have e := L.inner_split C (q i) (q j)
    have h3 := real_inner_le_norm (L.P C (q i)) (L.P C (q j))
    have main := mix_le (R := ‖q i - L.P C (q i)‖) (R' := ‖q j - L.P C (q j)‖) (h.a0 i j)
      (c := ⟪q i, q j⟫) (α := ‖L.P C (q i)‖) (α' := ‖L.P C (q j)‖) (by
        rw [e]
        have : a i j * ‖q j - L.P C (q j)‖ * ‖q i - L.P C (q i)‖ = a i j * ‖q i - L.P C (q i)‖ * ‖q j - L.P C (q j)‖ := by ring
        linarith)
    rwa [← L.sq_split C (q i), ← L.sq_split C (q j)] at main
  have pc : ∀ i j, i ≠ j → ⟪f i, f j⟫ ≤ ‖p i j‖ * ‖f j‖ := fun i j _ => by
    have : ⟪f i, f j⟫ = ⟪p i j, f j⟫ := by
      conv_lhs => rw [← L.P_of_mem (m j)]
      exact (L.inner_P _ _ _).symm
    rw [this]; exact real_inner_le_norm _ _
  have cost := fun i => num.cost i ‖f i‖ (‖u i‖ ^ 2) (‖q i‖ ^ 2) (fun j => ‖p i j‖) (fun j => ‖L.P (pinned i j) (q i)‖ ^ 2)
    (norm_nonneg _) (fun _ => norm_nonneg _) (fun j hj => ps i j hj.symm) (top i) (less i) (low i)
  have V : ‖∑ i, w i • q i‖ ^ 2 ≤ ∑ i, ((w i ^ 2 + ∑ j ∈ univ.erase i, w i * w j * a i j) * ‖q i‖ ^ 2 +
      ∑ j ∈ univ.erase i, w i * w j * (1 - a i j) * ‖L.P (pinned i j) (q i)‖ ^ 2) := by
    have e1 : ∑ i, ((w i ^ 2 + ∑ j ∈ univ.erase i, w i * w j * a i j) * ‖q i‖ ^ 2 +
        ∑ j ∈ univ.erase i, w i * w j * (1 - a i j) * ‖L.P (pinned i j) (q i)‖ ^ 2) =
        ∑ i, w i ^ 2 * ‖q i‖ ^ 2 + ∑ i, ∑ j ∈ univ.erase i, w i * w j *
          (a i j * ‖q i‖ ^ 2 + (1 - a i j) * ‖L.P (pinned i j) (q i)‖ ^ 2) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [add_mul, sum_mul, add_assoc, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    have e2 := sum_swap fun i j => w i * w j * (a i j * ‖q i‖ ^ 2 + (1 - a i j) * ‖L.P (pinned i j) (q i)‖ ^ 2)
    have e3 : ∑ i, ∑ j ∈ univ.erase i, w i * w j * (a i j * ‖q i‖ ^ 2 + (1 - a i j) * ‖L.P (pinned i j) (q i)‖ ^ 2) =
        ∑ i, ∑ j ∈ univ.erase i, w i * w j / 2 * ((1 - a i j) * (‖L.P (pinned i j) (q i)‖ ^ 2 +
          ‖L.P (pinned j i) (q j)‖ ^ 2) + a i j * (‖q i‖ ^ 2 + ‖q j‖ ^ 2)) := by
      have half : ∀ s t : ℝ, s = t → s = (s + t) / 2 := fun s t h => by rw [← h]; ring
      rw [half _ _ e2, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [num.a_symm j i]; ring
    rw [e1, e3, norm_sum_sq]
    refine add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun i _ => sum_le_sum fun j hj => ?_)
    · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    · rw [inner_smul_left, inner_smul_right]
      have := mul_le_mul_of_nonneg_left (cr i j (ne_of_mem_erase hj).symm) (by have := num.w0 i; have := num.w0 j; positivity : 0 ≤ w i * w j / 2)
      simp only [conj_trivial]
      linarith
  have S1 : ‖∑ i, f i‖ ^ 2 ≤ ∑ i, ‖f i‖ ^ 2 + ∑ i, ∑ j ∈ univ.erase i, ‖p i j‖ * ‖f j‖ := by
    rw [norm_sum_sq]
    exact add_le_add le_rfl (sum_le_sum fun i _ => sum_le_sum fun j hj => pc i j (ne_of_mem_erase hj).symm)
  have O0 : ∀ i j, i ≠ j → 0 ≤ (g * r - Y i j * μ i j - Y j i * μ j i) * d i j := fun i j hij =>
    mul_nonneg (by linarith [num.slope i j hij, num.slope j i hij.symm]) (h.d0 i j)
  have key := form_le (O := fun i j => (g * r - Y i j * μ i j - Y j i * μ j i) * d i j)
    (D := fun i => r * (w i - g) - K i - ∑ j ∈ univ.erase i, Y j i * μ j i ^ 2) (v := v) (x := fun i => ‖f i‖) O0
    (fun i j => by rw [num.d_symm i j]; ring) num.v0 num.row
  have flat : ∑ i, ∑ j ∈ univ.erase i, (g * r * (‖p i j‖ * ‖f j‖) - Y i j * ‖p i j‖ ^ 2) ≤
      ∑ i, (r * (w i - g) - K i) * ‖f i‖ ^ 2 := by
    have point : ∀ i, ∀ j ∈ univ.erase i, g * r * (‖p i j‖ * ‖f j‖) - Y i j * ‖p i j‖ ^ 2 ≤
        (g * r - 2 * (Y i j * μ i j)) * d i j * (‖f i‖ * ‖f j‖) + Y i j * μ i j ^ 2 * ‖f j‖ ^ 2 := fun i j hj => by
      have hij := (ne_of_mem_erase hj).symm
      have h1 := mul_nonneg (num.Y0 i j) (sq_nonneg (‖p i j‖ - μ i j * ‖f j‖))
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ps i j hij) (norm_nonneg (f j)))
        (by linarith [num.slope i j hij] : 0 ≤ g * r - 2 * (Y i j * μ i j))
      nlinarith
    refine (sum_le_sum fun i _ => sum_le_sum (point i)).trans ?_
    have e1 : ∑ i, ∑ j ∈ univ.erase i, ((g * r - 2 * (Y i j * μ i j)) * d i j * (‖f i‖ * ‖f j‖) + Y i j * μ i j ^ 2 * ‖f j‖ ^ 2) =
        ∑ i, ∑ j ∈ univ.erase i, (g * r - Y i j * μ i j - Y j i * μ j i) * d i j * (‖f i‖ * ‖f j‖) +
          ∑ i, (∑ j ∈ univ.erase i, Y j i * μ j i ^ 2) * ‖f i‖ ^ 2 := by
      have s1 := sum_swap fun i j => Y i j * μ i j * d i j * (‖f i‖ * ‖f j‖)
      have s2 := sum_swap fun i j => Y i j * μ i j ^ 2 * ‖f j‖ ^ 2
      have s3 : ∑ i, ∑ j ∈ univ.erase i, Y j i * μ j i * d j i * (‖f j‖ * ‖f i‖) =
          ∑ i, ∑ j ∈ univ.erase i, Y j i * μ j i * d i j * (‖f i‖ * ‖f j‖) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [num.d_symm j i]; ring
      have s4 : ∑ i, (∑ j ∈ univ.erase i, Y j i * μ j i ^ 2) * ‖f i‖ ^ 2 =
          ∑ i, ∑ j ∈ univ.erase i, Y j i * μ j i ^ 2 * ‖f i‖ ^ 2 := sum_congr rfl fun i _ => sum_mul _ _ _
      rw [s4, ← s2]
      have s5 : ∀ (c e k : Fin 4 → Fin 4 → ℝ), ∑ i, ∑ j ∈ univ.erase i, (c i j - 2 * e i j + k i j) =
          ∑ i, ∑ j ∈ univ.erase i, c i j - 2 * ∑ i, ∑ j ∈ univ.erase i, e i j + ∑ i, ∑ j ∈ univ.erase i, k i j :=
        fun c e k => by simp only [sum_add_distrib, sum_sub_distrib, mul_sum]
      have s6 : ∀ (c e k : Fin 4 → Fin 4 → ℝ), ∑ i, ∑ j ∈ univ.erase i, (c i j - e i j - k i j) =
          ∑ i, ∑ j ∈ univ.erase i, c i j - ∑ i, ∑ j ∈ univ.erase i, e i j - ∑ i, ∑ j ∈ univ.erase i, k i j :=
        fun c e k => by simp only [sum_sub_distrib]
      have t1 := s5 (fun i j => g * r * d i j * (‖f i‖ * ‖f j‖)) (fun i j => Y i j * μ i j * d i j * (‖f i‖ * ‖f j‖))
        fun i j => Y i j * μ i j ^ 2 * ‖f j‖ ^ 2
      have t2 := s6 (fun i j => g * r * d i j * (‖f i‖ * ‖f j‖)) (fun i j => Y i j * μ i j * d i j * (‖f i‖ * ‖f j‖))
        fun i j => Y j i * μ j i * d i j * (‖f i‖ * ‖f j‖)
      have t3 : ∑ i, ∑ j ∈ univ.erase i, ((g * r - 2 * (Y i j * μ i j)) * d i j * (‖f i‖ * ‖f j‖) + Y i j * μ i j ^ 2 * ‖f j‖ ^ 2) =
          ∑ i, ∑ j ∈ univ.erase i, (g * r * d i j * (‖f i‖ * ‖f j‖) - 2 * (Y i j * μ i j * d i j * (‖f i‖ * ‖f j‖)) +
            Y i j * μ i j ^ 2 * ‖f j‖ ^ 2) := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      have t4 : ∑ i, ∑ j ∈ univ.erase i, (g * r - Y i j * μ i j - Y j i * μ j i) * d i j * (‖f i‖ * ‖f j‖) =
          ∑ i, ∑ j ∈ univ.erase i, (g * r * d i j * (‖f i‖ * ‖f j‖) - Y i j * μ i j * d i j * (‖f i‖ * ‖f j‖) -
            Y j i * μ j i * d i j * (‖f i‖ * ‖f j‖)) := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [t3, t4, t1, t2]
      linarith
    rw [e1]
    have e2 : ∑ i, (r * (w i - g) - K i - ∑ j ∈ univ.erase i, Y j i * μ j i ^ 2) * ‖f i‖ ^ 2 =
        ∑ i, (r * (w i - g) - K i) * ‖f i‖ ^ 2 - ∑ i, (∑ j ∈ univ.erase i, Y j i * μ j i ^ 2) * ‖f i‖ ^ 2 := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [e2] at key
    linarith
  have same : ⟪∑ i, w i • u i, y⟫ = ⟪∑ i, w i • q i, y⟫ := by
    rw [sum_inner, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    have : ⟪∑ j ∈ univ.erase i, p i j, y⟫ = 0 := by
      rw [sum_inner]
      exact sum_eq_zero fun j _ => by change ⟪L.P {j} (f i), y⟫ = 0; rw [L.inner_P, hy j, inner_zero_right]
    rw [inner_smul_left, inner_smul_left]
    simp only [q]
    rw [inner_sub_left, this, sub_zero]
  have Q : ⟪∑ i, w i • u i, y⟫ ^ 2 ≤ ‖∑ i, w i • q i‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [same, ← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
  have total : ∑ i, w i * ‖F - L.P (others i) F‖ ^ 2 = ∑ i, w i * (‖f i‖ ^ 2 - ‖u i‖ ^ 2) + (∑ i, w i) * ‖y‖ ^ 2 -
      ∑ i, w i * ‖L.P (others i) y‖ ^ 2 - 2 * ⟪∑ i, w i • u i, y⟫ := by
    rw [sum_inner, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [each, inner_smul_left]; simp only [conj_trivial]; ring
  have light : ∑ i, w i * ‖L.P (others i) y‖ ^ 2 ≤ (2 + 2 * A + 2 * B - 2 * A * B) * ‖y‖ ^ 2 :=
    (sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (num.w1 i)).trans T
  have fin := scalar_gap (X := ∑ i, w i * (‖f i‖ ^ 2 - ‖u i‖ ^ 2) - g * ‖∑ i, f i‖ ^ 2) (q := ⟪∑ i, w i • u i, y⟫)
    (s := (∑ i, w i) * ‖y‖ ^ 2 - ∑ i, w i * ‖L.P (others i) y‖ ^ 2 - g * ‖y‖ ^ 2) (sq_nonneg ‖y‖) num.r0 (by
      have c1 := sum_le_sum fun i (_ : i ∈ univ) => cost i
      have c2 := mul_le_mul_of_nonneg_left S1 (mul_nonneg g0 num.r0.le)
      have e1 : ∑ i, (r * w i * ‖u i‖ ^ 2 + (w i ^ 2 + ∑ j ∈ univ.erase i, w i * w j * a i j) * ‖q i‖ ^ 2 +
          ∑ j ∈ univ.erase i, w i * w j * (1 - a i j) * ‖L.P (pinned i j) (q i)‖ ^ 2) =
          r * ∑ i, w i * ‖u i‖ ^ 2 + ∑ i, ((w i ^ 2 + ∑ j ∈ univ.erase i, w i * w j * a i j) * ‖q i‖ ^ 2 +
            ∑ j ∈ univ.erase i, w i * w j * (1 - a i j) * ‖L.P (pinned i j) (q i)‖ ^ 2) := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      have e2 : ∑ i, (K i * ‖f i‖ ^ 2 - ∑ j ∈ univ.erase i, Y i j * ‖p i j‖ ^ 2) =
          ∑ i, K i * ‖f i‖ ^ 2 - ∑ i, ∑ j ∈ univ.erase i, Y i j * ‖p i j‖ ^ 2 := sum_sub_distrib _ _
      have e3 : ∑ i, (r * (w i - g) - K i) * ‖f i‖ ^ 2 = r * ∑ i, w i * ‖f i‖ ^ 2 - g * r * ∑ i, ‖f i‖ ^ 2 -
          ∑ i, K i * ‖f i‖ ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      have e4 : ∑ i, ∑ j ∈ univ.erase i, (g * r * (‖p i j‖ * ‖f j‖) - Y i j * ‖p i j‖ ^ 2) =
          g * r * ∑ i, ∑ j ∈ univ.erase i, ‖p i j‖ * ‖f j‖ - ∑ i, ∑ j ∈ univ.erase i, Y i j * ‖p i j‖ ^ 2 := by
        simp only [sum_sub_distrib, mul_sum]
      have e5 : ∑ i, w i * (‖f i‖ ^ 2 - ‖u i‖ ^ 2) = ∑ i, w i * ‖f i‖ ^ 2 - ∑ i, w i * ‖u i‖ ^ 2 := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      refine V.trans ?_
      rw [e1, e2] at c1
      rw [e4, e3] at flat
      rw [e5]
      nlinarith) (sq_nonneg _) Q (by
        have := mul_le_mul_of_nonneg_right num.room (sq_nonneg ‖y‖)
        linarith)
  rw [var, total]
  linarith

def energy (L : Layers H) (w : Fin 4 → ℝ) (x : H) : ℝ := ∑ i, w i * ‖x - L.P (others i) x‖ ^ 2

lemma continuous_energy (L : Layers H) (w : Fin 4 → ℝ) : Continuous (L.energy w) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_id.sub (L.P (others i)).continuous).norm.pow 2)

lemma energy_relabel (L : Layers H) (σ : Equiv.Perm (Fin 4)) (w : Fin 4 → ℝ) (x : H) :
    (L.relabel σ).energy (fun i => w (σ i)) x = L.energy w x := by
  refine (sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp σ fun i => w i * ‖x - L.P (others i) x‖ ^ 2)
  have : (others i).map σ.toEmbedding = others (σ i) := by
    unfold others; rw [map_erase, map_univ_equiv]; rfl
  rw [← this]; rfl

theorem gap_of_pairs [CompleteSpace H] {a d : Fin 4 → Fin 4 → ℝ} {b : Fin 4 → Fin 4 → Fin 4 → ℝ} {A B r g : ℝ}
    {w K v : Fin 4 → ℝ} {Y μ : Fin 4 → Fin 4 → ℝ} (h : L.Pairs a d b) (num : Numbers a d b A B r g w K v Y μ)
    (g0 : 0 ≤ g) (x : H) : g * (‖x‖ ^ 2 - ⟪x, L.one⟫ ^ 2) ≤ L.energy w x := by
  set M := (⨆ i : Fin 4, L.space {i}).topologicalClosure
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set y := x - M.starProjection x
  have sub : ∀ i : Fin 4, L.space {i} ≤ M := fun i =>
    (le_iSup (fun i : Fin 4 => L.space {i}) i).trans (Submodule.le_topologicalClosure _)
  have hy : ∀ i : Fin 4, L.P {i} y = 0 := fun i => by
    have h1 : ⟪y, L.P {i} y⟫ = 0 := Submodule.starProjection_inner_eq_zero x _ (sub i (L.P_mem _ y))
    rw [L.inner_P_self] at h1
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  let good : Set H := {m | g * (‖m + y‖ ^ 2 - ⟪m + y, L.one⟫ ^ 2) ≤ L.energy w (m + y)}
  have closed : IsClosed good := by
    have add : Continuous fun m : H => m + y := continuous_id.add continuous_const
    refine isClosed_le ?_ ((L.continuous_energy w).comp add)
    exact continuous_const.mul ((add.norm.pow 2).sub ((add.inner continuous_const).pow 2))
  have dense : ((⨆ i : Fin 4, L.space {i} : Submodule ℝ H) : Set H) ⊆ good := by
    intro m hm
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hm
    have e : (f.sum fun _ xi => xi) = ∑ i, f i := Finsupp.sum_fintype _ _ fun _ => rfl
    change g * (‖(f.sum fun _ xi => xi) + y‖ ^ 2 - ⟪(f.sum fun _ xi => xi) + y, L.one⟫ ^ 2) ≤
      L.energy w ((f.sum fun _ xi => xi) + y)
    rw [e]
    refine split_gap h num g0 (∑ i, ⟪f i, L.one⟫) (f := fun i => f i - ⟪f i, L.one⟫ • L.one)
      (fun i => Submodule.sub_mem _ (hf i) (Submodule.smul_mem _ _ (L.one_mem _))) (fun i => ?_) hy ?_
    · rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, L.norm_one]; simp
    · rw [sum_sub_distrib, sum_smul]; abel
  have mem : M.starProjection x ∈ closure ((⨆ i : Fin 4, L.space {i} : Submodule ℝ H) : Set H) :=
    Submodule.starProjection_apply_mem M x
  have fin := closure_minimal dense closed mem
  have e : M.starProjection x + y = x := by simp only [y]; abel
  change g * (‖M.starProjection x + y‖ ^ 2 - ⟪M.starProjection x + y, L.one⟫ ^ 2) ≤
    L.energy w (M.starProjection x + y) at fin
  rwa [e] at fin

end Layers

end Results.YMSquareBound
