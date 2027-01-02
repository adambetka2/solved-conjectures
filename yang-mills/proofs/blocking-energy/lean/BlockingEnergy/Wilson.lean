module

public import BlockingEnergy.Periodic
public import BlockingEnergy.Polar
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators Matrix
open YMMassGap.SUNRigidity

namespace BlockingEnergy
variable {N : ℕ}

noncomputable def density (U : Config (SUN N)) (p : Plaq) : ℝ :=
  N - (plaq U p.1 p.2.1 p.2.2).val.trace.re

section Density
open scoped Matrix.Norms.Frobenius
attribute [local instance] matrixInner

lemma density_mag (U : Config (SUN N)) (p : Plaq) : mag (standard N) U p ^ 2 = 2 * density U p :=
  chord_trace _

lemma density_nonneg (U : Config (SUN N)) (p : Plaq) : 0 ≤ density U p := by
  have := density_mag U p
  nlinarith [sq_nonneg (mag (standard N) U p)]

variable {ι : Type} [Fintype ι] [Nonempty ι] {M ℓ : ℕ}

theorem local_bound (hM : 3 ≤ M) (P : Retraction N) : ∃ A : ℝ, 0 < A ∧
    ∀ (C : Contours ι M ℓ) (U : Config (SUN N)) (J : ℕ) (Λ : Finset Plaq),
      ∑ p ∈ Λ, density ((block C P)^[J] U) p ≤
        A * ∑ p ∈ reach M (ℓ + 2 * M) J Λ, density U p := by
  obtain ⟨r, hr, K, hK, h⟩ := block_accurate (ι := ι) (M := M) (ℓ := ℓ) P
  refine ⟨bound (Mat N) M ℓ r K, by unfold bound; positivity, fun C U J Λ => ?_⟩
  have a := compact_bound (ρ := standard N) (U := fun i => (block C P)^[i] U) hM hr hK
    (fun i => by rw [Function.iterate_succ_apply']; exact h C _) J Λ
  simp only [density_mag, ← Finset.mul_sum, Function.iterate_zero, id_eq] at a
  linarith

theorem local_regular (hM : 3 ≤ M) (P : Retraction N) : ∃ B : ℝ, 0 < B ∧
    ∀ (C : Contours ι M ℓ) (U : Config (SUN N)) (δ : ℝ), 0 ≤ δ → B * δ ≤ 1 →
      ∀ (J : ℕ) (Λ : Finset Plaq),
        (∀ i ≤ J, ∀ p ∈ reach M (ℓ + 2 * M) (J - i) Λ, 2 * density ((block C P)^[i] U) p ≤ δ ^ 2) →
          ∑ p ∈ Λ, density ((block C P)^[J] U) p ≤
            (1 + B * δ) * ∑ p ∈ reach M (ℓ + 2 * M) J Λ, density U p := by
  obtain ⟨r, hr, K, hK, h⟩ := block_accurate (ι := ι) (M := M) (ℓ := ℓ) P
  have hL := loss_nonneg (M := M) (ℓ := ℓ) hK
  have hG : 0 ≤ growth M ℓ K := by unfold growth; positivity
  have hS : 0 < scale M ℓ r K := by unfold scale; positivity
  refine ⟨scale M ℓ r K + 200 * growth M ℓ K, by positivity, fun C U δ hδ hB J Λ k => ?_⟩
  have a := regular (ρ := standard N) (U := fun i => (block C P)^[i] U) hM hr hK hδ
    (by nlinarith [mul_nonneg hG hδ])
    (fun i => by rw [Function.iterate_succ_apply']; exact h C _) J Λ
    (fun i hi p hp => by
      have := k i hi p hp
      rw [← density_mag] at this
      exact le_of_sq_le_sq this hδ)
  simp only [density_mag, ← Finset.mul_sum, Function.iterate_zero, id_eq] at a
  have b : 0 ≤ ∑ p ∈ reach M (ℓ + 2 * M) J Λ, density U p :=
    Finset.sum_nonneg fun p _ => density_nonneg U p
  have c : (1 + 200 * (growth M ℓ K * δ)) * ∑ p ∈ reach M (ℓ + 2 * M) J Λ, density U p ≤
      (1 + (scale M ℓ r K + 200 * growth M ℓ K) * δ) * ∑ p ∈ reach M (ℓ + 2 * M) J Λ, density U p :=
    mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hS.le hδ]) b
  linarith

lemma density_swap (U : Config (SUN N)) (x : Site) (μ ν : Fin 4) :
    density U (x, μ, ν) = density U (x, ν, μ) := by
  have h := curv_symm (standard N) U x μ ν
  have a := density_mag U (x, μ, ν)
  have b := density_mag U (x, ν, μ)
  have c : mag (standard N) U (x, μ, ν) = mag (standard N) U (x, ν, μ) := h
  rw [c] at a
  linarith

end Density

noncomputable def siteAction (U : Config (SUN N)) (x : Site) : ℝ :=
  ∑ d ∈ Finset.univ.filter (fun d : Fin 4 × Fin 4 => d.1 < d.2), density U (x, d)

noncomputable def action (U : Config (SUN N)) : ℝ := ∑' x, siteAction U x

noncomputable def torusAction (L : ℕ) (U : Config (SUN N)) : ℝ :=
  ∑ x ∈ grid 0 L, siteAction U x

lemma density_diag (U : Config (SUN N)) (x : Site) (μ : Fin 4) : density U (x, μ, μ) = 0 := by
  simp [density, plaq]

lemma site_double (U : Config (SUN N)) (x : Site) : ∑ d, density U (x, d) = 2 * siteAction U x := by
  rw [siteAction]
  have a : ∑ d ∈ Finset.univ.filter (fun d : Fin 4 × Fin 4 => d.2 < d.1), density U (x, d) =
      ∑ d ∈ Finset.univ.filter (fun d : Fin 4 × Fin 4 => d.1 < d.2), density U (x, d) :=
    Finset.sum_nbij' Prod.swap Prod.swap (by simp) (by simp) (by simp) (by simp)
      fun d _ => density_swap U x d.1 d.2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun d : Fin 4 × Fin 4 => d.1 < d.2]
  have b : ∑ d ∈ Finset.univ.filter (fun d : Fin 4 × Fin 4 => ¬d.1 < d.2), density U (x, d) =
      ∑ d ∈ Finset.univ.filter (fun d : Fin 4 × Fin 4 => d.2 < d.1), density U (x, d) := by
    refine (Finset.sum_subset (fun d hd => ?_) fun d hd hd' => ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact not_lt.2 hd.le
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hd hd'
      obtain ⟨μ, ν⟩ := d
      obtain rfl : μ = ν := le_antisymm hd' hd
      exact density_diag U x μ
  rw [b, a]
  ring

lemma torus_double (L : ℕ) (U : Config (SUN N)) : torusSum L (density U) = 2 * torusAction L U := by
  rw [torusSum, torusAction, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => site_double U x

lemma action_double {U : Config (SUN N)} (h : Summable (density U)) :
    ∑' p, density U p = 2 * action U := by
  rw [h.tsum_prod, action, ← tsum_mul_left]
  exact tsum_congr fun x => by rw [tsum_fintype, site_double]

def Periodic (L : ℕ) (U : Config (SUN N)) : Prop := ∀ (c x : Site) (μ : Fin 4), U (x + L • c) μ = U x μ

lemma walk_periodic {L : ℕ} {U : Config (SUN N)} (h : Periodic L U) (w : Word) (x c : Site) :
    walk U w (x + L • c) = walk U w x := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨k, b⟩ := s
    cases b
    · rw [walk, walk, show x + L • c - unit k = x - unit k + L • c by abel, h, ih]
    · rw [walk, walk, show x + L • c + unit k = x + unit k + L • c by abel, h, ih]

lemma line_periodic {L : ℕ} {U : Config (SUN N)} (h : Periodic L U) (μ : Fin 4) (n : ℕ) (x c : Site) :
    line U μ n (x + L • c) = line U μ n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [line, line, show x + L • c + unit μ = x + unit μ + L • c by abel, h, ih]

lemma density_periodic {L : ℕ} {U : Config (SUN N)} (h : Periodic L U) : period L (density U) := by
  rintro c x ⟨μ, ν⟩
  simp only [density, plaq]
  rw [show x + L • c + unit μ = x + unit μ + L • c by abel,
    show x + L • c + unit ν = x + unit ν + L • c by abel, h, h, h, h]

variable {ι : Type} [Fintype ι] {M ℓ : ℕ}

lemma block_periodic {L : ℕ} (C : Contours ι M ℓ) (P : Retraction N) {U : Config (SUN N)}
    (h : Periodic (L * M) U) : Periodic L (block C P U) := by
  intro c x μ
  have e : ∀ i, contour C U i (x + L • c) μ = contour C U i x μ := fun i => by
    have s : M • (x + L • c) = M • x + (L * M) • c := by rw [smul_add, smul_smul, mul_comm M L]
    simp only [contour, s]
    rw [show M • x + (L * M) • c + disp (C.word i) = M • x + disp (C.word i) + (L * M) • c by abel,
      show M • x + (L * M) • c + M • unit μ = M • x + M • unit μ + (L * M) • c by abel,
      walk_periodic h, walk_periodic h, line_periodic h]
  simp only [block, e]

lemma iterate_periodic {L : ℕ} (C : Contours ι M ℓ) (P : Retraction N) (J : ℕ) {U : Config (SUN N)}
    (h : Periodic (L * M ^ J) U) : Periodic L ((block C P)^[J] U) := by
  induction J generalizing U with
  | zero => simpa using h
  | succ J ih =>
    rw [Function.iterate_succ_apply]
    refine ih (block_periodic C P ?_)
    rwa [mul_assoc, ← pow_succ]

variable [Nonempty ι]

theorem wilson_action_bound (hM : 3 ≤ M) (P : Retraction N) : ∃ A : ℝ, 0 < A ∧
    ∀ (C : Contours ι M ℓ) (U : Config (SUN N)), Summable (density U) → ∀ J : ℕ,
      Summable (density ((block C P)^[J] U)) ∧ action ((block C P)^[J] U) ≤ A * action U := by
  obtain ⟨A, hA, h⟩ := local_bound (ι := ι) (M := M) (ℓ := ℓ) hM P
  refine ⟨A, hA, fun C U hU J => ?_⟩
  have a : ∀ Λ : Finset Plaq, ∑ p ∈ Λ, density ((block C P)^[J] U) p ≤ A * ∑' p, density U p :=
    fun Λ => (h C U J Λ).trans (mul_le_mul_of_nonneg_left
      (hU.sum_le_tsum _ fun p _ => density_nonneg U p) hA.le)
  have s := summable_of_sum_le (fun p => density_nonneg ((block C P)^[J] U) p) a
  refine ⟨s, ?_⟩
  have b := s.tsum_le_of_sum_le a
  rw [action_double s, action_double hU] at b
  linarith

theorem torus_action_bound (hM : 3 ≤ M) (P : Retraction N) : ∃ A : ℝ, 0 < A ∧
    ∀ (C : Contours ι M ℓ) (J L : ℕ), 0 < L → ∀ U : Config (SUN N), Periodic (L * M ^ J) U →
      torusAction L ((block C P)^[J] U) ≤ A * torusAction (L * M ^ J) U := by
  obtain ⟨A, hA, h⟩ := local_bound (ι := ι) (M := M) (ℓ := ℓ) hM P
  refine ⟨A, hA, fun C J L hL U hU => ?_⟩
  have a := torus_transfer (J := J) (by omega : 2 ≤ M) hL hA.le (density_nonneg U)
    (density_periodic hU) (density_periodic (iterate_periodic C P J hU)) (h C U J)
  rw [torus_double, torus_double] at a
  linarith

theorem torus_action_regular (hM : 3 ≤ M) (P : Retraction N) : ∃ B : ℝ, 0 < B ∧
    ∀ (C : Contours ι M ℓ) (J L : ℕ), 0 < L → ∀ U : Config (SUN N), Periodic (L * M ^ J) U →
      ∀ δ : ℝ, 0 ≤ δ → B * δ ≤ 1 → (∀ i ≤ J, ∀ p, 2 * density ((block C P)^[i] U) p ≤ δ ^ 2) →
        torusAction L ((block C P)^[J] U) ≤ (1 + B * δ) * torusAction (L * M ^ J) U := by
  obtain ⟨B, hB, h⟩ := local_regular (ι := ι) (M := M) (ℓ := ℓ) hM P
  refine ⟨B, hB, fun C J L hL U hU δ hδ hB' k => ?_⟩
  have a := torus_transfer (J := J) (by omega : 2 ≤ M) hL (by positivity : 0 ≤ 1 + B * δ)
    (density_nonneg U) (density_periodic hU) (density_periodic (iterate_periodic C P J hU))
    fun Λ => h C U δ hδ hB' J Λ fun i hi p _ => k i hi p
  rw [torus_double, torus_double] at a
  linarith

def straight (k : Fin 4) (n : ℤ) : Word := List.replicate n.natAbs (k, decide (0 ≤ n))

lemma disp_append (v w : Word) : disp (v ++ w) = disp v + disp w := by
  induction v with
  | nil => simp [disp]
  | cons s v ih =>
    obtain ⟨k, b⟩ := s
    cases b <;> simp [disp, ih, add_assoc]

lemma disp_straight (k : Fin 4) (n : ℤ) : disp (straight k n) = n • unit k := by
  have a : ∀ (b : Bool) (m : ℕ), disp (List.replicate m (k, b)) =
      (if b then (m : ℤ) else -(m : ℤ)) • unit k := by
    intro b m
    induction m with
    | zero => simp [disp]
    | succ m ih =>
      rw [List.replicate_succ]
      cases b
      · rw [disp, ih]
        simp only [Bool.false_eq_true, ite_false, Nat.cast_succ]
        module
      · rw [disp, ih]
        simp only [ite_true, Nat.cast_succ]
        module
  rw [straight, a]
  by_cases h : 0 ≤ n
  · simp [h, abs_of_nonneg h]
  · have : n ≤ 0 := by omega
    simp [h, abs_of_nonpos this]

def centred (m : ℕ) (s : Fin 4 → Fin (2 * m + 1)) (k : Fin 4) : ℤ := (s k : ℤ) - m

def axisWord (m : ℕ) (s : Fin 4 → Fin (2 * m + 1)) : Word :=
  straight 0 (centred m s 0) ++ straight 1 (centred m s 1) ++ straight 2 (centred m s 2) ++
    straight 3 (centred m s 3)

lemma axis_disp (m : ℕ) (s : Fin 4 → Fin (2 * m + 1)) : disp (axisWord m s) = centred m s := by
  rw [axisWord, disp_append, disp_append, disp_append, disp_straight, disp_straight, disp_straight,
    disp_straight]
  funext i
  fin_cases i <;> simp [unit]

def axisContours (m : ℕ) : Contours (Fin 4 → Fin (2 * m + 1)) (2 * m + 1) (4 * m) where
  word := axisWord m
  length s := by
    have h : ∀ k, (straight k (centred m s k)).length ≤ m := fun k => by
      rw [straight, List.length_replicate]
      have := (s k).2
      unfold centred
      omega
    simp only [axisWord, List.length_append]
    linarith [h 0, h 1, h 2, h 3]
  even y := by
    have h : {s | ∃ z : Site, disp (axisWord m s) + (2 * m + 1) • z = y}.ncard = 1 := by
      rw [Set.ncard_eq_one]
      have hp : (0 : ℤ) < 2 * m + 1 := by positivity
      have r : ∀ k, 0 ≤ (y k + m) % (2 * m + 1) ∧ (y k + m) % (2 * m + 1) < 2 * m + 1 := fun k =>
        ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
      refine ⟨fun k => ⟨((y k + m) % (2 * m + 1)).toNat, by have := r k; omega⟩, ?_⟩
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, axis_disp]
      constructor
      · rintro ⟨z, hz⟩
        funext k
        apply Fin.ext
        have e := congrFun hz k
        rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, centred] at e
        push_cast at e
        have b := (s k).2
        have c : (y k + m) % (2 * m + 1) = (s k : ℤ) := by
          rw [show y k + m = (s k : ℤ) + (2 * m + 1) * z k by linarith, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast b)
        change (s k : ℕ) = ((y k + m) % (2 * m + 1)).toNat
        rw [c]
        simp
      · rintro rfl
        refine ⟨fun k => (y k + m) / (2 * m + 1), funext fun k => ?_⟩
        rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, centred]
        have d := Int.emod_add_mul_ediv (y k + m) (2 * m + 1)
        have e : (((y k + m) % (2 * m + 1)).toNat : ℤ) = (y k + m) % (2 * m + 1) :=
          Int.toNat_of_nonneg (r k).1
        change (((y k + m) % (2 * m + 1)).toNat : ℤ) - m + _ = _
        rw [e]
        push_cast
        linarith
    rw [h]
    simp

theorem centred_polar_bound (N m : ℕ) (hm : 1 ≤ m) : ∃ A : ℝ, 0 < A ∧
    ∀ (J L : ℕ), 0 < L → ∀ U : Config (SUN N), Periodic (L * (2 * m + 1) ^ J) U →
      torusAction L ((block (axisContours m) (polar N))^[J] U) ≤
        A * torusAction (L * (2 * m + 1) ^ J) U := by
  obtain ⟨A, hA, h⟩ := torus_action_bound (N := N) (ι := Fin 4 → Fin (2 * m + 1))
    (M := 2 * m + 1) (ℓ := 4 * m) (by omega) (polar N)
  exact ⟨A, hA, h (axisContours m)⟩

theorem centred_polar_regular (N m : ℕ) (hm : 1 ≤ m) : ∃ B : ℝ, 0 < B ∧
    ∀ (J L : ℕ), 0 < L → ∀ U : Config (SUN N), Periodic (L * (2 * m + 1) ^ J) U →
      ∀ δ : ℝ, 0 ≤ δ → B * δ ≤ 1 →
        (∀ i ≤ J, ∀ p, 2 * density ((block (axisContours m) (polar N))^[i] U) p ≤ δ ^ 2) →
          torusAction L ((block (axisContours m) (polar N))^[J] U) ≤
            (1 + B * δ) * torusAction (L * (2 * m + 1) ^ J) U := by
  obtain ⟨B, hB, h⟩ := torus_action_regular (N := N) (ι := Fin 4 → Fin (2 * m + 1))
    (M := 2 * m + 1) (ℓ := 4 * m) (by omega) (polar N)
  exact ⟨B, hB, h (axisContours m)⟩

end BlockingEnergy
