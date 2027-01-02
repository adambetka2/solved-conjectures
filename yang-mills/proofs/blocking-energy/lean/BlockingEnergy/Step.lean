module

public import BlockingEnergy.Tiles

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators

namespace BlockingEnergy

section Average
variable {ι E : Type*} [Fintype ι] [NormedRing E] [InnerProductSpace ℝ E]

noncomputable def avg (f : ι → E) : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i

lemma avg_norm [Nonempty ι] {f : ι → E} {c : ℝ} (h : ∀ i, ‖f i‖ ≤ c) : ‖avg f‖ ≤ c := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [avg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hc]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp

lemma avg_const [Nonempty ι] (x : E) : avg (fun _ : ι => x) = x := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

lemma avg_sub (f g : ι → E) : avg (fun i => f i - g i) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, smul_sub]

lemma avg_add (f g : ι → E) : avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, smul_add]

variable [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]

lemma avg_left (x : E) (f : ι → E) : avg (fun i => x * f i) = x * avg f := by
  rw [avg, avg, mul_smul_comm, Finset.mul_sum]

lemma avg_right (x : E) (f : ι → E) : avg (fun i => f i * x) = avg f * x := by
  rw [avg, avg, smul_mul_assoc, Finset.sum_mul]

lemma avg_near [Nonempty ι] {f : ι → E} {s : ℝ} (h : ∀ i j, ‖f i - f j‖ ≤ s) (i : ι) :
    ‖avg f - f i‖ ≤ s := by
  rw [← avg_const (ι := ι) (f i), ← avg_sub]
  exact avg_norm fun j => h j i

lemma pivot {G : Type*} [Group G] (ρ : Rep G E) [Nonempty ι] {A B : ι → G} {P Q : G} {s t : ℝ}
    (hA : ∀ i j, ‖ρ.hom (A i) - ρ.hom (A j)‖ ≤ s) (hB : ∀ i j, ‖ρ.hom (B i) - ρ.hom (B j)‖ ≤ s)
    (hP : ‖ρ.hom P - avg fun i => ρ.hom (A i)‖ ≤ t) (hQ : ‖ρ.hom Q - avg fun i => ρ.hom (B i)‖ ≤ t) :
    ‖ρ.hom (P * Q) - avg fun i => ρ.hom (A i * B i)‖ ≤ 2 * t + s ^ 2 := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  have hs : 0 ≤ s := (norm_nonneg _).trans (hA o o)
  set a := avg fun i => ρ.hom (A i)
  set b := avg fun i => ρ.hom (B i)
  have e : ρ.hom (P * Q) - avg (fun i => ρ.hom (A i * B i)) =
      (ρ.hom P - a) * ρ.hom Q + avg (fun i => ρ.hom (A i) * (ρ.hom Q - b)) +
        avg (fun i => (ρ.hom (A i) - ρ.hom (A o)) * (b - ρ.hom (B i))) := by
    have z : avg (fun i => b - ρ.hom (B i)) = 0 := by
      rw [avg_sub, avg_const]; exact sub_self b
    have h₁ : avg (fun i => (ρ.hom (A i) - ρ.hom (A o)) * (b - ρ.hom (B i))) =
        avg (fun i => ρ.hom (A i) * (b - ρ.hom (B i))) := by
      simp only [sub_mul (ρ.hom (A _)) (ρ.hom (A o))]
      rw [avg_sub, avg_left, z, mul_zero, sub_zero]
    have h₂ : avg (fun i => ρ.hom (A i) * (b - ρ.hom (B i))) =
        a * b - avg (fun i => ρ.hom (A i * B i)) := by
      simp only [mul_sub, map_mul]
      rw [avg_sub, avg_right]
    rw [h₁, h₂, avg_right, map_mul]
    noncomm_ring
  rw [e]
  have h₁ : ‖(ρ.hom P - a) * ρ.hom Q‖ ≤ t := by rw [ρ.right]; exact hP
  have h₂ : ‖avg (fun i => ρ.hom (A i) * (ρ.hom Q - b))‖ ≤ t :=
    avg_norm fun i => by rw [ρ.left]; exact hQ
  have h₃ : ‖avg (fun i => (ρ.hom (A i) - ρ.hom (A o)) * (b - ρ.hom (B i)))‖ ≤ s ^ 2 :=
    avg_norm fun i => (norm_mul_le _ _).trans (by
      rw [sq]
      exact mul_le_mul (hA i o) (avg_near hB i) (norm_nonneg _) hs)
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

end Average

structure Contours (ι : Type*) [Fintype ι] (M ℓ : ℕ) where
  word : ι → Word
  length : ∀ i, (word i).length ≤ ℓ
  even : ∀ y : Site, M ^ 4 * {i | ∃ z : Site, disp (word i) + M • z = y}.ncard = Fintype.card ι

section Step
variable {ι G E : Type*} [Fintype ι] [Group G] [NormedRing E] [InnerProductSpace ℝ E]
  {M ℓ : ℕ} (C : Contours ι M ℓ) (ρ : Rep G E) (U : Config G)

def contour (i : ι) (x : Site) (μ : Fin 4) : G :=
  walk U (C.word i) (M • x) * line U μ M (M • x + disp (C.word i)) *
    (walk U (C.word i) (M • x + M • unit μ))⁻¹

def Blocks (r K : ℝ) (U V : Config G) : Prop := ∀ x μ, ∀ s ≤ r,
  (∀ i j, ‖ρ.hom (contour C U i x μ) - ρ.hom (contour C U j x μ)‖ ≤ s) →
    ‖ρ.hom (V x μ) - avg fun i => ρ.hom (contour C U i x μ)‖ ≤ K * s ^ 2

def place (i : ι) (x : Site) (μ ν : Fin 4) (a b : ℕ) : Site :=
  cell μ ν (M • x + disp (C.word i)) a b

def piece (i : ι) (x : Site) (μ ν : Fin 4) (a b : ℕ) : E :=
  conj ρ (walk U (C.word i) (M • x) * lasso U μ ν (M • x + disp (C.word i)) a b)
    (charge ρ U (place C i x μ ν a b) μ ν) *
      ρ.hom (contour C U i x ν * contour C U i (x + unit ν) μ)

noncomputable def linear (x : Site) (μ ν : Fin 4) : E :=
  avg fun i => ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, piece C ρ U i x μ ν a b

lemma piece_norm (i : ι) (x : Site) (μ ν : Fin 4) (a b : ℕ) :
    ‖piece C ρ U i x μ ν a b‖ = curv ρ U (place C i x μ ν a b) μ ν := by
  rw [piece, ρ.right, conj_norm]; rfl

variable {ρ U}

lemma place_near {i : ι} {x : Site} {μ ν : Fin 4} {a b : ℕ} (ha : a < M) (hb : b < M) :
    near (ℓ + 2 * M) (M • x) (place C i x μ ν a b) := by
  refine near_trans (y := M • x + disp (C.word i)) (near_add fun j => (disp_bound _ j).trans ?_)
    fun j => cell_bound μ ν j ha hb _
  exact_mod_cast C.length i

lemma spread {δ : ℝ} {x : Site} (h : small ρ U (ℓ + M) δ (M • x)) (μ : Fin 4) (i j : ι) :
    ‖ρ.hom (contour C U i x μ) - ρ.hom (contour C U j x μ)‖ ≤ 2 * (ℓ * (M * δ)) := by
  have a : ∀ i, ‖ρ.hom (contour C U i x μ) - ρ.hom (line U μ M (M • x))‖ ≤ ℓ * (M * δ) := fun i => by
    refine (transport μ M (C.word i) (M • x)
      (fun z b => h z (near_mono (by have := C.length i; omega) b))).trans ?_
    have := h.nonneg
    gcongr
    exact C.length i
  have b := norm_sub_le_norm_sub_add_norm_sub (ρ.hom (contour C U i x μ))
    (ρ.hom (line U μ M (M • x))) (ρ.hom (contour C U j x μ))
  rw [norm_sub_rev (ρ.hom (line U μ M (M • x)))] at b
  linarith [a i, a j]

lemma contour_square (i : ι) (x : Site) (μ ν : Fin 4) :
    contour C U i x μ * contour C U i (x + unit μ) ν =
      walk U (C.word i) (M • x) * rect U μ ν M M (M • x + disp (C.word i)) *
        (walk U (C.word i) (M • x))⁻¹ * (contour C U i x ν * contour C U i (x + unit ν) μ) := by
  simp only [contour, rect, smul_add]
  rw [show M • x + M • unit ν + M • unit μ = M • x + M • unit μ + M • unit ν by abel,
    show M • x + M • unit μ + disp (C.word i) = M • x + disp (C.word i) + M • unit μ by abel,
    show M • x + M • unit ν + disp (C.word i) = M • x + disp (C.word i) + M • unit ν by abel]
  group

variable [Nonempty ι] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]

theorem step {r K δ : ℝ} {V : Config G} (hV : Blocks C ρ r K U V) {x : Site}
    (h : small ρ U (ℓ + 2 * M) δ (M • x)) (hr : 2 * (ℓ * (M * δ)) ≤ r) (μ ν : Fin 4) :
    ‖ρ.hom (V x μ * V (x + unit μ) ν) - ρ.hom (V x ν * V (x + unit ν) μ) - linear C ρ U x μ ν‖ ≤
      (4 * K * (2 * ℓ * M) ^ 2 + 2 * (2 * ℓ * M) ^ 2 + M ^ 4) * δ ^ 2 := by
  have h₀ : ∀ α, small ρ U (ℓ + M) δ (M • (x + unit α)) := fun α => by
    rw [smul_add]
    exact small.move (S := M) (by rwa [show M + (ℓ + M) = ℓ + 2 * M by ring])
      (near_add (smul_unit_bound M α))
  have h₁ : small ρ U (ℓ + M) δ (M • x) := fun z b => h z (near_mono (by omega) b)
  have p := pivot ρ (spread C h₁ μ) (spread C (h₀ μ) ν) (hV x μ _ hr (spread C h₁ μ))
    (hV (x + unit μ) ν _ hr (spread C (h₀ μ) ν))
  have q := pivot ρ (spread C h₁ ν) (spread C (h₀ ν) μ) (hV x ν _ hr (spread C h₁ ν))
    (hV (x + unit ν) μ _ hr (spread C (h₀ ν) μ))
  have t : ‖avg (fun i => ρ.hom (contour C U i x μ * contour C U i (x + unit μ) ν) -
      ρ.hom (contour C U i x ν * contour C U i (x + unit ν) μ) -
        ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, piece C ρ U i x μ ν a b)‖ ≤ (M * (M * δ)) ^ 2 := by
    refine avg_norm fun i => ?_
    have a := (tile (ρ := ρ) (U := U) μ ν M M (M • x + disp (C.word i))
      fun a ha b hb => h _ (place_near C ha hb) μ ν).conj (walk U (C.word i) (M • x))
    have e : ρ.hom (contour C U i x μ * contour C U i (x + unit μ) ν) -
      ρ.hom (contour C U i x ν * contour C U i (x + unit ν) μ) -
        ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, piece C ρ U i x μ ν a b =
        (ρ.hom (walk U (C.word i) (M • x) * rect U μ ν M M (M • x + disp (C.word i)) *
          (walk U (C.word i) (M • x))⁻¹) - 1 - conj ρ (walk U (C.word i) (M • x))
            (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
              conj ρ (lasso U μ ν (M • x + disp (C.word i)) a b)
                (charge ρ U (cell μ ν (M • x + disp (C.word i)) a b) μ ν))) *
          ρ.hom (contour C U i x ν * contour C U i (x + unit ν) μ) := by
      rw [contour_square, map_mul ρ.hom _ (contour C U i x ν * contour C U i (x + unit ν) μ), sub_mul,
        sub_mul, one_mul, conj_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [conj_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← conj_mul]
      rfl
    rw [e, ρ.right]
    exact a.2
  rw [avg_sub, avg_sub] at t
  have e : ρ.hom (V x μ * V (x + unit μ) ν) - ρ.hom (V x ν * V (x + unit ν) μ) - linear C ρ U x μ ν =
      (ρ.hom (V x μ * V (x + unit μ) ν) -
        avg fun i => ρ.hom (contour C U i x μ * contour C U i (x + unit μ) ν)) -
      (ρ.hom (V x ν * V (x + unit ν) μ) -
        avg fun i => ρ.hom (contour C U i x ν * contour C U i (x + unit ν) μ)) +
      (avg (fun i => ρ.hom (contour C U i x μ * contour C U i (x + unit μ) ν)) -
        avg (fun i => ρ.hom (contour C U i x ν * contour C U i (x + unit ν) μ)) -
          linear C ρ U x μ ν) := by abel
  rw [e]
  have f := norm_add_le (ρ.hom (V x μ * V (x + unit μ) ν) -
        avg (fun i => ρ.hom (contour C U i x μ * contour C U i (x + unit μ) ν)) -
      (ρ.hom (V x ν * V (x + unit ν) μ) -
        avg fun i => ρ.hom (contour C U i x ν * contour C U i (x + unit ν) μ)))
      (avg (fun i => ρ.hom (contour C U i x μ * contour C U i (x + unit μ) ν)) -
        avg (fun i => ρ.hom (contour C U i x ν * contour C U i (x + unit ν) μ)) -
          linear C ρ U x μ ν)
  have g := norm_sub_le (ρ.hom (V x μ * V (x + unit μ) ν) -
        avg (fun i => ρ.hom (contour C U i x μ * contour C U i (x + unit μ) ν)))
      (ρ.hom (V x ν * V (x + unit ν) μ) -
        avg fun i => ρ.hom (contour C U i x ν * contour C U i (x + unit ν) μ))
  have k : ‖avg (fun i => ρ.hom (contour C U i x μ * contour C U i (x + unit μ) ν)) -
        avg (fun i => ρ.hom (contour C U i x ν * contour C U i (x + unit ν) μ)) -
          linear C ρ U x μ ν‖ ≤ (M * (M * δ)) ^ 2 := t
  nlinarith

end Step
end BlockingEnergy
