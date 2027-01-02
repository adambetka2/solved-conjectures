module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators

namespace BlockingEnergy

abbrev Site := Fin 4 → ℤ

abbrev Config (G : Type*) := Site → Fin 4 → G

abbrev Word := List (Fin 4 × Bool)

def unit (μ : Fin 4) : Site := Pi.single μ 1

def near (R : ℕ) (x y : Site) : Prop := ∀ i, |y i - x i| ≤ R

lemma near_refl (R : ℕ) (x : Site) : near R x x := fun i => by simp

lemma near_mono {R S : ℕ} (h : R ≤ S) {x y : Site} (a : near R x y) : near S x y :=
  fun i => (a i).trans (by exact_mod_cast h)

lemma near_trans {R S : ℕ} {x y z : Site} (a : near R x y) (b : near S y z) : near (R + S) x z :=
  fun i => by
    have h₁ := a i
    have h₂ := b i
    push_cast
    calc |z i - x i| = |(y i - x i) + (z i - y i)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

lemma near_add {R : ℕ} {x d : Site} (h : ∀ i, |d i| ≤ R) : near R x (x + d) := fun i => by
  simpa using h i

lemma near_sub {R : ℕ} {x d : Site} (h : ∀ i, |d i| ≤ R) : near R x (x - d) := fun i => by
  simpa using h i

lemma unit_bound (μ i : Fin 4) : |unit μ i| ≤ ((1 : ℕ) : ℤ) := by
  unfold unit
  by_cases h : i = μ
  · subst h; simp
  · simp [h]

lemma smul_unit_bound (n : ℕ) (μ i : Fin 4) : |(n • unit μ) i| ≤ (n : ℤ) := by
  have h := unit_bound μ i
  rw [Pi.smul_apply, nsmul_eq_mul, abs_mul, Nat.abs_cast]
  push_cast at h
  nlinarith [abs_nonneg (unit μ i), Int.natCast_nonneg n]

structure Rep (G E : Type*) [Group G] [NormedRing E] where
  hom : G →* E
  left : ∀ g x, ‖hom g * x‖ = ‖x‖
  right : ∀ g x, ‖x * hom g‖ = ‖x‖

section Paths
variable {G E : Type*} [Group G] [NormedRing E] (ρ : Rep G E) (U : Config G)

def line (μ : Fin 4) : ℕ → Site → G
  | 0, _ => 1
  | n + 1, x => U x μ * line μ n (x + unit μ)

lemma line_snoc (μ : Fin 4) (n : ℕ) (x : Site) :
    line U μ (n + 1) x = line U μ n x * U (x + n • unit μ) μ := by
  induction n generalizing x with
  | zero => simp [line]
  | succ n ih =>
    rw [line, ih, line, mul_assoc, show x + unit μ + n • unit μ = x + (n + 1) • unit μ by
      rw [add_smul, one_smul]; abel]

def walk : Word → Site → G
  | [], _ => 1
  | (k, true) :: w, x => U x k * walk w (x + unit k)
  | (k, false) :: w, x => (U (x - unit k) k)⁻¹ * walk w (x - unit k)

def disp : Word → Site
  | [] => 0
  | (k, true) :: w => unit k + disp w
  | (k, false) :: w => -unit k + disp w

lemma disp_bound (w : Word) (i : Fin 4) : |disp w i| ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp [disp]
  | cons s w ih =>
    have h := unit_bound s.1 i
    obtain ⟨k, b⟩ := s
    push_cast at h ⊢
    rw [List.length_cons]
    push_cast
    cases b
    · change |-unit k i + disp w i| ≤ _
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    · change |unit k i + disp w i| ≤ _
      exact (abs_add_le _ _).trans (by linarith)

def plaq (x : Site) (μ ν : Fin 4) : G :=
  U x μ * U (x + unit μ) ν * (U (x + unit ν) μ)⁻¹ * (U x ν)⁻¹

def curv (x : Site) (μ ν : Fin 4) : ℝ := ‖ρ.hom (plaq U x μ ν) - 1‖

lemma curv_nonneg (x : Site) (μ ν : Fin 4) : 0 ≤ curv ρ U x μ ν := norm_nonneg _

lemma Rep.sandwich (a b g h : G) : ‖ρ.hom (a * g * b) - ρ.hom (a * h * b)‖ = ‖ρ.hom g - ρ.hom h‖ := by
  rw [map_mul, map_mul, map_mul, map_mul, ← sub_mul, ← mul_sub, ρ.right, ρ.left]

lemma Rep.quotient (g h : G) : ‖ρ.hom (g * h⁻¹) - 1‖ = ‖ρ.hom g - ρ.hom h‖ := by
  have a := ρ.sandwich 1 h⁻¹ g h
  rw [one_mul, one_mul, mul_inv_cancel, map_one] at a
  exact a

lemma curv_eq (x : Site) (μ ν : Fin 4) :
    curv ρ U x μ ν = ‖ρ.hom (U x μ * U (x + unit μ) ν) - ρ.hom (U x ν * U (x + unit ν) μ)‖ := by
  rw [← ρ.quotient, curv, plaq]
  congr 3
  group

lemma curv_symm (x : Site) (μ ν : Fin 4) : curv ρ U x μ ν = curv ρ U x ν μ := by
  rw [curv_eq, curv_eq, norm_sub_rev]

def small (R : ℕ) (δ : ℝ) (x : Site) : Prop := ∀ y, near R x y → ∀ μ ν, curv ρ U y μ ν ≤ δ

variable {ρ U}

lemma small.nonneg {R : ℕ} {δ : ℝ} {x : Site} (h : small ρ U R δ x) : 0 ≤ δ :=
  (curv_nonneg ρ U x 0 0).trans (h x (near_refl R x) 0 0)

lemma small.move {R S : ℕ} {δ : ℝ} {x y : Site} (h : small ρ U (S + R) δ x) (a : near S x y) :
    small ρ U R δ y := fun z b => h z (near_trans a b)

lemma strip {δ : ℝ} (k μ : Fin 4) (n : ℕ) (x : Site) (h : small ρ U n δ x) :
    ‖ρ.hom (U x k * line U μ n (x + unit k) * (U (x + n • unit μ) k)⁻¹) - ρ.hom (line U μ n x)‖ ≤
      n * δ := by
  induction n generalizing x with
  | zero => simp [line]
  | succ n ih =>
    have h₁ : small ρ U n δ (x + unit μ) :=
      small.move (S := 1) (by rwa [add_comm]) (near_add (unit_bound μ))
    have a := ih (x + unit μ) h₁
    have b := h x (near_refl _ x) k μ
    rw [curv_eq] at b
    have c := ρ.sandwich 1 (line U μ n (x + unit k + unit μ) * (U (x + (n + 1) • unit μ) k)⁻¹)
      (U x k * U (x + unit k) μ) (U x μ * U (x + unit μ) k)
    have d := ρ.sandwich (U x μ) 1
      (U (x + unit μ) k * line U μ n (x + unit μ + unit k) * (U (x + unit μ + n • unit μ) k)⁻¹)
      (line U μ n (x + unit μ))
    have e₁ : x + unit μ + n • unit μ = x + (n + 1) • unit μ := by rw [add_smul, one_smul]; abel
    have e₂ : x + unit μ + unit k = x + unit k + unit μ := by abel
    rw [e₁, e₂] at d a
    have f := norm_sub_le_norm_sub_add_norm_sub
      (ρ.hom (U x k * line U μ (n + 1) (x + unit k) * (U (x + (n + 1) • unit μ) k)⁻¹))
      (ρ.hom (U x μ * (U (x + unit μ) k * line U μ n (x + unit k + unit μ) *
        (U (x + (n + 1) • unit μ) k)⁻¹) * 1)) (ρ.hom (line U μ (n + 1) x))
    have g₁ : U x k * line U μ (n + 1) (x + unit k) * (U (x + (n + 1) • unit μ) k)⁻¹ =
        1 * (U x k * U (x + unit k) μ) *
          (line U μ n (x + unit k + unit μ) * (U (x + (n + 1) • unit μ) k)⁻¹) := by
      rw [line]; group
    have g₂ : U x μ * (U (x + unit μ) k * line U μ n (x + unit k + unit μ) *
        (U (x + (n + 1) • unit μ) k)⁻¹) * 1 = 1 * (U x μ * U (x + unit μ) k) *
          (line U μ n (x + unit k + unit μ) * (U (x + (n + 1) • unit μ) k)⁻¹) := by group
    have g₃ : line U μ (n + 1) x = U x μ * line U μ n (x + unit μ) * 1 := by rw [line, mul_one]
    have s₁ : ‖ρ.hom (U x k * line U μ (n + 1) (x + unit k) * (U (x + (n + 1) • unit μ) k)⁻¹) -
        ρ.hom (U x μ * (U (x + unit μ) k * line U μ n (x + unit k + unit μ) *
        (U (x + (n + 1) • unit μ) k)⁻¹) * 1)‖ ≤ δ := by rw [g₁, g₂, c]; exact b
    have s₂ : ‖ρ.hom (U x μ * (U (x + unit μ) k * line U μ n (x + unit k + unit μ) *
        (U (x + (n + 1) • unit μ) k)⁻¹) * 1) - ρ.hom (line U μ (n + 1) x)‖ ≤ n * δ := by
      rw [g₃, d]; exact a
    push_cast
    linarith

lemma transport {δ : ℝ} (μ : Fin 4) (n : ℕ) (w : Word) (x : Site)
    (h : small ρ U (w.length + n) δ x) :
    ‖ρ.hom (walk U w x * line U μ n (x + disp w) * (walk U w (x + n • unit μ))⁻¹) -
      ρ.hom (line U μ n x)‖ ≤ w.length * (n * δ) := by
  induction w generalizing x with
  | nil => simp [walk, disp]
  | cons s w ih =>
    obtain ⟨k, b⟩ := s
    have hl : ((k, b) :: w).length + n = 1 + (w.length + n) := by rw [List.length_cons]; omega
    rw [hl] at h
    rw [List.length_cons]
    push_cast
    cases b
    · have h₁ : small ρ U (w.length + n) δ (x - unit k) := h.move (near_sub (unit_bound k))
      have a := ih (x - unit k) h₁
      have b := strip k μ n (x - unit k) (fun z c => h₁ z (near_mono (by omega) c))
      have e₁ : x - unit k + n • unit μ = x + n • unit μ - unit k := by abel
      have e₂ : x - unit k + unit k = x := by abel
      rw [e₁] at a b
      rw [e₂] at b
      have c := ρ.sandwich (U (x - unit k) k)⁻¹ (U (x + n • unit μ - unit k) k)
        (walk U w (x - unit k) * line U μ n (x - unit k + disp w) *
          (walk U w (x + n • unit μ - unit k))⁻¹) (line U μ n (x - unit k))
      have d := ρ.sandwich (U (x - unit k) k)⁻¹ (U (x + n • unit μ - unit k) k)
        (U (x - unit k) k * line U μ n x * (U (x + n • unit μ - unit k) k)⁻¹)
        (line U μ n (x - unit k))
      have g₁ : walk U ((k, false) :: w) x * line U μ n (x + disp ((k, false) :: w)) *
          (walk U ((k, false) :: w) (x + n • unit μ))⁻¹ =
          (U (x - unit k) k)⁻¹ * (walk U w (x - unit k) * line U μ n (x - unit k + disp w) *
          (walk U w (x + n • unit μ - unit k))⁻¹) * U (x + n • unit μ - unit k) k := by
        rw [walk, walk, disp, show x + (-unit k + disp w) = x - unit k + disp w by abel]
        group
      have g₂ : (U (x - unit k) k)⁻¹ * (U (x - unit k) k * line U μ n x *
          (U (x + n • unit μ - unit k) k)⁻¹) * U (x + n • unit μ - unit k) k = line U μ n x := by
        group
      rw [g₂] at d
      rw [g₁]
      have f := norm_sub_le_norm_sub_add_norm_sub
        (ρ.hom ((U (x - unit k) k)⁻¹ * (walk U w (x - unit k) * line U μ n (x - unit k + disp w) *
          (walk U w (x + n • unit μ - unit k))⁻¹) * U (x + n • unit μ - unit k) k))
        (ρ.hom ((U (x - unit k) k)⁻¹ * line U μ n (x - unit k) * U (x + n • unit μ - unit k) k))
        (ρ.hom (line U μ n x))
      rw [c, norm_sub_rev (ρ.hom ((U (x - unit k) k)⁻¹ * line U μ n (x - unit k) *
        U (x + n • unit μ - unit k) k)), d] at f
      linarith
    · have h₁ : small ρ U (w.length + n) δ (x + unit k) := h.move (near_add (unit_bound k))
      have a := ih (x + unit k) h₁
      have b := strip k μ n x (fun z c => h z (near_mono (by omega) c))
      have e₁ : x + unit k + n • unit μ = x + n • unit μ + unit k := by abel
      rw [e₁] at a
      have c := ρ.sandwich (U x k) (U (x + n • unit μ) k)⁻¹
        (walk U w (x + unit k) * line U μ n (x + unit k + disp w) *
          (walk U w (x + n • unit μ + unit k))⁻¹) (line U μ n (x + unit k))
      have g₁ : walk U ((k, true) :: w) x * line U μ n (x + disp ((k, true) :: w)) *
          (walk U ((k, true) :: w) (x + n • unit μ))⁻¹ =
          U x k * (walk U w (x + unit k) * line U μ n (x + unit k + disp w) *
          (walk U w (x + n • unit μ + unit k))⁻¹) * (U (x + n • unit μ) k)⁻¹ := by
        rw [walk, walk, disp, show x + (unit k + disp w) = x + unit k + disp w by abel]
        group
      rw [g₁]
      have f := norm_sub_le_norm_sub_add_norm_sub
        (ρ.hom (U x k * (walk U w (x + unit k) * line U μ n (x + unit k + disp w) *
          (walk U w (x + n • unit μ + unit k))⁻¹) * (U (x + n • unit μ) k)⁻¹))
        (ρ.hom (U x k * line U μ n (x + unit k) * (U (x + n • unit μ) k)⁻¹))
        (ρ.hom (line U μ n x))
      rw [c] at f
      linarith

end Paths
end BlockingEnergy
