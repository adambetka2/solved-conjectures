module

public import BlockingEnergy.Paths

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators

namespace BlockingEnergy
variable {G E : Type*} [Group G] [NormedRing E] {ρ : Rep G E} {U : Config G}

def conj (ρ : Rep G E) (g : G) (x : E) : E := ρ.hom g * x * ρ.hom g⁻¹

lemma conj_norm (g : G) (x : E) : ‖conj ρ g x‖ = ‖x‖ := by rw [conj, ρ.right, ρ.left]

lemma conj_mul (g h : G) (x : E) : conj ρ (g * h) x = conj ρ g (conj ρ h x) := by
  simp only [conj, mul_inv_rev, map_mul, mul_assoc]

lemma conj_sum {ι : Type*} (s : Finset ι) (g : G) (f : ι → E) :
    conj ρ g (∑ i ∈ s, f i) = ∑ i ∈ s, conj ρ g (f i) := by
  simp only [conj, Finset.mul_sum, Finset.sum_mul]

lemma conj_sub (g : G) (x y : E) : conj ρ g (x - y) = conj ρ g x - conj ρ g y := by
  simp only [conj, mul_sub, sub_mul]

lemma conj_group (g h : G) : conj ρ g (ρ.hom h - 1) = ρ.hom (g * h * g⁻¹) - 1 := by
  rw [conj, mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]

def Approx (ρ : Rep G E) (g : G) (f : E) (s : ℝ) : Prop :=
  ‖ρ.hom g - 1‖ ≤ s ∧ ‖ρ.hom g - 1 - f‖ ≤ s ^ 2

lemma Approx.one : Approx ρ (1 : G) 0 0 := by simp [Approx]

lemma Approx.conj {g : G} {f : E} {s : ℝ} (h : Approx ρ g f s) (k : G) :
    Approx ρ (k * g * k⁻¹) (conj ρ k f) s := by
  refine ⟨?_, ?_⟩
  · rw [← conj_group, conj_norm]; exact h.1
  · rw [← conj_group, ← conj_sub, conj_norm]; exact h.2

lemma Approx.mul {g h : G} {a b : E} {s t : ℝ} (x : Approx ρ g a s) (y : Approx ρ h b t) :
    Approx ρ (g * h) (a + b) (s + t) := by
  have hs := (norm_nonneg _).trans x.1
  have ht := (norm_nonneg _).trans y.1
  refine ⟨?_, ?_⟩
  · have e : ρ.hom (g * h) - 1 = ρ.hom g * (ρ.hom h - 1) + (ρ.hom g - 1) := by
      rw [map_mul]; noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [ρ.left]
    linarith [x.1, y.1]
  · have e : ρ.hom (g * h) - 1 - (a + b) = (ρ.hom g - 1 - a) + (ρ.hom h - 1 - b) +
        (ρ.hom g - 1) * (ρ.hom h - 1) := by
      rw [map_mul]; noncomm_ring
    rw [e]
    have c := (norm_mul_le (ρ.hom g - 1) (ρ.hom h - 1)).trans
      (mul_le_mul x.1 y.1 (norm_nonneg _) hs)
    have d := (norm_add_le (ρ.hom g - 1 - a + (ρ.hom h - 1 - b)) ((ρ.hom g - 1) * (ρ.hom h - 1)))
    have f := norm_add_le (ρ.hom g - 1 - a) (ρ.hom h - 1 - b)
    nlinarith [x.2, y.2, mul_nonneg hs ht]

lemma Approx.mono {g : G} {f : E} {s t : ℝ} (h : Approx ρ g f s) (a : s ≤ t) : Approx ρ g f t :=
  ⟨h.1.trans a, h.2.trans (pow_le_pow_left₀ ((norm_nonneg _).trans h.1) a 2)⟩

variable (U) in
def rect (μ ν : Fin 4) (m n : ℕ) (x : Site) : G :=
  line U μ m x * line U ν n (x + m • unit μ) * (line U μ m (x + n • unit ν))⁻¹ * (line U ν n x)⁻¹

variable (U) in
def lasso (μ ν : Fin 4) (x : Site) (a b : ℕ) : G :=
  line U μ a x * line U ν b (x + a • unit μ)

def cell (μ ν : Fin 4) (x : Site) (a b : ℕ) : Site := x + a • unit μ + b • unit ν

variable (ρ U) in
def charge (x : Site) (μ ν : Fin 4) : E := ρ.hom (plaq U x μ ν) - 1

lemma cell_bound (μ ν i : Fin 4) {n a b : ℕ} (ha : a < n) (hb : b < n) (x : Site) :
    |cell μ ν x a b i - x i| ≤ ((2 * n : ℕ) : ℤ) := by
  have h₁ := smul_unit_bound a μ i
  have h₂ := smul_unit_bound b ν i
  have e : cell μ ν x a b i - x i = (a • unit μ) i + (b • unit ν) i := by
    simp only [cell, Pi.add_apply]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  push_cast
  have : (a : ℤ) < n := by exact_mod_cast ha
  have : (b : ℤ) < n := by exact_mod_cast hb
  linarith

lemma column {δ : ℝ} (μ ν : Fin 4) (n : ℕ) (x : Site)
    (h : ∀ b < n, curv ρ U (x + b • unit ν) μ ν ≤ δ) :
    Approx ρ (U x μ * line U ν n (x + unit μ) * (U (x + n • unit ν) μ)⁻¹ * (line U ν n x)⁻¹)
      (∑ b ∈ Finset.range n, conj ρ (line U ν b x) (charge ρ U (x + b • unit ν) μ ν)) (n * δ) := by
  induction n with
  | zero => simpa [line] using Approx.one (ρ := ρ)
  | succ n ih =>
    have a := ih fun b hb => h b (by omega)
    have hp : Approx ρ (plaq U (x + n • unit ν) μ ν) (charge ρ U (x + n • unit ν) μ ν) δ :=
      ⟨h n (by omega), by rw [charge, sub_self, norm_zero]; positivity⟩
    have b := a.mul (hp.conj (line U ν n x))
    rw [Finset.sum_range_succ]
    convert b using 1
    · rw [line_snoc, line_snoc, plaq, show x + unit μ + n • unit ν = x + n • unit ν + unit μ by abel,
        show x + (n + 1) • unit ν = x + n • unit ν + unit ν by rw [add_smul, one_smul]; abel]
      group
    · push_cast; ring

lemma tile {δ : ℝ} (μ ν : Fin 4) (m n : ℕ) (x : Site)
    (h : ∀ a < m, ∀ b < n, curv ρ U (cell μ ν x a b) μ ν ≤ δ) :
    Approx ρ (rect U μ ν m n x)
      (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range n,
        conj ρ (lasso U μ ν x a b) (charge ρ U (cell μ ν x a b) μ ν)) (m * (n * δ)) := by
  induction m with
  | zero => simpa [rect, line] using Approx.one (ρ := ρ)
  | succ m ih =>
    have a := ih fun a ha => h a (by omega)
    have c := (column (ρ := ρ) (U := U) μ ν n (x + m • unit μ) (h m (by omega))).conj (line U μ m x)
    have b := c.mul a
    rw [Finset.sum_range_succ]
    convert b using 1
    · rw [rect, rect, line_snoc, line_snoc,
        show x + (m + 1) • unit μ = x + m • unit μ + unit μ by rw [add_smul, one_smul]; abel,
        show x + n • unit ν + m • unit μ = x + m • unit μ + n • unit ν by abel]
      group
    · rw [conj_sum]
      simp only [← conj_mul]
      rw [add_comm]
      rfl
    · push_cast; ring

end BlockingEnergy
