module

public import Conway99.GramSort
public import Conway99.SevenOrbits
public import Conway99.SevenSpec

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace SevenGram

open GramSearch

structure OrbitData (R : Fin 12 → Fin 12 → ℕ) (c : Fin 12 → ℤ) : Prop where
  symm : ∀ s t, R s t = R t s
  cval : ∀ s, c s = 1 ∨ c s = -1 ∨ c s = 0
  csum : ∑ s, c s = 0
  csq : ∑ s, c s * c s = 6
  row : ∀ s, ∑ t, R s t = 12
  crow : ∀ s, ∑ t, c t * (R s t : ℤ) = 0
  quad : ∀ s t, ∑ k, (R s k : ℤ) * (R t k : ℤ) + (R s t : ℤ) + 2 * c s * c t =
    if s = t then 24 else 12
  diag : ∀ s, R s s = 0 ∨ R s s = 2

def Rm (R : Fin 12 → Fin 12 → ℕ) : Matrix (Fin 12) (Fin 12) ℤ := fun s t => (R s t : ℤ)

def Cm (c : Fin 12 → ℤ) : Matrix (Fin 12) (Fin 12) ℤ := fun s t => c s * c t

def Jm : Matrix (Fin 12) (Fin 12) ℤ := fun _ _ => 1

theorem sum_form (f g k : Fin 12 → ℤ) (a b d e₁ e₂ : ℤ) (t : Fin 12) :
    ∑ s, (a * f s + (if s = t then b else 0) + d + e₁ * g s + e₂ * k s) =
      a * ∑ s, f s + b + 12 * d + e₁ * ∑ s, g s + e₂ * ∑ s, k s := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

section Products

variable {R : Fin 12 → Fin 12 → ℕ} {c : Fin 12 → ℤ}

theorem OrbitData.RR (h : OrbitData R c) :
    Rm R * Rm R = (12 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) + (12 : ℤ) • Jm - (2 : ℤ) • Cm c -
      Rm R := by
  ext s t
  have hq := h.quad s t
  have hs : ∀ k, (R s k : ℤ) * (R k t : ℤ) = (R s k : ℤ) * (R t k : ℤ) := fun k => by
    rw [h.symm k t]
  simp only [Matrix.mul_apply, Rm, Jm, Cm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun k _ => hs k]
  split_ifs at hq ⊢ <;> linarith

theorem OrbitData.RJ (h : OrbitData R c) : Rm R * Jm = (12 : ℤ) • Jm := by
  ext s t
  simp only [Matrix.mul_apply, Rm, Jm, mul_one, Matrix.smul_apply, smul_eq_mul]
  have := h.row s
  exact_mod_cast this

theorem OrbitData.JR (h : OrbitData R c) : Jm * Rm R = (12 : ℤ) • Jm := by
  ext s t
  simp only [Matrix.mul_apply, Rm, Jm, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul]
  have := h.row t
  rw [Finset.sum_congr rfl fun k _ => h.symm t k] at this
  exact_mod_cast this

theorem OrbitData.RC (h : OrbitData R c) : Rm R * Cm c = 0 := by
  ext s t
  simp only [Matrix.mul_apply, Rm, Cm, Matrix.zero_apply]
  have e : ∀ k, (R s k : ℤ) * (c k * c t) = c t * (c k * (R s k : ℤ)) := fun k => by ring
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum, h.crow s, mul_zero]

theorem OrbitData.CR (h : OrbitData R c) : Cm c * Rm R = 0 := by
  ext s t
  simp only [Matrix.mul_apply, Rm, Cm, Matrix.zero_apply]
  have e : ∀ k, c s * c k * (R k t : ℤ) = c s * (c k * (R t k : ℤ)) := fun k => by
    rw [h.symm k t]
    ring
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum, h.crow t, mul_zero]

theorem JJ : Jm * Jm = (12 : ℤ) • Jm := by
  ext s t
  simp [Matrix.mul_apply, Jm]

theorem OrbitData.JC (h : OrbitData R c) : Jm * Cm c = 0 := by
  ext s t
  simp only [Matrix.mul_apply, Jm, Cm, one_mul, Matrix.zero_apply]
  rw [← Finset.sum_mul, h.csum, zero_mul]

theorem OrbitData.CJ (h : OrbitData R c) : Cm c * Jm = 0 := by
  ext s t
  simp only [Matrix.mul_apply, Jm, Cm, mul_one, Matrix.zero_apply]
  rw [← Finset.mul_sum, h.csum, mul_zero]

theorem OrbitData.CC (h : OrbitData R c) : Cm c * Cm c = (6 : ℤ) • Cm c := by
  ext s t
  simp only [Matrix.mul_apply, Cm, Matrix.smul_apply, smul_eq_mul]
  have e : ∀ k, c s * c k * (c k * c t) = c s * c t * (c k * c k) := fun k => by ring
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum, h.csq]
  ring

theorem OrbitData.le_four (h : OrbitData R c) (s t : Fin 12) : R s t ≤ 4 := by
  have hq := h.quad s s
  simp only [↓reduceIte] at hq
  have hle : (R s t : ℤ) * (R s t : ℤ) ≤ ∑ k, (R s k : ℤ) * (R s k : ℤ) :=
    Finset.single_le_sum (f := fun k => (R s k : ℤ) * (R s k : ℤ))
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ t)
  by_contra hgt
  have h5 : (5 : ℤ) ≤ (R s t : ℤ) := by
    have : 5 ≤ R s t := by omega
    exact_mod_cast this
  have hcc : 0 ≤ c s * c s := mul_self_nonneg _
  have hrr : (0 : ℤ) ≤ (R s s : ℤ) := Int.natCast_nonneg _
  nlinarith

theorem OrbitData.card_sign (h : OrbitData R c) :
    (Finset.univ.filter fun s => c s = 1).card = 3 ∧
      (Finset.univ.filter fun s => c s = -1).card = 3 := by
  have h1 : ∀ s, c s = (if c s = 1 then (1 : ℤ) else 0) - (if c s = -1 then 1 else 0) :=
    fun s => by rcases h.cval s with hc | hc | hc <;> simp [hc]
  have h2 : ∀ s, c s * c s = (if c s = 1 then (1 : ℤ) else 0) + (if c s = -1 then 1 else 0) :=
    fun s => by rcases h.cval s with hc | hc | hc <;> simp [hc]
  have e1 : ∑ s, ((if c s = 1 then (1 : ℤ) else 0) - (if c s = -1 then 1 else 0)) = 0 :=
    (Finset.sum_congr rfl fun s _ => (h1 s).symm).trans h.csum
  have e2 : ∑ s, ((if c s = 1 then (1 : ℤ) else 0) + (if c s = -1 then 1 else 0)) = 6 :=
    (Finset.sum_congr rfl fun s _ => (h2 s).symm).trans h.csq
  rw [Finset.sum_sub_distrib, ← Finset.natCast_card_filter, ← Finset.natCast_card_filter] at e1
  rw [Finset.sum_add_distrib, ← Finset.natCast_card_filter, ← Finset.natCast_card_filter] at e2
  constructor <;> omega

def gram0 (R : Fin 12 → Fin 12 → ℕ) (c : Fin 12 → ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  (3 : ℤ) • Rm R + (12 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) - (4 : ℤ) • Jm - (2 : ℤ) • Cm c

def gram14 (R : Fin 12 → Fin 12 → ℕ) (c : Fin 12 → ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  (12 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) - (4 : ℤ) • Rm R + (3 : ℤ) • Jm - (2 : ℤ) • Cm c

theorem gram0_apply (R : Fin 12 → Fin 12 → ℕ) (c : Fin 12 → ℤ) (s t : Fin 12) :
    gram0 R c s t = 3 * (R s t : ℤ) + (if s = t then 12 else 0) - 4 - 2 * (c s * c t) := by
  simp only [gram0, Rm, Jm, Cm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_one, mul_ite, mul_zero]

theorem gram14_apply (R : Fin 12 → Fin 12 → ℕ) (c : Fin 12 → ℤ) (s t : Fin 12) :
    gram14 R c s t = (if s = t then 12 else 0) - 4 * (R s t : ℤ) + 3 - 2 * (c s * c t) := by
  simp only [gram14, Rm, Jm, Cm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_one, mul_ite, mul_zero]

theorem OrbitData.gram0_mul (h : OrbitData R c) :
    gram0 R c * gram0 R c = (21 : ℤ) • gram0 R c := by
  unfold gram0
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
    Matrix.mul_one, h.RR, h.RJ, h.JR, h.RC, h.CR, JJ, h.JC, h.CJ, h.CC]
  module

theorem OrbitData.gram14_mul (h : OrbitData R c) :
    gram14 R c * gram14 R c = (28 : ℤ) • gram14 R c := by
  unfold gram14
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
    Matrix.mul_one, h.RR, h.RJ, h.JR, h.RC, h.CR, JJ, h.JC, h.CJ, h.CC]
  module

theorem OrbitData.gram0_symm (h : OrbitData R c) : (gram0 R c).IsSymm := by
  refine Matrix.IsSymm.ext fun s t => ?_
  rw [gram0_apply, gram0_apply, h.symm t s, mul_comm (c t)]
  simp only [eq_comm]

theorem OrbitData.gram14_symm (h : OrbitData R c) : (gram14 R c).IsSymm := by
  refine Matrix.IsSymm.ext fun s t => ?_
  rw [gram14_apply, gram14_apply, h.symm t s, mul_comm (c t)]
  simp only [eq_comm]

theorem OrbitData.row_int (h : OrbitData R c) (t : Fin 12) : ∑ s, (R t s : ℤ) = 12 := by
  have := h.row t
  exact_mod_cast this

theorem OrbitData.gram0_sum (h : OrbitData R c) (t : Fin 12) : ∑ s, gram0 R c s t = 0 := by
  have e : ∀ s, gram0 R c s t =
      3 * (R t s : ℤ) + (if s = t then 12 else 0) + (-4) + (-2 * c t) * c s + 0 * c s :=
    fun s => by
      rw [gram0_apply, h.symm s t]
      ring
  rw [Finset.sum_congr rfl fun s _ => e s, sum_form, h.row_int, h.csum]
  ring

theorem OrbitData.gram14_sum (h : OrbitData R c) (t : Fin 12) : ∑ s, gram14 R c s t = 0 := by
  have e : ∀ s, gram14 R c s t =
      (-4) * (R t s : ℤ) + (if s = t then 12 else 0) + 3 + (-2 * c t) * c s + 0 * c s :=
    fun s => by
      rw [gram14_apply, h.symm s t]
      ring
  rw [Finset.sum_congr rfl fun s _ => e s, sum_form, h.row_int, h.csum]
  ring

theorem OrbitData.gram0_csum (h : OrbitData R c) (t : Fin 12) :
    ∑ s, c s * gram0 R c s t = 0 := by
  have e : ∀ s, c s * gram0 R c s t =
      3 * (c s * (R t s : ℤ)) + (if s = t then 12 * c t else 0) + 0 + (-4) * c s +
        (-2 * c t) * (c s * c s) :=
    fun s => by
      rw [gram0_apply, h.symm s t]
      split_ifs with hst
      · subst hst
        ring
      · ring
  rw [Finset.sum_congr rfl fun s _ => e s, sum_form, h.crow, h.csum, h.csq]
  ring

theorem OrbitData.gram14_csum (h : OrbitData R c) (t : Fin 12) :
    ∑ s, c s * gram14 R c s t = 0 := by
  have e : ∀ s, c s * gram14 R c s t =
      (-4) * (c s * (R t s : ℤ)) + (if s = t then 12 * c t else 0) + 0 + 3 * c s +
        (-2 * c t) * (c s * c s) :=
    fun s => by
      rw [gram14_apply, h.symm s t]
      split_ifs with hst
      · subst hst
        ring
      · ring
  rw [Finset.sum_congr rfl fun s _ => e s, sum_form, h.crow, h.csum, h.csq]
  ring

theorem OrbitData.gram0_trace (h : OrbitData R c) (htr : ∑ s, R s s = 0) :
    (gram0 R c).trace = 4 * 21 := by
  have hz : ∑ s, (R s s : ℤ) = 0 := by exact_mod_cast htr
  have e : ∀ s, gram0 R c s s =
      3 * (R s s : ℤ) + (if s = s then 0 else 0) + 8 + (-2) * (c s * c s) + 0 * c s :=
    fun s => by
      rw [gram0_apply]
      simp only [↓reduceIte]
      ring
  change ∑ s, gram0 R c s s = 4 * 21
  rw [Finset.sum_congr rfl fun s _ => e s]
  simp only [↓reduceIte, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum, hz, h.csq, h.csum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem OrbitData.gram14_trace (h : OrbitData R c) (htr : ∑ s, R s s = 14) :
    (gram14 R c).trace = 4 * 28 := by
  have hz : ∑ s, (R s s : ℤ) = 14 := by exact_mod_cast htr
  have e : ∀ s, gram14 R c s s =
      (-4) * (R s s : ℤ) + (if s = s then 0 else 0) + 15 + (-2) * (c s * c s) + 0 * c s :=
    fun s => by
      rw [gram14_apply]
      simp only [↓reduceIte]
      ring
  change ∑ s, gram14 R c s s = 4 * 28
  rw [Finset.sum_congr rfl fun s _ => e s]
  simp only [↓reduceIte, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum, hz, h.csq, h.csum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

def τ1 (c : Fin 12 → ℤ) (s : Fin 12) : ℕ := if c s = 1 then 3 else if c s = -1 then 4 else 5

def τ2 (R : Fin 12 → Fin 12 → ℕ) (c : Fin 12 → ℤ) (s : Fin 12) : ℕ :=
  if R s s = 2 then (if c s = 1 then 0 else if c s = -1 then 1 else 2)
  else (if c s = 1 then 3 else if c s = -1 then 4 else 5)

theorem OrbitData.cOf_τ1 (h : OrbitData R c) (s : Fin 12) : cOf (τ1 c s) = c s := by
  rcases h.cval s with hc | hc | hc <;> simp [τ1, cOf, hc]

theorem OrbitData.cOf_τ2 (h : OrbitData R c) (s : Fin 12) : cOf (τ2 R c s) = c s := by
  rcases h.cval s with hc | hc | hc <;> rcases h.diag s with hd | hd <;> simp [τ2, cOf, hc, hd]

theorem trace0_false (hsearch : dfs spec1 12 0 init = false) (h : OrbitData R c)
    (htr : ∑ s, R s s = 0) : False := by
  have hdiag0 : ∀ s, R s s = 0 := fun s =>
    (Finset.sum_eq_zero_iff.mp htr) s (Finset.mem_univ s)
  obtain ⟨hp, hn⟩ := h.card_sign
  have hlt4 : (Finset.univ.filter fun s => τ1 c s < 4).card = 3 := by
    rw [← hp]
    refine congrArg Finset.card (Finset.filter_congr fun s _ => ?_)
    rcases h.cval s with hc | hc | hc <;> simp [τ1, hc]
  have hlt5 : (Finset.univ.filter fun s => τ1 c s < 5).card = 6 := by
    have e : ∀ s, (if τ1 c s < 5 then (1 : ℤ) else 0) =
        (if c s = 1 then (1 : ℤ) else 0) + (if c s = -1 then 1 else 0) := fun s => by
      rcases h.cval s with hc | hc | hc <;> simp [τ1, hc]
    have e2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => e s
    rw [Finset.sum_add_distrib, ← Finset.natCast_card_filter, ← Finset.natCast_card_filter,
      ← Finset.natCast_card_filter, hp, hn] at e2
    exact_mod_cast e2
  have hlt3 : ∀ τ, τ ≤ 3 → (Finset.univ.filter fun s => τ1 c s < τ).card = 0 := fun τ hτ =>
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ => by
      unfold τ1
      split_ifs <;> omega)
  obtain ⟨G, hG⟩ := exists_model (N := 12) spec1 rfl (gram0 R c) (τ1 c) 6 (by decide) h.gram0_symm
    h.gram0_mul (h.gram0_trace htr)
    (fun s => by
      rw [gram0_apply, hdiag0 s]
      rcases h.cval s with hc | hc | hc <;> simp [spec1, τ1, hc])
    (fun s t hst => by
      change gram0 R c s t ∈
        (List.range 5).map fun r : ℕ => 3 * (r : ℤ) - 4 - 2 * cOf (τ1 c s) * cOf (τ1 c t)
      rw [List.mem_map]
      refine ⟨R s t, List.mem_range.mpr ?_, ?_⟩
      · have := h.le_four s t
        omega
      · rw [h.cOf_τ1, h.cOf_τ1, gram0_apply]
        simp only [hst, ↓reduceIte]
        ring)
    h.gram0_sum
    (fun t => by
      have := h.gram0_csum t
      rw [← this]
      exact Finset.sum_congr rfl fun s _ => by
        change cOf (τ1 c s) * _ = _
        rw [h.cOf_τ1])
    (by decide)
    (fun s => by
      unfold τ1
      split_ifs <;> omega)
    (by decide)
    (fun τ hτ => by
      have hR : ∀ τ, τ < 6 → (Finset.univ.filter fun i : Fin 12 => spec1.typ i < τ).card =
          [0, 0, 0, 0, 3, 6].getD τ 0 := by decide
      rw [hR τ hτ]
      interval_cases τ
      · exact hlt3 0 (by omega)
      · exact hlt3 1 (by omega)
      · exact hlt3 2 (by omega)
      · exact hlt3 3 (by omega)
      · exact hlt4
      · exact hlt5)
    (fun τ τ' v hlt => ite_eq_right hlt) (by decide) (by decide)
  exact not_model spec1 hsearch G hG

theorem OrbitData.neg (h : OrbitData R c) : OrbitData R (fun s => -c s) where
  symm := h.symm
  cval := fun s => by rcases h.cval s with hc | hc | hc <;> simp [hc]
  csum := by rw [Finset.sum_neg_distrib, h.csum, neg_zero]
  csq := by simpa using h.csq
  row := h.row
  crow := fun s => by simpa [Finset.sum_neg_distrib] using h.crow s
  quad := fun s t => by simpa using h.quad s t
  diag := h.diag

theorem OrbitData.counts (h : OrbitData R c) (htr : ∑ s, R s s = 14) (a b : ℕ)
    (ha : (Finset.univ.filter fun s => R s s = 2 ∧ c s = 1).card = a)
    (hb : (Finset.univ.filter fun s => R s s = 2 ∧ c s = -1).card = b) :
    (Finset.univ.filter fun s => τ2 R c s < 1).card = a ∧
    (Finset.univ.filter fun s => τ2 R c s < 2).card = a + b ∧
    (Finset.univ.filter fun s => τ2 R c s < 3).card = 7 ∧
    (Finset.univ.filter fun s => τ2 R c s < 4).card + a = 10 ∧
    (Finset.univ.filter fun s => τ2 R c s < 5).card + (a + b) = 13 ∧
    a ≤ 3 ∧ b ≤ 3 ∧ 1 ≤ a + b := by
  obtain ⟨hp, hn⟩ := h.card_sign
  have hD : (Finset.univ.filter fun s => R s s = 2).card = 7 := by
    have e : ∀ s, (R s s : ℤ) = 2 * (if R s s = 2 then (1 : ℤ) else 0) := fun s => by
      rcases h.diag s with hd | hd <;> simp [hd]
    have hz : ∑ s, (R s s : ℤ) = 14 := by exact_mod_cast htr
    rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, ← Finset.natCast_card_filter] at hz
    omega
  have hN1 : (Finset.univ.filter fun s => τ2 R c s < 1).card = a := by
    rw [← ha]
    refine congrArg Finset.card (Finset.filter_congr fun s _ => ?_)
    rcases h.cval s with hc | hc | hc <;> rcases h.diag s with hd | hd <;> simp [τ2, hc, hd]
  have hN2 : (Finset.univ.filter fun s => τ2 R c s < 2).card = a + b := by
    have e : ∀ s, (if τ2 R c s < 2 then (1 : ℤ) else 0) =
        (if R s s = 2 ∧ c s = 1 then (1 : ℤ) else 0) + (if R s s = 2 ∧ c s = -1 then 1 else 0) :=
      fun s => by
        rcases h.cval s with hc | hc | hc <;> rcases h.diag s with hd | hd <;> simp [τ2, hc, hd]
    have e2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => e s
    rw [Finset.sum_add_distrib, ← Finset.natCast_card_filter, ← Finset.natCast_card_filter,
      ← Finset.natCast_card_filter, ha, hb] at e2
    exact_mod_cast e2
  have hN3 : (Finset.univ.filter fun s => τ2 R c s < 3).card = 7 := by
    rw [← hD]
    refine congrArg Finset.card (Finset.filter_congr fun s _ => ?_)
    rcases h.cval s with hc | hc | hc <;> rcases h.diag s with hd | hd <;> simp [τ2, hc, hd]
  have hN4 : (Finset.univ.filter fun s => τ2 R c s < 4).card + a = 10 := by
    have e : ∀ s, (if τ2 R c s < 4 then (1 : ℤ) else 0) +
        (if R s s = 2 ∧ c s = 1 then (1 : ℤ) else 0) =
        (if R s s = 2 then (1 : ℤ) else 0) + (if c s = 1 then 1 else 0) :=
      fun s => by
        rcases h.cval s with hc | hc | hc <;> rcases h.diag s with hd | hd <;> simp [τ2, hc, hd]
    have e2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => e s
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.natCast_card_filter,
      ← Finset.natCast_card_filter, ← Finset.natCast_card_filter, ← Finset.natCast_card_filter,
      ha, hD, hp] at e2
    exact_mod_cast e2
  have hN5 : (Finset.univ.filter fun s => τ2 R c s < 5).card + (a + b) = 13 := by
    have e : ∀ s, (if τ2 R c s < 5 then (1 : ℤ) else 0) +
        ((if R s s = 2 ∧ c s = 1 then (1 : ℤ) else 0) +
          (if R s s = 2 ∧ c s = -1 then 1 else 0)) =
        (if R s s = 2 then (1 : ℤ) else 0) + ((if c s = 1 then 1 else 0) +
          (if c s = -1 then 1 else 0)) :=
      fun s => by
        rcases h.cval s with hc | hc | hc <;> rcases h.diag s with hd | hd <;> simp [τ2, hc, hd]
    have e2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => e s
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.natCast_card_filter, ← Finset.natCast_card_filter,
      ← Finset.natCast_card_filter, ← Finset.natCast_card_filter, ← Finset.natCast_card_filter,
      ← Finset.natCast_card_filter, ha, hb, hD, hp, hn] at e2
    exact_mod_cast e2
  have ha3 : a ≤ 3 := by
    rw [← ha, ← hp]
    exact Finset.card_le_card fun s hs => by
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hs.2.2⟩
  have hb3 : b ≤ 3 := by
    rw [← hb, ← hn]
    exact Finset.card_le_card fun s hs => by
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hs.2.2⟩
  have h12 : (Finset.univ.filter fun s => τ2 R c s < 5).card ≤ 12 := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin 12)) (fun s => τ2 R c s < 5)
    simpa using this
  exact ⟨hN1, hN2, hN3, hN4, hN5, ha3, hb3, by omega⟩

theorem trace14_pattern (a b : ℕ) (hsearch : dfs (spec2 a b (7 - a - b)) 12 0 init = false)
    (h : OrbitData R c) (htr : ∑ s, R s s = 14)
    (ha : (Finset.univ.filter fun s => R s s = 2 ∧ c s = 1).card = a)
    (hb : (Finset.univ.filter fun s => R s s = 2 ∧ c s = -1).card = b)
    (hmono : ∀ j, j < 12 → ∀ i, i ≤ j → typ2 a b (7 - a - b) i ≤ typ2 a b (7 - a - b) j)
    (hB : ∀ i, i < 12 → typ2 a b (7 - a - b) i < 6)
    (hc : ∀ τ, τ < 6 → (Finset.univ.filter fun i : Fin 12 => typ2 a b (7 - a - b) i < τ).card =
      [0, a, a + b, 7, 10 - a, 13 - a - b].getD τ 0)
    (hT : ∀ u, u < 12 → lastC2 a b (7 - a - b) < u → cOf (typ2 a b (7 - a - b) u) = 0)
    (hL : lastC2 a b (7 - a - b) < 12 →
      cOf (typ2 a b (7 - a - b) (lastC2 a b (7 - a - b))) *
        cOf (typ2 a b (7 - a - b) (lastC2 a b (7 - a - b))) = 1) : False := by
  obtain ⟨hN1, hN2, hN3, hN4, hN5, -, -, -⟩ := h.counts htr a b ha hb
  obtain ⟨G, hG⟩ := exists_model (N := 12) (spec2 a b (7 - a - b)) rfl (gram14 R c) (τ2 R c) 6
    (by
      change (0 : ℤ) < 28
      norm_num)
    h.gram14_symm h.gram14_mul (h.gram14_trace htr)
    (fun s => by
      rw [gram14_apply]
      rcases h.cval s with hc | hc | hc <;> rcases h.diag s with hd | hd <;>
        simp [spec2, nrm2, τ2, hc, hd])
    (fun s t hst => by
      change gram14 R c s t ∈
        (List.range 5).map fun r : ℕ => 3 - 4 * (r : ℤ) - 2 * cOf (τ2 R c s) * cOf (τ2 R c t)
      rw [List.mem_map]
      refine ⟨R s t, List.mem_range.mpr ?_, ?_⟩
      · have := h.le_four s t
        omega
      · rw [h.cOf_τ2, h.cOf_τ2, gram14_apply]
        simp only [hst, ↓reduceIte]
        ring)
    h.gram14_sum
    (fun t => by
      have := h.gram14_csum t
      rw [← this]
      exact Finset.sum_congr rfl fun s _ => by
        change cOf (τ2 R c s) * _ = _
        rw [h.cOf_τ2])
    hmono
    (fun s => by
      unfold τ2
      split_ifs <;> omega)
    hB
    (fun τ hτ => by
      refine Eq.trans ?_ (hc τ hτ).symm
      interval_cases τ
      · simp
      · exact hN1
      · exact hN2
      · exact hN3
      · change _ = 10 - a
        omega
      · change _ = 13 - a - b
        omega)
    (fun τ τ' v hlt => ite_eq_right hlt) hT hL
  exact not_model _ hsearch G hG

theorem trace14_aux
    (hsearch : ∀ a b : ℕ, a ≤ b → b ≤ 3 → 1 ≤ a + b →
      dfs (spec2 a b (7 - a - b)) 12 0 init = false)
    (h : OrbitData R c) (htr : ∑ s, R s s = 14) (a b : ℕ)
    (ha : (Finset.univ.filter fun s => R s s = 2 ∧ c s = 1).card = a)
    (hb : (Finset.univ.filter fun s => R s s = 2 ∧ c s = -1).card = b) (hab : a ≤ b) : False := by
  obtain ⟨-, -, -, -, -, -, hb3, hpos⟩ := h.counts htr a b ha hb
  interval_cases b <;> interval_cases a <;>
    first
    | omega
    | exact trace14_pattern _ _ (hsearch _ _ (by omega) (by omega) (by omega)) h htr ha hb
        (by decide) (by decide) (by decide) (by decide) (by decide)

theorem trace14_false
    (hsearch : ∀ a b : ℕ, a ≤ b → b ≤ 3 → 1 ≤ a + b →
      dfs (spec2 a b (7 - a - b)) 12 0 init = false)
    (h : OrbitData R c) (htr : ∑ s, R s s = 14) : False := by
  rcases le_total (Finset.univ.filter fun s => R s s = 2 ∧ c s = 1).card
    (Finset.univ.filter fun s => R s s = 2 ∧ c s = -1).card with hab | hab
  · exact trace14_aux hsearch h htr _ _ rfl rfl hab
  · refine trace14_aux hsearch h.neg htr _ _ rfl rfl ?_
    have e1 : (Finset.univ.filter fun s => R s s = 2 ∧ -c s = 1) =
        Finset.univ.filter fun s => R s s = 2 ∧ c s = -1 :=
      Finset.filter_congr fun s _ => by rw [neg_eq_iff_eq_neg]
    have e2 : (Finset.univ.filter fun s => R s s = 2 ∧ -c s = -1) =
        Finset.univ.filter fun s => R s s = 2 ∧ c s = 1 :=
      Finset.filter_congr fun s _ => by rw [neg_inj]
    change (Finset.univ.filter fun s => R s s = 2 ∧ -c s = 1).card ≤
      (Finset.univ.filter fun s => R s s = 2 ∧ -c s = -1).card
    rw [e1, e2]
    exact hab

end Products

end SevenGram

end Conway99
