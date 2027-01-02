module

public import Conway99.GramSort
public import Conway99.LineSpec

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace LineGram

open GramSearch Matrix

structure OrbitData (R : Fin 10 → Fin 10 → ℕ) (B : Fin 10 → Fin 3 → ℕ) : Prop where
  symm : ∀ s t, R s t = R t s
  even : ∀ s, Even (R s s)
  mod : (∑ s, R s s) % 7 = 2
  le : ∀ s i, B s i ≤ 1
  row : ∀ s, ∑ t, R s t + ∑ i, B s i = 14
  quad : ∀ s t, ∑ k, R s k * R t k + R s t + 3 * ∑ i, B s i * B t i =
    18 + if s = t then 12 else 0
  cross : ∀ s i, ∑ k, R s k * B k i + 3 * B s i = 6
  col : ∀ i, ∑ s, B s i = 4
  pair : ∀ i j, i ≠ j → ∑ s, B s i * B s j = 2

def Tm (R : Fin 10 → Fin 10 → ℕ) : Matrix (Fin 10) (Fin 10) ℤ :=
  fun s t => (if s = t then 9 else 0) + 3 - 3 * (R s t : ℤ)

def Um (B : Fin 10 → Fin 3 → ℕ) : Matrix (Fin 10) (Fin 3) ℤ := fun s i => 1 - 3 * (B s i : ℤ)

def J3 : Matrix (Fin 3) (Fin 3) ℤ := fun _ _ => 1

def L3 : Matrix (Fin 3) (Fin 3) ℤ := (18 : ℤ) • 1 - J3

def N3 : Matrix (Fin 3) (Fin 3) ℤ := (18 : ℤ) • 1 + (4 : ℤ) • J3

def K1 : Matrix (Fin 3) (Fin 3) ℤ := (6 : ℤ) • 1 - J3

def K2 : Matrix (Fin 3) (Fin 3) ℤ := !![3, 5, -2; 5, 3, -2; -2, -2, 10]

def sand (B : Fin 10 → Fin 3 → ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    Matrix (Fin 10) (Fin 10) ℤ := Um B * A * (Um B)ᵀ

theorem sand_add (B : Fin 10 → Fin 3 → ℕ) (A A' : Matrix (Fin 3) (Fin 3) ℤ) :
    sand B (A + A') = sand B A + sand B A' := by
  unfold sand
  rw [Matrix.mul_add, Matrix.add_mul]

theorem sand_sub (B : Fin 10 → Fin 3 → ℕ) (A A' : Matrix (Fin 3) (Fin 3) ℤ) :
    sand B (A - A') = sand B A - sand B A' := by
  unfold sand
  rw [Matrix.mul_sub, Matrix.sub_mul]

theorem sand_smul (B : Fin 10 → Fin 3 → ℕ) (c : ℤ) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    sand B (c • A) = c • sand B A := by
  unfold sand
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem identity_one :
    (108 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) + (6 : ℤ) • (L3 * K1) + (6 : ℤ) • (K1 * L3) -
      K1 * N3 * K1 = (126 : ℤ) • K1 := by decide

theorem identity_two :
    (432 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) + (12 : ℤ) • (L3 * K2) + (12 : ℤ) • (K2 * L3) -
      K2 * N3 * K2 = (252 : ℤ) • K2 := by decide

section Products

variable {R : Fin 10 → Fin 10 → ℕ} {B : Fin 10 → Fin 3 → ℕ}

theorem OrbitData.sq (h : OrbitData R B) (i : Fin 3) : ∑ s, B s i * B s i = 4 := by
  rw [← h.col i]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := h.le s i
  interval_cases (B s i) <;> rfl

theorem OrbitData.UU (h : OrbitData R B) : (Um B)ᵀ * Um B = N3 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Um, N3, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, J3, smul_eq_mul, mul_one]
  have e : ∀ s, (1 - 3 * (B s i : ℤ)) * (1 - 3 * (B s j : ℤ)) =
      1 - 3 * (B s i : ℤ) - 3 * (B s j : ℤ) + 9 * ((B s i * B s j : ℕ) : ℤ) := fun s => by
    push_cast
    ring
  rw [Finset.sum_congr rfl fun s _ => e s]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [h.col i, h.col j]
  by_cases hij : i = j
  · subst hij
    rw [h.sq i]
    simp
  · rw [h.pair i j hij]
    simp [hij]

theorem OrbitData.rowSum (h : OrbitData R B) (s : Fin 10) :
    ((∑ t, R s t : ℕ) : ℤ) = 14 - ∑ i, (B s i : ℤ) := by
  have := h.row s
  have h2 : ((∑ t, R s t : ℕ) : ℤ) + ∑ i, (B s i : ℤ) = 14 := by exact_mod_cast this
  linarith

theorem OrbitData.TU (h : OrbitData R B) : Tm R * Um B = Um B * L3 := by
  ext s i
  simp only [Matrix.mul_apply, Tm, Um, L3, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, J3, smul_eq_mul]
  have e : ∀ k, ((if s = k then 9 else 0) + 3 - 3 * (R s k : ℤ)) * (1 - 3 * (B k i : ℤ)) =
      (if s = k then 9 * (1 - 3 * (B k i : ℤ)) else 0) +
        (3 - 9 * (B k i : ℤ) - 3 * (R s k : ℤ) + 9 * ((R s k * B k i : ℕ) : ℤ)) := fun k => by
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun k _ => e k]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  have hc : ((∑ k, B k i : ℕ) : ℤ) = 4 := by exact_mod_cast h.col i
  have hx : ((∑ k, R s k * B k i : ℕ) : ℤ) = 6 - 3 * (B s i : ℤ) := by
    have := h.cross s i
    have h2 : ((∑ k, R s k * B k i : ℕ) : ℤ) + 3 * (B s i : ℤ) = 6 := by exact_mod_cast this
    linarith
  have e2 : ∀ j : Fin 3, (1 - 3 * (B s j : ℤ)) * ((18 : ℤ) * (if j = i then 1 else 0) - 1) =
      (if j = i then 18 * (1 - 3 * (B s j : ℤ)) else 0) - (1 - 3 * (B s j : ℤ)) := fun j => by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => e2 j]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hc, hx, h.rowSum s]
  push_cast
  ring

theorem Tm_transpose (h : OrbitData R B) : (Tm R)ᵀ = Tm R := by
  ext s t
  simp only [Matrix.transpose_apply, Tm, h.symm t s, eq_comm]

theorem J3_transpose : J3ᵀ = J3 := by
  ext i j
  rfl

theorem L3_transpose : L3ᵀ = L3 := by
  unfold L3
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, J3_transpose]

theorem OrbitData.UT (h : OrbitData R B) : (Um B)ᵀ * Tm R = L3 * (Um B)ᵀ := by
  have h1 := congrArg Matrix.transpose h.TU
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Tm_transpose h, L3_transpose] at h1
  exact h1

theorem OrbitData.TT (h : OrbitData R B) :
    Tm R * Tm R = (21 : ℤ) • Tm R - sand B ((3 : ℤ) • 1) := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sand,
    Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_apply]
  simp only [Tm, Um]
  have e : ∀ k, ((if s = k then 9 else 0) + 3 - 3 * (R s k : ℤ)) *
      ((if k = t then 9 else 0) + 3 - 3 * (R k t : ℤ)) =
      (if s = k then 9 * ((if k = t then 9 else 0) + 3 - 3 * (R k t : ℤ)) else 0) +
        (if k = t then 9 * (3 - 3 * (R s k : ℤ)) else 0) +
        (9 - 9 * (R t k : ℤ) - 9 * (R s k : ℤ) + 9 * ((R s k * R t k : ℕ) : ℤ)) := fun k => by
    rw [h.symm k t]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun k _ => e k]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hq : ((∑ k, R s k * R t k : ℕ) : ℤ) =
      18 + (if s = t then 12 else 0) - (R s t : ℤ) - 3 * ∑ i, ((B s i * B t i : ℕ) : ℤ) := by
    have := h.quad s t
    have h2 : ((∑ k, R s k * R t k : ℕ) : ℤ) + (R s t : ℤ) +
        3 * ∑ i, ((B s i * B t i : ℕ) : ℤ) = 18 + (if s = t then 12 else 0) := by
      split_ifs at this ⊢ <;> exact_mod_cast this
    linarith
  have e3 : ∀ i : Fin 3, (3 : ℤ) * (1 - 3 * (B s i : ℤ)) * (1 - 3 * (B t i : ℤ)) =
      3 - 9 * (B s i : ℤ) - 9 * (B t i : ℤ) + 27 * ((B s i * B t i : ℕ) : ℤ) := fun i => by
    push_cast
    ring
  have e4 : ∑ x : Fin 3, (3 : ℤ) * (1 - 3 * (B s x : ℤ)) * (1 - 3 * (B t x : ℤ)) =
      9 - 9 * ∑ i, (B s i : ℤ) - 9 * ∑ i, (B t i : ℤ) +
        27 * ∑ i, ((B s i * B t i : ℕ) : ℤ) := by
    rw [Finset.sum_congr rfl fun i _ => e3 i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hq, h.rowSum s, h.rowSum t, e4]
  split_ifs <;> push_cast <;> ring

theorem OrbitData.T_sand (h : OrbitData R B) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    Tm R * sand B A = sand B (L3 * A) := by
  unfold sand
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.TU, Matrix.mul_assoc (Um B) L3 A]

theorem OrbitData.sand_T (h : OrbitData R B) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    sand B A * Tm R = sand B (A * L3) := by
  unfold sand
  rw [Matrix.mul_assoc, h.UT, ← Matrix.mul_assoc, Matrix.mul_assoc (Um B) A L3]

theorem OrbitData.sand_sand (h : OrbitData R B) (A A' : Matrix (Fin 3) (Fin 3) ℤ) :
    sand B A * sand B A' = sand B (A * N3 * A') := by
  unfold sand
  calc Um B * A * (Um B)ᵀ * (Um B * A' * (Um B)ᵀ)
      = Um B * A * ((Um B)ᵀ * Um B) * A' * (Um B)ᵀ := by simp only [Matrix.mul_assoc]
    _ = Um B * (A * N3 * A') * (Um B)ᵀ := by
        rw [h.UU]
        simp only [Matrix.mul_assoc]

def gram1 (R : Fin 10 → Fin 10 → ℕ) (B : Fin 10 → Fin 3 → ℕ) : Matrix (Fin 10) (Fin 10) ℤ :=
  (6 : ℤ) • Tm R - sand B K1

def gram2 (R : Fin 10 → Fin 10 → ℕ) (B : Fin 10 → Fin 3 → ℕ) : Matrix (Fin 10) (Fin 10) ℤ :=
  (12 : ℤ) • Tm R - sand B K2

theorem OrbitData.gram1_mul (h : OrbitData R B) :
    gram1 R B * gram1 R B = (126 : ℤ) • gram1 R B := by
  have hX := congrArg (sand B) identity_one
  simp only [sand_add, sand_sub, sand_smul] at hX
  unfold gram1
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h.TT, h.T_sand, h.sand_T,
    h.sand_sand, sand_smul]
  rw [smul_sub (126 : ℤ), ← hX]
  module

theorem OrbitData.gram2_mul (h : OrbitData R B) :
    gram2 R B * gram2 R B = (252 : ℤ) • gram2 R B := by
  have hX := congrArg (sand B) identity_two
  simp only [sand_add, sand_sub, sand_smul] at hX
  unfold gram2
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h.TT, h.T_sand, h.sand_T,
    h.sand_sand, sand_smul]
  rw [smul_sub (252 : ℤ), ← hX]
  module

theorem K1_transpose : K1ᵀ = K1 := by decide

theorem K2_transpose : K2ᵀ = K2 := by decide

theorem sand_transpose (B : Fin 10 → Fin 3 → ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    (sand B A)ᵀ = sand B Aᵀ := by
  unfold sand
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem OrbitData.gram1_symm (h : OrbitData R B) : (gram1 R B).IsSymm := by
  unfold Matrix.IsSymm gram1
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Tm_transpose h, sand_transpose, K1_transpose]

theorem OrbitData.gram2_symm (h : OrbitData R B) : (gram2 R B).IsSymm := by
  unfold Matrix.IsSymm gram2
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Tm_transpose h, sand_transpose, K2_transpose]

theorem sand_trace (h : OrbitData R B) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    (sand B A).trace = (N3 * A).trace := by
  unfold sand
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h.UU]

theorem Tm_trace (R : Fin 10 → Fin 10 → ℕ) : (Tm R).trace = 120 - 3 * ∑ s, (R s s : ℤ) := by
  change ∑ s, Tm R s s = _
  simp only [Tm, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum]
  norm_num

theorem trace_one : (N3 * K1).trace = 306 := by decide

theorem trace_two : (N3 * K2).trace = 360 := by decide

theorem OrbitData.gram1_trace (h : OrbitData R B) :
    (gram1 R B).trace = 414 - 18 * ∑ s, (R s s : ℤ) := by
  unfold gram1
  rw [Matrix.trace_sub, Matrix.trace_smul, Tm_trace, sand_trace h, trace_one]
  simp only [smul_eq_mul]
  ring

theorem OrbitData.gram2_trace (h : OrbitData R B) :
    (gram2 R B).trace = 1080 - 36 * ∑ s, (R s s : ℤ) := by
  unfold gram2
  rw [Matrix.trace_sub, Matrix.trace_smul, Tm_trace, sand_trace h, trace_two]
  simp only [smul_eq_mul]
  ring

theorem sand_apply (B : Fin 10 → Fin 3 → ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ) (s t : Fin 10) :
    sand B A s t = ∑ i, ∑ j, Um B s i * A i j * Um B t j := by
  simp only [sand, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem K1_apply (i j : Fin 3) : K1 i j = if i = j then 5 else -1 := by
  simp only [K1, J3, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> norm_num

theorem K2_apply (i j : Fin 3) :
    K2 i j = if i = j then (if i = 2 then 10 else 3) else if i = 2 ∨ j = 2 then -2 else 5 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem gram1_apply (R : Fin 10 → Fin 10 → ℕ) (B : Fin 10 → Fin 3 → ℕ) (s t : Fin 10) :
    gram1 R B s t = (if s = t then 54 else 0) + 18 - 18 * (R s t : ℤ) -
      6 * (Um B s 0 * Um B t 0 + Um B s 1 * Um B t 1 + Um B s 2 * Um B t 2) +
      (Um B s 0 + Um B s 1 + Um B s 2) * (Um B t 0 + Um B t 1 + Um B t 2) := by
  unfold gram1
  rw [Matrix.sub_apply, Matrix.smul_apply, sand_apply]
  simp only [Fin.sum_univ_three, K1_apply, Tm, smul_eq_mul]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  split_ifs <;> ring

theorem gram2_apply (R : Fin 10 → Fin 10 → ℕ) (B : Fin 10 → Fin 3 → ℕ) (s t : Fin 10) :
    gram2 R B s t = (if s = t then 108 else 0) + 36 - 36 * (R s t : ℤ) -
      12 * (Um B s 0 * Um B t 0 + Um B s 1 * Um B t 1 + Um B s 2 * Um B t 2) +
      2 * ((Um B s 0 + Um B s 1 + Um B s 2) * (Um B t 0 + Um B t 1 + Um B t 2)) +
      7 * ((Um B s 0 - Um B s 1) * (Um B t 0 - Um B t 1)) := by
  unfold gram2
  rw [Matrix.sub_apply, Matrix.smul_apply, sand_apply]
  simp only [Fin.sum_univ_three, K2_apply, Tm, smul_eq_mul]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, or_true, true_or, or_self]
  split_ifs <;> ring

theorem OrbitData.sum_U (h : OrbitData R B) (i : Fin 3) : ∑ s, Um B s i = -2 := by
  simp only [Um, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, ← Nat.cast_sum, h.col i]
  norm_num

theorem OrbitData.sum_T (h : OrbitData R B) (t : Fin 10) :
    ∑ s, Tm R s t = -(Um B t 0 + Um B t 1 + Um B t 2) := by
  have e : ∀ s, Tm R s t = (if s = t then 9 else 0) + (3 - 3 * (R t s : ℤ)) := fun s => by
    simp only [Tm, h.symm s t]
    ring
  rw [Finset.sum_congr rfl fun s _ => e s]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, ← Nat.cast_sum, h.rowSum t, Fin.sum_univ_three, Um]
  push_cast
  ring

theorem OrbitData.gram2_sum (h : OrbitData R B) (t : Fin 10) : ∑ s, gram2 R B s t = 0 := by
  unfold gram2
  simp only [Matrix.sub_apply, Matrix.smul_apply, sand_apply, Fin.sum_univ_three, smul_eq_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    h.sum_T t, h.sum_U]
  simp only [K2_apply]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, or_true, true_or, or_self]
  ring

theorem sq_row {N : ℕ} (G : Matrix (Fin N) (Fin N) ℤ) (m : ℤ) (hs : G.IsSymm)
    (hGG : G * G = m • G) (s : Fin N) : ∑ t, G s t * G s t = m * G s s := by
  have h1 := congrFun (congrFun hGG s) s
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hs.apply t s]

theorem zero_row {N : ℕ} (G : Matrix (Fin N) (Fin N) ℤ) (m : ℤ) (hs : G.IsSymm)
    (hGG : G * G = m • G) (t : Fin N) (ht : G t t = 0) (s : Fin N) : G s t = 0 := by
  have h1 := sq_row G m hs hGG t
  rw [ht, mul_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (G t k)).mp h1 s
    (Finset.mem_univ s)
  rw [hs.apply s t] at h2
  exact mul_self_eq_zero.mp h2

end Products

section Counting

variable {R : Fin 10 → Fin 10 → ℕ} {B : Fin 10 → Fin 3 → ℕ}

def mOf (B : Fin 10 → Fin 3 → ℕ) (s : Fin 10) : ℕ := B s 0 + B s 1 + B s 2

def patId (B : Fin 10 → Fin 3 → ℕ) (s : Fin 10) : ℕ := B s 0 + 2 * B s 1 + 4 * B s 2

def cnt (B : Fin 10 → Fin 3 → ℕ) (Q : ℕ) : ℕ := (Finset.univ.filter fun s => patId B s = Q).card

def typeId (R : Fin 10 → Fin 10 → ℕ) (B : Fin 10 → Fin 3 → ℕ) (s : Fin 10) : ℕ :=
  R s s / 2 + 2 * patId B s

theorem OrbitData.bits (h : OrbitData R B) (s : Fin 10) :
    (B s 0 = 0 ∨ B s 0 = 1) ∧ (B s 1 = 0 ∨ B s 1 = 1) ∧ (B s 2 = 0 ∨ B s 2 = 1) := by
  have h0 := h.le s 0
  have h1 := h.le s 1
  have h2 := h.le s 2
  omega

theorem OrbitData.gram1_diag (h : OrbitData R B) (s : Fin 10) :
    gram1 R B s s = 63 - 18 * (R s s : ℤ) - 36 * (mOf B s : ℤ) + 9 * (mOf B s : ℤ) ^ 2 := by
  rw [gram1_apply]
  obtain ⟨h0, h1, h2⟩ := h.bits s
  simp only [Um, mOf, ↓reduceIte]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    (rw [h0, h1, h2]; push_cast; ring)

theorem OrbitData.gram1_diag_nonneg (h : OrbitData R B) (s : Fin 10) : 0 ≤ gram1 R B s s := by
  have h1 := sq_row (gram1 R B) 126 h.gram1_symm h.gram1_mul s
  have h2 : 0 ≤ ∑ t, gram1 R B s t * gram1 R B s t :=
    Finset.sum_nonneg fun t _ => mul_self_nonneg _
  linarith

theorem OrbitData.diag_mem (h : OrbitData R B) (s : Fin 10) :
    (R s s = 0 ∨ R s s = 2) ∧ (mOf B s = 2 → R s s = 0) := by
  have hn := h.gram1_diag_nonneg s
  rw [h.gram1_diag] at hn
  obtain ⟨k, hk⟩ := h.even s
  obtain ⟨h0, h1, h2⟩ := h.bits s
  have hm : mOf B s = 0 ∨ mOf B s = 1 ∨ mOf B s = 2 ∨ mOf B s = 3 := by
    unfold mOf
    omega
  rcases hm with hm | hm | hm | hm <;> rw [hm] at hn ⊢ <;> norm_num at hn <;> omega

theorem OrbitData.trace_mem (h : OrbitData R B) : ∑ s, R s s = 2 ∨ ∑ s, R s s = 16 := by
  have hle : ∑ s, R s s ≤ ∑ _s : Fin 10, 2 := Finset.sum_le_sum fun s _ => by
    rcases (h.diag_mem s).1 with e | e <;> omega
  have hev : Even (∑ s, R s s) := Finset.even_sum _ fun s _ => h.even s
  obtain ⟨k, hk⟩ := hev
  have hmod := h.mod
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  omega

theorem sum_ind (B : Fin 10 → Fin 3 → ℕ) (Q : ℕ) :
    ∑ s, (if patId B s = Q then 1 else 0) = cnt B Q :=
  (Finset.card_filter _ _).symm

theorem OrbitData.pat_counts (h : OrbitData R B) :
    cnt B 7 ≤ 2 ∧ ∀ Q, Q < 8 → cnt B Q = patCount (cnt B 7) Q := by
  have p0 : ∀ s, (if patId B s = 1 then 1 else 0) + (if patId B s = 3 then 1 else 0) +
      (if patId B s = 5 then 1 else 0) + (if patId B s = 7 then 1 else 0) = B s 0 := by
    intro s
    obtain ⟨h0, h1, h2⟩ := h.bits s
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [patId, h0, h1, h2]
  have p1 : ∀ s, (if patId B s = 2 then 1 else 0) + (if patId B s = 3 then 1 else 0) +
      (if patId B s = 6 then 1 else 0) + (if patId B s = 7 then 1 else 0) = B s 1 := by
    intro s
    obtain ⟨h0, h1, h2⟩ := h.bits s
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [patId, h0, h1, h2]
  have p2 : ∀ s, (if patId B s = 4 then 1 else 0) + (if patId B s = 5 then 1 else 0) +
      (if patId B s = 6 then 1 else 0) + (if patId B s = 7 then 1 else 0) = B s 2 := by
    intro s
    obtain ⟨h0, h1, h2⟩ := h.bits s
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [patId, h0, h1, h2]
  have p01 : ∀ s, (if patId B s = 3 then 1 else 0) + (if patId B s = 7 then 1 else 0) =
      B s 0 * B s 1 := by
    intro s
    obtain ⟨h0, h1, h2⟩ := h.bits s
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [patId, h0, h1, h2]
  have p02 : ∀ s, (if patId B s = 5 then 1 else 0) + (if patId B s = 7 then 1 else 0) =
      B s 0 * B s 2 := by
    intro s
    obtain ⟨h0, h1, h2⟩ := h.bits s
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [patId, h0, h1, h2]
  have p12 : ∀ s, (if patId B s = 6 then 1 else 0) + (if patId B s = 7 then 1 else 0) =
      B s 1 * B s 2 := by
    intro s
    obtain ⟨h0, h1, h2⟩ := h.bits s
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [patId, h0, h1, h2]
  have pall : ∀ s, (if patId B s = 0 then 1 else 0) + (if patId B s = 1 then 1 else 0) +
      (if patId B s = 2 then 1 else 0) + (if patId B s = 3 then 1 else 0) +
      (if patId B s = 4 then 1 else 0) + (if patId B s = 5 then 1 else 0) +
      (if patId B s = 6 then 1 else 0) + (if patId B s = 7 then 1 else 0) = 1 := by
    intro s
    obtain ⟨h0, h1, h2⟩ := h.bits s
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [patId, h0, h1, h2]
  have s0 := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 10))) rfl fun s _ => p0 s
  have s1 := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 10))) rfl fun s _ => p1 s
  have s2 := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 10))) rfl fun s _ => p2 s
  have s01 := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 10))) rfl fun s _ => p01 s
  have s02 := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 10))) rfl fun s _ => p02 s
  have s12 := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 10))) rfl fun s _ => p12 s
  have sall := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 10))) rfl fun s _ => pall s
  simp only [Finset.sum_add_distrib, sum_ind] at s0 s1 s2 s01 s02 s12 sall
  rw [h.col 0] at s0
  rw [h.col 1] at s1
  rw [h.col 2] at s2
  rw [h.pair 0 1 (by decide)] at s01
  rw [h.pair 0 2 (by decide)] at s02
  rw [h.pair 1 2 (by decide)] at s12
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at sall
  refine ⟨by omega, fun Q hQ => ?_⟩
  unfold patCount
  interval_cases Q <;> simp <;> omega

theorem card_lt_eq_sum {N : ℕ} (f : Fin N → ℕ) (t : ℕ) :
    (Finset.univ.filter fun s => f s < t).card =
      ∑ t' ∈ Finset.range t, (Finset.univ.filter fun s => f s = t').card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hu : (Finset.univ.filter fun s => f s < t + 1) =
        (Finset.univ.filter fun s => f s < t) ∪ (Finset.univ.filter fun s => f s = t) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [hu, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter.mpr fun s _ h1 h2 => by omega

theorem OrbitData.same_pat (h : OrbitData R B) (s t : Fin 10) (hne : s ≠ t)
    (hp : patId B s = patId B t) (hm : 1 ≤ mOf B s) : R s s = 0 := by
  obtain ⟨a0, a1, a2⟩ := h.bits s
  obtain ⟨b0, b1, b2⟩ := h.bits t
  have e0 : B t 0 = B s 0 := by
    unfold patId at hp
    omega
  have e1 : B t 1 = B s 1 := by
    unfold patId at hp
    omega
  have e2 : B t 2 = B s 2 := by
    unfold patId at hp
    omega
  have hst : gram1 R B s t ≠ 0 := by
    rw [gram1_apply]
    simp only [Um, hne, ↓reduceIte, e0, e1, e2]
    unfold mOf at hm
    have hR : (0 : ℤ) ≤ (R s t : ℤ) := Int.natCast_nonneg _
    rcases a0 with a0 | a0 <;> rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;>
      simp only [a0, a1, a2] at hm ⊢ <;> push_cast <;> omega
  have hss : gram1 R B s s ≠ 0 := by
    intro h0
    apply hst
    have h1 := zero_row (gram1 R B) 126 h.gram1_symm h.gram1_mul s h0 t
    rw [h.gram1_symm.apply s t] at h1
    exact h1
  rw [h.gram1_diag] at hss
  obtain ⟨hd, hd2⟩ := h.diag_mem s
  have hmv : mOf B s = 1 ∨ mOf B s = 2 ∨ mOf B s = 3 := by
    unfold mOf at hm ⊢
    omega
  rcases hmv with hmv | hmv | hmv
  · rw [hmv] at hss
    rcases hd with hd | hd
    · exact hd
    · rw [hd] at hss
      norm_num at hss
  · exact hd2 hmv
  · rw [hmv] at hss
    rcases hd with hd | hd
    · exact hd
    · rw [hd] at hss
      norm_num at hss

theorem OrbitData.trace_ne_sixteen (h : OrbitData R B) : ∑ s, R s s ≠ 16 := by
  intro htr
  have hpt : ∀ s, R s s + 2 * (if R s s = 0 then 1 else 0) = 2 := fun s => by
    rcases (h.diag_mem s).1 with e | e <;> simp [e]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 10))) rfl fun s _ => hpt s
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, htr] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have hZ : (Finset.univ.filter fun s => R s s = 0).card = 2 := by omega
  obtain ⟨hτ, hcnt⟩ := h.pat_counts
  have h3 : cnt B 3 = 2 - cnt B 7 := by simpa [patCount] using hcnt 3 (by norm_num)
  have h5 : cnt B 5 = 2 - cnt B 7 := by simpa [patCount] using hcnt 5 (by norm_num)
  have h6 : cnt B 6 = 2 - cnt B 7 := by simpa [patCount] using hcnt 6 (by norm_num)
  have h1 : cnt B 1 = cnt B 7 := by simpa [patCount] using hcnt 1 (by norm_num)
  by_cases hτ2 : cnt B 7 = 2
  · have hsub : (Finset.univ.filter fun s => patId B s = 7) ∪
        (Finset.univ.filter fun s => patId B s = 1) ⊆
        Finset.univ.filter fun s => R s s = 0 := by
      intro s hs
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hs
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ s, ?_⟩
      obtain ⟨b0, b1, b2⟩ := h.bits s
      rcases hs with ⟨-, hs⟩ | ⟨-, hs⟩
      · have hc7 : 1 < (Finset.univ.filter fun s => patId B s = 7).card := by
          change 1 < cnt B 7
          omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc7
        rw [Finset.mem_filter] at hx hy
        have hms : 1 ≤ mOf B s := by
          unfold patId at hs
          unfold mOf
          omega
        by_cases hsx : s = x
        · exact h.same_pat s y (hsx ▸ hxy) (hs.trans hy.2.symm) hms
        · exact h.same_pat s x hsx (hs.trans hx.2.symm) hms
      · have hc1 : 1 < (Finset.univ.filter fun s => patId B s = 1).card := by
          change 1 < cnt B 1
          omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc1
        rw [Finset.mem_filter] at hx hy
        have hms : 1 ≤ mOf B s := by
          unfold patId at hs
          unfold mOf
          omega
        by_cases hsx : s = x
        · exact h.same_pat s y (hsx ▸ hxy) (hs.trans hy.2.symm) hms
        · exact h.same_pat s x hsx (hs.trans hx.2.symm) hms
    have hdisj : Disjoint (Finset.univ.filter fun s => patId B s = 7)
        (Finset.univ.filter fun s => patId B s = 1) :=
      Finset.disjoint_filter.mpr fun s _ h1 h2 => by omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hZ] at hcard
    change cnt B 7 + cnt B 1 ≤ 2 at hcard
    omega
  · have hsub : (Finset.univ.filter fun s => patId B s = 3) ∪
        ((Finset.univ.filter fun s => patId B s = 5) ∪
          (Finset.univ.filter fun s => patId B s = 6)) ⊆
        Finset.univ.filter fun s => R s s = 0 := by
      intro s hs
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      obtain ⟨b0, b1, b2⟩ := h.bits s
      refine (h.diag_mem s).2 ?_
      unfold patId at hs
      unfold mOf
      omega
    have hd1 : Disjoint (Finset.univ.filter fun s => patId B s = 5)
        (Finset.univ.filter fun s => patId B s = 6) :=
      Finset.disjoint_filter.mpr fun s _ h1 h2 => by omega
    have hd2 : Disjoint (Finset.univ.filter fun s => patId B s = 3)
        ((Finset.univ.filter fun s => patId B s = 5) ∪
          (Finset.univ.filter fun s => patId B s = 6)) := by
      rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_filter.mpr fun s _ h1 h2 => by omega,
        Finset.disjoint_filter.mpr fun s _ h1 h2 => by omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hZ] at hcard
    change cnt B 3 + (cnt B 5 + cnt B 6) ≤ 2 at hcard
    omega

theorem OrbitData.le_five (h : OrbitData R B) (s t : Fin 10) : R s t ≤ 5 := by
  have hq := h.quad s s
  simp only [↓reduceIte] at hq
  have hle : R s t * R s t ≤ ∑ k, R s k * R s k :=
    Finset.single_le_sum (f := fun k => R s k * R s k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)
  by_contra hcon
  have h6 : 6 ≤ R s t := by omega
  have h36 := Nat.mul_le_mul h6 h6
  omega

theorem OrbitData.bitL_typeId (h : OrbitData R B) (s : Fin 10) :
    bitL (typeId R B s) 0 = (B s 0 : ℤ) ∧ bitL (typeId R B s) 1 = (B s 1 : ℤ) ∧
      bitL (typeId R B s) 2 = (B s 2 : ℤ) ∧ typeId R B s % 2 = R s s / 2 ∧
      typeId R B s < 16 := by
  obtain ⟨h0, h1, h2⟩ := h.bits s
  rcases (h.diag_mem s).1 with hd | hd <;> rcases h0 with h0 | h0 <;>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    norm_num [bitL, typeId, patId, hd, h0, h1, h2]

theorem OrbitData.gram2_eq (h : OrbitData R B) (s t : Fin 10) :
    gram2 R B s t = offL (typeId R B s) (typeId R B t) + (if s = t then 108 else 0) -
      36 * (R s t : ℤ) := by
  obtain ⟨a0, a1, a2, -, -⟩ := h.bitL_typeId s
  obtain ⟨b0, b1, b2, -, -⟩ := h.bitL_typeId t
  rw [gram2_apply]
  simp only [offL, cL, sL, dL, uL, a0, a1, a2, b0, b1, b2, Um]
  split_ifs <;> ring

theorem unique_two (htr : ∑ s, R s s = 2) (a₀ : Fin 10)
    (ha : R a₀ a₀ = 2) (s : Fin 10) (hs : s ≠ a₀) : R s s = 0 := by
  have h1 := Finset.add_sum_erase Finset.univ (fun s => R s s) (Finset.mem_univ a₀)
  rw [htr, ha] at h1
  have h2 : ∑ x ∈ Finset.univ.erase a₀, R x x = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp h2) s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)

theorem OrbitData.type_counts (h : OrbitData R B) (htr : ∑ s, R s s = 2) (a₀ : Fin 10)
    (ha : R a₀ a₀ = 2) (t : ℕ) (ht : t < 16) :
    (Finset.univ.filter fun s => typeId R B s = t).card =
      cntL (cnt B 7) (patId B a₀) t := by
  obtain ⟨-, hcnt⟩ := h.pat_counts
  unfold cntL
  by_cases hodd : t % 2 = 1
  · rw [ite_eq_left hodd]
    by_cases hP : t / 2 = patId B a₀
    · rw [ite_eq_left hP]
      have hset : (Finset.univ.filter fun s => typeId R B s = t) = {a₀} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hs
          by_contra hne
          have h0 := unique_two htr a₀ ha s hne
          unfold typeId at hs
          omega
        · rintro rfl
          unfold typeId
          omega
      rw [hset, Finset.card_singleton]
    · rw [ite_eq_right hP, Finset.card_eq_zero]
      refine Finset.filter_eq_empty_iff.mpr fun s _ hs => ?_
      by_cases hne : s = a₀
      · subst hne
        unfold typeId at hs
        omega
      · have h0 := unique_two htr a₀ ha s hne
        unfold typeId at hs
        omega
  · rw [ite_eq_right hodd]
    have hset : (Finset.univ.filter fun s => typeId R B s = t) =
        (Finset.univ.filter fun s => patId B s = t / 2).erase a₀ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro hs
        have hne : s ≠ a₀ := by
          rintro rfl
          unfold typeId at hs
          omega
        have h0 := unique_two htr a₀ ha s hne
        refine ⟨hne, ?_⟩
        unfold typeId at hs
        omega
      · rintro ⟨hne, hp⟩
        have h0 := unique_two htr a₀ ha s hne
        unfold typeId
        omega
    rw [hset, ← hcnt (t / 2) (by omega)]
    by_cases hP : t / 2 = patId B a₀
    · rw [ite_eq_left hP, Finset.card_erase_of_mem (by simp [hP])]
      rfl
    · rw [ite_eq_right hP, Nat.sub_zero, Finset.erase_eq_of_notMem (by simp [Ne.symm hP])]
      rfl

theorem OrbitData.line_pattern (h : OrbitData R B) (τ P : ℕ)
    (hsearch : dfs (specL τ P) 10 0 init = false) (htr : ∑ s, R s s = 2)
    (hτ : cnt B 7 = τ) (a₀ : Fin 10) (ha : R a₀ a₀ = 2) (hP : patId B a₀ = P)
    (hmono : ∀ j, j < 10 → ∀ i, i ≤ j → (specL τ P).typ i ≤ (specL τ P).typ j)
    (hB : ∀ i, i < 10 → (specL τ P).typ i < 16)
    (hc : ∀ t, t < 16 → (Finset.univ.filter fun i : Fin 10 => (specL τ P).typ i < t).card =
      ∑ t' ∈ Finset.range t, cntL τ P t') : False := by
  have htrace : (gram2 R B).trace = 4 * 252 := by
    have hz : ∑ s, (R s s : ℤ) = 2 := by exact_mod_cast htr
    rw [h.gram2_trace, hz]
    norm_num
  obtain ⟨G, hG⟩ := exists_model (N := 10) (specL τ P) rfl (gram2 R B) (typeId R B) 16
    (by
      change (0 : ℤ) < 252
      norm_num)
    h.gram2_symm h.gram2_mul htrace
    (fun s => by
      obtain ⟨-, -, -, hmod, -⟩ := h.bitL_typeId s
      rw [h.gram2_eq]
      change _ = offL (typeId R B s) (typeId R B s) + 108 -
        72 * ((typeId R B s % 2 : ℕ) : ℤ)
      rw [hmod]
      rcases (h.diag_mem s).1 with hd | hd <;> simp [hd])
    (fun s t hst => by
      change gram2 R B s t ∈ (List.range 6).map fun r : ℕ =>
        offL (typeId R B s) (typeId R B t) - 36 * (r : ℤ)
      rw [List.mem_map]
      refine ⟨R s t, List.mem_range.mpr ?_, ?_⟩
      · have := h.le_five s t
        omega
      · rw [h.gram2_eq]
        simp only [hst, ↓reduceIte]
        ring)
    h.gram2_sum
    (fun t => by
      refine Finset.sum_eq_zero fun s _ => ?_
      change (0 : ℤ) * _ = 0
      rw [zero_mul])
    hmono
    (fun s => (h.bitL_typeId s).2.2.2.2)
    hB
    (fun t ht => by
      rw [card_lt_eq_sum, hc t ht]
      refine Finset.sum_congr rfl fun t' ht' => ?_
      have ht'' := Finset.mem_range.mp ht'
      rw [h.type_counts htr a₀ ha t' (by omega), hτ, hP])
    (fun τ' τ'' v hlt => ite_eq_right hlt)
    (fun u _ hl => by
      change (99 : ℕ) < u at hl
      omega)
    (fun hl => by
      change (99 : ℕ) < 10 at hl
      omega)
  exact not_model _ hsearch G hG

def okPair (τ P : ℕ) : Prop :=
  (τ = 0 ∧ P = 0) ∨ ((τ = 1 ∨ τ = 2) ∧ (P = 0 ∨ P = 1 ∨ P = 2 ∨ P = 4 ∨ P = 7))

instance (τ P : ℕ) : Decidable (okPair τ P) := by
  unfold okPair
  infer_instance

theorem line_false
    (hsearch : ∀ τ P, okPair τ P → dfs (specL τ P) 10 0 init = false)
    (h : OrbitData R B) : False := by
  rcases h.trace_mem with htr | htr
  · obtain ⟨a₀, ha⟩ : ∃ a₀, R a₀ a₀ = 2 := by
      by_contra hcon
      push Not at hcon
      have h0 : ∑ s, R s s = 0 := Finset.sum_eq_zero fun s _ => by
        rcases (h.diag_mem s).1 with e | e
        · exact e
        · exact absurd e (hcon s)
      omega
    obtain ⟨hτ, hcnt⟩ := h.pat_counts
    obtain ⟨b0, b1, b2⟩ := h.bits a₀
    have hm2 : mOf B a₀ ≠ 2 := fun hm => by
      have := (h.diag_mem a₀).2 hm
      omega
    have hpos : 1 ≤ cnt B (patId B a₀) := Finset.card_pos.mpr ⟨a₀, by simp⟩
    obtain ⟨P, hPe⟩ : ∃ P, patId B a₀ = P := ⟨_, rfl⟩
    obtain ⟨τ, hτe⟩ : ∃ τ, cnt B 7 = τ := ⟨_, rfl⟩
    have hP8 : P < 8 := by
      rw [← hPe]
      unfold patId
      omega
    have hpc := hcnt P hP8
    rw [hPe] at hpos
    rw [hτe] at hτ hpc
    have hmP : P ≠ 3 ∧ P ≠ 5 ∧ P ≠ 6 := by
      rw [← hPe]
      unfold patId
      unfold mOf at hm2
      omega
    have hok : okPair τ P := by
      unfold okPair
      unfold patCount at hpc
      interval_cases τ <;> interval_cases P <;> simp_all
    have hτ3 : τ < 3 := by omega
    interval_cases τ <;> interval_cases P <;>
      first
      | exact h.line_pattern _ _ (hsearch _ _ hok) htr hτe a₀ ha hPe (by decide) (by decide)
          (by decide)
      | exact absurd hok (by decide)
  · exact h.trace_ne_sixteen htr

end Counting

end LineGram

end Conway99
