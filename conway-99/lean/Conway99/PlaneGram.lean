module

public import Conway99.GramSort
public import Conway99.NineGram
public import Conway99.PlaneOrbits
public import Conway99.PlaneSpec

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace PlaneGram

open GramSearch NineGram Matrix

structure OrbitData (R : Fin 11 → Fin 11 → ℕ) : Prop where
  symm : ∀ s t, R s t = R t s
  row : ∀ s, ∑ t, R s t = 14
  quad : ∀ s t, ∑ k, R s k * R t k + R s t = if s = t then 30 else 18
  even : ∀ s, Even (R s s)
  lower : 16 ≤ ∑ s, R s s
  mod : (∑ s, R s s) % 7 = 2

section Products

variable {R : Fin 11 → Fin 11 → ℕ}

theorem OrbitData.RR (h : OrbitData R) :
    Rm R * Rm R = (12 : ℤ) • (1 : Matrix (Fin 11) (Fin 11) ℤ) + (18 : ℤ) • Jm - Rm R := by
  ext s t
  have hq : (∑ k, (R s k : ℤ) * (R t k : ℤ)) + (R s t : ℤ) = if s = t then 30 else 18 := by
    have := h.quad s t
    split_ifs at this ⊢ <;> exact_mod_cast this
  have hs : ∀ k, (R s k : ℤ) * (R k t : ℤ) = (R s k : ℤ) * (R t k : ℤ) := fun k => by
    rw [h.symm k t]
  simp only [Matrix.mul_apply, Rm, Jm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun k _ => hs k]
  split_ifs at hq ⊢ <;> linarith

theorem OrbitData.row_int (h : OrbitData R) (t : Fin 11) : ∑ s, (R t s : ℤ) = 14 := by
  have := h.row t
  exact_mod_cast this

theorem OrbitData.RJ (h : OrbitData R) : Rm R * Jm = (14 : ℤ) • Jm := by
  ext s t
  simp only [Matrix.mul_apply, Rm, Jm, mul_one, Matrix.smul_apply, smul_eq_mul]
  exact h.row_int s

theorem OrbitData.JR (h : OrbitData R) : Jm * Rm R = (14 : ℤ) • Jm := by
  ext s t
  simp only [Matrix.mul_apply, Rm, Jm, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul]
  have := h.row_int t
  rw [Finset.sum_congr rfl fun k _ => by rw [h.symm t k]] at this
  exact this

theorem OrbitData.gram_mul (h : OrbitData R) : gram R * gram R = (7 : ℤ) • gram R := by
  unfold gram
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
    Matrix.mul_one, h.RR, h.RJ, h.JR, JJ]
  module

theorem OrbitData.gram_symm (h : OrbitData R) : (gram R).IsSymm := by
  refine Matrix.IsSymm.ext fun s t => ?_
  rw [gram_apply, gram_apply, h.symm t s]
  simp only [eq_comm]

theorem OrbitData.gram_sum (h : OrbitData R) (t : Fin 11) : ∑ s, gram R s t = 0 := by
  have e : ∀ s, gram R s t = (if s = t then 3 else 0) + (1 - (R t s : ℤ)) := fun s => by
    rw [gram_apply, h.symm s t]
    ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    h.row_int]
  simp

theorem OrbitData.row_sq (h : OrbitData R) (s : Fin 11) :
    ∑ t, gram R s t * gram R s t = 7 * gram R s s := by
  have h1 := congrFun (congrFun h.gram_mul s) s
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h.gram_symm.apply t s]

theorem OrbitData.diag_le (h : OrbitData R) (s : Fin 11) : R s s ≤ 4 := by
  have h1 := h.row_sq s
  have h2 : 0 ≤ ∑ t, gram R s t * gram R s t :=
    Finset.sum_nonneg fun t _ => mul_self_nonneg _
  rw [h1, gram_apply] at h2
  simp only [↓reduceIte] at h2
  omega

theorem OrbitData.diag_mem (h : OrbitData R) (s : Fin 11) :
    R s s = 0 ∨ R s s = 2 ∨ R s s = 4 := by
  obtain ⟨k, hk⟩ := h.even s
  have := h.diag_le s
  omega

theorem OrbitData.le_five (h : OrbitData R) (s t : Fin 11) : R s t ≤ 5 := by
  have hq := h.quad s s
  simp only [↓reduceIte] at hq
  have hle : R s t * R s t ≤ ∑ k, R s k * R s k :=
    Finset.single_le_sum (f := fun k => R s k * R s k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)
  nlinarith

theorem OrbitData.trace_mem (h : OrbitData R) :
    ∑ s, R s s = 16 ∨ ∑ s, R s s = 30 ∨ ∑ s, R s s = 44 := by
  have hup : ∑ s, R s s ≤ ∑ _s : Fin 11, 4 := Finset.sum_le_sum fun s _ => h.diag_le s
  have hev : Even (∑ s, R s s) := Finset.even_sum _ fun s _ => h.even s
  obtain ⟨k, hk⟩ := hev
  have hlow := h.lower
  have hmod := h.mod
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hup
  omega

theorem gram_trace (R : Fin 11 → Fin 11 → ℕ) : (gram R).trace = 44 - ∑ s, (R s s : ℤ) := by
  have e : ∀ s, gram R s s = 4 - (R s s : ℤ) := fun s => by
    rw [gram_apply]
    simp only [↓reduceIte]
    ring
  change ∑ s, gram R s s = _
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib]
  simp

def τP (R : Fin 11 → Fin 11 → ℕ) (s : Fin 11) : ℕ :=
  if R s s = 4 then 0 else if R s s = 0 then 1 else 2

theorem OrbitData.counts (h : OrbitData R) (htr : ∑ s, R s s = 16) (z : ℕ)
    (hz : (Finset.univ.filter fun s => R s s = 4).card = z) :
    (Finset.univ.filter fun s => τP R s < 1).card = z ∧
      (Finset.univ.filter fun s => τP R s < 2).card = z + (3 + z) ∧ z ≤ 4 := by
  have e1 : ∀ s, R s s = 4 * (if R s s = 4 then 1 else 0) + 2 * (if R s s = 2 then 1 else 0) :=
    fun s => by rcases h.diag_mem s with hd | hd | hd <;> simp [hd]
  have e2 : ∀ s, (if R s s = 4 then 1 else 0) + (if R s s = 2 then 1 else 0) +
      (if R s s = 0 then 1 else 0) = 1 :=
    fun s => by rcases h.diag_mem s with hd | hd | hd <;> simp [hd]
  have e3 : ∀ s, (if τP R s < 2 then 1 else 0) =
      (if R s s = 4 then 1 else 0) + (if R s s = 0 then 1 else 0) :=
    fun s => by rcases h.diag_mem s with hd | hd | hd <;> simp [τP, hd]
  have s1 := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => e1 s
  have s2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => e2 s
  have s3 := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => e3 s
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.card_filter,
    ← Finset.card_filter, htr, hz] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter,
    ← Finset.card_filter, ← Finset.card_filter, hz] at s2
  rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter,
    ← Finset.card_filter, hz] at s3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s2
  have hN1 : (Finset.univ.filter fun s => τP R s < 1).card = z := by
    rw [← hz]
    refine congrArg Finset.card (Finset.filter_congr fun s _ => ?_)
    rcases h.diag_mem s with hd | hd | hd <;> simp [τP, hd]
  exact ⟨hN1, by omega, by omega⟩

theorem plane_pattern (z : ℕ) (hsearch : dfs (specP z (3 + z)) 11 0 init = false)
    (h : OrbitData R) (htr : ∑ s, R s s = 16)
    (hz : (Finset.univ.filter fun s => R s s = 4).card = z)
    (hmono : ∀ j, j < 11 → ∀ i, i ≤ j → typP z (3 + z) i ≤ typP z (3 + z) j)
    (hB : ∀ i, i < 11 → typP z (3 + z) i < 3)
    (hc : ∀ τ, τ < 3 → (Finset.univ.filter fun i : Fin 11 => typP z (3 + z) i < τ).card =
      [0, z, z + (3 + z)].getD τ 0) : False := by
  obtain ⟨hN1, hN2, -⟩ := h.counts htr z hz
  have htrace : (gram R).trace = 4 * 7 := by
    have hz' : ∑ s, (R s s : ℤ) = 16 := by exact_mod_cast htr
    rw [gram_trace, hz']
    norm_num
  obtain ⟨G, hG⟩ := exists_model (N := 11) (specP z (3 + z)) rfl (gram R) (τP R) 3
    (by
      change (0 : ℤ) < 7
      norm_num)
    h.gram_symm h.gram_mul htrace
    (fun s => by
      rw [gram_apply]
      rcases h.diag_mem s with hd | hd | hd <;> simp [specP, τP, hd])
    (fun s t hst => by
      change gram R s t ∈ (List.range 6).map fun r : ℕ => 1 - (r : ℤ)
      rw [List.mem_map]
      refine ⟨R s t, List.mem_range.mpr ?_, ?_⟩
      · have := h.le_five s t
        omega
      · rw [gram_apply]
        simp only [hst, ↓reduceIte]
        ring)
    h.gram_sum
    (fun t => by
      refine Finset.sum_eq_zero fun s _ => ?_
      change (0 : ℤ) * _ = 0
      rw [zero_mul])
    hmono
    (fun s => by
      unfold τP
      split_ifs <;> omega)
    hB
    (fun τ hτ => by
      refine Eq.trans ?_ (hc τ hτ).symm
      interval_cases τ
      · simp
      · exact hN1
      · exact hN2)
    (fun τ τ' v hlt => ite_eq_right hlt)
    (fun u _ hl => by
      change (99 : ℕ) < u at hl
      omega)
    (fun hl => by
      change (99 : ℕ) < 11 at hl
      omega)
  exact not_model _ hsearch G hG

theorem rank_four_false (hs9 : dfs spec9 11 0 init = false)
    (hsearch : ∀ z, 1 ≤ z → z ≤ 4 → dfs (specP z (3 + z)) 11 0 init = false)
    (h : OrbitData R) (htr : ∑ s, R s s = 16) : False := by
  obtain ⟨z, hz⟩ : ∃ z, (Finset.univ.filter fun s => R s s = 4).card = z := ⟨_, rfl⟩
  obtain ⟨-, -, hz4⟩ := h.counts htr z hz
  by_cases hz0 : z = 0
  · subst hz0
    have hno : ∀ s, R s s ≠ 4 := fun s hs => by
      have hmem : s ∈ Finset.univ.filter fun s => R s s = 4 := by simp [hs]
      rw [Finset.card_eq_zero.mp hz] at hmem
      exact absurd hmem (Finset.notMem_empty s)
    refine NineGram.nine_false hs9 ⟨h.symm, h.row, h.quad, fun s => ?_, htr⟩
    rcases h.diag_mem s with hd | hd | hd
    · exact Or.inl hd
    · exact Or.inr hd
    · exact absurd hd (hno s)
  · have hz1 : 1 ≤ z := Nat.pos_of_ne_zero hz0
    interval_cases z <;>
      exact plane_pattern _ (hsearch _ (by norm_num) (by norm_num)) h htr hz (by decide)
        (by decide) (by decide)

theorem count_two (T : Finset (Fin 11)) (f : Fin 11 → ℤ) (hlo : ∀ t ∈ T, -2 ≤ f t)
    (hhi : ∀ t ∈ T, f t ≤ 1) (hsum : ∑ t ∈ T, f t = -2) (hsq : ∑ t ∈ T, f t * f t = 10)
    (hnz : (T.filter fun t => f t ≠ 0).card ≤ 6) :
    2 ≤ (T.filter fun t => f t = -2).card := by
  have hval : ∀ t ∈ T, f t = -2 ∨ f t = -1 ∨ f t = 0 ∨ f t = 1 := fun t ht => by
    have := hlo t ht
    have := hhi t ht
    omega
  have e1 : ∀ t ∈ T, f t * f t + f t =
      2 * (if f t = 1 then (1 : ℤ) else 0) + 2 * (if f t = -2 then (1 : ℤ) else 0) :=
    fun t ht => by rcases hval t ht with h | h | h | h <;> simp [h]
  have e2 : ∀ t ∈ T, f t * f t - f t =
      2 * (if f t = -1 then (1 : ℤ) else 0) + 6 * (if f t = -2 then (1 : ℤ) else 0) :=
    fun t ht => by rcases hval t ht with h | h | h | h <;> simp [h]
  have e3 : ∀ t ∈ T, (if f t ≠ 0 then (1 : ℤ) else 0) =
      (if f t = 1 then (1 : ℤ) else 0) + (if f t = -1 then (1 : ℤ) else 0) +
        (if f t = -2 then (1 : ℤ) else 0) :=
    fun t ht => by rcases hval t ht with h | h | h | h <;> simp [h]
  have s1 := Finset.sum_congr rfl e1
  have s2 := Finset.sum_congr rfl e2
  have s3 := Finset.sum_congr rfl e3
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole, hsq, hsum] at s1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole, hsq, hsum] at s2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
    Finset.sum_boole, Finset.sum_boole] at s3
  have hnz' : ((T.filter fun t => f t ≠ 0).card : ℤ) ≤ 6 := by exact_mod_cast hnz
  omega

theorem count_four (T : Finset (Fin 11)) (f : Fin 11 → ℤ) (hlo : ∀ t ∈ T, -3 ≤ f t)
    (hhi : ∀ t ∈ T, f t ≤ 1) (hsum : ∑ t ∈ T, f t = -4) (hsq : ∑ t ∈ T, f t * f t = 12)
    (hd : 1 ≤ (T.filter fun t => f t = -2).card) :
    6 ≤ (T.filter fun t => f t ≠ 0).card := by
  have hval : ∀ t ∈ T, f t = -3 ∨ f t = -2 ∨ f t = -1 ∨ f t = 0 ∨ f t = 1 := fun t ht => by
    have := hlo t ht
    have := hhi t ht
    omega
  have e1 : ∀ t ∈ T, f t * f t + f t =
      2 * (if f t = 1 then (1 : ℤ) else 0) + 2 * (if f t = -2 then (1 : ℤ) else 0) +
        6 * (if f t = -3 then (1 : ℤ) else 0) :=
    fun t ht => by rcases hval t ht with h | h | h | h | h <;> simp [h]
  have e2 : ∀ t ∈ T, f t * f t - f t =
      2 * (if f t = -1 then (1 : ℤ) else 0) + 6 * (if f t = -2 then (1 : ℤ) else 0) +
        12 * (if f t = -3 then (1 : ℤ) else 0) :=
    fun t ht => by rcases hval t ht with h | h | h | h | h <;> simp [h]
  have e3 : ∀ t ∈ T, (if f t ≠ 0 then (1 : ℤ) else 0) =
      (if f t = 1 then (1 : ℤ) else 0) + (if f t = -1 then (1 : ℤ) else 0) +
        (if f t = -2 then (1 : ℤ) else 0) + (if f t = -3 then (1 : ℤ) else 0) :=
    fun t ht => by rcases hval t ht with h | h | h | h | h <;> simp [h]
  have s1 := Finset.sum_congr rfl e1
  have s2 := Finset.sum_congr rfl e2
  have s3 := Finset.sum_congr rfl e3
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, Finset.sum_boole,
    hsq, hsum] at s1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, Finset.sum_boole,
    hsq, hsum] at s2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_boole, Finset.sum_boole, Finset.sum_boole, Finset.sum_boole] at s3
  have hd' : (1 : ℤ) ≤ ((T.filter fun t => f t = -2).card : ℤ) := by exact_mod_cast hd
  have h6 : (6 : ℤ) ≤ ((T.filter fun t => f t ≠ 0).card : ℤ) := by omega
  exact_mod_cast h6

theorem gram_le_one (R : Fin 11 → Fin 11 → ℕ) {s t : Fin 11} (hst : s ≠ t) : gram R s t ≤ 1 := by
  rw [gram_apply]
  simp only [hst, ↓reduceIte]
  have : (0 : ℤ) ≤ (R s t : ℤ) := Int.natCast_nonneg _
  omega

theorem OrbitData.gram_row (h : OrbitData R) (s : Fin 11) : ∑ t, gram R s t = 0 := by
  rw [← h.gram_sum s]
  exact Finset.sum_congr rfl fun t _ => (h.gram_symm.apply s t).symm

theorem OrbitData.gram_cs (h : OrbitData R) (s t : Fin 11) :
    gram R s t * gram R s t ≤ gram R s s * gram R t t := by
  have hst : ∑ k, gram R s k * gram R t k = 7 * gram R s t := by
    have h1 := congrFun (congrFun h.gram_mul s) t
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun k _ => by rw [h.gram_symm.apply t k]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => gram R s k)
    (fun k => gram R t k)
  simp only [pow_two] at hcs
  rw [hst, h.row_sq s, h.row_sq t] at hcs
  nlinarith

theorem OrbitData.gram_zero_row (h : OrbitData R) (s t : Fin 11) (ht : gram R t t = 0) :
    gram R s t = 0 := by
  have hcs := h.gram_cs s t
  rw [ht, mul_zero] at hcs
  have := mul_self_nonneg (gram R s t)
  exact mul_self_eq_zero.mp (le_antisymm hcs this)

theorem OrbitData.antipode (h : OrbitData R) (s t : Fin 11) (hs : gram R s s = 2)
    (ht : gram R t t = 2) (hst : gram R s t = -2) (k : Fin 11) :
    gram R k s + gram R k t = 0 := by
  have hmv : ∀ j, (gram R *ᵥ (Pi.single s 1 + Pi.single t 1)) j = gram R j s + gram R j t := by
    intro j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_add, Finset.sum_add_distrib]
  have hx : (Pi.single s 1 + Pi.single t 1 : Fin 11 → ℤ) ⬝ᵥ
      (gram R *ᵥ (Pi.single s 1 + Pi.single t 1)) = 0 := by
    have hts : gram R t s = -2 := by rw [h.gram_symm.apply s t]; exact hst
    simp only [dotProduct, hmv, Pi.add_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hs, ht, hst, hts]
    norm_num
  have hz := mulVec_eq_zero_of_form_eq_zero (gram R) 7 (by norm_num) h.gram_symm h.gram_mul _ hx
  have := congrFun hz k
  rw [hmv] at this
  exact this

theorem OrbitData.four_row_false (h : OrbitData R) (htr : ∑ s, gram R s s = 14)
    (hdv : ∀ s, gram R s s = 0 ∨ gram R s s = 2 ∨ gram R s s = 4) (w t : Fin 11)
    (hw : gram R w w = 4) (hne : t ≠ w) (hwt : gram R w t = -2) : False := by
  have hsum : ∑ u ∈ Finset.univ.erase w, gram R w u = -4 := by
    have := Finset.add_sum_erase Finset.univ (fun u => gram R w u) (Finset.mem_univ w)
    rw [h.gram_row w, hw] at this
    linarith
  have hsq : ∑ u ∈ Finset.univ.erase w, gram R w u * gram R w u = 12 := by
    have := Finset.add_sum_erase Finset.univ (fun u => gram R w u * gram R w u)
      (Finset.mem_univ w)
    rw [h.row_sq w, hw] at this
    linarith
  have hlo : ∀ u ∈ Finset.univ.erase w, -3 ≤ gram R w u := by
    intro u hu
    have hle : gram R w u * gram R w u ≤ ∑ v ∈ Finset.univ.erase w, gram R w v * gram R w v :=
      Finset.single_le_sum (f := fun v => gram R w v * gram R w v)
        (fun v _ => mul_self_nonneg _) hu
    rw [hsq] at hle
    nlinarith
  have hhi : ∀ u ∈ Finset.univ.erase w, gram R w u ≤ 1 := fun u hu =>
    gram_le_one R (Finset.ne_of_mem_erase hu).symm
  have hd : 1 ≤ ((Finset.univ.erase w).filter fun u => gram R w u = -2).card :=
    Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩,
      hwt⟩⟩
  have h6 := count_four _ _ hlo hhi hsum hsq hd
  have hsub : ((Finset.univ.erase w).filter fun u => gram R w u ≠ 0) ⊆
      (Finset.univ.erase w).filter fun u => gram R u u ≠ 0 := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, fun h0 => hu.2 (h.gram_zero_row w u h0)⟩
  have h6' := h6.trans (Finset.card_le_card hsub)
  have hpt : ∀ u ∈ Finset.univ.erase w, 2 * (if gram R u u ≠ 0 then (1 : ℤ) else 0) ≤ gram R u u :=
    fun u _ => by rcases hdv u with a | a | a <;> simp [a]
  have hsumle := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, Finset.sum_boole] at hsumle
  have htot := Finset.add_sum_erase Finset.univ (fun u => gram R u u) (Finset.mem_univ w)
  rw [htr, hw] at htot
  have h6'' : (6 : ℤ) ≤ (((Finset.univ.erase w).filter fun u => gram R u u ≠ 0).card : ℤ) := by
    exact_mod_cast h6'
  linarith

theorem rank_two_false (h : OrbitData R) (htr : ∑ s, R s s = 30) : False := by
  have hdiag : ∀ s, gram R s s = 4 - (R s s : ℤ) := fun s => by
    rw [gram_apply]
    simp only [↓reduceIte]
    ring
  have hdv : ∀ s, gram R s s = 0 ∨ gram R s s = 2 ∨ gram R s s = 4 := fun s => by
    rcases h.diag_mem s with a | a | a <;> rw [hdiag, a] <;> simp
  have htrM : ∑ s, gram R s s = 14 := by
    have hz : ∑ s, (R s s : ℤ) = 30 := by exact_mod_cast htr
    rw [Finset.sum_congr rfl fun s _ => hdiag s, Finset.sum_sub_distrib, hz]
    simp
  have hpt : ∀ u : Fin 11, 2 * (if gram R u u ≠ 0 then (1 : ℤ) else 0) ≤ gram R u u := fun u => by
    rcases hdv u with a | a | a <;> simp [a]
  have hnz7 : ((Finset.univ.filter fun u => gram R u u ≠ 0).card : ℤ) ≤ 7 := by
    have hsumle := Finset.sum_le_sum (s := Finset.univ) fun u _ => hpt u
    rw [← Finset.mul_sum, Finset.sum_boole, htrM] at hsumle
    linarith
  have hex : ∃ s, gram R s s = 2 := by
    by_contra hno
    have e : ∀ s, gram R s s = 4 * (if gram R s s = 4 then (1 : ℤ) else 0) := fun s => by
      rcases hdv s with a | a | a
      · simp [a]
      · exact absurd ⟨s, a⟩ hno
      · simp [a]
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => e s
    rw [htrM, ← Finset.mul_sum, Finset.sum_boole] at hs
    omega
  obtain ⟨s, hs2⟩ := hex
  have hsum : ∑ u ∈ Finset.univ.erase s, gram R s u = -2 := by
    have := Finset.add_sum_erase Finset.univ (fun u => gram R s u) (Finset.mem_univ s)
    rw [h.gram_row s, hs2] at this
    linarith
  have hsq : ∑ u ∈ Finset.univ.erase s, gram R s u * gram R s u = 10 := by
    have := Finset.add_sum_erase Finset.univ (fun u => gram R s u * gram R s u)
      (Finset.mem_univ s)
    rw [h.row_sq s, hs2] at this
    linarith
  have hlo : ∀ u ∈ Finset.univ.erase s, -2 ≤ gram R s u := by
    intro u _
    have hcs := h.gram_cs s u
    rw [hs2] at hcs
    rcases hdv u with a | a | a <;> rw [a] at hcs <;> nlinarith
  have hhi : ∀ u ∈ Finset.univ.erase s, gram R s u ≤ 1 := fun u hu =>
    gram_le_one R (Finset.ne_of_mem_erase hu).symm
  have hnz : ((Finset.univ.erase s).filter fun u => gram R s u ≠ 0).card ≤ 6 := by
    have hsub : ((Finset.univ.erase s).filter fun u => gram R s u ≠ 0) ⊆
        (Finset.univ.filter fun u => gram R u u ≠ 0).erase s := by
      intro u hu
      rw [Finset.mem_filter, Finset.mem_erase] at hu
      rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨hu.1.1, Finset.mem_univ u, fun h0 => hu.2 (h.gram_zero_row s u h0)⟩
    have hmem : s ∈ Finset.univ.filter fun u => gram R u u ≠ 0 := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ s, by rw [hs2]; norm_num⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem] at hcard
    have : (Finset.univ.filter fun u => gram R u u ≠ 0).card ≤ 7 := by exact_mod_cast hnz7
    omega
  have h2 := count_two _ _ hlo hhi hsum hsq hnz
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 <
    ((Finset.univ.erase s).filter fun u => gram R s u = -2).card)
  rw [Finset.mem_filter, Finset.mem_erase] at ht₁ ht₂
  have hbig : ∀ t, t ≠ s → gram R s t = -2 → gram R t t = 2 := by
    intro t hts hst
    have hcs := h.gram_cs s t
    rw [hs2, hst] at hcs
    rcases hdv t with a | a | a
    · rw [a] at hcs
      norm_num at hcs
    · exact a
    · exact (h.four_row_false htrM hdv t s a hts.symm (by rw [h.gram_symm.apply s t]; exact hst)).elim
  have ha₁ := hbig t₁ ht₁.1.1 ht₁.2
  have hanti := h.antipode s t₁ hs2 ha₁ ht₁.2 t₂
  have hsym : gram R t₂ s = -2 := by rw [h.gram_symm.apply s t₂]; exact ht₂.2
  have hle := gram_le_one R (s := t₂) (t := t₁) (fun e => hne e.symm)
  linarith

theorem OrbitData.all_one (h : OrbitData R) (htr : ∑ s, R s s = 44) :
    (∀ s, R s s = 4) ∧ ∀ s t, s ≠ t → R s t = 1 := by
  have hd : ∀ s, R s s = 4 := by
    by_contra hne
    push Not at hne
    obtain ⟨s₀, hs₀⟩ := hne
    have hlt : ∑ s, R s s < ∑ _s : Fin 11, 4 :=
      Finset.sum_lt_sum (fun s _ => h.diag_le s)
        ⟨s₀, Finset.mem_univ _, lt_of_le_of_ne (h.diag_le s₀) hs₀⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega
  refine ⟨hd, fun s t hst => ?_⟩
  have ht : gram R t t = 0 := by
    rw [gram_apply, hd t]
    simp
  have h0 := h.gram_zero_row s t ht
  rw [gram_apply] at h0
  simp only [hst, ↓reduceIte, zero_add] at h0
  omega

end Products

section Charts

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem orbitData_of_chart (hG : IsConway99 G) (C : FreeChart G 11 (ZMod 3 × ZMod 3))
    (hfull : C.rest = ∅)
    (hfix : ∀ c : ZMod 3 × ZMod 3, c ≠ 0 → fixedFinset (C.act c) = ∅) :
    OrbitData fun a b => C.R a b where
  symm := C.R_comm
  row := fun s => by
    have h := C.sum_R hG s
    rw [C.restNb_eq_zero hfull, add_zero] at h
    exact h
  quad := fun s t => by
    have h := C.quadratic hG s t
    simp only [C.restCommon_eq_zero hfull, Finset.sum_const_zero, add_zero, Fintype.card_prod,
      ZMod.card] at h
    split_ifs at h ⊢ <;> omega
  even := C.even_R_self
  lower := C.sixteen_le_trace hG hfull hfix
  mod := C.trace_mod hG hfull hfix

theorem free_chart_false (hs9 : dfs spec9 11 0 init = false)
    (hsearch : ∀ z, 1 ≤ z → z ≤ 4 → dfs (specP z (3 + z)) 11 0 init = false)
    (hG : IsConway99 G) (C : FreeChart G 11 (ZMod 3 × ZMod 3)) (hfull : C.rest = ∅)
    (hfix : ∀ c : ZMod 3 × ZMod 3, c ≠ 0 → fixedFinset (C.act c) = ∅) : False := by
  have h := orbitData_of_chart hG C hfull hfix
  rcases h.trace_mem with htr | htr | htr
  · exact rank_four_false hs9 hsearch h htr
  · exact rank_two_false h htr
  · obtain ⟨hd, hoff⟩ := h.all_one htr
    exact C.clique_false hG hfull hd hoff

theorem exists_fixed_of_search (hs9 : dfs spec9 11 0 init = false)
    (hsearch : ∀ z, 1 ≤ z → z ≤ 4 → dfs (specP z (3 + z)) 11 0 init = false)
    (hG : IsConway99 G) (α β : SimpleGraph.Aut G) (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1)
    (hcomm : Commute α β) :
    ∃ c : ZMod 3 × ZMod 3, c ≠ 0 ∧ ∃ v, planeAct α β c v = v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, C, hC, hrest⟩ := exists_freeChart_plane α β hα hβ hcomm
  have hfull : C.rest = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
    obtain ⟨c, hc, hcv⟩ := (hrest v).mp hv
    exact hcon c hc v hcv
  have hn := C.plane_card hG hfull
  subst hn
  refine free_chart_false hs9 hsearch hG C hfull fun c hc => ?_
  rw [hC]
  exact Finset.eq_empty_of_forall_notMem fun v hv => hcon c hc v (Finset.mem_filter.mp hv).2

end Charts

end PlaneGram

end Conway99
