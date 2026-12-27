module

public import Conway99.OrbitSearch

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

namespace OrbitSearch

def encL : List ℕ → ℕ
  | [] => 0
  | v :: l => v + 256 * encL l

def sqSum : List ℕ → ℕ
  | [] => 0
  | v :: l => v * v + sqSum l

def look3Check : Bool :=
  (List.range 6).all fun a => (List.range 6).all fun b => (List.range 6).all fun c =>
    !(Nat.ble (a + b + c) 14 && Nat.ble (a * a + b * b + c * c) 34) ||
      (look3 (a + b + c) (a * a + b * b + c * c)).contains (a + 256 * (b + 256 * (c + 256 * 0)))

set_option maxRecDepth 1000000 in
theorem look3Check_eq : look3Check = true := by decide +kernel

theorem look3_complete (a b c : ℕ) (ha : a < 6) (hb : b < 6) (hc : c < 6) (hs : a + b + c ≤ 14)
    (hq : a * a + b * b + c * c ≤ 34) :
    a + 256 * (b + 256 * (c + 256 * 0)) ∈ look3 (a + b + c) (a * a + b * b + c * c) := by
  have h := look3Check_eq
  unfold look3Check at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.mpr hb)
  rw [List.all_eq_true] at h2
  have h3 := h2 c (List.mem_range.mpr hc)
  have hc1 : (Nat.ble (a + b + c) 14 && Nat.ble (a * a + b * b + c * c) 34) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨hs, hq⟩
  rw [hc1] at h3
  simpa using h3

theorem mem_genPiece (g : ℕ → ℕ → List ℕ) (s q v t : ℕ) (hvs : v ≤ s) (hvq : v * v ≤ q)
    (ht : t ∈ g (s - v) (q - v * v)) : v + 256 * t ∈ genPiece g s q v := by
  unfold genPiece
  have hc : (Nat.ble v s && Nat.ble (v * v) q) = true := by
    simp [Nat.ble_eq, hvs, hvq]
  rw [hc, Bool.cond_true]
  exact List.mem_map.mpr ⟨t, ht, rfl⟩

theorem mem_gen : ∀ (k : ℕ) (l : List ℕ) (s q : ℕ), l.length = k + 3 → (∀ v ∈ l, v ≤ 5) →
    l.sum = s → sqSum l = q → s ≤ 14 → q ≤ 34 → encL l ∈ gen k s q := by
  intro k
  induction k with
  | zero =>
    intro l s q hlen hle hs hq hs14 hq34
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
    have ha : a ≤ 5 := hle a (by simp)
    have hb : b ≤ 5 := hle b (by simp)
    have hc : c ≤ 5 := hle c (by simp)
    have hs' : a + b + c = s := by simpa [add_assoc] using hs
    have hq' : a * a + b * b + c * c = q := by simpa [sqSum, add_assoc] using hq
    have h := look3_complete a b c (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hs', hq'] at h
    simpa [gen, encL] using h
  | succ k ih =>
    intro l s q hlen hle hs hq hs14 hq34
    cases l with
    | nil => simp at hlen
    | cons v l' =>
      have hv : v ≤ 5 := hle v (by simp)
      simp only [List.sum_cons] at hs
      simp only [sqSum] at hq
      have hmem := ih l' (s - v) (q - v * v) (by simpa using hlen)
        (fun w hw => hle w (by simp [hw])) (by omega) (by omega) (by omega) (by omega)
      have hp := mem_genPiece (gen k) s q v (encL l') (by omega) (by omega) hmem
      have he : encL (v :: l') = v + 256 * encL l' := rfl
      rw [he]
      simp only [gen, List.mem_append]
      interval_cases v
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))

theorem mem_cands (x : ℕ) (rows : List (ℕ × ℕ)) (l : List ℕ) (r : ℕ) (hx : x ≤ 5)
    (hlen : l.length = 8 - x) (hle : ∀ v ∈ l, v ≤ 5)
    (hs : preSum x rows + diag x + l.sum = 14)
    (hq : preSq x rows + diag x * diag x + diag x + sqSum l = 34)
    (hr : r = preOf x rows + diag x * 256 ^ x + 256 ^ (x + 1) * encL l)
    (hok : okRow x r rows = true) : r ∈ cands x rows := by
  have hgen := mem_gen (5 - x) l (14 - (preSum x rows + diag x))
    (34 - (preSq x rows + diag x * diag x + diag x)) (by omega) hle (by omega) (by omega)
    (by omega) (by omega)
  unfold cands
  have hc : (Nat.ble (preSum x rows + diag x) 14 &&
      Nat.ble (preSq x rows + diag x * diag x + diag x) 34) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq]
    constructor <;> omega
  rw [hc, Bool.cond_true]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨encL l, hgen, hr.symm⟩, hok⟩

theorem dfs_step (f x : ℕ) (rows : List (ℕ × ℕ)) (r : ℕ) (hr : r ∈ cands x rows)
    (h : dfs f (x + 1) (rows ++ [(r, rev9 r)]) = true) : dfs (f + 1) x rows = true := by
  rw [dfs]
  exact List.any_eq_true.mpr ⟨r, hr, h⟩

theorem okRow_cons (x r : ℕ) (ry : ℕ × ℕ) (rs : List (ℕ × ℕ))
    (h1 : r * ry.2 / 256 ^ 8 % 256 + digit ry.1 x = 22) (h2 : okRow x r rs = true) :
    okRow x r (ry :: rs) = true := by
  rw [okRow, Bool.and_eq_true]
  exact ⟨Nat.beq_eq_true_eq _ _ ▸ h1, h2⟩

def enc9 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℕ) : ℕ :=
  d0 + 256 * (d1 + 256 * (d2 + 256 * (d3 + 256 * (d4 + 256 * (d5 + 256 * (d6 + 256 *
    (d7 + 256 * d8)))))))

theorem digit_enc9 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℕ) (h0 : d0 ≤ 5) (h1 : d1 ≤ 5) (h2 : d2 ≤ 5) (h3 : d3 ≤ 5) (h4 : d4 ≤ 5) (h5 : d5 ≤ 5) (h6 : d6 ≤ 5) (h7 : d7 ≤ 5) (h8 : d8 ≤ 5) :
    digit (enc9 d0 d1 d2 d3 d4 d5 d6 d7 d8) 0 = d0 ∧
    digit (enc9 d0 d1 d2 d3 d4 d5 d6 d7 d8) 1 = d1 ∧
    digit (enc9 d0 d1 d2 d3 d4 d5 d6 d7 d8) 2 = d2 ∧
    digit (enc9 d0 d1 d2 d3 d4 d5 d6 d7 d8) 3 = d3 ∧
    digit (enc9 d0 d1 d2 d3 d4 d5 d6 d7 d8) 4 = d4 ∧
    digit (enc9 d0 d1 d2 d3 d4 d5 d6 d7 d8) 5 = d5 ∧
    digit (enc9 d0 d1 d2 d3 d4 d5 d6 d7 d8) 6 = d6 ∧
    digit (enc9 d0 d1 d2 d3 d4 d5 d6 d7 d8) 7 = d7 ∧
    digit (enc9 d0 d1 d2 d3 d4 d5 d6 d7 d8) 8 = d8 := by
  unfold digit enc9
  norm_num
  omega

theorem rev9_enc9 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℕ) (h0 : d0 ≤ 5) (h1 : d1 ≤ 5) (h2 : d2 ≤ 5) (h3 : d3 ≤ 5) (h4 : d4 ≤ 5) (h5 : d5 ≤ 5) (h6 : d6 ≤ 5) (h7 : d7 ≤ 5) (h8 : d8 ≤ 5) :
    rev9 (enc9 d0 d1 d2 d3 d4 d5 d6 d7 d8) = enc9 d8 d7 d6 d5 d4 d3 d2 d1 d0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
    digit_enc9 d0 d1 d2 d3 d4 d5 d6 d7 d8 h0 h1 h2 h3 h4 h5 h6 h7 h8
  unfold rev9
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
  rfl

theorem extract_mid (L D H : ℕ) (hL : L < 18446744073709551616) (hD : D < 256) :
    (L + 18446744073709551616 * D + 4722366482869645213696 * H) / 256 ^ 8 % 256 = D := by
  norm_num
  omega

theorem dot_enc9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ)
    (ha0 : a0 ≤ 5) (ha1 : a1 ≤ 5) (ha2 : a2 ≤ 5) (ha3 : a3 ≤ 5) (ha4 : a4 ≤ 5) (ha5 : a5 ≤ 5) (ha6 : a6 ≤ 5) (ha7 : a7 ≤ 5) (ha8 : a8 ≤ 5)
    (hb0 : b0 ≤ 5) (hb1 : b1 ≤ 5) (hb2 : b2 ≤ 5) (hb3 : b3 ≤ 5) (hb4 : b4 ≤ 5) (hb5 : b5 ≤ 5) (hb6 : b6 ≤ 5) (hb7 : b7 ≤ 5) (hb8 : b8 ≤ 5) :
    enc9 a0 a1 a2 a3 a4 a5 a6 a7 a8 * enc9 b8 b7 b6 b5 b4 b3 b2 b1 b0 / 256 ^ 8 % 256 =
      a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7 + a8 * b8 := by
  have hm : ∀ a b : ℕ, a ≤ 5 → b ≤ 5 → a * b ≤ 25 := fun a b ha hb => Nat.mul_le_mul ha hb
  have m_0_0 := hm a0 b0 ha0 hb0
  have m_0_1 := hm a0 b1 ha0 hb1
  have m_0_2 := hm a0 b2 ha0 hb2
  have m_0_3 := hm a0 b3 ha0 hb3
  have m_0_4 := hm a0 b4 ha0 hb4
  have m_0_5 := hm a0 b5 ha0 hb5
  have m_0_6 := hm a0 b6 ha0 hb6
  have m_0_7 := hm a0 b7 ha0 hb7
  have m_0_8 := hm a0 b8 ha0 hb8
  have m_1_0 := hm a1 b0 ha1 hb0
  have m_1_1 := hm a1 b1 ha1 hb1
  have m_1_2 := hm a1 b2 ha1 hb2
  have m_1_3 := hm a1 b3 ha1 hb3
  have m_1_4 := hm a1 b4 ha1 hb4
  have m_1_5 := hm a1 b5 ha1 hb5
  have m_1_6 := hm a1 b6 ha1 hb6
  have m_1_7 := hm a1 b7 ha1 hb7
  have m_1_8 := hm a1 b8 ha1 hb8
  have m_2_0 := hm a2 b0 ha2 hb0
  have m_2_1 := hm a2 b1 ha2 hb1
  have m_2_2 := hm a2 b2 ha2 hb2
  have m_2_3 := hm a2 b3 ha2 hb3
  have m_2_4 := hm a2 b4 ha2 hb4
  have m_2_5 := hm a2 b5 ha2 hb5
  have m_2_6 := hm a2 b6 ha2 hb6
  have m_2_7 := hm a2 b7 ha2 hb7
  have m_2_8 := hm a2 b8 ha2 hb8
  have m_3_0 := hm a3 b0 ha3 hb0
  have m_3_1 := hm a3 b1 ha3 hb1
  have m_3_2 := hm a3 b2 ha3 hb2
  have m_3_3 := hm a3 b3 ha3 hb3
  have m_3_4 := hm a3 b4 ha3 hb4
  have m_3_5 := hm a3 b5 ha3 hb5
  have m_3_6 := hm a3 b6 ha3 hb6
  have m_3_7 := hm a3 b7 ha3 hb7
  have m_3_8 := hm a3 b8 ha3 hb8
  have m_4_0 := hm a4 b0 ha4 hb0
  have m_4_1 := hm a4 b1 ha4 hb1
  have m_4_2 := hm a4 b2 ha4 hb2
  have m_4_3 := hm a4 b3 ha4 hb3
  have m_4_4 := hm a4 b4 ha4 hb4
  have m_4_5 := hm a4 b5 ha4 hb5
  have m_4_6 := hm a4 b6 ha4 hb6
  have m_4_7 := hm a4 b7 ha4 hb7
  have m_4_8 := hm a4 b8 ha4 hb8
  have m_5_0 := hm a5 b0 ha5 hb0
  have m_5_1 := hm a5 b1 ha5 hb1
  have m_5_2 := hm a5 b2 ha5 hb2
  have m_5_3 := hm a5 b3 ha5 hb3
  have m_5_4 := hm a5 b4 ha5 hb4
  have m_5_5 := hm a5 b5 ha5 hb5
  have m_5_6 := hm a5 b6 ha5 hb6
  have m_5_7 := hm a5 b7 ha5 hb7
  have m_5_8 := hm a5 b8 ha5 hb8
  have m_6_0 := hm a6 b0 ha6 hb0
  have m_6_1 := hm a6 b1 ha6 hb1
  have m_6_2 := hm a6 b2 ha6 hb2
  have m_6_3 := hm a6 b3 ha6 hb3
  have m_6_4 := hm a6 b4 ha6 hb4
  have m_6_5 := hm a6 b5 ha6 hb5
  have m_6_6 := hm a6 b6 ha6 hb6
  have m_6_7 := hm a6 b7 ha6 hb7
  have m_6_8 := hm a6 b8 ha6 hb8
  have m_7_0 := hm a7 b0 ha7 hb0
  have m_7_1 := hm a7 b1 ha7 hb1
  have m_7_2 := hm a7 b2 ha7 hb2
  have m_7_3 := hm a7 b3 ha7 hb3
  have m_7_4 := hm a7 b4 ha7 hb4
  have m_7_5 := hm a7 b5 ha7 hb5
  have m_7_6 := hm a7 b6 ha7 hb6
  have m_7_7 := hm a7 b7 ha7 hb7
  have m_7_8 := hm a7 b8 ha7 hb8
  have m_8_0 := hm a8 b0 ha8 hb0
  have m_8_1 := hm a8 b1 ha8 hb1
  have m_8_2 := hm a8 b2 ha8 hb2
  have m_8_3 := hm a8 b3 ha8 hb3
  have m_8_4 := hm a8 b4 ha8 hb4
  have m_8_5 := hm a8 b5 ha8 hb5
  have m_8_6 := hm a8 b6 ha8 hb6
  have m_8_7 := hm a8 b7 ha8 hb7
  have m_8_8 := hm a8 b8 ha8 hb8
  have key : enc9 a0 a1 a2 a3 a4 a5 a6 a7 a8 * enc9 b8 b7 b6 b5 b4 b3 b2 b1 b0 =
      ((a0 * b8) + 256 * (a0 * b7 + a1 * b8) + 65536 * (a0 * b6 + a1 * b7 + a2 * b8) + 16777216 * (a0 * b5 + a1 * b6 + a2 * b7 + a3 * b8) + 4294967296 * (a0 * b4 + a1 * b5 + a2 * b6 + a3 * b7 + a4 * b8) + 1099511627776 * (a0 * b3 + a1 * b4 + a2 * b5 + a3 * b6 + a4 * b7 + a5 * b8) + 281474976710656 * (a0 * b2 + a1 * b3 + a2 * b4 + a3 * b5 + a4 * b6 + a5 * b7 + a6 * b8) + 72057594037927936 * (a0 * b1 + a1 * b2 + a2 * b3 + a3 * b4 + a4 * b5 + a5 * b6 + a6 * b7 + a7 * b8)) + 18446744073709551616 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7 + a8 * b8) +
      4722366482869645213696 * ((a1 * b0 + a2 * b1 + a3 * b2 + a4 * b3 + a5 * b4 + a6 * b5 + a7 * b6 + a8 * b7) + 256 * (a2 * b0 + a3 * b1 + a4 * b2 + a5 * b3 + a6 * b4 + a7 * b5 + a8 * b6) + 65536 * (a3 * b0 + a4 * b1 + a5 * b2 + a6 * b3 + a7 * b4 + a8 * b5) + 16777216 * (a4 * b0 + a5 * b1 + a6 * b2 + a7 * b3 + a8 * b4) + 4294967296 * (a5 * b0 + a6 * b1 + a7 * b2 + a8 * b3) + 1099511627776 * (a6 * b0 + a7 * b1 + a8 * b2) + 281474976710656 * (a7 * b0 + a8 * b1) + 72057594037927936 * (a8 * b0)) := by
    unfold enc9
    ring
  rw [key]
  exact extract_mid _ _ _ (by omega) (by omega)

theorem search_true (R : Fin 9 → Fin 9 → ℕ) (hb : ∀ i j, R i j ≤ 5)
    (hsym : ∀ i j, R i j = R j i)
    (hd0 : R 0 0 = 2) (hd1 : R 1 1 = 0) (hd2 : R 2 2 = 0) (hd3 : R 3 3 = 0) (hd4 : R 4 4 = 0)
    (hd5 : R 5 5 = 2)
    (hsum : ∀ i, R i 0 + R i 1 + R i 2 + R i 3 + R i 4 + R i 5 + R i 6 + R i 7 + R i 8 = 14)
    (hdot : ∀ i j, R i 0 * R j 0 + R i 1 * R j 1 + R i 2 * R j 2 + R i 3 * R j 3 + R i 4 * R j 4 + R i 5 * R j 5 + R i 6 * R j 6 + R i 7 * R j 7 + R i 8 * R j 8 +
      R i j = if i = j then 34 else 22)
    (hsort : R 0 1 ≤ R 0 2 ∧ R 0 2 ≤ R 0 3 ∧ R 0 3 ≤ R 0 4 ∧ R 0 5 ≤ R 0 6 ∧ R 0 6 ≤ R 0 7 ∧
      R 0 7 ≤ R 0 8) : search = true := by
  have b_0_1 : R 0 1 ≤ 5 := hb 0 1
  have b_0_2 : R 0 2 ≤ 5 := hb 0 2
  have b_0_3 : R 0 3 ≤ 5 := hb 0 3
  have b_0_4 : R 0 4 ≤ 5 := hb 0 4
  have b_0_5 : R 0 5 ≤ 5 := hb 0 5
  have b_0_6 : R 0 6 ≤ 5 := hb 0 6
  have b_0_7 : R 0 7 ≤ 5 := hb 0 7
  have b_0_8 : R 0 8 ≤ 5 := hb 0 8
  have b_1_2 : R 1 2 ≤ 5 := hb 1 2
  have b_1_3 : R 1 3 ≤ 5 := hb 1 3
  have b_1_4 : R 1 4 ≤ 5 := hb 1 4
  have b_1_5 : R 1 5 ≤ 5 := hb 1 5
  have b_1_6 : R 1 6 ≤ 5 := hb 1 6
  have b_1_7 : R 1 7 ≤ 5 := hb 1 7
  have b_1_8 : R 1 8 ≤ 5 := hb 1 8
  have b_2_3 : R 2 3 ≤ 5 := hb 2 3
  have b_2_4 : R 2 4 ≤ 5 := hb 2 4
  have b_2_5 : R 2 5 ≤ 5 := hb 2 5
  have b_2_6 : R 2 6 ≤ 5 := hb 2 6
  have b_2_7 : R 2 7 ≤ 5 := hb 2 7
  have b_2_8 : R 2 8 ≤ 5 := hb 2 8
  have b_3_4 : R 3 4 ≤ 5 := hb 3 4
  have b_3_5 : R 3 5 ≤ 5 := hb 3 5
  have b_3_6 : R 3 6 ≤ 5 := hb 3 6
  have b_3_7 : R 3 7 ≤ 5 := hb 3 7
  have b_3_8 : R 3 8 ≤ 5 := hb 3 8
  have b_4_5 : R 4 5 ≤ 5 := hb 4 5
  have b_4_6 : R 4 6 ≤ 5 := hb 4 6
  have b_4_7 : R 4 7 ≤ 5 := hb 4 7
  have b_4_8 : R 4 8 ≤ 5 := hb 4 8
  have b_5_6 : R 5 6 ≤ 5 := hb 5 6
  have b_5_7 : R 5 7 ≤ 5 := hb 5 7
  have b_5_8 : R 5 8 ≤ 5 := hb 5 8
  have s_1_0 : R 1 0 = R 0 1 := hsym 1 0
  have s_2_0 : R 2 0 = R 0 2 := hsym 2 0
  have s_2_1 : R 2 1 = R 1 2 := hsym 2 1
  have s_3_0 : R 3 0 = R 0 3 := hsym 3 0
  have s_3_1 : R 3 1 = R 1 3 := hsym 3 1
  have s_3_2 : R 3 2 = R 2 3 := hsym 3 2
  have s_4_0 : R 4 0 = R 0 4 := hsym 4 0
  have s_4_1 : R 4 1 = R 1 4 := hsym 4 1
  have s_4_2 : R 4 2 = R 2 4 := hsym 4 2
  have s_4_3 : R 4 3 = R 3 4 := hsym 4 3
  have s_5_0 : R 5 0 = R 0 5 := hsym 5 0
  have s_5_1 : R 5 1 = R 1 5 := hsym 5 1
  have s_5_2 : R 5 2 = R 2 5 := hsym 5 2
  have s_5_3 : R 5 3 = R 3 5 := hsym 5 3
  have s_5_4 : R 5 4 = R 4 5 := hsym 5 4
  have S_0 : 2 + R 0 1 + R 0 2 + R 0 3 + R 0 4 + R 0 5 + R 0 6 + R 0 7 + R 0 8 = 14 := by
    have h := hsum 0
    simp only [hd0] at h
    exact h
  have Q_0 : 2 * 2 + R 0 1 * R 0 1 + R 0 2 * R 0 2 + R 0 3 * R 0 3 + R 0 4 * R 0 4 + R 0 5 * R 0 5 + R 0 6 * R 0 6 + R 0 7 * R 0 7 + R 0 8 * R 0 8 + 2 = 34 := by
    have h := hdot 0 0
    simp only [hd0, ↓reduceIte] at h
    exact h
  have S_1 : R 0 1 + 0 + R 1 2 + R 1 3 + R 1 4 + R 1 5 + R 1 6 + R 1 7 + R 1 8 = 14 := by
    have h := hsum 1
    simp only [s_1_0, hd1] at h
    exact h
  have Q_1 : R 0 1 * R 0 1 + 0 * 0 + R 1 2 * R 1 2 + R 1 3 * R 1 3 + R 1 4 * R 1 4 + R 1 5 * R 1 5 + R 1 6 * R 1 6 + R 1 7 * R 1 7 + R 1 8 * R 1 8 + 0 = 34 := by
    have h := hdot 1 1
    simp only [s_1_0, hd1, ↓reduceIte] at h
    exact h
  have S_2 : R 0 2 + R 1 2 + 0 + R 2 3 + R 2 4 + R 2 5 + R 2 6 + R 2 7 + R 2 8 = 14 := by
    have h := hsum 2
    simp only [s_2_0, s_2_1, hd2] at h
    exact h
  have Q_2 : R 0 2 * R 0 2 + R 1 2 * R 1 2 + 0 * 0 + R 2 3 * R 2 3 + R 2 4 * R 2 4 + R 2 5 * R 2 5 + R 2 6 * R 2 6 + R 2 7 * R 2 7 + R 2 8 * R 2 8 + 0 = 34 := by
    have h := hdot 2 2
    simp only [s_2_0, s_2_1, hd2, ↓reduceIte] at h
    exact h
  have S_3 : R 0 3 + R 1 3 + R 2 3 + 0 + R 3 4 + R 3 5 + R 3 6 + R 3 7 + R 3 8 = 14 := by
    have h := hsum 3
    simp only [s_3_0, s_3_1, s_3_2, hd3] at h
    exact h
  have Q_3 : R 0 3 * R 0 3 + R 1 3 * R 1 3 + R 2 3 * R 2 3 + 0 * 0 + R 3 4 * R 3 4 + R 3 5 * R 3 5 + R 3 6 * R 3 6 + R 3 7 * R 3 7 + R 3 8 * R 3 8 + 0 = 34 := by
    have h := hdot 3 3
    simp only [s_3_0, s_3_1, s_3_2, hd3, ↓reduceIte] at h
    exact h
  have S_4 : R 0 4 + R 1 4 + R 2 4 + R 3 4 + 0 + R 4 5 + R 4 6 + R 4 7 + R 4 8 = 14 := by
    have h := hsum 4
    simp only [s_4_0, s_4_1, s_4_2, s_4_3, hd4] at h
    exact h
  have Q_4 : R 0 4 * R 0 4 + R 1 4 * R 1 4 + R 2 4 * R 2 4 + R 3 4 * R 3 4 + 0 * 0 + R 4 5 * R 4 5 + R 4 6 * R 4 6 + R 4 7 * R 4 7 + R 4 8 * R 4 8 + 0 = 34 := by
    have h := hdot 4 4
    simp only [s_4_0, s_4_1, s_4_2, s_4_3, hd4, ↓reduceIte] at h
    exact h
  have S_5 : R 0 5 + R 1 5 + R 2 5 + R 3 5 + R 4 5 + 2 + R 5 6 + R 5 7 + R 5 8 = 14 := by
    have h := hsum 5
    simp only [s_5_0, s_5_1, s_5_2, s_5_3, s_5_4, hd5] at h
    exact h
  have Q_5 : R 0 5 * R 0 5 + R 1 5 * R 1 5 + R 2 5 * R 2 5 + R 3 5 * R 3 5 + R 4 5 * R 4 5 + 2 * 2 + R 5 6 * R 5 6 + R 5 7 * R 5 7 + R 5 8 * R 5 8 + 2 = 34 := by
    have h := hdot 5 5
    simp only [s_5_0, s_5_1, s_5_2, s_5_3, s_5_4, hd5, ↓reduceIte] at h
    exact h
  have P_1_0 : R 0 1 * 2 + 0 * R 0 1 + R 1 2 * R 0 2 + R 1 3 * R 0 3 + R 1 4 * R 0 4 + R 1 5 * R 0 5 + R 1 6 * R 0 6 + R 1 7 * R 0 7 + R 1 8 * R 0 8 + R 0 1 = 22 := by
    have h := hdot 1 0
    have hne : ¬ (((1 : Fin 9)) = 0) := by decide
    simp only [s_1_0, hd1, hd0, hne, ↓reduceIte] at h
    exact h
  have P_2_0 : R 0 2 * 2 + R 1 2 * R 0 1 + 0 * R 0 2 + R 2 3 * R 0 3 + R 2 4 * R 0 4 + R 2 5 * R 0 5 + R 2 6 * R 0 6 + R 2 7 * R 0 7 + R 2 8 * R 0 8 + R 0 2 = 22 := by
    have h := hdot 2 0
    have hne : ¬ (((2 : Fin 9)) = 0) := by decide
    simp only [s_2_0, s_2_1, hd2, hd0, hne, ↓reduceIte] at h
    exact h
  have P_2_1 : R 0 2 * R 0 1 + R 1 2 * 0 + 0 * R 1 2 + R 2 3 * R 1 3 + R 2 4 * R 1 4 + R 2 5 * R 1 5 + R 2 6 * R 1 6 + R 2 7 * R 1 7 + R 2 8 * R 1 8 + R 1 2 = 22 := by
    have h := hdot 2 1
    have hne : ¬ (((2 : Fin 9)) = 1) := by decide
    simp only [s_2_0, s_2_1, hd2, s_1_0, hd1, hne, ↓reduceIte] at h
    exact h
  have P_3_0 : R 0 3 * 2 + R 1 3 * R 0 1 + R 2 3 * R 0 2 + 0 * R 0 3 + R 3 4 * R 0 4 + R 3 5 * R 0 5 + R 3 6 * R 0 6 + R 3 7 * R 0 7 + R 3 8 * R 0 8 + R 0 3 = 22 := by
    have h := hdot 3 0
    have hne : ¬ (((3 : Fin 9)) = 0) := by decide
    simp only [s_3_0, s_3_1, s_3_2, hd3, hd0, hne, ↓reduceIte] at h
    exact h
  have P_3_1 : R 0 3 * R 0 1 + R 1 3 * 0 + R 2 3 * R 1 2 + 0 * R 1 3 + R 3 4 * R 1 4 + R 3 5 * R 1 5 + R 3 6 * R 1 6 + R 3 7 * R 1 7 + R 3 8 * R 1 8 + R 1 3 = 22 := by
    have h := hdot 3 1
    have hne : ¬ (((3 : Fin 9)) = 1) := by decide
    simp only [s_3_0, s_3_1, s_3_2, hd3, s_1_0, hd1, hne, ↓reduceIte] at h
    exact h
  have P_3_2 : R 0 3 * R 0 2 + R 1 3 * R 1 2 + R 2 3 * 0 + 0 * R 2 3 + R 3 4 * R 2 4 + R 3 5 * R 2 5 + R 3 6 * R 2 6 + R 3 7 * R 2 7 + R 3 8 * R 2 8 + R 2 3 = 22 := by
    have h := hdot 3 2
    have hne : ¬ (((3 : Fin 9)) = 2) := by decide
    simp only [s_3_0, s_3_1, s_3_2, hd3, s_2_0, s_2_1, hd2, hne, ↓reduceIte] at h
    exact h
  have P_4_0 : R 0 4 * 2 + R 1 4 * R 0 1 + R 2 4 * R 0 2 + R 3 4 * R 0 3 + 0 * R 0 4 + R 4 5 * R 0 5 + R 4 6 * R 0 6 + R 4 7 * R 0 7 + R 4 8 * R 0 8 + R 0 4 = 22 := by
    have h := hdot 4 0
    have hne : ¬ (((4 : Fin 9)) = 0) := by decide
    simp only [s_4_0, s_4_1, s_4_2, s_4_3, hd4, hd0, hne, ↓reduceIte] at h
    exact h
  have P_4_1 : R 0 4 * R 0 1 + R 1 4 * 0 + R 2 4 * R 1 2 + R 3 4 * R 1 3 + 0 * R 1 4 + R 4 5 * R 1 5 + R 4 6 * R 1 6 + R 4 7 * R 1 7 + R 4 8 * R 1 8 + R 1 4 = 22 := by
    have h := hdot 4 1
    have hne : ¬ (((4 : Fin 9)) = 1) := by decide
    simp only [s_4_0, s_4_1, s_4_2, s_4_3, hd4, s_1_0, hd1, hne, ↓reduceIte] at h
    exact h
  have P_4_2 : R 0 4 * R 0 2 + R 1 4 * R 1 2 + R 2 4 * 0 + R 3 4 * R 2 3 + 0 * R 2 4 + R 4 5 * R 2 5 + R 4 6 * R 2 6 + R 4 7 * R 2 7 + R 4 8 * R 2 8 + R 2 4 = 22 := by
    have h := hdot 4 2
    have hne : ¬ (((4 : Fin 9)) = 2) := by decide
    simp only [s_4_0, s_4_1, s_4_2, s_4_3, hd4, s_2_0, s_2_1, hd2, hne, ↓reduceIte] at h
    exact h
  have P_4_3 : R 0 4 * R 0 3 + R 1 4 * R 1 3 + R 2 4 * R 2 3 + R 3 4 * 0 + 0 * R 3 4 + R 4 5 * R 3 5 + R 4 6 * R 3 6 + R 4 7 * R 3 7 + R 4 8 * R 3 8 + R 3 4 = 22 := by
    have h := hdot 4 3
    have hne : ¬ (((4 : Fin 9)) = 3) := by decide
    simp only [s_4_0, s_4_1, s_4_2, s_4_3, hd4, s_3_0, s_3_1, s_3_2, hd3, hne, ↓reduceIte] at h
    exact h
  have P_5_0 : R 0 5 * 2 + R 1 5 * R 0 1 + R 2 5 * R 0 2 + R 3 5 * R 0 3 + R 4 5 * R 0 4 + 2 * R 0 5 + R 5 6 * R 0 6 + R 5 7 * R 0 7 + R 5 8 * R 0 8 + R 0 5 = 22 := by
    have h := hdot 5 0
    have hne : ¬ (((5 : Fin 9)) = 0) := by decide
    simp only [s_5_0, s_5_1, s_5_2, s_5_3, s_5_4, hd5, hd0, hne, ↓reduceIte] at h
    exact h
  have P_5_1 : R 0 5 * R 0 1 + R 1 5 * 0 + R 2 5 * R 1 2 + R 3 5 * R 1 3 + R 4 5 * R 1 4 + 2 * R 1 5 + R 5 6 * R 1 6 + R 5 7 * R 1 7 + R 5 8 * R 1 8 + R 1 5 = 22 := by
    have h := hdot 5 1
    have hne : ¬ (((5 : Fin 9)) = 1) := by decide
    simp only [s_5_0, s_5_1, s_5_2, s_5_3, s_5_4, hd5, s_1_0, hd1, hne, ↓reduceIte] at h
    exact h
  have P_5_2 : R 0 5 * R 0 2 + R 1 5 * R 1 2 + R 2 5 * 0 + R 3 5 * R 2 3 + R 4 5 * R 2 4 + 2 * R 2 5 + R 5 6 * R 2 6 + R 5 7 * R 2 7 + R 5 8 * R 2 8 + R 2 5 = 22 := by
    have h := hdot 5 2
    have hne : ¬ (((5 : Fin 9)) = 2) := by decide
    simp only [s_5_0, s_5_1, s_5_2, s_5_3, s_5_4, hd5, s_2_0, s_2_1, hd2, hne, ↓reduceIte] at h
    exact h
  have P_5_3 : R 0 5 * R 0 3 + R 1 5 * R 1 3 + R 2 5 * R 2 3 + R 3 5 * 0 + R 4 5 * R 3 4 + 2 * R 3 5 + R 5 6 * R 3 6 + R 5 7 * R 3 7 + R 5 8 * R 3 8 + R 3 5 = 22 := by
    have h := hdot 5 3
    have hne : ¬ (((5 : Fin 9)) = 3) := by decide
    simp only [s_5_0, s_5_1, s_5_2, s_5_3, s_5_4, hd5, s_3_0, s_3_1, s_3_2, hd3, hne, ↓reduceIte] at h
    exact h
  have P_5_4 : R 0 5 * R 0 4 + R 1 5 * R 1 4 + R 2 5 * R 2 4 + R 3 5 * R 3 4 + R 4 5 * 0 + 2 * R 4 5 + R 5 6 * R 4 6 + R 5 7 * R 4 7 + R 5 8 * R 4 8 + R 4 5 = 22 := by
    have h := hdot 5 4
    have hne : ¬ (((5 : Fin 9)) = 4) := by decide
    simp only [s_5_0, s_5_1, s_5_2, s_5_3, s_5_4, hd5, s_4_0, s_4_1, s_4_2, s_4_3, hd4, hne, ↓reduceIte] at h
    exact h
  obtain ⟨r0, hr0⟩ : ∃ r, r = enc9 2 (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 0 5) (R 0 6) (R 0 7) (R 0 8) := ⟨_, rfl⟩
  have dg0 := digit_enc9 2 (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 0 5) (R 0 6) (R 0 7) (R 0 8) (by norm_num) b_0_1 b_0_2 b_0_3 b_0_4 b_0_5 b_0_6 b_0_7 b_0_8
  rw [← hr0] at dg0
  obtain ⟨dg0_0, dg0_1, dg0_2, dg0_3, dg0_4, dg0_5, dg0_6, dg0_7, dg0_8⟩ := dg0
  have rv0 : rev9 r0 = enc9 (R 0 8) (R 0 7) (R 0 6) (R 0 5) (R 0 4) (R 0 3) (R 0 2) (R 0 1) 2 := by
    rw [hr0]
    exact rev9_enc9 2 (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 0 5) (R 0 6) (R 0 7) (R 0 8) (by norm_num) b_0_1 b_0_2 b_0_3 b_0_4 b_0_5 b_0_6 b_0_7 b_0_8
  obtain ⟨r1, hr1⟩ : ∃ r, r = enc9 (R 0 1) 0 (R 1 2) (R 1 3) (R 1 4) (R 1 5) (R 1 6) (R 1 7) (R 1 8) := ⟨_, rfl⟩
  have dg1 := digit_enc9 (R 0 1) 0 (R 1 2) (R 1 3) (R 1 4) (R 1 5) (R 1 6) (R 1 7) (R 1 8) b_0_1 (by norm_num) b_1_2 b_1_3 b_1_4 b_1_5 b_1_6 b_1_7 b_1_8
  rw [← hr1] at dg1
  obtain ⟨dg1_0, dg1_1, dg1_2, dg1_3, dg1_4, dg1_5, dg1_6, dg1_7, dg1_8⟩ := dg1
  have rv1 : rev9 r1 = enc9 (R 1 8) (R 1 7) (R 1 6) (R 1 5) (R 1 4) (R 1 3) (R 1 2) 0 (R 0 1) := by
    rw [hr1]
    exact rev9_enc9 (R 0 1) 0 (R 1 2) (R 1 3) (R 1 4) (R 1 5) (R 1 6) (R 1 7) (R 1 8) b_0_1 (by norm_num) b_1_2 b_1_3 b_1_4 b_1_5 b_1_6 b_1_7 b_1_8
  obtain ⟨r2, hr2⟩ : ∃ r, r = enc9 (R 0 2) (R 1 2) 0 (R 2 3) (R 2 4) (R 2 5) (R 2 6) (R 2 7) (R 2 8) := ⟨_, rfl⟩
  have dg2 := digit_enc9 (R 0 2) (R 1 2) 0 (R 2 3) (R 2 4) (R 2 5) (R 2 6) (R 2 7) (R 2 8) b_0_2 b_1_2 (by norm_num) b_2_3 b_2_4 b_2_5 b_2_6 b_2_7 b_2_8
  rw [← hr2] at dg2
  obtain ⟨dg2_0, dg2_1, dg2_2, dg2_3, dg2_4, dg2_5, dg2_6, dg2_7, dg2_8⟩ := dg2
  have rv2 : rev9 r2 = enc9 (R 2 8) (R 2 7) (R 2 6) (R 2 5) (R 2 4) (R 2 3) 0 (R 1 2) (R 0 2) := by
    rw [hr2]
    exact rev9_enc9 (R 0 2) (R 1 2) 0 (R 2 3) (R 2 4) (R 2 5) (R 2 6) (R 2 7) (R 2 8) b_0_2 b_1_2 (by norm_num) b_2_3 b_2_4 b_2_5 b_2_6 b_2_7 b_2_8
  obtain ⟨r3, hr3⟩ : ∃ r, r = enc9 (R 0 3) (R 1 3) (R 2 3) 0 (R 3 4) (R 3 5) (R 3 6) (R 3 7) (R 3 8) := ⟨_, rfl⟩
  have dg3 := digit_enc9 (R 0 3) (R 1 3) (R 2 3) 0 (R 3 4) (R 3 5) (R 3 6) (R 3 7) (R 3 8) b_0_3 b_1_3 b_2_3 (by norm_num) b_3_4 b_3_5 b_3_6 b_3_7 b_3_8
  rw [← hr3] at dg3
  obtain ⟨dg3_0, dg3_1, dg3_2, dg3_3, dg3_4, dg3_5, dg3_6, dg3_7, dg3_8⟩ := dg3
  have rv3 : rev9 r3 = enc9 (R 3 8) (R 3 7) (R 3 6) (R 3 5) (R 3 4) 0 (R 2 3) (R 1 3) (R 0 3) := by
    rw [hr3]
    exact rev9_enc9 (R 0 3) (R 1 3) (R 2 3) 0 (R 3 4) (R 3 5) (R 3 6) (R 3 7) (R 3 8) b_0_3 b_1_3 b_2_3 (by norm_num) b_3_4 b_3_5 b_3_6 b_3_7 b_3_8
  obtain ⟨r4, hr4⟩ : ∃ r, r = enc9 (R 0 4) (R 1 4) (R 2 4) (R 3 4) 0 (R 4 5) (R 4 6) (R 4 7) (R 4 8) := ⟨_, rfl⟩
  have dg4 := digit_enc9 (R 0 4) (R 1 4) (R 2 4) (R 3 4) 0 (R 4 5) (R 4 6) (R 4 7) (R 4 8) b_0_4 b_1_4 b_2_4 b_3_4 (by norm_num) b_4_5 b_4_6 b_4_7 b_4_8
  rw [← hr4] at dg4
  obtain ⟨dg4_0, dg4_1, dg4_2, dg4_3, dg4_4, dg4_5, dg4_6, dg4_7, dg4_8⟩ := dg4
  have rv4 : rev9 r4 = enc9 (R 4 8) (R 4 7) (R 4 6) (R 4 5) 0 (R 3 4) (R 2 4) (R 1 4) (R 0 4) := by
    rw [hr4]
    exact rev9_enc9 (R 0 4) (R 1 4) (R 2 4) (R 3 4) 0 (R 4 5) (R 4 6) (R 4 7) (R 4 8) b_0_4 b_1_4 b_2_4 b_3_4 (by norm_num) b_4_5 b_4_6 b_4_7 b_4_8
  obtain ⟨r5, hr5⟩ : ∃ r, r = enc9 (R 0 5) (R 1 5) (R 2 5) (R 3 5) (R 4 5) 2 (R 5 6) (R 5 7) (R 5 8) := ⟨_, rfl⟩
  have dg5 := digit_enc9 (R 0 5) (R 1 5) (R 2 5) (R 3 5) (R 4 5) 2 (R 5 6) (R 5 7) (R 5 8) b_0_5 b_1_5 b_2_5 b_3_5 b_4_5 (by norm_num) b_5_6 b_5_7 b_5_8
  rw [← hr5] at dg5
  obtain ⟨dg5_0, dg5_1, dg5_2, dg5_3, dg5_4, dg5_5, dg5_6, dg5_7, dg5_8⟩ := dg5
  have rv5 : rev9 r5 = enc9 (R 5 8) (R 5 7) (R 5 6) 2 (R 4 5) (R 3 5) (R 2 5) (R 1 5) (R 0 5) := by
    rw [hr5]
    exact rev9_enc9 (R 0 5) (R 1 5) (R 2 5) (R 3 5) (R 4 5) 2 (R 5 6) (R 5 7) (R 5 8) b_0_5 b_1_5 b_2_5 b_3_5 b_4_5 (by norm_num) b_5_6 b_5_7 b_5_8
  have dt_1_0 : r1 * rev9 r0 / 256 ^ 8 % 256 =
      R 0 1 * 2 + 0 * R 0 1 + R 1 2 * R 0 2 + R 1 3 * R 0 3 + R 1 4 * R 0 4 + R 1 5 * R 0 5 + R 1 6 * R 0 6 + R 1 7 * R 0 7 + R 1 8 * R 0 8 := by
    rw [rv0, hr1]
    exact dot_enc9 (R 0 1) 0 (R 1 2) (R 1 3) (R 1 4) (R 1 5) (R 1 6) (R 1 7) (R 1 8) 2 (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 0 5) (R 0 6) (R 0 7) (R 0 8)
      b_0_1 (by norm_num) b_1_2 b_1_3 b_1_4 b_1_5 b_1_6 b_1_7 b_1_8
      (by norm_num) b_0_1 b_0_2 b_0_3 b_0_4 b_0_5 b_0_6 b_0_7 b_0_8
  have dt_2_0 : r2 * rev9 r0 / 256 ^ 8 % 256 =
      R 0 2 * 2 + R 1 2 * R 0 1 + 0 * R 0 2 + R 2 3 * R 0 3 + R 2 4 * R 0 4 + R 2 5 * R 0 5 + R 2 6 * R 0 6 + R 2 7 * R 0 7 + R 2 8 * R 0 8 := by
    rw [rv0, hr2]
    exact dot_enc9 (R 0 2) (R 1 2) 0 (R 2 3) (R 2 4) (R 2 5) (R 2 6) (R 2 7) (R 2 8) 2 (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 0 5) (R 0 6) (R 0 7) (R 0 8)
      b_0_2 b_1_2 (by norm_num) b_2_3 b_2_4 b_2_5 b_2_6 b_2_7 b_2_8
      (by norm_num) b_0_1 b_0_2 b_0_3 b_0_4 b_0_5 b_0_6 b_0_7 b_0_8
  have dt_2_1 : r2 * rev9 r1 / 256 ^ 8 % 256 =
      R 0 2 * R 0 1 + R 1 2 * 0 + 0 * R 1 2 + R 2 3 * R 1 3 + R 2 4 * R 1 4 + R 2 5 * R 1 5 + R 2 6 * R 1 6 + R 2 7 * R 1 7 + R 2 8 * R 1 8 := by
    rw [rv1, hr2]
    exact dot_enc9 (R 0 2) (R 1 2) 0 (R 2 3) (R 2 4) (R 2 5) (R 2 6) (R 2 7) (R 2 8) (R 0 1) 0 (R 1 2) (R 1 3) (R 1 4) (R 1 5) (R 1 6) (R 1 7) (R 1 8)
      b_0_2 b_1_2 (by norm_num) b_2_3 b_2_4 b_2_5 b_2_6 b_2_7 b_2_8
      b_0_1 (by norm_num) b_1_2 b_1_3 b_1_4 b_1_5 b_1_6 b_1_7 b_1_8
  have dt_3_0 : r3 * rev9 r0 / 256 ^ 8 % 256 =
      R 0 3 * 2 + R 1 3 * R 0 1 + R 2 3 * R 0 2 + 0 * R 0 3 + R 3 4 * R 0 4 + R 3 5 * R 0 5 + R 3 6 * R 0 6 + R 3 7 * R 0 7 + R 3 8 * R 0 8 := by
    rw [rv0, hr3]
    exact dot_enc9 (R 0 3) (R 1 3) (R 2 3) 0 (R 3 4) (R 3 5) (R 3 6) (R 3 7) (R 3 8) 2 (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 0 5) (R 0 6) (R 0 7) (R 0 8)
      b_0_3 b_1_3 b_2_3 (by norm_num) b_3_4 b_3_5 b_3_6 b_3_7 b_3_8
      (by norm_num) b_0_1 b_0_2 b_0_3 b_0_4 b_0_5 b_0_6 b_0_7 b_0_8
  have dt_3_1 : r3 * rev9 r1 / 256 ^ 8 % 256 =
      R 0 3 * R 0 1 + R 1 3 * 0 + R 2 3 * R 1 2 + 0 * R 1 3 + R 3 4 * R 1 4 + R 3 5 * R 1 5 + R 3 6 * R 1 6 + R 3 7 * R 1 7 + R 3 8 * R 1 8 := by
    rw [rv1, hr3]
    exact dot_enc9 (R 0 3) (R 1 3) (R 2 3) 0 (R 3 4) (R 3 5) (R 3 6) (R 3 7) (R 3 8) (R 0 1) 0 (R 1 2) (R 1 3) (R 1 4) (R 1 5) (R 1 6) (R 1 7) (R 1 8)
      b_0_3 b_1_3 b_2_3 (by norm_num) b_3_4 b_3_5 b_3_6 b_3_7 b_3_8
      b_0_1 (by norm_num) b_1_2 b_1_3 b_1_4 b_1_5 b_1_6 b_1_7 b_1_8
  have dt_3_2 : r3 * rev9 r2 / 256 ^ 8 % 256 =
      R 0 3 * R 0 2 + R 1 3 * R 1 2 + R 2 3 * 0 + 0 * R 2 3 + R 3 4 * R 2 4 + R 3 5 * R 2 5 + R 3 6 * R 2 6 + R 3 7 * R 2 7 + R 3 8 * R 2 8 := by
    rw [rv2, hr3]
    exact dot_enc9 (R 0 3) (R 1 3) (R 2 3) 0 (R 3 4) (R 3 5) (R 3 6) (R 3 7) (R 3 8) (R 0 2) (R 1 2) 0 (R 2 3) (R 2 4) (R 2 5) (R 2 6) (R 2 7) (R 2 8)
      b_0_3 b_1_3 b_2_3 (by norm_num) b_3_4 b_3_5 b_3_6 b_3_7 b_3_8
      b_0_2 b_1_2 (by norm_num) b_2_3 b_2_4 b_2_5 b_2_6 b_2_7 b_2_8
  have dt_4_0 : r4 * rev9 r0 / 256 ^ 8 % 256 =
      R 0 4 * 2 + R 1 4 * R 0 1 + R 2 4 * R 0 2 + R 3 4 * R 0 3 + 0 * R 0 4 + R 4 5 * R 0 5 + R 4 6 * R 0 6 + R 4 7 * R 0 7 + R 4 8 * R 0 8 := by
    rw [rv0, hr4]
    exact dot_enc9 (R 0 4) (R 1 4) (R 2 4) (R 3 4) 0 (R 4 5) (R 4 6) (R 4 7) (R 4 8) 2 (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 0 5) (R 0 6) (R 0 7) (R 0 8)
      b_0_4 b_1_4 b_2_4 b_3_4 (by norm_num) b_4_5 b_4_6 b_4_7 b_4_8
      (by norm_num) b_0_1 b_0_2 b_0_3 b_0_4 b_0_5 b_0_6 b_0_7 b_0_8
  have dt_4_1 : r4 * rev9 r1 / 256 ^ 8 % 256 =
      R 0 4 * R 0 1 + R 1 4 * 0 + R 2 4 * R 1 2 + R 3 4 * R 1 3 + 0 * R 1 4 + R 4 5 * R 1 5 + R 4 6 * R 1 6 + R 4 7 * R 1 7 + R 4 8 * R 1 8 := by
    rw [rv1, hr4]
    exact dot_enc9 (R 0 4) (R 1 4) (R 2 4) (R 3 4) 0 (R 4 5) (R 4 6) (R 4 7) (R 4 8) (R 0 1) 0 (R 1 2) (R 1 3) (R 1 4) (R 1 5) (R 1 6) (R 1 7) (R 1 8)
      b_0_4 b_1_4 b_2_4 b_3_4 (by norm_num) b_4_5 b_4_6 b_4_7 b_4_8
      b_0_1 (by norm_num) b_1_2 b_1_3 b_1_4 b_1_5 b_1_6 b_1_7 b_1_8
  have dt_4_2 : r4 * rev9 r2 / 256 ^ 8 % 256 =
      R 0 4 * R 0 2 + R 1 4 * R 1 2 + R 2 4 * 0 + R 3 4 * R 2 3 + 0 * R 2 4 + R 4 5 * R 2 5 + R 4 6 * R 2 6 + R 4 7 * R 2 7 + R 4 8 * R 2 8 := by
    rw [rv2, hr4]
    exact dot_enc9 (R 0 4) (R 1 4) (R 2 4) (R 3 4) 0 (R 4 5) (R 4 6) (R 4 7) (R 4 8) (R 0 2) (R 1 2) 0 (R 2 3) (R 2 4) (R 2 5) (R 2 6) (R 2 7) (R 2 8)
      b_0_4 b_1_4 b_2_4 b_3_4 (by norm_num) b_4_5 b_4_6 b_4_7 b_4_8
      b_0_2 b_1_2 (by norm_num) b_2_3 b_2_4 b_2_5 b_2_6 b_2_7 b_2_8
  have dt_4_3 : r4 * rev9 r3 / 256 ^ 8 % 256 =
      R 0 4 * R 0 3 + R 1 4 * R 1 3 + R 2 4 * R 2 3 + R 3 4 * 0 + 0 * R 3 4 + R 4 5 * R 3 5 + R 4 6 * R 3 6 + R 4 7 * R 3 7 + R 4 8 * R 3 8 := by
    rw [rv3, hr4]
    exact dot_enc9 (R 0 4) (R 1 4) (R 2 4) (R 3 4) 0 (R 4 5) (R 4 6) (R 4 7) (R 4 8) (R 0 3) (R 1 3) (R 2 3) 0 (R 3 4) (R 3 5) (R 3 6) (R 3 7) (R 3 8)
      b_0_4 b_1_4 b_2_4 b_3_4 (by norm_num) b_4_5 b_4_6 b_4_7 b_4_8
      b_0_3 b_1_3 b_2_3 (by norm_num) b_3_4 b_3_5 b_3_6 b_3_7 b_3_8
  have dt_5_0 : r5 * rev9 r0 / 256 ^ 8 % 256 =
      R 0 5 * 2 + R 1 5 * R 0 1 + R 2 5 * R 0 2 + R 3 5 * R 0 3 + R 4 5 * R 0 4 + 2 * R 0 5 + R 5 6 * R 0 6 + R 5 7 * R 0 7 + R 5 8 * R 0 8 := by
    rw [rv0, hr5]
    exact dot_enc9 (R 0 5) (R 1 5) (R 2 5) (R 3 5) (R 4 5) 2 (R 5 6) (R 5 7) (R 5 8) 2 (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 0 5) (R 0 6) (R 0 7) (R 0 8)
      b_0_5 b_1_5 b_2_5 b_3_5 b_4_5 (by norm_num) b_5_6 b_5_7 b_5_8
      (by norm_num) b_0_1 b_0_2 b_0_3 b_0_4 b_0_5 b_0_6 b_0_7 b_0_8
  have dt_5_1 : r5 * rev9 r1 / 256 ^ 8 % 256 =
      R 0 5 * R 0 1 + R 1 5 * 0 + R 2 5 * R 1 2 + R 3 5 * R 1 3 + R 4 5 * R 1 4 + 2 * R 1 5 + R 5 6 * R 1 6 + R 5 7 * R 1 7 + R 5 8 * R 1 8 := by
    rw [rv1, hr5]
    exact dot_enc9 (R 0 5) (R 1 5) (R 2 5) (R 3 5) (R 4 5) 2 (R 5 6) (R 5 7) (R 5 8) (R 0 1) 0 (R 1 2) (R 1 3) (R 1 4) (R 1 5) (R 1 6) (R 1 7) (R 1 8)
      b_0_5 b_1_5 b_2_5 b_3_5 b_4_5 (by norm_num) b_5_6 b_5_7 b_5_8
      b_0_1 (by norm_num) b_1_2 b_1_3 b_1_4 b_1_5 b_1_6 b_1_7 b_1_8
  have dt_5_2 : r5 * rev9 r2 / 256 ^ 8 % 256 =
      R 0 5 * R 0 2 + R 1 5 * R 1 2 + R 2 5 * 0 + R 3 5 * R 2 3 + R 4 5 * R 2 4 + 2 * R 2 5 + R 5 6 * R 2 6 + R 5 7 * R 2 7 + R 5 8 * R 2 8 := by
    rw [rv2, hr5]
    exact dot_enc9 (R 0 5) (R 1 5) (R 2 5) (R 3 5) (R 4 5) 2 (R 5 6) (R 5 7) (R 5 8) (R 0 2) (R 1 2) 0 (R 2 3) (R 2 4) (R 2 5) (R 2 6) (R 2 7) (R 2 8)
      b_0_5 b_1_5 b_2_5 b_3_5 b_4_5 (by norm_num) b_5_6 b_5_7 b_5_8
      b_0_2 b_1_2 (by norm_num) b_2_3 b_2_4 b_2_5 b_2_6 b_2_7 b_2_8
  have dt_5_3 : r5 * rev9 r3 / 256 ^ 8 % 256 =
      R 0 5 * R 0 3 + R 1 5 * R 1 3 + R 2 5 * R 2 3 + R 3 5 * 0 + R 4 5 * R 3 4 + 2 * R 3 5 + R 5 6 * R 3 6 + R 5 7 * R 3 7 + R 5 8 * R 3 8 := by
    rw [rv3, hr5]
    exact dot_enc9 (R 0 5) (R 1 5) (R 2 5) (R 3 5) (R 4 5) 2 (R 5 6) (R 5 7) (R 5 8) (R 0 3) (R 1 3) (R 2 3) 0 (R 3 4) (R 3 5) (R 3 6) (R 3 7) (R 3 8)
      b_0_5 b_1_5 b_2_5 b_3_5 b_4_5 (by norm_num) b_5_6 b_5_7 b_5_8
      b_0_3 b_1_3 b_2_3 (by norm_num) b_3_4 b_3_5 b_3_6 b_3_7 b_3_8
  have dt_5_4 : r5 * rev9 r4 / 256 ^ 8 % 256 =
      R 0 5 * R 0 4 + R 1 5 * R 1 4 + R 2 5 * R 2 4 + R 3 5 * R 3 4 + R 4 5 * 0 + 2 * R 4 5 + R 5 6 * R 4 6 + R 5 7 * R 4 7 + R 5 8 * R 4 8 := by
    rw [rv4, hr5]
    exact dot_enc9 (R 0 5) (R 1 5) (R 2 5) (R 3 5) (R 4 5) 2 (R 5 6) (R 5 7) (R 5 8) (R 0 4) (R 1 4) (R 2 4) (R 3 4) 0 (R 4 5) (R 4 6) (R 4 7) (R 4 8)
      b_0_5 b_1_5 b_2_5 b_3_5 b_4_5 (by norm_num) b_5_6 b_5_7 b_5_8
      b_0_4 b_1_4 b_2_4 b_3_4 (by norm_num) b_4_5 b_4_6 b_4_7 b_4_8
  have M_0 : r0 ∈ cands 0 [] := by
    have hdiag : diag 0 = 2 := rfl
    have e1 : preSum 0 [] = 0 := by
      simp only [preSum]
    have e2 : preSq 0 [] = 0 := by
      simp only [preSq]
    have e3 : preOf 0 [] = 0 := by
      simp only [preOf]
    refine mem_cands 0 _ [R 0 1, R 0 2, R 0 3, R 0 4, R 0 5, R 0 6, R 0 7, R 0 8] r0 (by norm_num) rfl ?_ ?_ ?_ ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [e1, hdiag]
      simp only [List.sum_cons, List.sum_nil]
      clear * - S_0
      omega
    · rw [e2, hdiag]
      simp only [sqSum]
      clear * - Q_0
      omega
    · rw [e3, hdiag, hr0]
      simp only [encL, enc9]
      ring
    · rfl
  have M_1 : r1 ∈ cands 1 [(r0, rev9 r0)] := by
    have hdiag : diag 1 = 0 := rfl
    have e1 : preSum 1 [(r0, rev9 r0)] = R 0 1 + 0 := by
      simp only [preSum, dg0_1]
    have e2 : preSq 1 [(r0, rev9 r0)] = R 0 1 * R 0 1 + 0 := by
      simp only [preSq, dg0_1]
    have e3 : preOf 1 [(r0, rev9 r0)] = R 0 1 + 256 * 0 := by
      simp only [preOf, dg0_1]
    refine mem_cands 1 _ [R 1 2, R 1 3, R 1 4, R 1 5, R 1 6, R 1 7, R 1 8] r1 (by norm_num) rfl ?_ ?_ ?_ ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [e1, hdiag]
      simp only [List.sum_cons, List.sum_nil]
      clear * - S_1
      omega
    · rw [e2, hdiag]
      simp only [sqSum]
      clear * - Q_1
      omega
    · rw [e3, hdiag, hr1]
      simp only [encL, enc9]
      ring
    · refine okRow_cons _ _ _ _ ?_ (rfl)
      · show r1 * rev9 r0 / 256 ^ 8 % 256 + digit r0 1 = 22
        rw [dt_1_0, dg0_1]
        exact P_1_0
  have M_2 : r2 ∈ cands 2 [(r0, rev9 r0), (r1, rev9 r1)] := by
    have hdiag : diag 2 = 0 := rfl
    have e1 : preSum 2 [(r0, rev9 r0), (r1, rev9 r1)] = R 0 2 + (R 1 2 + 0) := by
      simp only [preSum, dg0_2, dg1_2]
    have e2 : preSq 2 [(r0, rev9 r0), (r1, rev9 r1)] = R 0 2 * R 0 2 + (R 1 2 * R 1 2 + 0) := by
      simp only [preSq, dg0_2, dg1_2]
    have e3 : preOf 2 [(r0, rev9 r0), (r1, rev9 r1)] = R 0 2 + 256 * (R 1 2 + 256 * 0) := by
      simp only [preOf, dg0_2, dg1_2]
    refine mem_cands 2 _ [R 2 3, R 2 4, R 2 5, R 2 6, R 2 7, R 2 8] r2 (by norm_num) rfl ?_ ?_ ?_ ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [e1, hdiag]
      simp only [List.sum_cons, List.sum_nil]
      clear * - S_2
      omega
    · rw [e2, hdiag]
      simp only [sqSum]
      clear * - Q_2
      omega
    · rw [e3, hdiag, hr2]
      simp only [encL, enc9]
      ring
    · refine okRow_cons _ _ _ _ ?_ (okRow_cons _ _ _ _ ?_ (rfl))
      · show r2 * rev9 r0 / 256 ^ 8 % 256 + digit r0 2 = 22
        rw [dt_2_0, dg0_2]
        exact P_2_0
      · show r2 * rev9 r1 / 256 ^ 8 % 256 + digit r1 2 = 22
        rw [dt_2_1, dg1_2]
        exact P_2_1
  have M_3 : r3 ∈ cands 3 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2)] := by
    have hdiag : diag 3 = 0 := rfl
    have e1 : preSum 3 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2)] = R 0 3 + (R 1 3 + (R 2 3 + 0)) := by
      simp only [preSum, dg0_3, dg1_3, dg2_3]
    have e2 : preSq 3 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2)] = R 0 3 * R 0 3 + (R 1 3 * R 1 3 + (R 2 3 * R 2 3 + 0)) := by
      simp only [preSq, dg0_3, dg1_3, dg2_3]
    have e3 : preOf 3 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2)] = R 0 3 + 256 * (R 1 3 + 256 * (R 2 3 + 256 * 0)) := by
      simp only [preOf, dg0_3, dg1_3, dg2_3]
    refine mem_cands 3 _ [R 3 4, R 3 5, R 3 6, R 3 7, R 3 8] r3 (by norm_num) rfl ?_ ?_ ?_ ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [e1, hdiag]
      simp only [List.sum_cons, List.sum_nil]
      clear * - S_3
      omega
    · rw [e2, hdiag]
      simp only [sqSum]
      clear * - Q_3
      omega
    · rw [e3, hdiag, hr3]
      simp only [encL, enc9]
      ring
    · refine okRow_cons _ _ _ _ ?_ (okRow_cons _ _ _ _ ?_ (okRow_cons _ _ _ _ ?_ (rfl)))
      · show r3 * rev9 r0 / 256 ^ 8 % 256 + digit r0 3 = 22
        rw [dt_3_0, dg0_3]
        exact P_3_0
      · show r3 * rev9 r1 / 256 ^ 8 % 256 + digit r1 3 = 22
        rw [dt_3_1, dg1_3]
        exact P_3_1
      · show r3 * rev9 r2 / 256 ^ 8 % 256 + digit r2 3 = 22
        rw [dt_3_2, dg2_3]
        exact P_3_2
  have M_4 : r4 ∈ cands 4 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2), (r3, rev9 r3)] := by
    have hdiag : diag 4 = 0 := rfl
    have e1 : preSum 4 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2), (r3, rev9 r3)] = R 0 4 + (R 1 4 + (R 2 4 + (R 3 4 + 0))) := by
      simp only [preSum, dg0_4, dg1_4, dg2_4, dg3_4]
    have e2 : preSq 4 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2), (r3, rev9 r3)] = R 0 4 * R 0 4 + (R 1 4 * R 1 4 + (R 2 4 * R 2 4 + (R 3 4 * R 3 4 + 0))) := by
      simp only [preSq, dg0_4, dg1_4, dg2_4, dg3_4]
    have e3 : preOf 4 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2), (r3, rev9 r3)] = R 0 4 + 256 * (R 1 4 + 256 * (R 2 4 + 256 * (R 3 4 + 256 * 0))) := by
      simp only [preOf, dg0_4, dg1_4, dg2_4, dg3_4]
    refine mem_cands 4 _ [R 4 5, R 4 6, R 4 7, R 4 8] r4 (by norm_num) rfl ?_ ?_ ?_ ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · rw [e1, hdiag]
      simp only [List.sum_cons, List.sum_nil]
      clear * - S_4
      omega
    · rw [e2, hdiag]
      simp only [sqSum]
      clear * - Q_4
      omega
    · rw [e3, hdiag, hr4]
      simp only [encL, enc9]
      ring
    · refine okRow_cons _ _ _ _ ?_ (okRow_cons _ _ _ _ ?_ (okRow_cons _ _ _ _ ?_ (okRow_cons _ _ _ _ ?_ (rfl))))
      · show r4 * rev9 r0 / 256 ^ 8 % 256 + digit r0 4 = 22
        rw [dt_4_0, dg0_4]
        exact P_4_0
      · show r4 * rev9 r1 / 256 ^ 8 % 256 + digit r1 4 = 22
        rw [dt_4_1, dg1_4]
        exact P_4_1
      · show r4 * rev9 r2 / 256 ^ 8 % 256 + digit r2 4 = 22
        rw [dt_4_2, dg2_4]
        exact P_4_2
      · show r4 * rev9 r3 / 256 ^ 8 % 256 + digit r3 4 = 22
        rw [dt_4_3, dg3_4]
        exact P_4_3
  have M_5 : r5 ∈ cands 5 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2), (r3, rev9 r3), (r4, rev9 r4)] := by
    have hdiag : diag 5 = 2 := rfl
    have e1 : preSum 5 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2), (r3, rev9 r3), (r4, rev9 r4)] = R 0 5 + (R 1 5 + (R 2 5 + (R 3 5 + (R 4 5 + 0)))) := by
      simp only [preSum, dg0_5, dg1_5, dg2_5, dg3_5, dg4_5]
    have e2 : preSq 5 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2), (r3, rev9 r3), (r4, rev9 r4)] = R 0 5 * R 0 5 + (R 1 5 * R 1 5 + (R 2 5 * R 2 5 + (R 3 5 * R 3 5 + (R 4 5 * R 4 5 + 0)))) := by
      simp only [preSq, dg0_5, dg1_5, dg2_5, dg3_5, dg4_5]
    have e3 : preOf 5 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2), (r3, rev9 r3), (r4, rev9 r4)] = R 0 5 + 256 * (R 1 5 + 256 * (R 2 5 + 256 * (R 3 5 + 256 * (R 4 5 + 256 * 0)))) := by
      simp only [preOf, dg0_5, dg1_5, dg2_5, dg3_5, dg4_5]
    refine mem_cands 5 _ [R 5 6, R 5 7, R 5 8] r5 (by norm_num) rfl ?_ ?_ ?_ ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · rw [e1, hdiag]
      simp only [List.sum_cons, List.sum_nil]
      clear * - S_5
      omega
    · rw [e2, hdiag]
      simp only [sqSum]
      clear * - Q_5
      omega
    · rw [e3, hdiag, hr5]
      simp only [encL, enc9]
      ring
    · refine okRow_cons _ _ _ _ ?_ (okRow_cons _ _ _ _ ?_ (okRow_cons _ _ _ _ ?_ (okRow_cons _ _ _ _ ?_ (okRow_cons _ _ _ _ ?_ (rfl)))))
      · show r5 * rev9 r0 / 256 ^ 8 % 256 + digit r0 5 = 22
        rw [dt_5_0, dg0_5]
        exact P_5_0
      · show r5 * rev9 r1 / 256 ^ 8 % 256 + digit r1 5 = 22
        rw [dt_5_1, dg1_5]
        exact P_5_1
      · show r5 * rev9 r2 / 256 ^ 8 % 256 + digit r2 5 = 22
        rw [dt_5_2, dg2_5]
        exact P_5_2
      · show r5 * rev9 r3 / 256 ^ 8 % 256 + digit r3 5 = 22
        rw [dt_5_3, dg3_5]
        exact P_5_3
      · show r5 * rev9 r4 / 256 ^ 8 % 256 + digit r4 5 = 22
        rw [dt_5_4, dg4_5]
        exact P_5_4
  have hs0 : sorted0 r0 = true := by
    unfold sorted0
    rw [dg0_1, dg0_2, dg0_3, dg0_4, dg0_5, dg0_6, dg0_7, dg0_8]
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨⟨⟨⟨⟨hsort.1, hsort.2.1⟩, hsort.2.2.1⟩, hsort.2.2.2.1⟩, hsort.2.2.2.2.1⟩, hsort.2.2.2.2.2⟩
  have h6 : dfs 0 6 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2), (r3, rev9 r3), (r4, rev9 r4), (r5, rev9 r5)] = true := rfl
  have h5 : dfs 1 5 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2), (r3, rev9 r3), (r4, rev9 r4)] = true := dfs_step 0 5 _ r5 M_5 h6
  have h4 : dfs 2 4 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2), (r3, rev9 r3)] = true := dfs_step 1 4 _ r4 M_4 h5
  have h3 : dfs 3 3 [(r0, rev9 r0), (r1, rev9 r1), (r2, rev9 r2)] = true := dfs_step 2 3 _ r3 M_3 h4
  have h2 : dfs 4 2 [(r0, rev9 r0), (r1, rev9 r1)] = true := dfs_step 3 2 _ r2 M_2 h3
  have h1 : dfs 5 1 [(r0, rev9 r0)] = true := dfs_step 4 1 _ r1 M_1 h2
  unfold search
  exact List.any_eq_true.mpr ⟨r0, List.mem_filter.mpr ⟨M_0, hs0⟩, h1⟩

end OrbitSearch

def IsOrbitMatrix (R : Fin 9 → Fin 9 → ℕ) : Prop :=
  (∀ i j, R i j = R j i) ∧
  (∀ i, R i i = if i = 0 ∨ 5 ≤ (i : ℕ) then 2 else 0) ∧
  (∀ i, ∑ j, R i j = 14) ∧
  (∀ i j, ∑ k, R i k * R j k + R i j = if i = j then 34 else 22)

theorem sum_univ_nine (g : Fin 9 → ℕ) :
    ∑ k, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [← add_assoc]
  rfl

theorem IsOrbitMatrix.le_five {R : Fin 9 → Fin 9 → ℕ} (hR : IsOrbitMatrix R) (i j : Fin 9) :
    R i j ≤ 5 := by
  have h := hR.2.2.2 i i
  simp only [↓reduceIte] at h
  have hle : R i j * R i j ≤ ∑ k, R i k * R i k :=
    Finset.single_le_sum (f := fun k => R i k * R i k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  nlinarith

theorem not_isOrbitMatrix_of_sorted (R : Fin 9 → Fin 9 → ℕ) (hR : IsOrbitMatrix R)
    (hsort : R 0 1 ≤ R 0 2 ∧ R 0 2 ≤ R 0 3 ∧ R 0 3 ≤ R 0 4 ∧ R 0 5 ≤ R 0 6 ∧ R 0 6 ≤ R 0 7 ∧
      R 0 7 ≤ R 0 8) : False := by
  have hb := hR.le_five
  obtain ⟨hsym, hdiag, hsum, hdot⟩ := hR
  have h := OrbitSearch.search_true R hb hsym ((hdiag 0).trans (by decide))
    ((hdiag 1).trans (by decide)) ((hdiag 2).trans (by decide)) ((hdiag 3).trans (by decide))
    ((hdiag 4).trans (by decide)) ((hdiag 5).trans (by decide))
    (fun i => by rw [← sum_univ_nine]; exact hsum i)
    (fun i j => by
      have h := hdot i j
      rw [sum_univ_nine] at h
      exact h) hsort
  rw [OrbitSearch.search_eq_false] at h
  exact Bool.false_ne_true h

def blockFun (τ₂ τ₁ : Fin 4 → Fin 4) (i : Fin 9) : Fin 9 :=
  if h0 : i.val = 0 then 0
  else if h : i.val < 5 then
    ⟨(τ₂ ⟨i.val - 1, by omega⟩).val + 1, by have := (τ₂ ⟨i.val - 1, by omega⟩).isLt; omega⟩
  else
    ⟨(τ₁ ⟨i.val - 5, by have := i.isLt; omega⟩).val + 5, by
      have := (τ₁ ⟨i.val - 5, by have := i.isLt; omega⟩).isLt; omega⟩

theorem blockFun_zero (τ₂ τ₁ : Fin 4 → Fin 4) : blockFun τ₂ τ₁ 0 = 0 := by
  simp [blockFun]

theorem blockFun_low (τ₂ τ₁ : Fin 4 → Fin 4) (k : Fin 4) :
    blockFun τ₂ τ₁ ⟨k.val + 1, by omega⟩ = ⟨(τ₂ k).val + 1, by omega⟩ := by
  have hk := k.isLt
  unfold blockFun
  rw [dite_eq_right_of_eq_false (by simp), dite_eq_left_of_eq_true (by simp; omega)]
  exact Fin.ext (by simp)

theorem blockFun_high (τ₂ τ₁ : Fin 4 → Fin 4) (k : Fin 4) :
    blockFun τ₂ τ₁ ⟨k.val + 5, by omega⟩ = ⟨(τ₁ k).val + 5, by omega⟩ := by
  have hk := k.isLt
  unfold blockFun
  rw [dite_eq_right_of_eq_false (by simp), dite_eq_right_of_eq_false (by simp)]
  exact Fin.ext (by simp)

theorem fin9_cases (i : Fin 9) :
    i = 0 ∨ (∃ k : Fin 4, i = ⟨k.val + 1, by omega⟩) ∨ ∃ k : Fin 4, i = ⟨k.val + 5, by omega⟩ := by
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h5 : i.val < 5
    · exact Or.inr (Or.inl ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨i.val - 5, by omega⟩, Fin.ext (by simp; omega)⟩)

theorem blockFun_leftInverse (τ₂ τ₁ : Equiv.Perm (Fin 4)) :
    Function.LeftInverse (blockFun τ₂.symm τ₁.symm) (blockFun τ₂ τ₁) := by
  intro i
  rcases fin9_cases i with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [blockFun_zero, blockFun_zero]
  · rw [blockFun_low, blockFun_low]
    exact Fin.ext (by simp)
  · rw [blockFun_high, blockFun_high]
    exact Fin.ext (by simp)

def blockPerm (τ₂ τ₁ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 9) where
  toFun := blockFun τ₂ τ₁
  invFun := blockFun τ₂.symm τ₁.symm
  left_inv := blockFun_leftInverse τ₂ τ₁
  right_inv := blockFun_leftInverse τ₂.symm τ₁.symm

theorem blockPerm_class (τ₂ τ₁ : Equiv.Perm (Fin 4)) (i : Fin 9) :
    (blockPerm τ₂ τ₁ i = 0 ∨ 5 ≤ (blockPerm τ₂ τ₁ i : ℕ)) ↔ (i = 0 ∨ 5 ≤ (i : ℕ)) := by
  change (blockFun τ₂ τ₁ i = 0 ∨ 5 ≤ (blockFun τ₂ τ₁ i : ℕ)) ↔ _
  rcases fin9_cases i with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [blockFun_zero]
  · rw [blockFun_low]
    have h1 := (τ₂ k).isLt
    have h2 := k.isLt
    simp only [Fin.ext_iff, Fin.val_zero]
    omega
  · rw [blockFun_high]
    simp only [Fin.ext_iff, Fin.val_zero]
    omega

theorem IsOrbitMatrix.reindex {R : Fin 9 → Fin 9 → ℕ} (hR : IsOrbitMatrix R)
    (π : Equiv.Perm (Fin 9))
    (hπ : ∀ i, (π i = 0 ∨ 5 ≤ (π i : ℕ)) ↔ (i = 0 ∨ 5 ≤ (i : ℕ))) :
    IsOrbitMatrix fun i j => R (π i) (π j) := by
  obtain ⟨hsym, hdiag, hsum, hdot⟩ := hR
  refine ⟨fun i j => hsym _ _, fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · change R (π i) (π i) = _
    rw [hdiag (π i)]
    simp only [hπ i]
  · change ∑ j, R (π i) (π j) = 14
    rw [← hsum (π i)]
    exact Equiv.sum_comp π (fun j => R (π i) j)
  · change ∑ k, R (π i) (π k) * R (π j) (π k) + R (π i) (π j) = _
    have h := hdot (π i) (π j)
    rw [← Equiv.sum_comp π (fun k => R (π i) k * R (π j) k)] at h
    rw [h]
    simp only [π.injective.eq_iff]

theorem not_isOrbitMatrix (R : Fin 9 → Fin 9 → ℕ) : ¬ IsOrbitMatrix R := by
  intro hR
  obtain ⟨g₂, hg₂⟩ : ∃ g : Fin 4 → ℕ, g = fun k => R 0 ⟨k.val + 1, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ g : Fin 4 → ℕ, g = fun k => R 0 ⟨k.val + 5, by omega⟩ := ⟨_, rfl⟩
  have hm₂ := Tuple.monotone_sort g₂
  have hm₁ := Tuple.monotone_sort g₁
  have hR' := hR.reindex (blockPerm (Tuple.sort g₂) (Tuple.sort g₁)) (blockPerm_class _ _)
  apply not_isOrbitMatrix_of_sorted _ hR'
  have h0 : blockPerm (Tuple.sort g₂) (Tuple.sort g₁) 0 = 0 :=
    blockFun_zero (Tuple.sort g₂) (Tuple.sort g₁)
  have hlow : ∀ k : Fin 4, R (blockPerm (Tuple.sort g₂) (Tuple.sort g₁) 0)
      (blockPerm (Tuple.sort g₂) (Tuple.sort g₁) ⟨k.val + 1, by omega⟩) =
      g₂ (Tuple.sort g₂ k) := by
    intro k
    rw [h0]
    have h := blockFun_low (Tuple.sort g₂) (Tuple.sort g₁) k
    change blockPerm (Tuple.sort g₂) (Tuple.sort g₁) ⟨k.val + 1, _⟩ = _ at h
    rw [h, hg₂]
  have hhigh : ∀ k : Fin 4, R (blockPerm (Tuple.sort g₂) (Tuple.sort g₁) 0)
      (blockPerm (Tuple.sort g₂) (Tuple.sort g₁) ⟨k.val + 5, by omega⟩) =
      g₁ (Tuple.sort g₁ k) := by
    intro k
    rw [h0]
    have h := blockFun_high (Tuple.sort g₂) (Tuple.sort g₁) k
    change blockPerm (Tuple.sort g₂) (Tuple.sort g₁) ⟨k.val + 5, _⟩ = _ at h
    rw [h, hg₁]
  have l0 := hlow 0
  have l1 := hlow 1
  have l2 := hlow 2
  have l3 := hlow 3
  have u0 := hhigh 0
  have u1 := hhigh 1
  have u2 := hhigh 2
  have u3 := hhigh 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (l0.trans_le (hm₂ (by decide : (0 : Fin 4) ≤ 1))).trans l1.symm.le
  · exact (l1.trans_le (hm₂ (by decide : (1 : Fin 4) ≤ 2))).trans l2.symm.le
  · exact (l2.trans_le (hm₂ (by decide : (2 : Fin 4) ≤ 3))).trans l3.symm.le
  · exact (u0.trans_le (hm₁ (by decide : (0 : Fin 4) ≤ 1))).trans u1.symm.le
  · exact (u1.trans_le (hm₁ (by decide : (1 : Fin 4) ≤ 2))).trans u2.symm.le
  · exact (u2.trans_le (hm₁ (by decide : (2 : Fin 4) ≤ 3))).trans u3.symm.le

end Conway99
