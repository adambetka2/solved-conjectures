module

public import Mathlib.Data.Fin.Tuple.Sort
public import SquareGap.FibreLoss
public import SquareGap.RowNumbers

@[expose] public section
set_option autoImplicit false

open Finset
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

namespace Results.YMSquareBound

def frac (n : ℕ) : ℚ := n / N

structure Table (m : ℕ) where
  β : ℕ
  g : ℕ
  T : ℕ
  U : ℕ
  l₀ : ℕ
  l₁ : ℕ
  cut : Fin (m + 1) → ℕ
  w : Fin m → ℕ
  s₂ : Fin m → ℕ
  s₃ : Fin m → ℕ
  s₄ : Fin m → ℕ
  u : Fin m → ℕ
  c : Fin m → ℕ
  o : Fin m → ℕ
  x : Fin m → ℕ
  y : Fin m → ℕ
  z : Fin m → ℕ
  p : Fin m → ℕ
  q : Fin m → ℕ
  pp : Fin m → Fin m → ℕ
  qq : Fin m → Fin m → ℕ

namespace Table

variable {m : ℕ} (τ : Table m)

def lo (c : Fin m) : ℚ := frac (τ.cut c.castSucc)

def hi (c : Fin m) : ℚ := frac (τ.cut c.succ)

def t (c : Fin m) : ℚ := frac τ.β * τ.hi c * frac (τ.u c)

def mb (c : Fin m) : ℚ := τ.hi c * frac (τ.c c)

def arc (n : ℕ) : ℚ := 1 / (2 * (frac n + 3) * (1 + frac n) ^ 2)

def e (c : Fin m) : ℚ := (2 / 3 * arc (τ.o c) + 1 / 3 * arc (τ.x c)) * (frac τ.β * τ.hi c) ^ 2

def ww (c : Fin m) : ℚ := (2 / 3 * arc (τ.o c) + 1 / 3 * arc (τ.z c)) * τ.hi c ^ 2

def mm (c : Fin m) : ℚ := 1 - 3 / (2 + frac (τ.y c))

def ClassOk (c : Fin m) : Prop :=
  τ.w c ≤ N ∧ 0 < τ.s₂ c ∧ 0 < τ.s₃ c ∧ 0 < τ.s₄ c ∧ 0 < τ.u c ∧ 0 < τ.c c ∧
  1 - frac τ.g * (2 - frac (τ.w c)) ≤ frac τ.l₀ + frac τ.l₁ * τ.lo c ^ 2 ∧
  (1 / frac (τ.s₂ c) ^ 2 - 1) ^ 2 ≤ 9 + max (τ.lo c - frac τ.β) 0 ^ 2 ∧
  (1 / frac (τ.s₃ c) ^ 2 - 1) ^ 2 ≤ 9 + max (τ.lo c - frac τ.T) 0 ^ 2 ∧
  (1 / frac (τ.s₄ c) ^ 2 - 1) ^ 2 ≤ 9 + max (τ.lo c - frac τ.U) 0 ^ 2 ∧
  (1 / frac (τ.u c) - 1) ^ 2 ≤ 9 + (τ.hi c ^ 2 + frac τ.β ^ 2) ∧
  (1 / frac (τ.c c) - 1) ^ 2 ≤ 9 + τ.hi c ^ 2 ∧
  frac (τ.o c) ^ 2 ≤ 9 + τ.lo c ^ 2 ∧
  frac (τ.x c) ^ 2 ≤ 9 + max (τ.lo c - frac τ.β) 0 ^ 2 ∧
  frac (τ.z c) ^ 2 ≤ 9 + max (τ.lo c - frac τ.T) 0 ^ 2 ∧
  4 + (τ.hi c + frac τ.T) ^ 2 ≤ frac (τ.y c) ^ 2 ∧
  τ.t c ≤ frac τ.T ∧ τ.e c + τ.e c ^ 2 < 1 ∧
  τ.t c ≤ frac (τ.p c) * (1 - (τ.e c + τ.e c ^ 2)) ∧
  (τ.e c + τ.e c ^ 2) + (τ.e c + τ.e c ^ 2) ^ 2 ≤ frac (τ.q c) * (1 - (τ.e c + τ.e c ^ 2))

instance (c : Fin m) : Decidable (τ.ClassOk c) := by unfold ClassOk; infer_instance

def err (k l : Fin m) : ℚ := τ.e k * τ.mm l + τ.t k ^ 2 * τ.ww l

def CrossOk (k l : Fin m) : Prop :=
  τ.t k * τ.mb l ≤ frac τ.U ∧ τ.err k l + τ.err k l ^ 2 < 1 ∧
  τ.t k * τ.mb l ≤ frac (τ.pp k l) * (1 - (τ.err k l + τ.err k l ^ 2)) ∧
  (τ.err k l + τ.err k l ^ 2) + (τ.err k l + τ.err k l ^ 2) ^ 2 ≤ frac (τ.qq k l) * (1 - (τ.err k l + τ.err k l ^ 2))

instance (k l : Fin m) : Decidable (τ.CrossOk k l) := by unfold CrossOk; infer_instance

def Sound : Prop := τ.β ≤ N ∧ τ.T ≤ N ∧ τ.U ≤ N ∧ (∀ c, τ.ClassOk c) ∧ ∀ k l, τ.CrossOk k l

instance : Decidable τ.Sound := by unfold Sound; infer_instance

variable (c : Fin 4 → Fin m)

def a (i j : Fin 4) : ℕ := τ.β * (τ.s₂ (c i) * τ.s₂ (c j)) / N ^ 2 + 1

def b (i j k : Fin 4) : ℕ := τ.p (c k) * (τ.s₃ (c i) * τ.s₃ (c j)) / N ^ 2 + τ.q (c k) + 1

def twin (i j k l : Fin 4) : ℕ := τ.pp (c k) (c l) * (τ.s₄ (c i) * τ.s₄ (c j)) / N ^ 2 + τ.qq (c k) (c l) + 1

def d (i j : Fin 4) : ℕ := min (τ.twin c i j (fst i j) (snd i j)) (τ.twin c i j (snd i j) (fst i j))

def check : Bool :=
  store₁ (fun i => τ.s₃ (c i)) fun s => store₁ (fun i => τ.p (c i)) fun p => store₁ (fun i => τ.q (c i)) fun q =>
  store₁ (fun i => τ.w (c i)) fun w => store₆ (τ.a c) fun A => store₆ (τ.d c) fun D =>
    Row.verdict A D (fun i j k => p k * (s i * s j) / N ^ 2 + q k + 1) w τ.g

lemma fst_comm : ∀ i j : Fin 4, fst i j = fst j i := by decide

lemma snd_comm : ∀ i j : Fin 4, snd i j = snd j i := by decide

lemma a_comm (i j : Fin 4) : τ.a c i j = τ.a c j i := by unfold a; rw [mul_comm (τ.s₂ (c i))]

lemma b_comm (i j k : Fin 4) : τ.b c i j k = τ.b c j i k := by unfold b; rw [mul_comm (τ.s₃ (c i))]

lemma twin_comm (i j k l : Fin 4) : τ.twin c i j k l = τ.twin c j i k l := by
  unfold twin; rw [mul_comm (τ.s₄ (c i))]

lemma d_comm (i j : Fin 4) : τ.d c i j = τ.d c j i := by
  unfold d; rw [fst_comm i j, snd_comm i j, τ.twin_comm c i j, τ.twin_comm c i j]

lemma div_up (n k : ℕ) (hk : 0 < k) : (n : ℝ) ≤ ((n / k + 1 : ℕ) : ℝ) * k := by
  have := Nat.lt_div_mul_add (a := n) hk
  have h : n ≤ (n / k + 1) * k := by rw [add_mul, one_mul]; omega
  exact_mod_cast h

lemma cast_frac (n : ℕ) : ((frac n : ℚ) : ℝ) = (n : ℝ) / N := by unfold frac; push_cast; rfl

lemma frac_nonneg (n : ℕ) : 0 ≤ frac n := by unfold frac; positivity

lemma frac_pos {n : ℕ} (h : 0 < n) : 0 < frac n := by
  unfold frac
  exact div_pos (by exact_mod_cast h) (by unfold N; norm_num)

theorem grade (h : τ.Sound) (c : Fin m) : Grade (frac τ.β : ℚ) (frac τ.T : ℚ) (frac τ.U : ℚ) (τ.lo c : ℚ) (τ.hi c : ℚ)
    (frac (τ.s₂ c) : ℚ) (frac (τ.s₃ c) : ℚ) (frac (τ.s₄ c) : ℚ) (τ.t c : ℚ) (τ.mb c : ℚ) (τ.e c : ℚ) (τ.ww c : ℚ)
    (τ.mm c : ℚ) := by
  obtain ⟨-, -, -, ok, -⟩ := h
  obtain ⟨-, p2, p3, p4, pu, pw, -, k2, k3, k4, ku, kw, ko, kx, kz, ky, tT, -⟩ := ok c
  have β0 := frac_nonneg τ.β
  have hi0 : 0 ≤ τ.hi c := frac_nonneg _
  have β0' : (0 : ℝ) ≤ (frac τ.β : ℚ) := by exact_mod_cast β0
  have lo0 : (0 : ℝ) ≤ (τ.lo c : ℚ) := by exact_mod_cast frac_nonneg _
  have po' : (0 : ℝ) ≤ (frac (τ.o c) : ℚ) := by exact_mod_cast frac_nonneg _
  have px' : (0 : ℝ) ≤ (frac (τ.x c) : ℚ) := by exact_mod_cast frac_nonneg _
  have pz' : (0 : ℝ) ≤ (frac (τ.z c) : ℚ) := by exact_mod_cast frac_nonneg _
  refine ⟨root_le (by exact_mod_cast frac_pos p2) (by exact_mod_cast k2),
    root_le (by exact_mod_cast frac_pos p3) (by exact_mod_cast k3),
    root_le (by exact_mod_cast frac_pos p4) (by exact_mod_cast k4), fun b r hb hbβ hr hrR => ?_, by exact_mod_cast tT,
    fun θ r hθ hr hrR => ?_, ?_, fun b r hb hbβ hr hlo hhi => ?_, fun θ r hθ hθT hr hlo hhi => ?_, ?_, ?_⟩
  · refine drop_bound (c := ((frac (τ.u c) : ℚ) : ℝ)) (by exact_mod_cast frac_pos pu) (by exact_mod_cast ku) (le_of_eq ?_)
      hb hbβ hr hrR
    unfold t; push_cast; ring
  · have := turn_bound (c := ((frac (τ.c c) : ℚ) : ℝ)) (by exact_mod_cast frac_pos pw) (by exact_mod_cast kw) hθ hr hrR
    refine this.trans (le_of_eq ?_)
    unfold mb; push_cast; ring
  · have : 0 ≤ τ.mb c := mul_nonneg hi0 (frac_nonneg _)
    exact_mod_cast this
  · have h1 := sag_le lo0 po' px' (by exact_mod_cast ko) (by exact_mod_cast kx) hbβ hlo
    have h2 : (b * r) ^ 2 ≤ (((frac τ.β : ℚ) : ℝ) * (τ.hi c : ℚ)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hb hr) (mul_le_mul hbβ hhi hr β0') 2
    refine (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    unfold e arc; push_cast; ring
  · have h1 := sag_le lo0 po' pz' (by exact_mod_cast ko) (by exact_mod_cast kz) hθT hlo
    have h2 : r ^ 2 ≤ (((τ.hi c : ℚ) : ℝ)) ^ 2 := pow_le_pow_left₀ hr hhi 2
    refine (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    unfold ww arc; push_cast; ring
  · have : 0 ≤ τ.ww c := by have := frac_nonneg (τ.z c); have := frac_nonneg (τ.o c); unfold ww arc; positivity
    exact_mod_cast this
  · refine (wide_bound (y := ((frac (τ.y c) : ℚ) : ℝ)) (by exact_mod_cast frac_nonneg _) (by exact_mod_cast ky)).trans
      (le_of_eq ?_)
    unfold mm; push_cast; ring

lemma blur_split {x s n P Q : ℝ} (hn : n < 1) (s0 : 0 ≤ s) (hP : x ≤ P * (1 - n)) (hQ : n + n ^ 2 ≤ Q * (1 - n)) :
    (x * s + n + n ^ 2) / (1 - n) ≤ P * s + Q := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hP s0]

lemma round (p s s' : ℕ) : (p : ℝ) / N * ((s : ℝ) / N * ((s' : ℝ) / N)) ≤ ((p * (s * s') / N ^ 2 + 1 : ℕ) : ℝ) / N := by
  have n0 := N_pos
  have := div_up (p * (s * s')) (N ^ 2) (by unfold N; norm_num)
  have e : (p : ℝ) / N * ((s : ℝ) / N * ((s' : ℝ) / N)) = p * (s * s') / N ^ 3 := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) n0]
  push_cast at this ⊢
  calc _ ≤ (((p * (s * s') / N ^ 2 : ℕ) : ℝ) + 1) * N ^ 2 * N := mul_le_mul_of_nonneg_right this n0.le
    _ = _ := by ring

lemma last_perm (σ : Equiv.Perm (Fin 4)) {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    σ (last i j l) = last (σ i) (σ j) (σ l) := by
  obtain ⟨h1, h2, h3, -⟩ := last_spec i j l hij hil hjl
  obtain ⟨-, -, -, all⟩ := last_spec (σ i) (σ j) (σ l) (σ.injective.ne hij) (σ.injective.ne hil) (σ.injective.ne hjl)
  rcases all (σ (last i j l)) with h | h | h | h
  · exact absurd (σ.injective h) h1
  · exact absurd (σ.injective h) h2
  · exact absurd (σ.injective h) h3
  · exact h

lemma rest_perm (σ : Equiv.Perm (Fin 4)) {i j : Fin 4} (hij : i ≠ j) :
    (σ (fst i j) = fst (σ i) (σ j) ∧ σ (snd i j) = snd (σ i) (σ j)) ∨
      (σ (fst i j) = snd (σ i) (σ j) ∧ σ (snd i j) = fst (σ i) (σ j)) := by
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := rest_spec i j hij
  obtain ⟨-, -, -, -, -, all⟩ := rest_spec (σ i) (σ j) (σ.injective.ne hij)
  have pick : ∀ e, e ≠ i → e ≠ j → σ e = fst (σ i) (σ j) ∨ σ e = snd (σ i) (σ j) := fun e h1 h2 => by
    rcases all (σ e) with h | h | h | h
    · exact absurd (σ.injective h) h1
    · exact absurd (σ.injective h) h2
    · exact Or.inl h
    · exact Or.inr h
  rcases pick _ h1 h2 with a | a <;> rcases pick _ h3 h4 with b | b
  · exact absurd (σ.injective (a.trans b.symm)) h0
  · exact Or.inl ⟨a, b⟩
  · exact Or.inr ⟨a, b⟩
  · exact absurd (σ.injective (a.trans b.symm)) h0

theorem exists_class (first : τ.cut 0 = 0) {x : ℝ} (hx : 0 ≤ x) (top : x ≤ (frac (τ.cut (Fin.last m)) : ℚ)) (hm : 0 < m) :
    ∃ c : Fin m, ((τ.lo c : ℚ) : ℝ) ≤ x ∧ x ≤ (τ.hi c : ℚ) := by
  have step : ∀ n (hn : n < m), x ≤ ((frac (τ.cut ⟨n + 1, by omega⟩) : ℚ) : ℝ) →
      ∃ c : Fin m, ((τ.lo c : ℚ) : ℝ) ≤ x ∧ x ≤ (τ.hi c : ℚ) := by
    intro n
    induction n with
    | zero =>
      intro hn h
      refine ⟨⟨0, hn⟩, le_trans (le_of_eq ?_) hx, h⟩
      have : τ.lo ⟨0, hn⟩ = 0 := by change frac (τ.cut 0) = 0; rw [first]; simp [frac]
      rw [this]; norm_num
    | succ n ih =>
      intro hn h
      rcases le_total x ((frac (τ.cut ⟨n + 1, by omega⟩) : ℚ) : ℝ) with h1 | h1
      · exact ih (by omega) h1
      · exact ⟨⟨n + 1, hn⟩, h1, h⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact step n (by omega) top

lemma twin_bound (sound : τ.Sound) (i j k l : Fin 4) :
    twice (fun i => ((frac (τ.s₄ (c i)) : ℚ) : ℝ)) (fun i => ((τ.t (c i) : ℚ) : ℝ))
      (fun i => ((τ.mb (c i) : ℚ) : ℝ)) (fun i => ((τ.e (c i) : ℚ) : ℝ)) (fun i => ((τ.ww (c i) : ℚ) : ℝ))
      (fun i => ((τ.mm (c i) : ℚ) : ℝ)) i j k l ≤ (τ.twin c i j k l : ℝ) / N := by
  obtain ⟨-, h1, h2, h3⟩ := sound.2.2.2.2 (c k) (c l)
  have r1 : (((τ.err (c k) (c l) : ℚ) : ℝ)) + ((τ.err (c k) (c l) : ℚ) : ℝ) ^ 2 < 1 := by exact_mod_cast h1
  have r2 : ((τ.t (c k) : ℚ) : ℝ) * ((τ.mb (c l) : ℚ) : ℝ) ≤ ((frac (τ.pp (c k) (c l)) : ℚ) : ℝ) *
      (1 - (((τ.err (c k) (c l) : ℚ) : ℝ) + ((τ.err (c k) (c l) : ℚ) : ℝ) ^ 2)) := by exact_mod_cast h2
  have r3 : (((τ.err (c k) (c l) : ℚ) : ℝ) + ((τ.err (c k) (c l) : ℚ) : ℝ) ^ 2) +
      (((τ.err (c k) (c l) : ℚ) : ℝ) + ((τ.err (c k) (c l) : ℚ) : ℝ) ^ 2) ^ 2 ≤ ((frac (τ.qq (c k) (c l)) : ℚ) : ℝ) *
      (1 - (((τ.err (c k) (c l) : ℚ) : ℝ) + ((τ.err (c k) (c l) : ℚ) : ℝ) ^ 2)) := by exact_mod_cast h3
  have s0 : (0 : ℝ) ≤ ((frac (τ.s₄ (c i)) : ℚ) : ℝ) * ((frac (τ.s₄ (c j)) : ℚ) : ℝ) :=
    mul_nonneg (by exact_mod_cast frac_nonneg _) (by exact_mod_cast frac_nonneg _)
  have main := blur_split r1 s0 r2 r3
  have e : ((τ.err (c k) (c l) : ℚ) : ℝ) = ((τ.e (c k) : ℚ) : ℝ) * ((τ.mm (c l) : ℚ) : ℝ) +
      ((τ.t (c k) : ℚ) : ℝ) ^ 2 * ((τ.ww (c l) : ℚ) : ℝ) := by unfold err; push_cast; rfl
  unfold twice blur
  rw [← e]
  refine main.trans ?_
  have rr := round (τ.pp (c k) (c l)) (τ.s₄ (c i)) (τ.s₄ (c j))
  rw [cast_frac, cast_frac, cast_frac, cast_frac]
  unfold twin
  rw [show τ.pp (c k) (c l) * (τ.s₄ (c i) * τ.s₄ (c j)) / N ^ 2 + τ.qq (c k) (c l) + 1 =
    (τ.pp (c k) (c l) * (τ.s₄ (c i) * τ.s₄ (c j)) / N ^ 2 + 1) + τ.qq (c k) (c l) by ring, Nat.cast_add, add_div]
  exact add_le_add rr le_rfl

theorem pairs (sound : τ.Sound) {b : ℝ} {h : Fin 4 → Fin 4 → ℝ} (hb : 0 ≤ b) (hbβ : b ≤ (τ.β : ℝ) / N)
    (low : ∀ i, ((τ.lo (c i) : ℚ) : ℝ) ≤ size h i) (high : ∀ i, size h i ≤ (τ.hi (c i) : ℚ)) :
    (layers (squareAction b h)).Pairs (fun i j => (mirror (τ.a c) i j : ℝ) / N) (fun i j => (mirror (τ.d c) i j : ℝ) / N)
      fun i j l => (τ.b c i j (last i j l) : ℝ) / N := by
  obtain ⟨β1, T1, U1, ok, cross⟩ := id sound
  have small : ∀ {n : ℕ}, n ≤ N → ((frac n : ℚ) : ℝ) ≤ 1 := fun {n} hn => by
    rw [cast_frac, div_le_one N_pos]; exact Nat.cast_le.mpr hn
  have E : ∀ k, _ := fun k => (ok (c k)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have main := pairs_of_grades (fun i => τ.grade sound (c i)) (small β1) (small T1) (small U1)
    (fun k l => by exact_mod_cast (cross (c k) (c l)).1) (fun k => by exact_mod_cast (E k).1)
    (fun k l => by have := (cross (c k) (c l)).2.1; unfold err at this; exact_mod_cast this) hb
    (by rw [cast_frac]; exact hbβ) low high
  refine main.weaken (fun _ _ => div_nonneg (Nat.cast_nonneg _) N_pos.le) (fun _ _ => div_nonneg (Nat.cast_nonneg _) N_pos.le)
    (fun i j hij => ?_) (fun i j hij => ?_) fun i j l => ?_
  · rw [mirror_of (τ.a_comm c) hij, cast_frac, cast_frac, cast_frac]; exact round _ _ _
  · have e : ((τ.d c i j : ℕ) : ℝ) / N = min ((τ.twin c i j (fst i j) (snd i j) : ℝ) / N) ((τ.twin c i j (snd i j) (fst i j) : ℝ) / N) := by
      unfold Table.d
      rw [Nat.cast_min, min_div_div_right N_pos.le]
    rw [mirror_of (τ.d_comm c) hij, e]
    exact min_le_min (τ.twin_bound c sound _ _ _ _) (τ.twin_bound c sound _ _ _ _)
  · set k := last i j l
    obtain ⟨h1, h2, h3⟩ := E k
    have r1 : (((τ.e (c k) : ℚ) : ℝ)) + ((τ.e (c k) : ℚ) : ℝ) ^ 2 < 1 := by exact_mod_cast h1
    have r2 : ((τ.t (c k) : ℚ) : ℝ) ≤ ((frac (τ.p (c k)) : ℚ) : ℝ) *
        (1 - (((τ.e (c k) : ℚ) : ℝ) + ((τ.e (c k) : ℚ) : ℝ) ^ 2)) := by exact_mod_cast h2
    have r3 : (((τ.e (c k) : ℚ) : ℝ) + ((τ.e (c k) : ℚ) : ℝ) ^ 2) +
        (((τ.e (c k) : ℚ) : ℝ) + ((τ.e (c k) : ℚ) : ℝ) ^ 2) ^ 2 ≤ ((frac (τ.q (c k)) : ℚ) : ℝ) *
        (1 - (((τ.e (c k) : ℚ) : ℝ) + ((τ.e (c k) : ℚ) : ℝ) ^ 2)) := by exact_mod_cast h3
    have s0 : (0 : ℝ) ≤ ((frac (τ.s₃ (c i)) : ℚ) : ℝ) * ((frac (τ.s₃ (c j)) : ℚ) : ℝ) :=
      mul_nonneg (by exact_mod_cast frac_nonneg _) (by exact_mod_cast frac_nonneg _)
    have main := blur_split r1 s0 r2 r3
    unfold blur
    refine main.trans ?_
    have rr := round (τ.p (c k)) (τ.s₃ (c i)) (τ.s₃ (c j))
    rw [cast_frac, cast_frac, cast_frac, cast_frac]
    unfold Table.b
    rw [show τ.p (c k) * (τ.s₃ (c i) * τ.s₃ (c j)) / N ^ 2 + τ.q (c k) + 1 =
      (τ.p (c k) * (τ.s₃ (c i) * τ.s₃ (c j)) / N ^ 2 + 1) + τ.q (c k) by ring, Nat.cast_add, add_div]
    exact add_le_add rr le_rfl

theorem weighted (hm : 0 < m) (sound : τ.Sound) (first : τ.cut 0 = 0) (top : 5 * τ.β ≤ τ.cut (Fin.last m))
    (good : ∀ c₀ c₁ c₂ c₃, c₀ ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ c₃ → τ.check ![c₀, c₁, c₂, c₃] = true) {b : ℝ}
    {h : Fin 4 → Fin 4 → ℝ} (hb : 0 ≤ b) (hbβ : b ≤ (τ.β : ℝ) / N) (hh : ∀ i, size h i ≤ 5 * ((τ.β : ℝ) / N)) :
    ∃ c : Fin 4 → Fin m, (∀ i, ((τ.lo (c i) : ℚ) : ℝ) ≤ size h i) ∧
      Weighted (squareAction b h) ((τ.g : ℝ) / N) fun i => (τ.w (c i) : ℝ) / N := by
  have top' : 5 * ((τ.β : ℝ) / N) ≤ (frac (τ.cut (Fin.last m)) : ℚ) := by
    rw [cast_frac, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast top) N_pos.le
  have pick : ∀ i, ∃ c : Fin m, ((τ.lo c : ℚ) : ℝ) ≤ size h i ∧ size h i ≤ (τ.hi c : ℚ) := fun i =>
    τ.exists_class first (Real.sqrt_nonneg _) ((hh i).trans top') hm
  choose c low high using pick
  refine ⟨c, low, ?_⟩
  set σ := Tuple.sort c
  have mono : Monotone (c ∘ σ) := Tuple.monotone_sort c
  have all : τ.check (c ∘ σ) = true := by
    have e : c ∘ σ = ![(c ∘ σ) 0, (c ∘ σ) 1, (c ∘ σ) 2, (c ∘ σ) 3] := by funext i; fin_cases i <;> rfl
    rw [e]
    exact good _ _ _ _ (mono (by decide)) (mono (by decide)) (mono (by decide))
  unfold check at all
  simp only [store₁_eq, store₆_eq] at all
  obtain ⟨A, B, r, K, v, Y, μ, num⟩ := Row.numbers (A := mirror (τ.a (c ∘ σ))) (D := mirror (τ.d (c ∘ σ)))
    (B := τ.b (c ∘ σ)) (w := fun i => τ.w ((c ∘ σ) i)) (fun i => (sound.2.2.2.1 _).1) (mirror_comm _) (mirror_comm _)
    (τ.b_comm _) all
  have da : ∀ i j, mirror (τ.a (c ∘ σ)) i j = mirror (τ.a c) (σ i) (σ j) := fun i j => by
    by_cases hij : i = j
    · subst hij
      have diag : ∀ (f : Fin 4 → Fin 4 → ℕ) k, mirror f k k = 0 := fun f k => by fin_cases k <;> rfl
      rw [diag, diag]
    · rw [mirror_of (τ.a_comm _) hij, mirror_of (τ.a_comm _) (σ.injective.ne hij)]; rfl
  have dd : ∀ i j, mirror (τ.d (c ∘ σ)) i j = mirror (τ.d c) (σ i) (σ j) := fun i j => by
    by_cases hij : i = j
    · subst hij
      have diag : ∀ (f : Fin 4 → Fin 4 → ℕ) k, mirror f k k = 0 := fun f k => by fin_cases k <;> rfl
      rw [diag, diag]
    · rw [mirror_of (τ.d_comm _) hij, mirror_of (τ.d_comm _) (σ.injective.ne hij)]
      unfold d twin
      simp only [Function.comp_apply]
      rcases rest_perm σ hij with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      exact min_comm _ _
  have db : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → τ.b (c ∘ σ) i j (last i j l) = τ.b c (σ i) (σ j) (last (σ i) (σ j) (σ l)) :=
    fun i j l h1 h2 h3 => by
      unfold Table.b
      simp only [Function.comp_apply]
      rw [last_perm σ h1 h2 h3]
  have P := τ.pairs c sound hb hbβ low high
  refine weighted_of_pairs P σ (K := K) (v := v) (Y := Y) (μ := μ) (A := A) (B := B) (r := r) ?_
    (div_nonneg (Nat.cast_nonneg _) N_pos.le)
  refine num.congr (fun i j => by rw [da]) (fun i j => by rw [dd]) fun i j l h1 h2 h3 => by rw [db i j l h1 h2 h3]

theorem square_loss (hm : 0 < m) (sound : τ.Sound) (first : τ.cut 0 = 0) (top : 5 * τ.β ≤ τ.cut (Fin.last m))
    (good : ∀ c₀ c₁ c₂ c₃, c₀ ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ c₃ → τ.check ![c₀, c₁, c₂, c₃] = true) {b : ℝ}
    {h : Fin 4 → Fin 4 → ℝ} (hb : 0 ≤ b) (hbβ : b ≤ (τ.β : ℝ) / N) (hh : ∀ i, size h i ≤ 5 * ((τ.β : ℝ) / N)) :
    HasLoss (squareAction b h) fun i => (τ.l₀ : ℝ) / N + (τ.l₁ : ℝ) / N * qnormSq (h i) := by
  obtain ⟨c, low, main⟩ := τ.weighted hm sound first top good hb hbβ hh
  refine (main.loss (div_nonneg (Nat.cast_nonneg _) N_pos.le)).mono fun i => ?_
  have h1 := (sound.2.2.2.1 (c i)).2.2.2.2.2.2.1
  have h2 : (1 : ℝ) - ((frac τ.g : ℚ) : ℝ) * (2 - ((frac (τ.w (c i)) : ℚ) : ℝ)) ≤
      ((frac τ.l₀ : ℚ) : ℝ) + ((frac τ.l₁ : ℚ) : ℝ) * ((τ.lo (c i) : ℚ) : ℝ) ^ 2 := by exact_mod_cast h1
  rw [cast_frac, cast_frac, cast_frac, cast_frac] at h2
  refine h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) N_pos.le)))
  have lo0 : (0 : ℝ) ≤ ((τ.lo (c i) : ℚ) : ℝ) := by exact_mod_cast frac_nonneg _
  calc ((τ.lo (c i) : ℚ) : ℝ) ^ 2 ≤ size h i ^ 2 := pow_le_pow_left₀ lo0 (low i) 2
    _ = qnormSq (h i) := Real.sq_sqrt (qnormSq_nonneg _)

theorem square_gap (hm : 0 < m) (sound : τ.Sound) (first : τ.cut 0 = 0) (top : 5 * τ.β ≤ τ.cut (Fin.last m))
    (good : ∀ c₀ c₁ c₂ c₃, c₀ ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ c₃ → τ.check ![c₀, c₁, c₂, c₃] = true) {b : ℝ}
    {h : Fin 4 → Fin 4 → ℝ} (hb : 0 ≤ b) (hbβ : b ≤ (τ.β : ℝ) / N) (hh : ∀ i, size h i ≤ 5 * ((τ.β : ℝ) / N)) :
    HasGap (squareAction b h) ((τ.g : ℝ) / N) := by
  obtain ⟨c, -, main⟩ := τ.weighted hm sound first top good hb hbβ hh
  exact main.gap fun i => (div_le_one N_pos).mpr (Nat.cast_le.mpr (sound.2.2.2.1 _).1)

end Table

end Results.YMSquareBound
