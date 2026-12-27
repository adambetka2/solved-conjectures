module

public import SquareGap.LinkLayers

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

namespace Results.YMSquareBound

section Levels

variable {b : ℝ} {h : Fin 4 → Fin 4 → ℝ}

abbrev size (h : Fin 4 → Fin 4 → ℝ) (i : Fin 4) : ℝ := √(qnormSq (h i))

lemma pairing_cases {i j : Fin 4} (hij : i ≠ j) (m : Fin 2) : pairing i j hij m = i ∨ pairing i j hij m = j := by
  fin_cases m
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma reach_pairing (b : ℝ) (k : Fin 4 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    reach b (fun m => k (pairing i j hij m)) = b * (root (k i) * root (k j)) := rfl

theorem bound_two (hb : 0 ≤ b) {k : Fin 4 → ℝ} (hk : ∀ i, 0 ≤ k i) (strong : ∀ i, k i = 0 ∨ k i + b ≤ size h i)
    {i j : Fin 4} (hij : i ≠ j) (hlt : b * (root (k i) * root (k j)) < 1) :
    (layers (squareAction b h)).Bound (Layers.pinned i j) i j (b * (root (k i) * root (k j))) := by
  obtain ⟨e1, e2, -, hi, hj⟩ := Layers.insert_pinned hij
  have all : insert i (insert j (Layers.pinned i j)) = univ := by rw [e1]; exact insert_erase (mem_univ i)
  exact bound_of_linked hij hi hj (mul_nonneg hb (mul_pos (root_pos _) (root_pos _)).le) (fun _ _ => rfl)
    (fun e he => absurd (all ▸ mem_univ e) he) fun V => linked_square hb (fun m => hk _)
      (by rw [reach_pairing b k hij]; exact hlt) _ (fun m => strong _) V

theorem bound_one (hb : 0 ≤ b) {i j l k : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hki : k ≠ i) (hkj : k ≠ j)
    (hkl : k ≠ l) (all : ∀ e, e = i ∨ e = j ∨ e = l ∨ e = k) (t0 : 0 ≤ drop b (size h k)) {q : Fin 4 → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hlt : drop b (size h k) * (root (q i) * root (q j)) < 1)
    (strong : ∀ i, q i = 0 ∨ q i + drop b (size h k) ≤ size h i)
    (small : sag b (size h k) * (b * size h k) ^ 2 + (sag b (size h k) * (b * size h k) ^ 2) ^ 2 < 1) :
    (layers (squareAction b h)).Bound {l} i j
      (blur (drop b (size h k) * (root (q i) * root (q j))) (sag b (size h k) * (b * size h k) ^ 2)) := by
  have e0 : 0 ≤ sag b (size h k) * (b * size h k) ^ 2 := mul_nonneg (sag_nonneg _ _) (sq_nonneg _)
  have kout : k ∉ insert i (insert j ({l} : Finset (Fin 4))) := by simp [hki, hkj, hkl]
  refine bound_of_linked (T := marg (squareAction b h) k) hij (by simpa using hil) (by simpa using hjl) ?_
    (fun F hF => (expect_marg _ k (hF k kout)).symm) (fun e he => ?_) fun V => ?_
  · unfold blur
    have := mul_nonneg t0 (mul_pos (root_pos (q i)) (root_pos (q j))).le
    exact div_nonneg (by positivity) (by linarith)
  · have : e = k := by
      rcases all e with h1 | h1 | h1 | h1
      · exact absurd (h1 ▸ mem_insert_self _ _) he
      · exact absurd (h1 ▸ mem_insert_of_mem (mem_insert_self _ _)) he
      · exact absurd (h1 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) he
      · exact h1
    subst this; exact marg_update _ _
  · obtain ⟨n, c, near⟩ := integrate hb h k le_rfl
    refine linked_near (k := fun m => q (pairing i j hij m)) t0 (fun m => hq _)
      (by rw [reach_pairing _ q hij]; exact hlt) (pairing i j hij) (fun m => strong _)
      (φ := fun U => Function.update U k n) V (fun w => extend_off (fun m => ?_) w V n) e0 small near
    rcases pairing_cases hij m with hm | hm <;> rw [hm]
    · exact hki.symm
    · exact hkj.symm

theorem bound_none (hb : 0 ≤ b) {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i)
    (hlj : l ≠ j) (all : ∀ e, e = i ∨ e = j ∨ e = k ∨ e = l) (t0 : 0 ≤ drop b (size h k))
    (s0 : 0 ≤ drop (drop b (size h k)) (size h l)) {q : Fin 4 → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hlt : drop (drop b (size h k)) (size h l) * (root (q i) * root (q j)) < 1)
    (strong : ∀ i, q i = 0 ∨ q i + drop (drop b (size h k)) (size h l) ≤ size h i) {t e : ℝ}
    (ht : size h l + drop b (size h k) ≤ t)
    (he : sag b (size h k) * (b * size h k) ^ 2 * (1 / 4 + 3 / 4 * M2UB t) +
      sag (drop b (size h k)) (size h l) * (drop b (size h k) * size h l) ^ 2 ≤ e) (small : e + e ^ 2 < 1) :
    (layers (squareAction b h)).Bound ∅ i j
      (blur (drop (drop b (size h k)) (size h l) * (root (q i) * root (q j))) e) := by
  have e0 : 0 ≤ e := le_trans (add_nonneg (mul_nonneg (mul_nonneg (sag_nonneg _ _) (sq_nonneg _))
    (by have := M2UB_nonneg (h := t); positivity)) (mul_nonneg (sag_nonneg _ _) (sq_nonneg _))) he
  have out : ∀ d : Fin 4, d ≠ i → d ≠ j → d ∉ insert i (insert j (∅ : Finset (Fin 4))) := fun d h1 h2 => by simp [h1, h2]
  refine bound_of_linked (T := marg (marg (squareAction b h) k) l) hij (notMem_empty _) (notMem_empty _) ?_
    (fun F hF => ?_) (fun d hd => ?_) fun V => ?_
  · unfold blur
    have := mul_nonneg s0 (mul_pos (root_pos (q i)) (root_pos (q j))).le
    exact div_nonneg (by positivity) (by linarith)
  · rw [expect_marg _ l (hF l (out l hli hlj)), expect_marg _ k (hF k (out k hki hkj))]
  · rcases all d with h1 | h1 | h1 | h1
    · exact absurd (h1 ▸ mem_insert_self _ _) hd
    · exact absurd (h1 ▸ mem_insert_of_mem (mem_insert_self _ _)) hd
    · subst h1; exact marg_free hkl.symm (marg_update _ _)
    · subst h1; exact marg_update _ _
  · obtain ⟨n, m, c, near⟩ := integrate_twice hb h hkl le_rfl le_rfl t0 ht
    have off : ∀ (d : Fin 4), d ≠ i → d ≠ j → ∀ m, pairing i j hij m ≠ d := fun d h1 h2 m => by
      rcases pairing_cases hij m with hm | hm <;> rw [hm]
      · exact h1.symm
      · exact h2.symm
    refine linked_near (k := fun m => q (pairing i j hij m)) s0 (fun m => hq _)
      (by rw [reach_pairing _ q hij]; exact hlt) (pairing i j hij) (fun m => strong _)
      (φ := fun U => Function.update (Function.update U k n) l m) V (fun w => ?_) e0 small
      fun U => (near U).trans he
    rw [extend_off (off k hki hkj), extend_off (off l hli hlj)]

end Levels

end Results.YMSquareBound
