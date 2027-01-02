module

public import WeakMitter.Triple
public import Mathlib.Algebra.Lie.CartanCriterion

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace WeakMitter

open LieAlgebra

variable {G : Type*} [LieRing G] [LieAlgebra ℝ G] {e h f : G}

def Highest (h e : G) (a : ℝ) (v : G) : Prop :=
  ⁅e, v⁆ = 0 ∧ ⁅h, v⁆ = a • v

def WeightBound (h e : G) : Prop :=
  ∀ (k : ℕ) (v : G), 2 < k → Highest h e k v → v = 0

def Level (e : G) (k : ℕ) (v : G) : Prop :=
  ⁅e, v⁆ = 0 ∧ ∃ u, (ad ℝ G e ^ k) u = v

lemma Level.step (ht : IsSl2Triple h e f) {k : ℕ} {v : G} (hv : Level e k v) :
    Level e (k + 1) (⁅h, v⁆ - (k : ℝ) • v) := by
  obtain ⟨he, u, hu⟩ := hv
  constructor
  · have heh : ⁅e, h⁆ = -((2 : ℝ) • e) := by rw [← ht.lie_h_e_smul ℝ, lie_skew]
    rw [lie_sub, leibniz_lie, heh, neg_lie, smul_lie, lie_smul, he]
    simp
  · have hn : (ad ℝ G e ^ (k + 1)) u = 0 := by
      rw [pow_succ', mul_apply_eq_comp, hu]
      exact he
    refine ⟨(k + 1 : ℝ)⁻¹ • ⁅f, u⁆, ?_⟩
    rw [map_smul, raising_power ht.lie_e_f (ht.lie_h_e_smul ℝ), hn, hu,
      lie_zero, zero_add, inv_smul_smul₀ (by positivity : (k + 1 : ℝ) ≠ 0)]

lemma Level.scale {k : ℕ} {v : G} (hv : Level e k v) (a : ℝ) : Level e k (a • v) := by
  obtain ⟨he, u, hu⟩ := hv
  exact ⟨by rw [lie_smul, he, smul_zero], a • u, by rw [map_smul, hu]⟩

lemma Level.zero [Module.Finite ℝ G] (ht : IsSl2Triple h e f) (hcap : WeightBound h e)
    {k : ℕ} {v : G} (hv : Level e k v) (hk : 2 < k) : v = 0 := by
  by_contra hn
  obtain ⟨j, _, hj⟩ := Module.End.exists_ker_pow_eq_ker_pow_succ (ad ℝ G e)
  have aux : ∀ i : ℕ, ∃ w, Level e (k + i) w ∧ w ≠ 0 := by
    intro i
    induction i with
    | zero => exact ⟨v, hv, hn⟩
    | succ i ih =>
      obtain ⟨w, hw, hw'⟩ := ih
      refine ⟨_, hw.step ht, ?_⟩
      intro heq
      exact hw' (hcap (k + i) w (by omega) ⟨hw.1, sub_eq_zero.mp heq⟩)
  obtain ⟨w, ⟨he, u, hu⟩, hw⟩ := aux j
  rw [add_comm, pow_add, mul_apply_eq_comp] at hu
  apply hw
  rw [← hu, ← LinearMap.mem_ker, hj, LinearMap.mem_ker, pow_succ', mul_apply_eq_comp, hu]
  exact he

lemma Level.two [Module.Finite ℝ G] (ht : IsSl2Triple h e f) (hcap : WeightBound h e)
    {v : G} (hv : Level e 2 v) : Highest h e 2 v := by
  have he := (hv.step ht).zero ht hcap (by decide)
  exact ⟨hv.1, by simpa using sub_eq_zero.mp he⟩

lemma Level.one [Module.Finite ℝ G] (ht : IsSl2Triple h e f) (hcap : WeightBound h e)
    {v : G} (hv : Level e 1 v) :
    ∃ a b, Highest h e 1 a ∧ Highest h e 2 b ∧ v = a + b := by
  let b := ⁅h, v⁆ - v
  have hb : Highest h e 2 b := by
    have H := (hv.step ht).two ht hcap
    simpa [b] using H
  refine ⟨v - b, b, ⟨by rw [lie_sub, hv.1, hb.1, sub_zero], ?_⟩, hb, by abel⟩
  rw [lie_sub, hb.2]
  unfold b
  module

lemma highest_parts [Module.Finite ℝ G] (ht : IsSl2Triple h e f) (hcap : WeightBound h e)
    {v : G} (hv : ⁅e, v⁆ = 0) :
    ∃ a b c, Highest h e 0 a ∧ Highest h e 1 b ∧ Highest h e 2 c ∧ v = a + b + c := by
  have h0 : Level e 0 v := ⟨hv, v, by simp⟩
  have h1 : Level e 1 ⁅h, v⁆ := by simpa using h0.step ht
  obtain ⟨b, c, hb, hc, heq⟩ := h1.one ht hcap
  have hc' : Highest h e 2 ((1 / 2 : ℝ) • c) :=
    ⟨by rw [lie_smul, hc.1, smul_zero], by rw [lie_smul, hc.2, smul_comm]⟩
  refine ⟨v - b - (1 / 2 : ℝ) • c, b, _, ⟨?_, ?_⟩, hb, hc', by abel⟩
  · rw [lie_sub, lie_sub, hv, hb.1, hc'.1]
    simp
  · rw [lie_sub, lie_sub, heq, hb.2, hc'.2]
    module

lemma Highest.commute_lower [Module.Finite ℝ G] (ht : IsSl2Triple h e f)
    {v : G} (hv : Highest h e 0 v) : ⁅f, v⁆ = 0 := by
  apply lower_unique ht.lie_e_f (ht.lie_h_e_smul ℝ)
  · rw [leibniz_lie e f, ht.lie_e_f, hv.1, hv.2, zero_smul, lie_zero, zero_add]
  · rw [leibniz_lie h f, ht.lie_lie_smul_f ℝ, neg_lie, smul_lie, hv.2,
      zero_smul, lie_zero, add_zero, neg_add_cancel]

lemma Highest.bracket {x y : G} {a b : ℝ} (hx : Highest h e a x) (hy : Highest h e b y) :
    Highest h e (a + b) ⁅x, y⁆ := by
  constructor
  · rw [leibniz_lie, hx.1, hy.1, zero_lie, lie_zero, zero_add]
  · rw [leibniz_lie, hx.2, hy.2, smul_lie, lie_smul, add_smul]

lemma Highest.double_lower (ht : IsSl2Triple h e f) {v : G} {k : ℕ}
    (hv : Highest h e k v) (hk : 2 ≤ k) :
    Highest h e ((2 * k - 2 : ℕ) : ℝ) ⁅⁅f, v⁆, v⁆ := by
  constructor
  · rw [leibniz_lie e, leibniz_lie e f, ht.lie_e_f, hv.1, hv.2, lie_zero, add_zero,
      smul_lie, lie_self, lie_zero, smul_zero, zero_add]
  · rw [leibniz_lie h, leibniz_lie h f, ht.lie_lie_smul_f ℝ, neg_lie, smul_lie,
      hv.2, lie_smul, add_lie, neg_lie, smul_lie, smul_lie, lie_smul, Nat.cast_sub (by omega)]
    push_cast
    module

end WeakMitter
