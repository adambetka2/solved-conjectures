module

public import WeakMitter.Weights
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace WeakMitter

open LieAlgebra

variable {G : Type*} [LieRing G] [LieAlgebra ℝ G] {e h f : G}

variable [Module.Finite ℝ G]

theorem cube_zero (ht : IsSl2Triple h e f) (hcap : WeightBound h e)
    {z : G} (hn : ∃ k : ℕ, (ad ℝ G e ^ k) z = 0) : ⁅e, ⁅e, ⁅e, z⁆⁆⁆ = 0 := by
  obtain ⟨k, hk⟩ := hn
  have H : ∀ i : ℕ, (ad ℝ G e ^ (3 + i)) z = 0 → (ad ℝ G e ^ 3) z = 0 := by
    intro i
    induction i with
    | zero => exact id
    | succ i ih =>
      intro hi
      apply ih
      apply Level.zero ht hcap (k := 3 + i) _ (by omega)
      refine ⟨?_, z, rfl⟩
      rw [← Nat.add_assoc, pow_succ', mul_apply_eq_comp] at hi
      exact hi
  change (ad ℝ G e ^ 3) z = 0
  apply H k
  rw [pow_add, mul_apply_eq_comp, hk, map_zero]

theorem bracket_parts (ht : IsSl2Triple h e f) (hcap : WeightBound h e)
    {z : G} (hn : ⁅e, ⁅e, ⁅e, z⁆⁆⁆ = 0) :
    ∃ a b c, Highest h e 1 a ∧ Highest h e 2 b ∧ Highest h e 2 c ∧
      ⁅e, z⁆ = a + b + (1 / 2 : ℝ) • ⁅f, c⁆ := by
  let c := ⁅e, ⁅e, z⁆⁆
  have h2 : Level e 2 c := ⟨hn, z, rfl⟩
  have hc := h2.two ht hcap
  have hs : ⁅e, ⁅f, c⁆⁆ = (2 : ℝ) • c := by
    rw [leibniz_lie, ht.lie_e_f, hc.2, hc.1, lie_zero, add_zero]
  let w := ⁅e, z⁆ - (1 / 2 : ℝ) • ⁅f, c⁆
  have hw : Level e 1 w := by
    constructor
    · unfold w
      rw [lie_sub, lie_smul, hs]
      change c - _ = 0
      module
    · have hfc : ⁅e, ⁅f, ⁅f, c⁆⁆⁆ = (2 : ℝ) • ⁅f, c⁆ := by
        rw [leibniz_lie e f, ht.lie_e_f, hs, leibniz_lie h, ht.lie_lie_smul_f ℝ,
          neg_lie, smul_lie, hc.2, lie_smul]
        module
      refine ⟨z - (1 / 4 : ℝ) • ⁅f, ⁅f, c⁆⁆, ?_⟩
      unfold w
      rw [pow_one, ad_apply, lie_sub, lie_smul, hfc]
      module
  obtain ⟨a, b, ha, hb, hw'⟩ := hw.one ht hcap
  exact ⟨a, b, c, ha, hb, hc, (sub_eq_iff_eq_add.mp hw')⟩

theorem Highest.linear_radical (ht : IsSl2Triple h e f) (hcap : WeightBound h e)
    (hn : ∀ z : G, ∃ k : ℕ, (ad ℝ G e ^ k) z = 0)
    {x : G} (hx : Highest h e 1 x)
    (hcomm : ∀ a, Highest h e 1 a → ⁅x, a⁆ = 0) :
    x ∈ radical ℝ G := by
  apply killingCompl_top_le_radical ℝ G
  rw [LieIdeal.mem_killingCompl]
  intro z _
  let B := LieModule.traceForm ℝ G G
  let d := ⁅f, x⁆
  have hd : ⁅h, d⁆ = -d := by
    unfold d
    rw [leibniz_lie, ht.lie_lie_smul_f ℝ, neg_lie, smul_lie, hx.2, lie_smul]
    module
  have hed : ⁅e, d⁆ = x := by
    unfold d
    rw [leibniz_lie, ht.lie_e_f, hx.2, hx.1, lie_zero, add_zero, one_smul]
  obtain ⟨a, b, c, ha, hb, hc, hz⟩ := bracket_parts ht hcap (cube_zero ht hcap (hn z))
  have hda : B d a = 0 := by
    unfold B d
    rw [LieModule.traceForm_apply_lie_apply, hcomm a ha, map_zero]
  have hdb : B d b = 0 := by
    have H := LieModule.traceForm_apply_lie_apply' ℝ G G h d b
    change B ⁅h, d⁆ b = - B d ⁅h, b⁆ at H
    rw [hd, hb.2, map_neg, LinearMap.neg_apply, map_smul, smul_eq_mul] at H
    linarith
  have hdc : B d ⁅f, c⁆ = 0 := by
    have hfc : ⁅h, ⁅f, c⁆⁆ = 0 := by
      rw [leibniz_lie, ht.lie_lie_smul_f ℝ, neg_lie, smul_lie, hc.2, lie_smul, neg_add_cancel]
    have H := LieModule.traceForm_apply_lie_apply' ℝ G G h d ⁅f, c⁆
    change B ⁅h, d⁆ ⁅f, c⁆ = - B d ⁅h, ⁅f, c⁆⁆ at H
    simpa [hd, hfc] using H
  rw [LieModule.traceForm_comm, ← hed, LieModule.traceForm_apply_lie_apply', hz]
  change - B d (a + b + (1 / 2 : ℝ) • ⁅f, c⁆) = 0
  rw [map_add, map_add, map_smul, hda, hdb, hdc, smul_zero, zero_add, zero_add, neg_zero]

end WeakMitter
