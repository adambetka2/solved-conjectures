module

public import Conway99.FiberAverage

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W] [DecidableEq W]

omit [AddCommGroup W] [Module (ZMod 3) W] [Fintype W] [DecidableEq V] in
lemma pair_injective (h : G.IsSRGWith 99 14 1 2) {f : V → W} (hf : Function.Injective f) :
    pairs f = 99 := by
  classical
  simp [pairs, hf.eq_iff, h.card]

omit [Fintype W] [DecidableEq W] in
lemma triple_equal (x : W) : x + x + x = 0 := by
  have t := congrArg (fun r : ZMod 3 => r • x) (show (3:ZMod 3) = 0 by decide)
  simpa only [show (3:ZMod 3) = 1 + 1 + 1 by decide, add_smul, one_smul, zero_smul] using t

variable (f : V → W)
    (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → f x + f y + f z = 0)
include p

omit [Fintype W] in
lemma triple_split (h : G.IsSRGWith 99 14 1 2) (hf : Function.Injective f) :
    triples f = 1485 + extra G f := by
  have unique (x y u : V) (b : f x + f y + f u = 0) :
      ∑ z, (if f x + f y + f z = 0 then (1:ℤ) else 0) = 1 := by
    have e (z : V) : f x + f y + f z = 0 ↔ z = u :=
      ⟨fun a => hf (add_left_cancel (a.trans b.symm)), fun t => t.symm ▸ b⟩
    simp [e]
  have part (x y : V) :
      ∑ z, (if f x + f y + f z = 0 then (1:ℤ) else 0) =
        (if x = y then 1 else 0) + Rigidity.edge G x y +
        ∑ z, if x ≠ y ∧ ¬G.Adj x y ∧ f x + f y + f z = 0 then 1 else 0 := by
    by_cases q : x = y
    · subst y
      rw [unique x x x (triple_equal _)]
      simp [Rigidity.edge]
    by_cases a : G.Adj x y
    · obtain ⟨z,xz,yz⟩ := Diagonal.triangle h a
      rw [unique x y z (p a xz yz)]
      simp [Rigidity.edge, q, a]
    simp [Rigidity.edge, q, a]
  unfold triples extra
  simp_rw [part]
  simp [sum_add_distrib, Rigidity.degree h, h.card]

theorem extra_bound (h : G.IsSRGWith 99 14 1 2) (hf : Function.Injective f) :
    7585974 ≤ (Fintype.card W : ℤ) * (18414 + 7 * extra G f) := by
  have q := fiber_moment f p h
  rw [triple_split f p h hf, pair_injective h hf] at q
  linarith only [q]

theorem five_space (h : G.IsSRGWith 99 14 1 2) (hf : Function.Injective f)
    (s : Fintype.card W ≤ 243) : 1830 ≤ extra G f := by
  have q := extra_bound f p h hf
  have a : 0 ≤ extra G f :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  have l := mul_le_mul_of_nonneg_right (show (Fintype.card W : ℤ) ≤ 243 by omega)
    (show 0 ≤ 18414 + 7 * extra G f by omega)
  omega

end Conway99.Ternary
