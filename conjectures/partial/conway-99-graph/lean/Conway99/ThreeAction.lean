module

public import Conway99.Automorphisms
public import Mathlib.Data.ZMod.Basic

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section ThreeAction

variable {V : Type*} {G : SimpleGraph V}

def threeAct (c : SimpleGraph.Aut G) (t : ZMod 3) : SimpleGraph.Aut G := c ^ t.val

theorem threeAct_add (c : SimpleGraph.Aut G) (h3 : c ^ 3 = 1) (s t : ZMod 3) :
    threeAct c (s + t) = threeAct c s * threeAct c t := by
  unfold threeAct
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ h3]

theorem threeAct_one (c : SimpleGraph.Aut G) : threeAct c 1 = c := by
  unfold threeAct
  rw [show (1 : ZMod 3).val = 1 from rfl, pow_one]

theorem threeAct_two (c : SimpleGraph.Aut G) : threeAct c 2 = c ^ 2 := by
  unfold threeAct
  rw [show (2 : ZMod 3).val = 2 from rfl]

theorem zmod_three_cases : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide

theorem card_neg_closed_three (T : Finset (ZMod 3)) (h0 : (0 : ZMod 3) ∉ T)
    (hneg : ∀ t, t ∈ T ↔ -t ∈ T) : T.card = 0 ∨ T.card = 2 := by
  have h12 : (1 : ZMod 3) ∈ T ↔ (2 : ZMod 3) ∈ T := by
    have h := hneg 1
    rwa [show (-1 : ZMod 3) = 2 from by decide] at h
  by_cases h1 : (1 : ZMod 3) ∈ T
  · right
    have h2 := h12.mp h1
    have hT : T = {1, 2} := by
      ext t
      rcases zmod_three_cases t with rfl | rfl | rfl
      · exact ⟨fun h => absurd h h0, fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => by decide, fun _ => h1⟩
      · exact ⟨fun _ => by decide, fun _ => h2⟩
    rw [hT]
    decide
  · left
    have h2 : (2 : ZMod 3) ∉ T := fun h => h1 (h12.mpr h)
    have hT : T = ∅ := by
      ext t
      rcases zmod_three_cases t with rfl | rfl | rfl
      · exact ⟨fun h => absurd h h0, fun h => absurd h (Finset.notMem_empty _)⟩
      · exact ⟨fun h => absurd h h1, fun h => absurd h (Finset.notMem_empty _)⟩
      · exact ⟨fun h => absurd h h2, fun h => absurd h (Finset.notMem_empty _)⟩
    rw [hT]
    exact Finset.card_empty

theorem apply_apply_apply (g : SimpleGraph.Aut G) (h3 : g ^ 3 = 1) (v : V) :
    g (g (g v)) = v := by
  have h := congrArg (fun τ : SimpleGraph.Aut G => τ v) h3
  have e : g ^ 3 = g * (g * g) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two]
  rw [e] at h
  exact h

end ThreeAction

end Conway99
