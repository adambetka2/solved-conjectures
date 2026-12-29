module

public import Frankl.PrincipalSize
public import Frankl.MeetCost
public import Frankl.CubeFaces

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real IncidenceAlgebra

theorem principal_product (hc : InfClosed (↑F : Set (Finset α))) (hn : 0 < F.card)
    (a : ℕ) (hp : ∀ i ∈ ground F, a ≤ 2 * degree F i) :
    (F.card : ℝ) ^ a ≤ ∏ Y : F, ((F.filter (· ⊆ Y.1)).card : ℝ) ^ 2 := by
  have hh : ∀ i ∈ ground F, (a : ℝ) / 2 ≤ (degree F i : ℝ) := by
    intro i hi
    have he : (a : ℝ) ≤ 2 * (degree F i : ℝ) := by exact_mod_cast hp i hi
    linarith
  have hl := principal_size (card_pos.mp hn) (G := F) (fun _ hx _ hy => hc hx hy) hh
  have hpos (Y) (hy : Y ∈ F) : 0 < ((F.filter (· ⊆ Y)).card : ℝ) :=
    Nat.cast_pos.mpr <| card_pos.mpr ⟨Y, mem_filter.mpr ⟨hy, Subset.rfl⟩⟩
  have hsq (Y) (hy : Y ∈ F) : 0 < ((F.filter (· ⊆ Y)).card : ℝ) ^ 2 :=
    pow_pos (hpos _ hy) _
  rw [prod_coe_sort F (fun Y => ((F.filter (· ⊆ Y)).card : ℝ) ^ 2)]
  apply (log_le_log_iff (pow_pos (Nat.cast_pos.mpr hn) _) (prod_pos hsq)).mp
  rw [log_pow, log_prod (fun Y hy => (hsq _ hy).ne')]
  simp_rw [log_pow, Nat.cast_ofNat, ← mul_sum]
  linarith

theorem meet_product (hc : InfClosed (↑F : Set (Finset α))) :
    (∏ Y : F, (F.card : ℝ) * meetCost (fun _ : F => 1) Y) ≤ (F.card : ℝ) ^ F.card := by
  have h := meet_bound hc (fun _ : F => 1) (fun _ => one_pos)
  simp only [one_mul] at h
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe]
  exact mul_le_of_le_one_right (by positivity) h

theorem moebius_gap (hc : InfClosed (↑F : Set (Finset α))) (hn : 1 < F.card)
    (hp : ∀ i ∈ ground F, F.card < 2 * degree F i) : MoebiusGap F := by
  have hf : (1 : ℝ) < F.card := by exact_mod_cast hn
  have hpow : (F.card : ℝ) ^ F.card < (F.card : ℝ) ^ (F.card + 1) :=
    pow_lt_pow_right₀ hf (Nat.lt_succ_self _)
  exact (meet_product hc).trans_lt <| hpow.trans_le <|
    principal_product hc (by omega) _ fun i hi => hp _ hi

theorem Counterexample.moebius (h : Counterexample F) :
    MoebiusGap (reflect (ground F) F) := by
  have hf : ∀ A ∈ F, A ⊆ ground F := fun _ h => mem_subset_ground h
  apply moebius_gap
  · intro A ha B hb
    obtain ⟨L, hl, rfl⟩ := mem_image.mp ha
    obtain ⟨M, hm, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨L ∪ M, h.closed hl hm, sdiff_union_distrib _ _ _⟩
  · rw [reflect_card hf]
    exact lt_trans (by decide) h.size
  · intro i hi
    obtain ⟨A, ha, hia⟩ := mem_ground.mp hi
    obtain ⟨B, -, rfl⟩ := mem_image.mp ha
    have he := reflect_degree hf (mem_sdiff.mp hia).1
    have hs := h.small i
    rw [reflect_card hf]
    omega

end Frankl
