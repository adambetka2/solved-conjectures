module

public import Frankl.PrincipalSize

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

namespace Mixture

variable {D E H : Finset (Finset α)} {w v u : Finset (Finset α) → ℝ}

open scoped Classical in
noncomputable def blocks (F : Finset (Finset α)) :=
  F.powerset.filter fun G : Finset (Finset α) => G.Nonempty ∧ SupClosed (↑G : Set (Finset α))

@[simp] theorem mem_blocks :
    G ∈ blocks F ↔ G ⊆ F ∧ G.Nonempty ∧ SupClosed (↑G : Set (Finset α)) := by
  simp [blocks]

noncomputable def loadAt (F : Finset (Finset α)) (A : Finset α)
    (w : Finset (Finset α) → ℝ) :=
  ∑ G ∈ (blocks F).filter (A ∈ ·), w G

def Represents (F : Finset (Finset α)) (w : Finset (Finset α) → ℝ) : Prop :=
  w ∈ Set.Icc (0 : Finset (Finset α) → ℝ) 1 ∧ ∀ A ∈ F, loadAt F A w = 1

noncomputable def kernel (G H : Finset (Finset α)) : ℝ :=
  (G.card : ℝ) * H.card * (2 * log (G ⊻ H).card - log G.card - log H.card)

theorem kernel_comm (G H : Finset (Finset α)) : kernel G H = kernel H G := by
  unfold kernel
  rw [sups_comm]
  ring

theorem sups_id (h : SupClosed (↑G : Set (Finset α))) : G ⊻ G = G := by
  ext A
  constructor
  · intro ha
    obtain ⟨B, hb, C, hc, rfl⟩ := mem_sups.mp ha
    exact h hb hc
  · intro ha
    exact mem_sups.mpr ⟨A, ha, A, ha, sup_idem A⟩

theorem kernel_zero (h : SupClosed (↑G : Set (Finset α))) : kernel G G = 0 := by
  unfold kernel
  rw [sups_id h]
  ring

noncomputable def potential (F : Finset (Finset α)) (w : Finset (Finset α) → ℝ)
    (G : Finset (Finset α)) : ℝ :=
  ∑ H ∈ blocks F, w H * kernel G H

noncomputable def form (F : Finset (Finset α)) (v w : Finset (Finset α) → ℝ) : ℝ :=
  ∑ G ∈ blocks F, v G * potential F w G

theorem form_comm (F : Finset (Finset α)) (v w : Finset (Finset α) → ℝ) :
    form F v w = form F w v := by
  simp only [form, potential, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun H _ => sum_congr rfl fun G _ => ?_
  rw [kernel_comm]
  ring

theorem cover_compact (F : Finset (Finset α)) : IsCompact {w | Represents F w} := by
  have he : {w | Represents F w} =
      Set.Icc (0 : Finset (Finset α) → ℝ) 1 ∩ ⋂ A ∈ F, {w | loadAt F A w = 1} := by
    ext w
    simp [Represents]
  rw [he]
  refine isCompact_Icc.inter_right (isClosed_iInter fun A => isClosed_iInter fun _ =>
    isClosed_eq ?_ continuous_const)
  exact continuous_finsetSum _ fun _ _ => continuous_apply _

theorem continuous_form (F : Finset (Finset α)) :
    Continuous (fun w => form F w w) := by
  unfold form potential
  exact continuous_finsetSum _ fun G _ => (continuous_apply G).mul
    (continuous_finsetSum _ fun H _ => (continuous_apply H).mul continuous_const)

structure Minimum (F : Finset (Finset α)) (w : Finset (Finset α) → ℝ) : Prop where
  cover : Represents F w
  minimal : ∀ v, Represents F v → form F w w ≤ form F v v

theorem minimize (hv : Represents F v) : ∃ w, Minimum F w := by
  obtain ⟨w, hw, hmin⟩ := (cover_compact F).exists_isMinOn ⟨v, hv⟩
    (continuous_form F).continuousOn
  exact ⟨w, hw, fun _ h => hmin h⟩

end Mixture

end Frankl
