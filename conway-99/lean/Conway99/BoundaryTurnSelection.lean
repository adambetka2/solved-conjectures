module

public import Conway99.BoundaryTurnBounds

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix (ZMod 2)
local notation "D" => bracket G
local notation "S" => evenSpace G
local notation "T" => turning G
local notation "I₂" => (evenSpace G ⊓ LinearMap.ker (bracket G - LinearMap.id))
local notation "C₂" => (evenSpace G ⊓ LinearMap.ker (bracket G))
local notation "R" => (balancedPairs G ⊓ LinearMap.ker (bracket G))

variable {X Y : Matrix V V 𝔽} {f g : V → 𝔽}

variable {H K : Finset V}

local notation "N" => G.neighborFinset
local notation "F" => Diagonal.across G

local notation "B" => boundaryTurnInternal G

local notation "L" => boundaryTurnLocal G

local notation "W" => boundaryTurnSides G
local notation "P" => boundaryTurnPerimeters G

local notation "η" => fun H => finrank 𝔽 (boundaryTurnClasses G H)
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "δ" => boundaryTurnLoss G
local notation "r₀" => boundaryTurnRank G

lemma boundaryTurn_degree_sum (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    (∑ i ∈ Hᶜ, (N i ∩ H).card) + 2 * B H = 14 * H.card := by
  rw [boundaryTurn_internal_twice,add_comm,sum_add_sum_compl]
  simp only [boundaryTurn_touch]
  rw [sum_comm]
  have e (i : V) : (∑ j, if G.Adj j i then 1 else 0) = 14 := by
    simp only [G.adj_comm _ i,← boundaryTurn_touch,inter_univ,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq]
  rw [sum_congr rfl (fun i _ => e i),sum_const,smul_eq_mul,mul_comm]

lemma boundaryTurn_next (h : G.IsSRGWith 99 14 1 2) (l : H.card < 99) :
    ∃ x ∉ H, (99 - H.card) * (N x ∩ H).card + 2 * B H ≤ 14 * H.card := by
  have a : (Hᶜ : Finset V).card = 99 - H.card := by rw [card_compl,h.card]
  have e : (Hᶜ : Finset V).Nonempty := card_pos.mp (by omega)
  obtain ⟨x,m,r⟩ := exists_min_image Hᶜ (fun i => (N i ∩ H).card) e
  have u := sum_le_sum (s := Hᶜ) (fun i p => r i p)
  rw [sum_const,smul_eq_mul,a] at u
  exact ⟨x,mem_compl.mp m,(Nat.add_le_add_right u _).trans (boundaryTurn_degree_sum h H).le⟩

def boundaryTurnCost : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let e := boundaryTurnCost n
    e + (14 * n - 2 * e) / (99 - n)

lemma boundaryTurn_step {e n d : ℕ} (a : n ≤ 97) (b : e ≤ boundaryTurnCost n)
    (c : (99 - n) * d + 2 * e ≤ 14 * n) : e + d ≤ boundaryTurnCost (n + 1) := by
  rw [boundaryTurnCost]
  dsimp only
  by_cases le : e + d ≤ boundaryTurnCost n
  · exact le.trans (Nat.le_add_right _ _)
  have u : (99-n) * (e+d-boundaryTurnCost n) + 2 * boundaryTurnCost n ≤ 14 * n := by
    have r := Nat.mul_le_mul_right (boundaryTurnCost n - e)
      (show 2 ≤ 99-n by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at r
    rw [Nat.mul_sub,Nat.mul_add]
    have t := Nat.mul_le_mul_left (99-n) (show boundaryTurnCost n ≤ e+d by omega)
    rw [Nat.mul_add] at t
    have g := Nat.mul_le_mul_left (99-n) b
    omega
  have z : e+d-boundaryTurnCost n ≤ (14 * n - 2 * boundaryTurnCost n) / (99-n) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    omega
  omega

theorem boundaryTurn_sparse (h : G.IsSRGWith 99 14 1 2) (n : ℕ) (l : n ≤ 98) :
    ∃ H : Finset V, H.card = n ∧ B H ≤ boundaryTurnCost n := by
  induction n with
  | zero => exact ⟨∅,rfl,by simp [boundaryTurnInternal,boundaryTurnCost]⟩
  | succ n ih =>
    obtain ⟨H,rfl,b⟩ := ih (by omega)
    obtain ⟨x,m,d⟩ := boundaryTurn_next h (H := H) (by omega)
    exact ⟨insert x H,card_insert_of_notMem m,by
      rw [boundaryTurn_insert_internal m]
      exact boundaryTurn_step (by omega) b d⟩

end Conway99.Correspondence
