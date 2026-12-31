module

public import Conway99.SquareSyzygyDistantCenters

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j k x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal Rigidity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

variable (r : SquareSyzygyChart B G c f)
local notation "L₀" => squareSyzygyLayer B
local notation "d₀" => squareSyzygyCountAt B
variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (h : G.IsSRGWith 99 14 1 2)
  (p₀ : ∀ ⦃i j⦄, B.Adj i j → c i ≠ f i j)

local notation "C₀" => univ.image c
local notation "Y₀" => squareSyzygyChartLabels B f

variable (n₁ : Fintype.card W < 18)
local notation "D₀" => squareSyzygyDistant B

include r h p₀ in
theorem SquareSyzygyChart.twelve (x : W) : 12 ≤ Fintype.card W := by
  by_contra! p
  have v := B.sum_degrees_eq_twice_card_edges
  have d : ∀ i, B.degree i = 3 := fun i => by simpa using r.degree i
  simp only [d,sum_const,card_univ,smul_eq_mul] at v
  have w := r.ten h p₀ x
  have k : Fintype.card W = 10 := by omega
  have z : Disjoint (C₀) (Y₀) := by
    apply disjoint_left.mpr
    intro l b e
    obtain ⟨i,_,rfl⟩ := mem_image.mp b
    obtain ⟨j,g,_⟩ := r.distant_label e
    have t := r.distant_count h p₀ (by omega) i
    have a := card_pos.mpr (show ((D₀) i).Nonempty from ⟨j,g⟩)
    omega
  obtain ⟨a,m,_,_⟩ := r.third x x x
  have u := r.outside h
  rw [sdiff_eq_self_of_disjoint z.symm] at u
  have t := r.five_labels h p₀ m
  have y : ((C₀).card : ℤ) ≤ 10 := by
    have n : (C₀).card ≤ (univ : Finset W).card := card_image_le
    rw [card_univ,k] at n
    exact_mod_cast n
  have l := mul_le_mul_of_nonneg_right y (show (0:ℤ) ≤ (C₀).card by positivity)
  have g : (5:ℤ) ≤ (Y₀).card := by exact_mod_cast t
  have j := mul_le_mul_of_nonneg_right y (show (0:ℤ) ≤ (Y₀).card by positivity)
  linarith

include r in
theorem SquareSyzygyChart.coincidence (m : x ≠ z) (v : c x = c z) :
    insert z ((N₀) z) ⊆ (D₀) x := by
  intro i e
  rw [mem_insert,_root_.SimpleGraph.mem_neighborFinset] at e
  rcases e with rfl|e
  · refine squareSyzygy_mem_distant.mpr ⟨m.symm,fun b => (r.side b).ne v,fun k => ?_⟩
    obtain ⟨a,p,q,d⟩ := squareSyzygy_mem_layer.mp k
    exact (mem_across.mp (r.corner p q d)).1 v
  apply r.distant_neighbor (by rw [v]; exact r.side e)
  intro w
  exact (mem_across.mp (r.corner w e.symm m)).1 v

include r h p₀ in
theorem SquareSyzygyChart.small_injective (n : Fintype.card W < 14) :
    Function.Injective c := by
  intro x z v
  by_contra m
  have a := card_le_card (r.coincidence m v)
  rw [card_insert_of_notMem (by simp),r.degree] at a
  have b := r.distant_count h p₀ (by omega) x
  omega

end Conway99.Correspondence
