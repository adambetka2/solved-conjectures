module

public import Conway99.BoundaryTurnWings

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

variable {H : Finset V} {p q r : V}

local notation "O" => outerPoints G H
local notation "U" => triangleFringe G H
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "δ" => boundaryTurnLoss G
local notation "r₀" => boundaryTurnRank G

local notation "E₀" => boundaryTurnFlags G H
local notation "P₀" => boundaryTurnPaths G H
local notation "Z₀" => boundaryTurnSquares G H
local notation "Q₀" => boundaryTurnFace G

local notation "ι₀" => boundaryTurnEmbedding G H
local notation "ρ₀" => boundaryTurnReading G H

open Diagonal
local notation "N" => G.neighborFinset
local notation "C" => common G

variable {L J : Finset V} {c d e : V}

lemma boundaryTurn_cross_sum (h : G.IsSRGWith 99 14 1 2)
    (n : j ∈ H) (u : L ⊆ O) (a : V) :
    ∑ b ∈ N j, (((L ∩ C a b).card : ℕ) : 𝔽) = 0 := by
  let F (b q : V) := if G.Adj b q then (1 : 𝔽) else 0
  have x (b : V) : L ∩ C a b = (L ∩ N a).filter (G.Adj b) := by
    ext q
    simp [mem_common,and_assoc]
  have y (q : V) : C j q = (N j).filter (fun b => G.Adj b q) := by
    ext b
    simp only [mem_common,mem_filter,_root_.SimpleGraph.mem_neighborFinset]
    exact and_congr_right fun _ => G.adj_comm q b
  have r (b : V) (_ : b ∈ N j) :
      (((L ∩ C a b).card : ℕ) : 𝔽) = ∑ q ∈ L ∩ N a, F b q := by
    rw [x]
    simp [F]
  rw [sum_congr rfl r,sum_comm]
  apply sum_eq_zero
  intro q m
  have d := boundaryTurn_wing_size h n (u (mem_inter.mp m).1)
  rw [y] at d
  simp only [F,← sum_filter,sum_const,d,two_smul,two_same]

theorem boundaryTurn_cross_far (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (d : i ≠ j) (l : BoundaryTurnLinked G H i j L)
    (u : p ∈ L) (f : a ∈ C i p) (g : b ∈ C j p) : ¬ G.Adj a b := by
  intro e
  have z := boundaryTurn_cross_sum h n l.1 a
  have y : b ∈ N j := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_common.mp g).1
  have r : L ∩ C a b = {p} := by
    rw [triangle_common_set h e (mem_common.mp f).2.symm (mem_common.mp g).2.symm]
    exact inter_eq_right.mpr (singleton_subset_iff.mpr u)
  rw [sum_eq_single_of_mem b y,r,card_singleton,Nat.cast_one] at z
  · exact one_ne_zero z
  intro c v k
  by_cases a₀ : (L ∩ C a c).Nonempty
  · obtain ⟨q,b₀⟩ := a₀
    obtain ⟨w,z⟩ := mem_inter.mp b₀
    obtain ⟨x,r⟩ := mem_common.mp z
    have s : a ∈ C i q := mem_common.mpr ⟨(mem_common.mp f).1,x.symm⟩
    have v₀ : c ∈ C j q :=
      mem_common.mpr ⟨(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp v,r.symm⟩
    have y₀ : ¬ G.Adj a c := fun p₀ =>
      k (boundaryTurn_wing_match h t m n d (l.1 u) f g e (l.1 w) v₀ p₀).symm
    rw [inter_eq_right.mpr (l.2 q w a s c v₀ y₀),
      Diagonal.two h (mem_across.mpr ⟨boundaryTurn_wing_ne h t m n d (l.1 w) s v₀,y₀⟩)]
    exact_mod_cast (show (2 : 𝔽) = 0 from by decide)
  rw [not_nonempty_iff_eq_empty.mp a₀,card_empty,Nat.cast_zero]

end Conway99.Correspondence
