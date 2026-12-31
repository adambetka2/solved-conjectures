module

public import Conway99.BoundaryTurnClasses
public import Conway99.OuterFaces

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

def boundaryTurnFlags (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    Finset (V × V) :=
  univ.filter fun e => e.2 ∈ outerPoints G H ∧ e.1 ∈ fringeLabels G H e.2

def boundaryTurnPaths (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    Finset ((V × V) × V) :=
  univ.filter fun t => t.1 ∈ boundaryTurnFlags G H ∧ t.2 ∈ outerLabels G H t.1.2 ∧
    ¬ G.Adj t.1.1 t.2

def boundaryTurnFace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (z : (V × V) × V) :
    Finset V := corners G (z.1.1,z.2)

def boundaryTurnSquares (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :=
  (boundaryTurnPaths G H).image (boundaryTurnFace G)

lemma boundaryTurn_flag :
    (a,p) ∈ boundaryTurnFlags G H ↔ p ∈ O ∧ a ∈ U ∧ G.Adj p a := by
  simp [boundaryTurnFlags,fringeLabels]

lemma boundaryTurn_path :
    ((a,p),q) ∈ boundaryTurnPaths G H ↔
      (p ∈ O ∧ a ∈ U ∧ G.Adj p a) ∧ (q ∈ O ∧ G.Adj p q) ∧ ¬ G.Adj a q := by
  simp only [boundaryTurnPaths,mem_filter,mem_univ,true_and,boundaryTurn_flag,
    outerLabels,mem_inter,_root_.SimpleGraph.mem_neighborFinset]

theorem boundaryTurn_flag_count (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    (boundaryTurnFlags G H).card = 360 := by
  have maps : Set.MapsTo Prod.snd (boundaryTurnFlags G H : Set (V × V)) (O : Set V) :=
    fun _ m => (mem_filter.mp m).2.1
  have fiber (p : V) (m : p ∈ O) :
      ((boundaryTurnFlags G H).filter fun z => z.2 = p).card = 6 := by
    have e : (boundaryTurnFlags G H).filter (fun z => z.2 = p) =
        (fringeLabels G H p).image (fun a => (a,p)) := by
      ext ⟨a,b⟩
      by_cases n : b = p
      · subst b
        simp [boundaryTurnFlags,m]
      simp [boundaryTurnFlags,n,Ne.symm n]
    rw [e,card_image_of_injective _ (fun _ _ d => (Prod.mk.inj d).1),fringe_label_size h t m]
  rw [card_eq_sum_card_fiberwise maps,sum_congr rfl fiber,sum_const,smul_eq_mul,outer_size h t]

lemma boundaryTurn_fan (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (w : (a,p) ∈ boundaryTurnFlags G H) :
    7 ≤ ((boundaryTurnPaths G H).filter (fun z => z.1 = (a,p))).card := by
  obtain ⟨m,_,e⟩ := boundaryTurn_flag.mp w
  obtain ⟨k,i,j⟩ := Diagonal.triangle h e
  have c := outer_label_size h t m
  have r : 7 ≤ ((outerLabels G H p).erase k).card := by
    by_cases v : k ∈ outerLabels G H p
    · rw [card_erase_of_mem v,c]
    rw [erase_eq_of_notMem v,c]
    decide
  refine r.trans (card_le_card_of_injOn (fun q => ((a,p),q)) ?_
    (fun _ _ _ _ d => (Prod.mk.inj d).2))
  intro q u
  obtain ⟨n,o⟩ := mem_erase.mp u
  have v := outer_label_mem.mp o
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,w,o,
    fun b => n (Diagonal.unique h e v.2 b i j)⟩,rfl⟩

theorem boundaryTurn_path_count (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    2520 ≤ (boundaryTurnPaths G H).card := by
  have maps : Set.MapsTo Prod.fst (boundaryTurnPaths G H : Set ((V × V) × V))
      (boundaryTurnFlags G H : Set (V × V)) := fun _ m => (mem_filter.mp m).2.1
  have e : 2520 = ∑ _ ∈ boundaryTurnFlags G H, 7 := by
    rw [sum_const,smul_eq_mul,boundaryTurn_flag_count h t]
  rw [e,card_eq_sum_card_fiberwise maps]
  exact sum_le_sum fun z m => boundaryTurn_fan h t (a := z.1) (p := z.2) m

end Conway99.Correspondence
