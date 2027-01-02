module

public import Conway99.BoundaryTurnSupport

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

def boundaryTurnSides (G : _root_.SimpleGraph V) (H : Finset V) :
    Submodule (ZMod 2) (Matrix V V (ZMod 2)) where
  carrier := {W | W ∈ edgeChains G ∧ ∀ i j, i ∉ H → j ∉ H → W i j = 0}
  zero_mem' := ⟨zero_mem _,fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨a,b⟩ ⟨p,q⟩
    exact ⟨add_mem a p,fun i j e r => by rw [Matrix.add_apply,b i j e r,q i j e r,add_zero]⟩
  smul_mem' := by
    rintro r X ⟨a,b⟩
    exact ⟨Submodule.smul_mem _ r a,fun i j e l => by rw [Matrix.smul_apply,b i j e l,smul_zero]⟩

lemma boundaryTurn_add_side (H : Finset V) (x : V) :
    finrank 𝔽 (boundaryTurnSides G (insert x H)) ≤
      finrank 𝔽 (boundaryTurnSides G H) + (N x \ H).card := by
  let f : Matrix V V 𝔽 →ₗ[𝔽] (↥(N x \ H) → 𝔽) :=
    { toFun := fun Y y => Y x y.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have le : boundaryTurnSides G (insert x H) ⊓ LinearMap.ker f ≤ boundaryTurnSides G H := by
    rintro Y ⟨⟨p,q⟩,r⟩
    have z (y : V) (a : y ∉ H) : Y x y = 0 := by
      by_cases e : G.Adj x y
      · exact congrFun (LinearMap.mem_ker.mp r) ⟨y,mem_sdiff.mpr ⟨by simpa using e,a⟩⟩
      exact p.2 x y e
    refine ⟨p,fun i j a b => ?_⟩
    by_cases c : i = x
    · exact c.symm ▸ z j b
    by_cases d : j = x
    · rw [p.1,d,z i a]
    exact q i j (by simp [c,a]) (by simp [d,b])
  have a := Submodule.finrank_mono le
  have b := image_dimension (boundaryTurnSides G (insert x H)) f
  have t := Submodule.finrank_le ((boundaryTurnSides G (insert x H)).map f)
  rw [finrank_fintype_fun_eq_card,Fintype.card_coe] at t
  omega

theorem boundaryTurn_side_count (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    finrank 𝔽 (boundaryTurnSides G H) + B H ≤ 14 * H.card := by
  induction H using Finset.induction_on with
  | empty =>
    have e : boundaryTurnSides G ∅ = ⊥ := by
      rw [eq_bot_iff]
      intro Y p
      exact show Y = 0 by ext i j; exact p.2 i j (notMem_empty _) (notMem_empty _)
    simp [e,boundaryTurnInternal]
  | @insert x H m ih =>
    have c := boundaryTurn_add_side (G := G) H x
    have d := card_sdiff_add_card_inter (N x) H
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq] at d
    rw [boundaryTurn_insert_internal m,card_insert_of_notMem m]
    omega

def boundaryTurnPerimeters (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  boundaryTurnMask G ∘ₗ perimeter G

theorem boundaryTurn_side_kernel (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    (boundaryTurnSides G H).map (boundaryTurnPerimeters G) ≤ L H ⊓ LinearMap.ker (T) := by
  rintro _ ⟨W,⟨p,r⟩,rfl⟩
  have e := perimeter_face h p
  refine ⟨⟨boundaryTurnMask_mem h e.1 e.2.2.2,?_⟩,LinearMap.mem_ker.mpr ?_⟩
  · intro i j d
    by_cases b : i = j ∨ G.Adj i j
    · exact ite_eq_left b
    obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr (not_or.mp b))
    have n : i ∉ H := fun m => disjoint_left.mp d (by simp [corners]) m
    have l : j ∉ H := fun m => disjoint_left.mp d (by simp [corners]) m
    have s : u ∉ H := fun m => disjoint_left.mp d (mem_union_right _
      (Diagonal.mem_common.mpr ⟨q.2.2.1,q.2.2.2.1.symm⟩)) m
    have t : v ∉ H := fun m => disjoint_left.mp d (mem_union_right _
      (Diagonal.mem_common.mpr ⟨q.2.2.2.2.2.symm,q.2.2.2.2.1⟩)) m
    rw [boundaryTurnPerimeters,LinearMap.comp_apply,boundaryTurnMask_apply q h,
      round_perimeter h p q,r _ _ n s,r _ _ s l,r _ _ n t,r _ _ t l]
    simp
  rw [boundaryTurnPerimeters,LinearMap.comp_apply,boundaryTurn_mask h e.1,boundaryTurn_eq_zero]
  intro i a j b _
  rw [perimeter_closed h]
  rfl

end Conway99.Correspondence
