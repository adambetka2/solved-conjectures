module

public import Conway99.BoundaryTurnSides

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

def boundaryTurnExtend (H : Finset V) : (H → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun f x := if m : x ∈ H then f ⟨x,m⟩ else 0
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

lemma boundaryTurn_cuts (h : G.IsSRGWith 99 14 1 2) (l : H ≠ univ) :
    H.card ≤ finrank 𝔽 ↥(W H ⊓ LinearMap.ker (P)) := by
  let f := cut G ∘ₗ boundaryTurnExtend H
  have a : ∃ i : V, i ∉ H := by
    by_contra! p
    exact l (eq_univ_of_forall p)
  obtain ⟨i,m⟩ := a
  have k : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro g t
    have e : boundaryTurnExtend H g ∈ LinearMap.ker (cut G) := t
    rw [cut_kernel h,Submodule.mem_span_singleton] at e
    obtain ⟨r,e⟩ := e
    have n := congrFun e i
    change r * 1 = (if b : i ∈ H then g ⟨i,b⟩ else 0) at n
    rw [dite_eq_right m] at n
    change g = 0
    funext j
    have b := congrFun e j
    change r * 1 = (if t : j.val ∈ H then g ⟨j.val,t⟩ else 0) at b
    rw [dite_eq_left j.property] at b
    exact b.symm.trans n
  have s : LinearMap.range f ≤ W H ⊓ LinearMap.ker (P) := by
    rintro _ ⟨g,rfl⟩
    refine ⟨⟨cut_edges _,fun i j a b => ?_⟩,LinearMap.mem_ker.mpr ?_⟩
    · change (if G.Adj i j then boundaryTurnExtend H g i + boundaryTurnExtend H g j else 0) = 0
      have z (x : V) (c : x ∉ H) : boundaryTurnExtend H g x = 0 := dite_eq_right c
      simp [z i a,z j b]
    change boundaryTurnMask G (perimeter G (cut G (boundaryTurnExtend H g))) = 0
    rw [cut_closed h,map_zero]
  have e := Submodule.finrank_mono s
  rw [LinearMap.finrank_range_of_inj k,finrank_fintype_fun_eq_card,Fintype.card_coe] at e
  exact e

theorem boundaryTurn_perimeter_count (h : G.IsSRGWith 99 14 1 2) (l : H ≠ univ) :
    finrank 𝔽 ((W H).map (P)) + B H ≤ 13 * H.card := by
  have a := boundaryTurn_cuts h l
  have b := image_dimension (W H) (P)
  have c := boundaryTurn_side_count h H
  omega

abbrev boundaryTurnClasses (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :=
  ↥(boundaryTurnLocal G H ⊓ LinearMap.ker (turning G)) ⧸
    ((boundaryTurnSides G H).map (boundaryTurnPerimeters G)).comap
      (boundaryTurnLocal G H ⊓ LinearMap.ker (turning G)).subtype

theorem boundaryTurn_class_count (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    finrank 𝔽 (boundaryTurnClasses G H) + finrank 𝔽 ((W H).map (P)) =
      finrank 𝔽 ↥(L H ⊓ LinearMap.ker (T)) := by
  let U := L H ⊓ LinearMap.ker (T)
  let Z := (W H).map (P)
  have e := Submodule.finrank_quotient_add_finrank (Z.comap U.subtype)
  have w : (Z.comap U.subtype).map U.subtype = Z := by
    rw [Submodule.map_comap_eq,Submodule.range_subtype]
    exact inf_eq_right.mpr (boundaryTurn_side_kernel h H)
  have l := Submodule.finrank_map_subtype_eq U (Z.comap U.subtype)
  rw [w] at l
  rw [← l] at e
  exact e

end Conway99.Correspondence
