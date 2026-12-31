module

public import Conway99.BoundaryTurnGraph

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

def boundaryTurnWeight {α : Type*} [DecidableEq α] (s : Finset α) :
    (↥s → 𝔽) →ₗ[𝔽] (α → 𝔽) where
  toFun w x := if m : x ∈ s then w ⟨x,m⟩ else 0
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

def boundaryTurnEmbedding (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    (↥(boundaryTurnSquares G H) → 𝔽) →ₗ[𝔽] Matrix V V 𝔽 where
  toFun w := Matrix.of fun i j => if (i,j) ∈ separated G then
    boundaryTurnWeight (boundaryTurnSquares G H) w (corners G (i,j)) else 0
  map_add' f g := by
    ext x y
    simp only [Matrix.of_apply,Matrix.add_apply,map_add,Pi.add_apply]
    split <;> simp
  map_smul' c f := by
    ext x y
    simp only [Matrix.of_apply,Matrix.smul_apply,map_smul,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

local notation "ι₀" => boundaryTurnEmbedding G H

lemma boundaryTurn_read_diagonal (w : ↥(Z₀) → 𝔽) {i : V × V} (m : i ∈ separated G) :
    (ι₀) w i.1 i.2 = boundaryTurnWeight (Z₀) w (corners G i) := ite_eq_left m

lemma boundaryTurn_far_pair (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (x,y) ∈ separated G :=
  mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr ⟨q.1,q.missing h⟩⟩

theorem boundaryTurn_embeds (h : G.IsSRGWith 99 14 1 2) :
    Function.Injective (boundaryTurnEmbedding G H) := by
  intro f g e
  funext s
  obtain ⟨s,m⟩ := s
  obtain ⟨⟨⟨a,p⟩,q⟩,u,rfl⟩ := mem_image.mp m
  obtain ⟨b,w⟩ := boundaryTurn_fourth h u
  have v := congrArg (fun X : Matrix V V 𝔽 => X a q) e
  rw [boundaryTurn_read_diagonal f (boundaryTurn_far_pair h w),
    boundaryTurn_read_diagonal g (boundaryTurn_far_pair h w)] at v
  change (if l : Q₀ ((a,p),q) ∈ Z₀ then f ⟨_,l⟩ else 0) =
    (if l : Q₀ ((a,p),q) ∈ Z₀ then g ⟨_,l⟩ else 0) at v
  rwa [dite_eq_left m,dite_eq_left m] at v

theorem boundaryTurn_embedded (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (boundaryTurnEmbedding G H) ≤ S := by
  rintro _ ⟨w,rfl⟩
  have z {x y : V} (m : (x,y) ∉ separated G) : (ι₀) w x y = 0 := ite_eq_right m
  refine ⟨fun x y => ?_,fun x => ?_,fun x y e => ?_,fun x u y v q => ?_⟩
  · by_cases m : (x,y) ∈ separated G
    · obtain ⟨u,v,q⟩ := corner_circuit h m
      rw [boundaryTurn_read_diagonal w m,
        boundaryTurn_read_diagonal w (boundaryTurn_far_pair h q.rot.rot),
        corners_circuit h q,corners_circuit h q.rot.rot]
      apply congrArg (boundaryTurnWeight (Z₀) w)
      ext i
      simp only [mem_insert,mem_singleton]
      tauto
    · have n : (y,x) ∉ separated G := fun n => m <| by
        obtain ⟨u,v,q⟩ := corner_circuit h n
        exact boundaryTurn_far_pair h q.rot.rot
      exact (z m).trans (z n).symm
  · exact z fun m => (Diagonal.mem_across.mp (mem_filter.mp m).2).1 rfl
  · exact z fun m => (Diagonal.mem_across.mp (mem_filter.mp m).2).2 e
  · rw [boundaryTurn_read_diagonal w (boundaryTurn_far_pair h q),
      boundaryTurn_read_diagonal w (boundaryTurn_far_pair h q.rot),
      corners_circuit h q,corners_circuit h q.rot]
    apply congrArg (boundaryTurnWeight (Z₀) w)
    ext i
    simp only [mem_insert,mem_singleton]
    tauto

end Conway99.Correspondence
