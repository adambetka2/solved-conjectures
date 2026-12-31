module

public import Conway99.SurfaceIdentity
public import Conway99.SphereClasses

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

def boundaryTurnEdges (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (w : Face G → ZMod 2) : Matrix V V (ZMod 2) :=
  Matrix.of fun i j => if G.Adj i j then ∑ L : Face G,
    if i ∈ L.val ∧ j ∈ L.val then w L else 0 else 0

lemma boundaryTurnEdges_mem (w : Face G → 𝔽) : boundaryTurnEdges G w ∈ edgeChains G := by
  refine ⟨fun i j => ?_,fun i j e => ite_eq_right e⟩
  simp only [boundaryTurnEdges,Matrix.of_apply]
  by_cases e : G.Adj i j
  · rw [ite_eq_left e,ite_eq_left e.symm]
    exact sum_congr rfl fun L _ => by simp only [and_comm]
  rw [ite_eq_right e,ite_eq_right (fun k => e k.symm)]

lemma boundaryTurnEdges_value (h : G.IsSRGWith 99 14 1 2) (w : Face G → 𝔽)
    (L : Face G) (e : G.Adj i j) (p : i ∈ L.val) (q : j ∈ L.val) :
    boundaryTurnEdges G w i j = w L := by
  simp only [boundaryTurnEdges,Matrix.of_apply,ite_eq_left e]
  rw [sum_eq_single_of_mem L (mem_univ _) ?_,ite_eq_left (And.intro p q)]
  intro K _ ne
  apply ite_eq_right
  rintro ⟨a,b⟩
  obtain ⟨z,c,d,r⟩ := Diagonal.line_triple (triangle_face L) p q e.ne
  obtain ⟨u,f,g,s⟩ := Diagonal.line_triple (triangle_face K) a b e.ne
  exact ne (Subtype.ext (by rw [s,r,Diagonal.unique h e f g c d]))

theorem boundaryTurn_triangles (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 ↥(R) = finrank 𝔽 ↥(C₂) + 231 := by
  obtain ⟨c⟩ := corners_exist G
  let l : Matrix V V 𝔽 →ₗ[𝔽] (Face G → 𝔽) :=
    { toFun := fun Y L => Y (c.x L) (c.y L)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have m : (R).map l = ⊤ := by
    refine top_unique ?_
    intro w _
    have p := boundaryTurnEdges_mem w
    refine ⟨perimeter G (boundaryTurnEdges G w),?_,?_⟩
    · rw [← cocycles_balanced h]
      exact perimeters_second h ⟨_,p,rfl⟩
    funext L
    obtain ⟨e,a,b⟩ := c.sides L
    have r : c.x L ∈ L.val := by rw [c.points L]; simp
    have s : c.y L ∈ L.val := by rw [c.points L]; simp
    have t : c.z L ∈ L.val := by rw [c.points L]; simp
    change perimeter G _ _ _ = _
    rw [triangle_perimeter h p e a b,boundaryTurnEdges_value h w L e r s,
      boundaryTurnEdges_value h w L a r t,boundaryTurnEdges_value h w L b.symm t s,
      two_same,add_zero]
  have sub : C₂ ≤ R ⊓ LinearMap.ker l := by
    rintro Y ⟨p,q⟩
    exact ⟨⟨⟨p.1,p.2.1,p.2.2.2⟩,q⟩,LinearMap.mem_ker.mpr
      (funext fun L => p.2.2.1 _ _ (c.sides L).1)⟩
  have b := image_dimension (R) l
  rw [m,finrank_top,finrank_fintype_fun_eq_card,face_count h] at b
  have u := Submodule.finrank_mono sub
  have a := triangle_dimension h
  omega

theorem boundaryTurn_commuting (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 ↥(C₂) = finrank 𝔽 (paritySpace G) + 111 := by
  have a := commuting_dimension h
  have b := commuting_exact h
  have c := even_dimension_exact h
  have d := boundaryTurn_triangles h
  rw [parity_even]
  omega

end Conway99.Correspondence
