module

public import Conway99.EdgeDirection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

def edgeValues (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    Matrix V V ℚ →ₗ[ℚ] (↥(exterior G x y z) → ℚ) where
  toFun Y i := Y y i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def edgeSilence (c : Corners G) (x y z : V) : Submodule ℚ (Matrix V V ℚ) :=
  edgeRest c x y ⊓ LinearMap.ker (edgeValues G x y z)

lemma rest_edge (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ edgeRest c x y) (a : G.Adj x y) :
    (Y * G.adjMatrix ℚ) y x = 0 := by
  have t : edgeDirection G x y Y = 0 := p.2
  have s := congrFun t x
  simp only [edgeDirection,LinearMap.sub_apply,Pi.sub_apply,defect_zero h p.1.1,
    defect_side h p.1.1 a.symm,Pi.zero_apply] at s
  linarith

lemma edge_values_rank (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    (a : G.Adj x y) (b : G.Adj x z) (d : G.Adj y z) :
    Module.finrank ℚ ((edgeRest c x y).map (edgeValues G x y z)) ≤ 11 := by
  have m : y ∈ G.neighborFinset x := by simpa using a
  have n : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨d.ne.symm,by simpa using b⟩
  have l : Fintype.card ↥(exterior G x y z) = 12 := by
    rw [Fintype.card_coe,exterior,card_erase_of_mem n,card_erase_of_mem m,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]
  have r : (edgeRest c x y).map (edgeValues G x y z) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro w
    have o : (fun _ => (1 : ℚ)) ∈ (edgeRest c x y).map (edgeValues G x y z) := by
      rw [w]
      trivial
    obtain ⟨Y,p,t⟩ := o
    have s : Opposed G Y := p.1.1.1
    have e : (∑ i, edgeValues G x y z Y i) = 0 := by
      rw [← rest_edge h p a,← s.exterior_sum a b d]
      exact Finset.sum_coe_sort _ (Y y)
    rw [t,sum_const,card_univ,l] at e
    norm_num at e
  have t := Submodule.finrank_lt_finrank_of_lt r
  rw [finrank_top,Module.finrank_pi,l] at t
  omega

theorem silence_bounds (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (T : Face G) :
    let S := edgeSilence c (c.x T) (c.y T) (c.z T)
    4 ≤ Module.finrank ℚ S ∧ Module.finrank ℚ (squareSpace G) ≤ Module.finrank ℚ S + 284 := by
  obtain ⟨a,b,d⟩ := c.sides T
  have t := edge_values_rank h c a b d
  have r := restrict_rank (edgeRest c (c.x T) (c.y T)) (edgeValues G (c.x T) (c.y T) (c.z T))
  have q := edge_rest_bounds h c T
  unfold edgeSilence
  dsimp only
  omega

lemma silence_left (p : Y ∈ edgeSilence c x y z) (b : G.Adj y z) (i : V) (m : G.Adj x i) :
    Y y i = 0 := by
  have s : Opposed G Y := p.1.1.1.1
  by_cases e : i = y
  · rw [e,s.diag]
  by_cases f : i = z
  · rw [f,s.edge b]
  have u : i ∈ exterior G x y z :=
    mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,by simpa using m⟩⟩
  have t : edgeValues G x y z Y = 0 := p.2
  exact congrFun t ⟨i,u⟩

lemma silence_right (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ edgeSilence c x y z)
    (a : G.Adj x y) (b : G.Adj x z) (d : G.Adj y z) (i : V) (m : G.Adj y i) :
    Y x i = 0 := by
  have s : Opposed G Y := p.1.1.1.1
  by_cases e : i = x
  · rw [e,s.diag]
  by_cases f : i = z
  · rw [f,s.edge b]
  have u : i ∈ exterior G y x z :=
    mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,by simpa using m⟩⟩
  obtain ⟨j,⟨v,g⟩,_⟩ := other_corner h a.symm d b u
  obtain ⟨_,q,r⟩ := (show j ≠ z ∧ j ≠ y ∧ G.Adj x j by
    simpa [exterior] using v)
  have w : circuit G x y i j := ⟨Ne.symm e,q.symm,a,m,g,r.symm⟩
  rw [s.square w,silence_left p d j r,neg_zero]

theorem silence_support (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ edgeSilence c x y z)
    (a : G.Adj x y) (b : G.Adj x z) (d : G.Adj y z) :
    Y.col x - Y.col y ∈ eigenspaceE G ∧
    ∀ i, G.Adj x i ∨ G.Adj y i → Y i x = 0 ∧ Y i y = 0 := by
  have s : Opposed G Y := p.1.1.1.1
  refine ⟨rest_column h p.1,fun i e => ?_⟩
  rw [s.symm.apply x i,s.symm.apply y i]
  rcases e with m|m
  · exact ⟨s.edge m,silence_left p d i m⟩
  exact ⟨silence_right h p a b d i m,s.edge m⟩

end Conway99.Correspondence
