module

public import Conway99.TurnProjection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

structure Thin (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ) : Prop where
  close : X ∈ closeSpace G
  diag : ∀ i, X i i = 0
  zero : ∀ i, ∑ j ∈ G.neighborFinset i, X i j = 0
  triangle : ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → G.Adj j k → X i j + X j k + X k i = 0

lemma kernel_thin (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) : Thin G X :=
  ⟨p.1,fun i => (edge_diagonal h p i).1,fun i => (edge_diagonal h p i).2,
    fun _ _ _ => edge_triangle h p⟩

lemma relative_thin (h : G.IsSRGWith 99 14 1 2) (p : Balanced G X) (m : Y ∈ closeSpace G)
    (e : shift G X = shift G Y) : Thin G Y := by
  have t := shift_centered h (X := X - Y) (by rw [map_sub,e,sub_self])
  rw [Matrix.sub_mul, p.toOpposed.balanced h p.edge_sum, zero_sub, neg_eq_zero] at t
  have d (i : V) : Y i i = 0 ∧ ∑ j ∈ G.neighborFinset i, Y i j = 0 := by
    have r := p.shift_diag i
    rw [e,shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj m.1,
      _root_.SimpleGraph.mul_adjMatrix_apply] at r
    have b := congrArg (fun M => M i i) t
    rw [close_row m,_root_.SimpleGraph.mul_adjMatrix_apply,Matrix.zero_apply] at b
    constructor <;> linarith
  refine ⟨m,fun i => (d i).1, fun i => (d i).2, ?_⟩
  intro i j k a b f
  have r := p.shift_edge h a
  rw [e,shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj m.1,
    close_common m (fun _ => (d j).1),close_common m (fun _ => (d i).1),triangle_common h a b f,
    triangle_common h a.symm f b,sum_singleton,sum_singleton] at r
  rw [Matrix.IsSymm.apply m.1 i k]
  linarith

def edgeSection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) := (1/3 : ℚ) • (skewProjection G).comp (commutator G)

omit [DecidableEq V] in
lemma section_mem (X : Matrix V V ℚ) : edgeSection G X ∈ skewEdges G :=
  (skewEdges G).smul_mem _ (skew_proj.map_mem _)

lemma section_edge (h : G.IsSRGWith 99 14 1 2) (p : Thin G X)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    edgeSection G X x y = (X y z - X x z) / 3 := by
  have f (M : Matrix V V ℚ) : skewProjection G M x y = (M x y - M y x) / 2 := ite_eq_left e
  rw [edgeSection, LinearMap.smul_apply, LinearMap.comp_apply, Matrix.smul_apply, f,
    commutator_apply, Matrix.sub_apply, Matrix.sub_apply, symm_adj p.close.1, symm_adj p.close.1,
    close_common p.close (fun _ => p.diag y),close_common p.close (fun _ => p.diag x),
    triangle_common h e a b, triangle_common h e.symm b a, sum_singleton, sum_singleton,
    smul_eq_mul]
  ring

lemma section_margin (h : G.IsSRGWith 99 14 1 2) (p : Thin G X) (e : G.Adj x y) :
    margin G (edgeSection G X) x y = X x y := by
  obtain ⟨z,a,b⟩ := Diagonal.triangle h e
  rw [margin_edge h (section_mem X) e a b, section_edge h p b.symm a.symm e.symm,
    section_edge h p a e b.symm, Matrix.IsSymm.apply p.close.1 x y,
    Matrix.IsSymm.apply p.close.1 y z]
  linarith [p.triangle e a b]

lemma section_rows (h : G.IsSRGWith 99 14 1 2) (p : Thin G X) :
    edgeSection G X * onesMatrix V = 0 := by
  apply margin_rows h (section_mem _)
  intro i
  rw [← p.zero i]
  exact sum_congr rfl fun j r => section_margin h p (by simpa using r : G.Adj i j)

theorem section_right (h : G.IsSRGWith 99 14 1 2) (p : Thin G X) :
    margin G (edgeSection G X) = X := by
  ext i j
  by_cases e : G.Adj i j
  · exact section_margin h p e
  by_cases d : i = j
  · subst j
    rw [margin_apply,Matrix.sub_apply,commutator_diag (section_mem X),section_rows h p,
      Matrix.zero_apply,(boundary_signs h _).diag,p.diag]
    ring
  exact ((boundary_close h (section_mem X)).2 d e).trans (p.close.2 d e).symm

lemma relative_signs (h : G.IsSRGWith 99 14 1 2) (p : Balanced G X) (m : Y ∈ closeSpace G)
    (e : shift G X = shift G Y) : X ∈ squareSpace G ⊔ outputs G := by
  have a := relative_thin h p m e
  have b := section_right h a
  have f := commutator_shift h (section_mem _) (section_rows h a)
  have s : X + boundary G (edgeSection G Y) ∈ signs G :=
    (signs G).add_mem p.toOpposed (boundary_signs h _)
  refine Submodule.mem_sup.mpr ⟨_, ⟨s, (show Opposed G _ from s).symm,?_⟩,
    _,(outputs G).neg_mem ⟨_,section_mem _,rfl⟩,add_neg_cancel_right _ _⟩
  change shift G (X + boundary G (edgeSection G Y)) = 0
  have t := congrArg (shift G) b
  rw [margin_apply,map_sub,f,zero_sub] at t
  rw [map_add,e,← t,neg_add_cancel]
def sources (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  skewEdges G ⊓ (edgeKernel G).comap (margin G)

def silent (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  skewEdges G ⊓ LinearMap.ker (boundary G)

lemma sources_margin (h : G.IsSRGWith 99 14 1 2) :
    (sources G).map (margin G) = edgeKernel G := by
  apply le_antisymm
  · rintro _ ⟨W,p,rfl⟩
    exact p.2
  intro X p
  have t := section_right h (kernel_thin h p)
  exact ⟨_,⟨section_mem _,show margin G (edgeSection G X) ∈ edgeKernel G by rwa [t]⟩,t⟩

lemma sources_boundary (h : G.IsSRGWith 99 14 1 2) :
    (sources G).map (boundary G) = squareSpace G ⊓ outputs G := by
  apply le_antisymm
  · rintro _ ⟨W,p,rfl⟩
    have m : margin G W ∈ edgeKernel G := p.2
    have u := margin_rows h p.1 (kernel_thin h m).zero
    have v : shift G (margin G W) = 0 := m.2
    rw [margin_apply,map_sub,commutator_shift h p.1 u,zero_sub,neg_eq_zero] at v
    exact ⟨⟨boundary_signs h W,(boundary_signs h W).symm,v⟩,W,p.1,rfl⟩
  rintro _ ⟨d,W,p,rfl⟩
  exact ⟨W,⟨p,lift_remainder h p d (boundary_close h p)⟩,rfl⟩

lemma sources_turns :
    sources G ⊓ LinearMap.ker (margin G) = turns G := by
  apply le_antisymm
  · exact fun _ p => ⟨p.1.1,p.2⟩
  intro W p
  exact ⟨⟨p.1,show margin G W ∈ edgeKernel G by
    rw [show margin G W = 0 from p.2]; exact Submodule.zero_mem _⟩,p.2⟩

lemma sources_silent (h : G.IsSRGWith 99 14 1 2) :
    sources G ⊓ LinearMap.ker (boundary G) = silent G := by
  apply le_antisymm
  · exact fun _ p => ⟨p.1.1,p.2⟩
  intro W p
  have b : boundary G W ∈ squareSpace G := by
    rw [show boundary G W = 0 from p.2]
    exact Submodule.zero_mem _
  exact ⟨⟨p.1,lift_remainder h p.1 b (boundary_close h p.1)⟩,p.2⟩

theorem square_outputs (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ ↥(squareSpace G ⊓ outputs G) + Module.finrank ℚ (silent G) =
      231 + Module.finrank ℚ (edgeKernel G) := by
  have u := restrict_rank (sources G) (margin G)
  have v := restrict_rank (sources G) (boundary G)
  rw [sources_margin h,sources_turns,turns_dimension h] at u
  rw [sources_boundary h,sources_silent h] at v
  omega

lemma turns_signs (h : G.IsSRGWith 99 14 1 2) (p : W ∈ turns G) :
    boundary G W = commutator G W ∧ boundary G W ∈ squareSpace G := by
  have e : commutator G W = boundary G W := sub_eq_zero.mp p.2
  have u := margin_rows h p.1 (fun i => by rw [show margin G W = 0 from p.2]; simp)
  have f := commutator_shift h p.1 u
  rw [e] at f
  exact ⟨e.symm,boundary_signs h W,(boundary_signs h W).symm,f⟩

lemma turns_boundary (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ ((turns G).map (boundary G)) = 231 := by
  have k : turns G ⊓ LinearMap.ker (boundary G) = ⊥ := by
    apply bot_unique
    intro W p
    have t : boundary G W = 0 := p.2
    rw [(turns_signs h p.1).1] at t
    exact (Submodule.mem_bot ℚ).mpr (skew_commuting_zero h p.1.1 t)
  have d := restrict_rank (turns G) (boundary G)
  rwa [k,finrank_bot,add_zero,turns_dimension h] at d

end Conway99.Correspondence
