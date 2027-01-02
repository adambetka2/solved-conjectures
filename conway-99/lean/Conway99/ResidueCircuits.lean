module

public import Conway99.ResidueDimensions

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "E₇" => residuePlus G
local notation "F₇" => residueMinus G
local notation "P₇" => residueForms (residuePlus G) (residueMinus G)
local notation "T₇" => residueKernel G

variable {X : Matrix V V 𝔽} {x y u v : V}

local notation "S₇" => PrismRank.seidel G
local notation "A₇" => G.adjMatrix 𝔽
local notation "H₇" => residueMerged G
local notation "U₇" => residueOverlap G

variable {w : ↥(residueSites G) → 𝔽}

local notation "Y₇" => residueMatrix G w
local notation "C₇" => residueCompatible G
local notation "B₇" => residueObstruction G

noncomputable def residueEdgeMap (G : _root_.SimpleGraph V) :
    Matrix V V 𝔽 →ₗ[𝔽] (G.edgeSet → 𝔽) where
  toFun X e := Sym2.lift ⟨fun i j => if Fintype.equivFin V i ≤ Fintype.equivFin V j
    then X i j else X j i, by
      intro i j
      dsimp only
      rcases lt_trichotomy (Fintype.equivFin V i) (Fintype.equivFin V j) with a|a|a
      · rw [ite_eq_left a.le,ite_eq_right a.not_ge]
      · rw [(Fintype.equivFin V).injective a]
      rw [ite_eq_right a.not_ge,ite_eq_left a.le]⟩ e.val
  map_add' X Z := by
    funext ⟨e,m⟩
    induction e using Sym2.ind with
    | _ i j =>
      change (if Fintype.equivFin V i ≤ Fintype.equivFin V j then (X+Z) i j else (X+Z) j i) =
        (if Fintype.equivFin V i ≤ Fintype.equivFin V j then X i j else X j i) +
        (if Fintype.equivFin V i ≤ Fintype.equivFin V j then Z i j else Z j i)
      split <;> rfl
  map_smul' c X := by
    funext ⟨e,m⟩
    induction e using Sym2.ind with
    | _ i j =>
      change (if Fintype.equivFin V i ≤ Fintype.equivFin V j then (c • X) i j else (c • X) j i) =
        c * (if Fintype.equivFin V i ≤ Fintype.equivFin V j then X i j else X j i)
      split <;> rfl

noncomputable def residuePotential (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (V → 𝔽) →ₗ[𝔽] (G.edgeSet → 𝔽) :=
  (residueEdgeMap G).comp
   ({ toFun := residueGradient G
      map_add' := fun x y => by
        ext i j
        simp only [residueGradient,Matrix.of_apply,Matrix.add_apply,Pi.add_apply]
        split <;> ring
      map_smul' := fun c x => by
        ext i j
        simp only [residueGradient,Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply,
          RingHom.id_apply,smul_eq_mul]
        split <;> ring } : (V → 𝔽) →ₗ[𝔽] Matrix V V 𝔽)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma residue_edge_zero (s : Xᵀ = -X) :
    residueEdgeMap G X = 0 ↔ ∀ ⦃i j⦄, G.Adj i j → X i j = 0 := by
  constructor
  · intro p i j e
    have d := congrFun p ⟨s(i,j),e⟩
    change (if Fintype.equivFin V i ≤ Fintype.equivFin V j then X i j else X j i) = 0 at d
    split at d
    · exact d
    have b : X j i = -X i j := congrArg (fun M => M i j) s
    exact neg_eq_zero.mp (b.symm.trans d)
  intro p
  funext ⟨e,m⟩
  induction e using Sym2.ind with
  | _ i j =>
    change G.Adj i j at m
    change (if Fintype.equivFin V i ≤ Fintype.equivFin V j then X i j else X j i) = 0
    rw [p m,p m.symm,ite_self]

lemma residue_potential_dimension (h : G.IsSRGWith 99 14 1 2) :
    98 ≤ finrank 𝔽 (LinearMap.range (residuePotential G)) := by
  let c : 𝔽 →ₗ[𝔽] (V → 𝔽) :=
    { toFun := fun a _ => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have b : LinearMap.ker (residuePotential G) ≤ LinearMap.range c := by
    intro z p
    have q := (residue_edge_zero (residue_gradient_skew z)).mp
      (show residueEdgeMap G (residueGradient G z) = 0 from p)
    have a : A₇ *ᵥ z = 0 := by
      funext i
      apply neg_eq_zero.mp
      rw [← residue_gradient_load h]
      refine sum_eq_zero fun j _ => ?_
      by_cases e : G.Adj i j
      · exact q e
      exact ite_eq_right e
    exact ⟨∑ j, z j,funext fun i => (residue_adj_constant h a i).symm⟩
  have t := (Submodule.finrank_mono b).trans c.finrank_range_le
  rw [finrank_self] at t
  have k := LinearMap.finrank_range_add_finrank_ker (residuePotential G)
  rw [finrank_pi,h.card] at k
  omega

omit [DecidableEq V] in
lemma residue_wedge_neighbor
    (p : X ∈ residueWedge U₇) (i : V) :
    ∑ j ∈ G.neighborFinset i, X j i = 0 := by
  have d : X i i = -X i i := congrArg (fun M => M i i) p.1
  have z : X i i = 0 :=
    (mul_eq_zero.mp (show (2 : 𝔽) * X i i = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp d)).resolve_left (by decide)
  have a := congrFun (residue_plus_three (p.2 i).1) i
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul,z,mul_zero] at a
  exact a

lemma residue_edges_disjoint (h : G.IsSRGWith 99 14 1 2) :
    Disjoint ((residueWedge U₇).map (residueEdgeMap G))
      (LinearMap.range (residuePotential G)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨X,p,rfl⟩ ⟨z,e⟩
  change residueEdgeMap G (residueGradient G z) = residueEdgeMap G X at e
  have t : residueEdgeMap G (residueGradient G z - X) = 0 := by rw [map_sub,e,sub_self]
  have s : (residueGradient G z - X)ᵀ = -(residueGradient G z - X) := by
    rw [transpose_sub,residue_gradient_skew,p.1]
    abel
  have a {i j : V} (b : G.Adj i j) : residueGradient G z i j = X i j :=
    sub_eq_zero.mp ((residue_edge_zero s).mp t b)
  have f : A₇ *ᵥ z = 0 := by
    funext i
    apply neg_eq_zero.mp
    rw [← residue_gradient_load h]
    have g : ∑ j ∈ G.neighborFinset i, residueGradient G z i j = 0 := by
      rw [← neg_zero,← residue_wedge_neighbor p i,← sum_neg_distrib]
      refine sum_congr rfl fun j m => ?_
      rw [a ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)]
      exact congrArg (fun M => M j i) p.1
    rw [← g]
    refine (sum_subset (subset_univ _) ?_).symm
    intro j _ n
    exact ite_eq_right (fun k => n ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr k))
  rw [← e,residue_edge_zero (residue_gradient_skew z)]
  intro i j _
  rw [residueGradient,Matrix.of_apply,residue_adj_constant h f i,
    residue_adj_constant h f j,sub_self,ite_self]

theorem residue_edge_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 ((residueWedge U₇).map (residueEdgeMap G)) ≤ 595 := by
  let L := (residueWedge U₇).map (residueEdgeMap G)
  let R := LinearMap.range (residuePotential G)
  have a := Submodule.finrank_sup_add_finrank_inf_eq L R
  rw [(residue_edges_disjoint h).eq_bot,finrank_bot,add_zero] at a
  have b := Submodule.finrank_le (L ⊔ R)
  rw [finrank_pi,← _root_.SimpleGraph.edgeFinset_card] at b
  have c := _root_.SimpleGraph.sum_degrees_eq_twice_card_edges G
  simp only [h.regular.degree_eq,sum_const,card_univ,h.card,smul_eq_mul] at c
  have d : 98 ≤ finrank 𝔽 R := residue_potential_dimension h
  change finrank 𝔽 L ≤ 595
  omega

noncomputable def residueFar (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule 𝔽 (Matrix V V 𝔽) :=
  residueWedge (residueOverlap G) ⊓ LinearMap.ker (residueEdgeMap G)

theorem residue_far_lower (h : G.IsSRGWith 99 14 1 2) :
    (finrank 𝔽 U₇).choose 2 ≤ 595 + finrank 𝔽 (residueFar G) := by
  have a := residue_restrict_rank (residueWedge U₇) (residueEdgeMap G)
  rw [residue_wedge_dimension] at a
  have b := residue_edge_bound h
  unfold residueFar
  omega

theorem residue_far_full (h : G.IsSRGWith 99 14 1 2) (r : finrank 𝔽 U₇ = 42) :
    266 ≤ finrank 𝔽 (residueFar G) := by
  have a := residue_far_lower h
  rw [r,Nat.choose_two_right] at a
  omega

theorem residue_obstruction_le (h : G.IsSRGWith 99 14 1 2) : B₇ ≤ residueFar G := by
  intro X p
  have s := residue_obstruction_support h p
  exact ⟨⟨s.1,residue_obstruction_image h p⟩,(residue_edge_zero s.1).mpr s.2.2⟩

end Conway99.Correspondence
