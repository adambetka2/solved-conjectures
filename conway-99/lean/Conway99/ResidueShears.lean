module

public import Conway99.ResidueSplitting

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

variable {R W B : Matrix V V 𝔽} {z : V}

local notation "D₇" => residueArcs G

def residueSlides (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule 𝔽 (Matrix V V 𝔽) where
  carrier := {X | X ∈ residueArcs G ∧ X.IsSymm ∧ residueShift G X = 0}
  zero_mem' := ⟨Submodule.zero_mem _,by simp [Matrix.IsSymm],map_zero _⟩
  add_mem' := fun {X Y} a b =>
    ⟨Submodule.add_mem _ a.1 b.1,a.2.1.add b.2.1,by rw [map_add,a.2.2,b.2.2,add_zero]⟩
  smul_mem' := fun c X a =>
    ⟨Submodule.smul_mem _ c a.1,by rw [Matrix.IsSymm,transpose_smul,a.2.1.eq],
      by rw [map_smul,a.2.2,smul_zero]⟩

def residueStills (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule 𝔽 (Matrix V V 𝔽) where
  carrier := {X | X ∈ residueArcs G ∧ Xᵀ = -X ∧ residueRotation G X = 0}
  zero_mem' := ⟨Submodule.zero_mem _,by simp,map_zero _⟩
  add_mem' := fun {X Y} a b =>
    ⟨Submodule.add_mem _ a.1 b.1,by rw [transpose_add,a.2.1,b.2.1,neg_add],
      by rw [map_add,a.2.2,b.2.2,add_zero]⟩
  smul_mem' := fun c X a =>
    ⟨Submodule.smul_mem _ c a.1,by rw [transpose_smul,a.2.1,smul_neg],
      by rw [map_smul,a.2.2,smul_zero]⟩

def residueShears (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  residueArcs G ⊓ (residueWedge (residueOverlap G)).comap
    (LinearMap.mulRight 𝔽 (PrismRank.seidel G))

omit [DecidableEq V] in
lemma residue_slide_load (p : B ∈ residueSlides G) : residueLoad B = 0 := by
  funext i
  have a : (A₇ * B) i i = (B * A₇) i i := by
    have d : (B * A₇)ᵀ = A₇ * B := by rw [transpose_mul,p.2.1.eq,residue_adj_transpose]
    exact (congrArg (fun M => M i i) d).symm
  have t : (A₇ * B + B * A₇ + B) i i = 0 := congrArg (fun M => M i i) p.2.2
  rw [Matrix.add_apply,Matrix.add_apply,a,residue_arc_center p.1,
    residue_arc_zero p.1 (by simp : ¬ G.Adj i i),add_zero,← two_mul] at t
  exact (mul_eq_zero.mp t).resolve_left (by decide)

omit [DecidableEq V] in
lemma residue_still_load (p : W ∈ residueStills G) : residueLoad W = 0 := by
  funext i
  have t : residueChange G W i i = 0 := congrArg (fun M => M i i) p.2.2
  rw [residue_skew_load (G := G) p.2.1 (fun _ _ => residue_arc_zero p.1)] at t
  exact (mul_eq_zero.mp t).resolve_left (by decide)

lemma residue_shear_mem (h : G.IsSRGWith 99 14 1 2) :
    R ∈ residueShears G ↔ R ∈ D₇ ∧ (R * S₇)ᵀ = -(R * S₇) := by
  refine ⟨fun p => ⟨p.1,p.2.1⟩,?_⟩
  rintro ⟨p,s⟩
  refine ⟨p,s,fun i => ?_⟩
  have a : (R * S₇) i ∈ U₇ := by
    rw [residue_overlap_eq h]
    refine ⟨R i,?_⟩
    rw [Matrix.mulVecLin_apply,← PrismRank.seidel_symm G,Matrix.mulVec_transpose,PrismRank.seidel_symm]
    rfl
  have d : (fun j => (R * S₇) j i) = -(R * S₇) i :=
    funext fun j => congrArg (fun M => M i j) s
  change (fun j => (R * S₇) j i) ∈ U₇
  rw [d]
  exact (U₇).neg_mem a

lemma residue_shear_even (h : G.IsSRGWith 99 14 1 2) :
    residueSlides G ≤ residueShears G := by
  intro X p
  refine (residue_shear_mem h).mpr ⟨p.1,?_⟩
  have d := residue_arc_identity (G := G) (residue_slide_load p)
  rw [p.2.1.eq,map_add,p.2.2,sub_self,residueChange,Matrix.mul_zero,Matrix.zero_mul,
    sub_zero,add_zero,sub_zero] at d
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans d.symm)

lemma residue_shear_odd (h : G.IsSRGWith 99 14 1 2) :
    residueStills G ≤ residueShears G := by
  intro X p
  refine (residue_shear_mem h).mpr ⟨p.1,?_⟩
  have d := residue_arc_identity (G := G) (residue_still_load p)
  have f (Y : Matrix V V 𝔽) : residueChange G Y = residueRotation G Y := rfl
  rw [p.2.1,add_neg_cancel,map_zero,sub_neg_eq_add,f,map_add,p.2.2,add_zero,sub_zero] at d
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans d.symm)

theorem residue_shear_split (h : G.IsSRGWith 99 14 1 2) :
    residueShears G = residueSlides G ⊔ residueStills G := by
  refine le_antisymm ?_ (sup_le (residue_shear_even h) (residue_shear_odd h))
  intro X p
  have t := residue_arc_split h p.1 p.2.1
  have q := residue_arc_transpose p.1
  have a : X + Xᵀ ∈ residueSlides G :=
    ⟨(D₇).add_mem p.1 q,by rw [Matrix.IsSymm,transpose_add,transpose_transpose,add_comm],t.1⟩
  have b : X - Xᵀ ∈ residueStills G :=
    ⟨(D₇).sub_mem p.1 q,by rw [transpose_sub,transpose_transpose,neg_sub],t.2⟩
  have d : X + Xᵀ + (X - Xᵀ) = (2 : 𝔽) • X := by rw [two_smul]; abel
  exact (Submodule.smul_mem_iff _ (by decide : (2 : 𝔽) ≠ 0)).mp
    (Submodule.mem_sup.mpr ⟨_,a,_,b,d⟩)

omit [DecidableEq V] in
lemma residue_shear_disjoint : Disjoint (residueSlides G) (residueStills G) := by
  rw [Submodule.disjoint_def]
  intro X a b
  have d : (2 : 𝔽) • X = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (a.2.1.eq.symm.trans b.2.1)
  exact (smul_eq_zero.mp d).resolve_left (by decide)

theorem residue_shear_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (residueShears G) = finrank 𝔽 (residueSlides G) + finrank 𝔽 (residueStills G) := by
  have d := Submodule.finrank_sup_add_finrank_inf_eq (residueSlides G) (residueStills G)
  rw [residue_shear_disjoint.eq_bot,finrank_bot,add_zero,← residue_shear_split h] at d
  exact d

end Conway99.Correspondence
