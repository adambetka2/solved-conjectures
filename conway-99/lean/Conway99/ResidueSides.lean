module

public import Conway99.ResidueQuotient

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

def residueArcs (G : _root_.SimpleGraph V) : Submodule 𝔽 (Matrix V V 𝔽) where
  carrier := {X | ∀ ⦃i j⦄, ¬ G.Adj i j → X i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {X Y} a b i j e => by rw [Matrix.add_apply,a e,b e,zero_add]
  smul_mem' := fun c X a i j e => by rw [Matrix.smul_apply,a e,smul_zero]

local notation "D₇" => residueArcs G

def residueShift (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End 𝔽 (Matrix V V 𝔽) where
  toFun X := G.adjMatrix 𝔽 * X + X * G.adjMatrix 𝔽 + X
  map_add' X Z := by rw [Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_add]; rfl

def residueRotation (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End 𝔽 (Matrix V V 𝔽) where
  toFun X := residueChange G X
  map_add' X Z := by
    simp only [residueChange,Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' c X := by
    simp only [residueChange,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma residue_arc_zero (p : X ∈ D₇) (a : ¬ G.Adj x y) : X x y = 0 := p a

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma residue_arc_transpose (p : X ∈ D₇) : Xᵀ ∈ D₇ :=
  fun i j e => residue_arc_zero (x := j) (y := i) p (fun a => e a.symm)

lemma residue_arc_right (p : X ∈ D₇) (x y : V) :
    (X * A₇) x y = ∑ z ∈ Diagonal.common G x y, X x z := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply]
  symm
  refine sum_subset (inter_subset_right (s₁ := G.neighborFinset x)) ?_
  intro i m n
  exact residue_arc_zero p fun e => n (Diagonal.mem_common.mpr ⟨e,by simpa using m⟩)

lemma residue_arc_left (p : X ∈ D₇) (x y : V) :
    (A₇ * X) x y = ∑ z ∈ Diagonal.common G x y, X z y := by
  rw [_root_.SimpleGraph.adjMatrix_mul_apply]
  symm
  refine sum_subset (inter_subset_left (s₂ := G.neighborFinset y)) ?_
  intro i m n
  exact residue_arc_zero p fun e => n (Diagonal.mem_common.mpr ⟨by simpa using m,e.symm⟩)

omit [DecidableEq V] in
lemma residue_arc_center (p : X ∈ D₇) (x : V) :
    (X * A₇) x x = residueLoad X x := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply]
  refine sum_subset (subset_univ _) ?_
  intro i _ n
  exact residue_arc_zero p (fun a => n ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr a))

lemma residue_arc_diagonal (p : X ∈ D₇) (x : V) :
    (X * S₇) x x = residueLoad X x := by
  rw [residue_load_seidel,residue_arc_center p,residue_arc_zero p (by simp : ¬ G.Adj x x)]
  ring

lemma residue_common_third (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) : Diagonal.common G x y = {z} := by
  refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr (Diagonal.mem_common.mpr ⟨a,b⟩))
    ?_).symm
  rw [Diagonal.one h e,card_singleton]

lemma residue_side_value (h : G.IsSRGWith 99 14 1 2) (p : B ∈ D₇)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    residueShift G B x y = B z y + B x z + B x y := by
  change (A₇ * B + B * A₇ + B) x y = _
  rw [Matrix.add_apply,Matrix.add_apply,residue_arc_left p,residue_arc_right p,
    residue_common_third h e a b,sum_singleton,sum_singleton]

lemma residue_rotation_value (h : G.IsSRGWith 99 14 1 2) (p : W ∈ D₇)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    residueChange G W x y = W z y - W x z := by
  rw [residueChange,Matrix.sub_apply,residue_arc_left p,residue_arc_right p,
    residue_common_third h e a b,sum_singleton,sum_singleton]

lemma residue_side_equal (h : G.IsSRGWith 99 14 1 2) (p : B ∈ D₇) (s : B.IsSymm)
    (q : circuit G x u y v) :
    residueShift G B x y = residueShift G B u v := by
  change (A₇ * B + B * A₇ + B) x y = (A₇ * B + B * A₇ + B) u v
  simp only [Matrix.add_apply,residue_arc_left p,residue_arc_right p,q.parents h,q.rot.parents h,
    sum_pair q.1.symm,sum_pair q.2.1,residue_arc_zero p (q.missing h),
    residue_arc_zero p (q.rot.missing h),s.apply u x,s.apply v y]
  ring

lemma residue_rotation_opposite (h : G.IsSRGWith 99 14 1 2) (p : W ∈ D₇) (s : Wᵀ = -W)
    (q : circuit G x u y v) :
    residueChange G W x y + residueChange G W u v = 0 := by
  have t (i j : V) : W j i = -W i j := congrArg (fun M => M i j) s
  simp only [residueChange,Matrix.sub_apply,residue_arc_left p,residue_arc_right p,
    q.parents h,q.rot.parents h,sum_pair q.1.symm,sum_pair q.2.1,t u x,t v y]
  ring

end Conway99.Correspondence
