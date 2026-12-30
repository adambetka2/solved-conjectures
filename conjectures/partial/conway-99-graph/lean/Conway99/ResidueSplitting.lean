module

public import Conway99.ResidueSides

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

lemma residue_shift_meets (h : G.IsSRGWith 99 14 1 2)
    (p : B ∈ D₇) (a : B.IsSymm) (q : W ∈ D₇)
    (d : residueShift G B = residueChange G W) (e : G.Adj x y) :
    residueChange G W x y = 0 := by
  obtain ⟨z,l,r⟩ := Diagonal.triangle h e
  have u := residue_side_value h p e l r
  have v := residue_side_value h p r e.symm l.symm
  have w := residue_side_value h p l.symm r.symm e
  rw [d,a.apply y z] at u
  rw [d,a.apply x y] at v
  rw [d,a.apply x y,a.apply y z,a.apply x z] at w
  have t : 3 * residueChange G W x y = 0 := by
    linear_combination 2 * u - v - w + residue_rotation_value h q e l r +
      residue_rotation_value h q r e.symm l.symm +
      residue_rotation_value h q l.symm r.symm e
  exact (mul_eq_zero.mp t).resolve_left (by decide)

lemma residue_rotation_load (h : G.IsSRGWith 99 14 1 2)
    (q : W ∈ D₇) (s : Wᵀ = -W) (a : ∀ ⦃i j⦄, G.Adj i j → residueChange G W i j = 0)
    (x : V) : residueLoad W x = 0 := by
  have inv (i : G.neighborSet x) : residueMate h (residueMate h i) = i :=
    Subtype.ext (CornerForms.mate_mate h i.2)
  let m : G.neighborSet x ≃ G.neighborSet x :=
    ⟨residueMate h,residueMate h,inv,inv⟩
  have r (i : G.neighborSet x) : W x (m i).1 = -W x i.1 := by
    have d : G.Adj i.1 (m i).1 := (CornerForms.mate_adj h i.2).2
    have e := residue_rotation_value h q d (G.adj_symm i.2) (G.adj_symm (m i).2)
    have b : W i.1 x = -W x i.1 := congrArg (fun M => M x i.1) s
    rw [a d,b] at e
    exact sub_eq_zero.mp e.symm
  have t := Equiv.sum_comp m (fun i => W x i.1)
  simp only [r,sum_neg_distrib] at t
  have b : (∑ i : G.neighborSet x, W x i.1) = residueLoad W x := by
    rw [← residue_arc_center q,_root_.SimpleGraph.mul_adjMatrix_apply]
    exact (Finset.sum_subtype (p := fun j => j ∈ G.neighborSet x)
      (G.neighborFinset x) (fun j => by simp) (W x)).symm
  rw [b] at t
  have d : 2 * residueLoad W x = 0 := by linear_combination -t
  exact (mul_eq_zero.mp d).resolve_left (by decide)

theorem residue_shift_separation (h : G.IsSRGWith 99 14 1 2)
    (p : B ∈ D₇) (a : B.IsSymm) (q : W ∈ D₇) (s : Wᵀ = -W)
    (d : residueShift G B = residueChange G W) :
    residueShift G B = 0 ∧ residueChange G W = 0 := by
  rw [d,and_self]
  have u := fun ⦃i j⦄ (e : G.Adj i j) => residue_shift_meets h p a q d e
  ext i j
  change residueChange G W i j = 0
  by_cases n : i = j
  · subst j
    rw [residue_skew_load (G := G) s (fun _ _ => residue_arc_zero q),
      residue_rotation_load h q s u,mul_zero]
  by_cases e : G.Adj i j
  · exact u e
  obtain ⟨k,l,m⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,e⟩)
  have f := residue_side_equal h p a m
  rw [d] at f
  have b := residue_rotation_opposite h q s m
  rw [← f,← two_mul] at b
  exact (mul_eq_zero.mp b).resolve_left (by decide)

lemma residue_arc_identity (c : residueLoad R = 0) :
    residueShift G (R + Rᵀ) - residueChange G (R - Rᵀ) = R * S₇ + (R * S₇)ᵀ := by
  have a : A₇ * Rᵀ = (R * A₇)ᵀ := by rw [transpose_mul,residue_adj_transpose]
  change A₇ * (R + Rᵀ) + (R + Rᵀ) * A₇ + (R + Rᵀ) - (A₇ * (R - Rᵀ) - (R - Rᵀ) * A₇) = _
  rw [Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,a]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,transpose_apply,residue_load_seidel,c,Pi.zero_apply]
  ring

theorem residue_arc_split (h : G.IsSRGWith 99 14 1 2) (p : R ∈ D₇)
    (s : (R * S₇)ᵀ = -(R * S₇)) :
    residueShift G (R + Rᵀ) = 0 ∧ residueChange G (R - Rᵀ) = 0 := by
  have c : residueLoad R = 0 := by
    funext i
    have t : (R * S₇) i i = -(R * S₇) i i := congrArg (fun M => M i i) s
    rw [residue_arc_diagonal p] at t
    have b : 2 * residueLoad R i = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp t
    exact (mul_eq_zero.mp b).resolve_left (by decide)
  have d := residue_arc_identity (G := G) c
  rw [s,add_neg_cancel,sub_eq_zero] at d
  exact residue_shift_separation h ((D₇).add_mem p (residue_arc_transpose p))
    (by rw [Matrix.IsSymm,transpose_add,transpose_transpose,add_comm])
    ((D₇).sub_mem p (residue_arc_transpose p))
    (by rw [transpose_sub,transpose_transpose,neg_sub]) d

end Conway99.Correspondence
