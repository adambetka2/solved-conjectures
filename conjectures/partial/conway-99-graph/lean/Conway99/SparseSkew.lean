module

public import Conway99.CyclicField

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {X Y Z K : Matrix V V ℤ} {x y u v : V}

variable {W : Matrix V V ℤ}

lemma mapped_energy (h : G.IsSRGWith 99 14 1 2) (p : TriangleWeights G W)
    (z : change G W = 0) (f : ℤ → ℤ) :
    linkEnergy G (fun i j => f (W i j)) = 0 := by
  let q := fun i j => f (W i j)
  have e : squareSum G (fun x u y v => difference q x u y v ^ 2) =
      squareSum G (fun _ _ _ _ => 0) := by
    refine square_equal fun x u y v d => ?_
    simp [q,difference,parallel_of_zero h p z d]
  exact e.trans (by simp [squareSum,flagSum])

lemma no_direction (h : G.IsSRGWith 99 14 1 2) (p : TriangleWeights G W)
    (t : Wᵀ = -W) (z : change G W = 0) : W = 0 := by
  have sk (i j : V) : W j i = -W i j := congrArg (fun U => U i j) t
  let q (a : ℤ) : ℤ := if a = 0 then 0 else 1
  let D := fun i j => q (W i j)
  have u : Selection G D := by
    refine ⟨fun i j => ?_,fun i j => ?_,fun {i j} n => ?_,fun {i j k} a b c => ?_⟩
    · simp [D,q,em]
    · simp [D,sk i j,q]
    · simp [D,p.support n,q]
    simp [D,p.next a b c]
  by_contra v
  have m : D ≠ 0 := by
    intro w
    apply v
    ext i j
    have d := congrFun (congrFun w i) j
    simpa [D,q] using d
  have g : D = edge G := by
    by_contra n
    have d := cut_bound h u m n
    rw [show linkEnergy G D = 0 from mapped_energy h p z q] at d
    omega
  let f (a : ℤ) : ℤ := if 0 < a then 1 else 0
  have e : CycleOrientation G (fun i j => f (W i j)) := by
    refine ⟨fun i j => ?_,fun i j => ?_,fun {i j k} a b c => ?_⟩
    · simp [f,le_or_gt]
    · rw [sk i j,← g]
      simp only [D,q,f]
      split_ifs <;> omega
    rw [p.next a b c]
  have d := reversal_bound h e
  rw [mapped_energy h p z f] at d
  omega

theorem sparse_skew (h : G.IsSRGWith 99 14 1 2) (t : Wᵀ = -W)
    (p : ∀ ⦃i j⦄, ¬ G.Adj i j → W i j = 0)
    (e : W * Matrix.of (edge G) = Matrix.of (edge G) * W) : W = 0 := by
  have a : (W * Matrix.of (edge G))ᵀ = -(W * Matrix.of (edge G)) := by
    rw [transpose_mul,edge_transpose,t,Matrix.mul_neg,e]
  have w : TriangleWeights G W := by
    refine ⟨fun n => p n,fun {i j k} u v d => ?_⟩
    have z := congrArg (fun M => M k i) a
    have s : W k j = -W j k := congrArg (fun M => M j k) t
    rw [Matrix.transpose_apply,Matrix.neg_apply,edge_side p h d.symm u v.symm,
      edge_side p h d v.symm u,s,neg_neg] at z
    exact z
  apply no_direction h w t
  have d := change_matrix G W
  change Matrix.of (change G W) = Matrix.of (edge G) * W - W * Matrix.of (edge G) at d
  rw [← e,sub_self] at d
  exact congrArg (fun M => (M : V → V → ℤ)) d

end Conway99.Transport

