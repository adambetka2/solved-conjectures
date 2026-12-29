module

public import Conway99.SphereAction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {X Y Z K : Matrix V V ℤ} {x y u v : V}

omit [DecidableEq V] in
lemma edge_total (h : G.IsSRGWith 99 14 1 2) :
    Matrix.of (edge G) * constantMatrix V = (14 : ℤ) • constantMatrix V := by
  ext i j
  simp [Matrix.mul_apply,constantMatrix,degree h]

lemma inward_value (e : G.Adj x y) (X : Matrix V V ℤ) :
    inward G X x y = (X * Matrix.of (edge G)) x y := by
  rw [inward,Matrix.sub_apply,sphere,remote_edge _ e,sub_zero]

lemma inward_fields (h : G.IsSRGWith 99 14 1 2) (z : X * constantMatrix V = 0)
    (d : ∀ i, X i i = 0) (a : ∀ i, (X * Matrix.of (edge G)) i i = 0) :
    EdgeField G (inward G X) ∧ SphereField G (sphere G X) := by
  have t (i j : V) :
      inward G X i j = (X * Matrix.of (edge G)) i j * edge G j i := by
    by_cases q : G.Adj i j
    · simp [inward_value q,edge,q.symm]
    have k : ¬ G.Adj j i := fun b => q b.symm
    by_cases w : i = j
    · subst j
      simp [inward,sphere,remote_self,a]
    simp [inward,sphere,remote,q,w,edge,k]
  have r : inward G X * constantMatrix V = 0 := by
    ext i j
    have e := congrArg (fun M => M i i) (centered_product h z)
    simp only [Matrix.add_mul,Matrix.add_apply,a,Matrix.smul_apply,d,smul_zero,add_zero] at e
    simpa only [Matrix.mul_apply,constantMatrix,Matrix.of_apply,mul_one,t,Matrix.zero_apply] using e
  refine ⟨⟨fun i j n => ?_,r⟩,remote_remote _ _,?_⟩
  · rw [t,edge,ite_eq_right (fun k => n k.symm),mul_zero]
  have q : inward G X + sphere G X = X * Matrix.of (edge G) := sub_add_cancel _ _
  have f := congrArg (fun M => M * constantMatrix V) q
  rwa [Matrix.add_mul,r,zero_add,Matrix.mul_assoc,edge_total h,Matrix.mul_smul,z,smul_zero] at f

lemma EdgeField.fields (p : EdgeField G Z) (h : G.IsSRGWith 99 14 1 2) :
    EdgeField G (inward G Z) ∧ SphereField G (sphere G Z) :=
  inward_fields h p.2 (fun _ => p.1 (by simp)) p.product_diag

lemma SphereField.fields (p : SphereField G X) (h : G.IsSRGWith 99 14 1 2) :
    EdgeField G (inward G X) ∧ SphereField G (sphere G X) :=
  inward_fields h p.2 p.diag p.product_diag

lemma SphereField.step (p : SphereField G X) (h : G.IsSRGWith 99 14 1 2) :
    SphereField G (sphere G X) := (p.fields h).2

lemma SphereField.cross (p : SphereField G X) (h : G.IsSRGWith 99 14 1 2) :
    SphereField G (transverse G X) := ((p.step h).step h).add ((p.step h).scale 2)

lemma EdgeField.reflect (p : EdgeField G Z) (h : G.IsSRGWith 99 14 1 2) :
    inward G (inward G Z) = Z := by
  ext x y
  by_cases e : G.Adj x y
  · obtain ⟨u,a,b⟩ := Diagonal.triangle h e
    rw [inward_value e,edge_side (p.fields h).1.1 h e a b,inward_value a,
      edge_side p.1 h a e b.symm]
  rw [(p.fields h).1.inward_out e,p.1 e]

lemma EdgeField.sphere_square (p : EdgeField G Z) (h : G.IsSRGWith 99 14 1 2) :
    sphere G (sphere G Z) = -(sphere G (inward G Z) + sphere G Z) := by
  have e := restricted_square h p.2
  rw [p.remote_zero,smul_zero,add_comm (sphere G (inward G Z)),add_assoc] at e
  exact eq_neg_of_add_eq_zero_left e

lemma EdgeField.cross_zero (p : EdgeField G Z) (h : G.IsSRGWith 99 14 1 2) :
    transverse G (sphere G Z) = 0 := by
  have t := congrArg (sphere G) (p.sphere_square h)
  rw [show -(sphere G (inward G Z) + sphere G Z) = 0 -
      (sphere G (inward G Z) + sphere G Z) by simp,sphere_sub,sphere_zero,sphere_add,
      (p.fields h).1.sphere_square h,p.reflect h] at t
  rw [transverse,t,p.sphere_square h]
  module

end Conway99.Transport

