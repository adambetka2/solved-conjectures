module

public import Conway99.PairRigidity

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {X Y Z K : Matrix V V ℤ} {x y u v : V}

def transverse (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℤ) :=
  sphere G (sphere G X) + (2 : ℤ) • sphere G X

section
omit [Fintype V]

lemma remote_add (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X Y : Matrix V V ℤ) :
    remote G (X+Y) = remote G X + remote G Y := by
  ext i j
  simp only [remote,Matrix.add_apply,Matrix.of_apply]
  split <;> simp

lemma remote_sub (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X Y : Matrix V V ℤ) :
    remote G (X-Y) = remote G X - remote G Y := by
  ext i j
  simp only [remote,Matrix.sub_apply,Matrix.of_apply]
  split <;> simp

lemma remote_neg (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℤ) :
    remote G (-X) = -remote G X := by
  ext i j
  simp only [remote,Matrix.neg_apply,Matrix.of_apply]
  split <;> simp

lemma remote_scale (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (a : ℤ) (X : Matrix V V ℤ) :
    remote G (a • X) = a • remote G X := by
  ext i j
  simp only [remote,Matrix.smul_apply,Matrix.of_apply]
  split <;> simp

lemma remote_transpose (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℤ) :
    remote G Xᵀ = (remote G X)ᵀ := by
  ext i j
  simp only [remote,Matrix.transpose_apply,Matrix.of_apply]
  exact if_congr (or_congr ⟨fun a => a.symm,fun a => a.symm⟩ eq_comm) rfl rfl

end

lemma sphere_zero (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : sphere G 0 = 0 := by
  rw [sphere,Matrix.zero_mul,remote_zero]

lemma sphere_add (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X Y : Matrix V V ℤ) :
    sphere G (X+Y) = sphere G X + sphere G Y := by
  rw [sphere,Matrix.add_mul,remote_add]
  rfl

lemma sphere_sub (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X Y : Matrix V V ℤ) :
    sphere G (X-Y) = sphere G X - sphere G Y := by
  rw [sphere,Matrix.sub_mul,remote_sub]
  rfl

lemma sphere_scale (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (a : ℤ) (X : Matrix V V ℤ) :
    sphere G (a • X) = a • sphere G X := by
  rw [sphere,Matrix.smul_mul,remote_scale]
  rfl

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma EdgeField.add (p : EdgeField G X) (q : EdgeField G Y) : EdgeField G (X+Y) := by
  exact ⟨fun _ _ n => by rw [Matrix.add_apply,p.1 n,q.1 n,add_zero],
    by rw [Matrix.add_mul,p.2,q.2,add_zero]⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma EdgeField.scale (p : EdgeField G X) (a : ℤ) : EdgeField G (a • X) := by
  exact ⟨fun _ _ n => by rw [Matrix.smul_apply,p.1 n,smul_zero],
    by rw [Matrix.smul_mul,p.2,smul_zero]⟩

lemma SphereField.add (p : SphereField G X) (q : SphereField G Y) : SphereField G (X+Y) :=
  ⟨by rw [remote_add,p.1,q.1],by rw [Matrix.add_mul,p.2,q.2,add_zero]⟩

lemma SphereField.scale (p : SphereField G X) (a : ℤ) : SphereField G (a • X) :=
  ⟨by rw [remote_scale,p.1],by rw [Matrix.smul_mul,p.2,smul_zero]⟩

lemma SphereField.edge (p : SphereField G X) (e : G.Adj x y) : X x y = 0 :=
  (congrArg (fun M => M x y) p.1.symm).trans (remote_edge _ e)

lemma SphereField.diag (p : SphereField G X) (x : V) : X x x = 0 :=
  (congrArg (fun M => M x x) p.1.symm).trans (remote_self _ x)

lemma SphereField.product_diag (p : SphereField G X) (x : V) :
    (X * Matrix.of (Rigidity.edge G)) x x = 0 := by
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro i _
  by_cases a : G.Adj i x
  · rw [p.edge a.symm,zero_mul]
  simp [Rigidity.edge,a]

lemma EdgeField.remote_zero (p : EdgeField G Z) : remote G Z = 0 := by
  ext i j
  simp only [remote,Matrix.of_apply,Matrix.zero_apply]
  split
  · rfl
  next v => exact p.1 (not_or.mp v).1

lemma restricted_square (h : G.IsSRGWith 99 14 1 2) (z : X * constantMatrix V = 0) :
    sphere G (inward G X) + sphere G (sphere G X) + sphere G X =
      (12 : ℤ) • remote G X := by
  calc
    _ = remote G ((X * Matrix.of (edge G) + X) * Matrix.of (edge G)) := by
      rw [← sphere_add,← sphere_add,inward,sub_add_cancel]
      rfl
    _ = _ := by rw [centered_product h z,remote_scale]

end Conway99.Transport

