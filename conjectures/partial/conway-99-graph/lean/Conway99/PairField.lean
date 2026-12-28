module

public import Conway99.CommutingLift

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {X Y Z K : Matrix V V ℤ} {x y u v : V}

def remote (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℤ) :=
  Matrix.of fun x y => if G.Adj x y ∨ x = y then 0 else X x y

def sphere (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℤ) :=
  remote G (X * Matrix.of (edge G))

def inward (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℤ) :=
  X * Matrix.of (edge G) - sphere G X

def pairError (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (Z : Matrix V V ℤ) :=
  inward G Z + Z

def EdgeField (G : _root_.SimpleGraph V) (Z : Matrix V V ℤ) : Prop :=
  (∀ ⦃x y⦄, ¬ G.Adj x y → Z x y = 0) ∧ Z * constantMatrix V = 0

def SphereField (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (K : Matrix V V ℤ) : Prop :=
  remote G K = K ∧ K * constantMatrix V = 0

def RigidPairs (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ Z : Matrix V V ℤ, EdgeField G Z → (sphere G Z)ᵀ = sphere G Z →
    Matrix.of (edge G) * sphere G Z + sphere G Z * Matrix.of (edge G) = -sphere G Z → Z = 0

def spread (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V ℤ) :=
  (Matrix.of (edge G) + 1) * W * (Matrix.of (edge G) + 1)

def StrictExtension (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ W : Matrix V V ℤ, EdgeField G W → Wᵀ = -W → pairError G W = 0 →
    W * Matrix.of (edge G) ≠ Matrix.of (edge G) * W →
    12 * totalEnergy W < totalEnergy (remote G (spread G W))

omit [Fintype V] in
lemma remote_zero (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    remote G 0 = 0 := by
  ext i j
  simp [remote]

omit [Fintype V] in
lemma remote_edge (X : Matrix V V ℤ) (e : G.Adj x y) : remote G X x y = 0 := by
  simp [remote,e]

omit [Fintype V] in
lemma remote_self (X : Matrix V V ℤ) (x : V) : remote G X x x = 0 := by
  simp [remote]

omit [Fintype V] in
lemma remote_remote (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℤ) :
    remote G (remote G X) = remote G X := by
  ext i j
  simp only [remote,Matrix.of_apply]
  split <;> rfl

lemma edge_product (a : ∀ ⦃x y⦄, ¬G.Adj x y → Z x y = 0) (x y : V) :
    (Z * Matrix.of (edge G)) x y = ∑ u ∈ Diagonal.common G x y, Z x u := by
  rw [Matrix.mul_apply,← sum_filter_of_ne (p := fun i => G.Adj x i ∧ G.Adj y i) ?_]
  · have c : univ.filter (fun i => G.Adj x i ∧ G.Adj y i) = Diagonal.common G x y := by
      ext; simp
    rw [c]
    apply sum_congr rfl
    intro i hi
    have d := Diagonal.mem_common.mp hi
    simp [edge,d.2.symm]
  intro i _ ne
  constructor
  · by_contra q
    exact ne (by simp [a q])
  · by_contra q
    have e : ¬ G.Adj i y := fun v => q v.symm
    exact ne (by simp [edge,e])

lemma edge_side (p : ∀ ⦃x y⦄, ¬G.Adj x y → Z x y = 0) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x u) (b : G.Adj y u) :
    (Z * Matrix.of (edge G)) x y = Z x u := by
  rw [edge_product p]
  have k : Diagonal.common G x y = {u} := by
    refine eq_of_subset_of_card_le ?_ (by rw [Diagonal.one h e,card_singleton])
    intro i r
    obtain ⟨i₁,i₂⟩ := Diagonal.mem_common.mp r
    exact mem_singleton.mpr (Diagonal.unique h e i₁ i₂ a b)
  rw [k,sum_singleton]

omit [DecidableEq V] in
lemma EdgeField.product_diag (p : EdgeField G Z) (x : V) : (Z * Matrix.of (edge G)) x x = 0 := by
  have r := congrArg (fun M => M x x) p.2
  simp only [Matrix.mul_apply,constantMatrix,Matrix.of_apply,mul_one,Matrix.zero_apply] at r
  rw [Matrix.mul_apply,← r]
  apply sum_congr rfl
  intro i _
  by_cases a : G.Adj x i
  · simp [edge,a.symm]
  simp [p.1 a]

lemma EdgeField.inward_out (p : EdgeField G Z) (e : ¬G.Adj x y) :
    inward G Z x y = 0 := by
  by_cases t : x = y
  · subst y
    simp [inward,sphere,remote_self,p.product_diag]
  simp [inward,sphere,remote,e,t]

lemma EdgeField.error_out (p : EdgeField G Z) (e : ¬G.Adj x y) :
    pairError G Z x y = 0 := by
  rw [pairError,Matrix.add_apply,p.inward_out e,p.1 e,add_zero]

lemma EdgeField.error_side (p : EdgeField G Z) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x u) (b : G.Adj y u) :
    pairError G Z x y = Z x u + Z x y := by
  rw [pairError,Matrix.add_apply,inward,Matrix.sub_apply,edge_side p.1 h e a b,sphere,
    remote_edge _ e,sub_zero]

lemma EdgeField.pair_read (p : EdgeField G Z) (h : G.IsSRGWith 99 14 1 2)
    (e : circuit G x u y v) : sphere G Z x y = Z x u + Z x v := by
  simp only [sphere,remote,Matrix.of_apply,ite_eq_right (not_or.mpr ⟨e.missing h,e.1⟩)]
  rw [edge_product p.1,e.parents h,sum_pair e.2.1]

end Conway99.Transport

