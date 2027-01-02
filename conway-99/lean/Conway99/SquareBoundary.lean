module

public import Conway99.CyclicLift

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : Corners G} {X Y W : Matrix V V ℚ} {x y u v : V}

def boundary (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) := (signProjection G).comp (commutator G)

def outputs (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (Matrix V V ℚ) :=
  (skewEdges G).map (boundary G)

lemma skew_common (p : W ∈ skewEdges G) (x y : V) :
    (W * G.adjMatrix ℚ) x y = ∑ z ∈ Diagonal.common G x y, W x z := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply]
  symm
  refine sum_subset (inter_subset_right (s₁ := G.neighborFinset x)) ?_
  intro u m n
  exact p.2 fun a => n (Diagonal.mem_common.mpr ⟨a,by simpa using m⟩)

lemma bracket_sign (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) (q : circuit G x u y v) :
    commutator G W x y = -commutator G W u v := by
  rw [commutator_apply, Matrix.sub_apply, Matrix.sub_apply, skew_adj p, skew_adj p,
    skew_common p y x, skew_common p x y, skew_common p v u, skew_common p u v,
    q.parents h, q.rot.parents h, q.rot.rot.parents h, q.rot.rot.rot.parents h,
    sum_pair q.2.1, sum_pair q.2.1.symm, sum_pair q.1.symm, sum_pair q.1,
    skew_apply p x u, skew_apply p y u, skew_apply p x v, skew_apply p y v]
  ring

lemma boundary_signs (h : G.IsSRGWith 99 14 1 2) (W : Matrix V V ℚ) :
    Opposed G (boundary G W) := (sign_proj h).map_mem (commutator G W)

lemma boundary_apply (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) (n : x ≠ y)
    (e : ¬G.Adj x y) : boundary G W x y = commutator G W x y := by
  obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,e⟩)
  change signProjection G (commutator G W) x y = _
  rw [sign_circuit h _ q, (commutator_symm p).apply x y, (commutator_symm p).apply u v,
    bracket_sign h p q]
  ring

lemma boundary_close (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) :
    commutator G W - boundary G W ∈ closeSpace G :=
  ⟨(commutator_symm p).sub (boundary_signs h W).symm,
    fun _ _ n e => sub_eq_zero.mpr (boundary_apply h p n e).symm⟩

lemma outputs_inter (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    primitive c ⊓ outputs G ≤ liftable c := by
  rintro Y ⟨q,⟨W,p,rfl⟩⟩
  exact (liftable_iff _).mpr ⟨q,W,p,fun _ _ n e => (boundary_apply h p n e).symm⟩

def pairing (T : Submodule ℚ (Matrix V V ℚ)) :
    Matrix V V ℚ →ₗ[ℚ] (T →ₗ[ℚ] ℚ) where
  toFun X :=
    { toFun := fun Y => (X * Y.val).trace
      map_add' := by
        intro Y Z
        change (X * (Y.val + Z.val)).trace = _
        rw [Matrix.mul_add, trace_add]
      map_smul' := by
        intro a Y
        change (X * (a • Y.val)).trace = _
        rw [Matrix.mul_smul, trace_smul]
        rfl }
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro Z
    change ((X + Y) * Z.val).trace = _ + _
    rw [Matrix.add_mul, trace_add]
    rfl
  map_smul' := by
    intro a X
    apply LinearMap.ext
    intro Y
    change (a • X * Y.val).trace = a • (X * Y.val).trace
    rw [Matrix.smul_mul, trace_smul]

def residual (c : Corners G) : Submodule ℚ (Matrix V V ℚ) :=
  (primitive c ⊔ outputs G) ⊓ LinearMap.ker (pairing (outputs G))

lemma residual_dimension (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    41 ≤ Module.finrank ℚ (residual c) := by
  have a := restrict_rank (primitive c ⊔ outputs G) (pairing (outputs G))
  have b := ((primitive c ⊔ outputs G).map (pairing (outputs G))).finrank_le
  rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at b
  have d := Submodule.finrank_sup_add_finrank_inf_eq (primitive c) (outputs G)
  have e := Submodule.finrank_mono (outputs_inter h c)
  have f := lift_codimension h c
  unfold residual
  omega

lemma residual_signs (h : G.IsSRGWith 99 14 1 2) (s : X ∈ residual c) : Opposed G X := by
  obtain ⟨Y,p,_,⟨W,_,rfl⟩,rfl⟩ := Submodule.mem_sup.mp s.1
  exact (signs G).add_mem p.1.1 (boundary_signs h W)

lemma residual_pair (h : G.IsSRGWith 99 14 1 2) (s : X ∈ residual c) (p : W ∈ skewEdges G) :
    ((X * G.adjMatrix ℚ - G.adjMatrix ℚ * X) * W).trace = 0 := by
  have u := residual_signs h s
  have a := vanishing_pair u.diag u.edge (boundary_close h p)
  have b : pairing (outputs G) X = 0 := s.2
  have e : (X * boundary G W).trace = 0 :=
    LinearMap.congr_fun b ⟨boundary G W,⟨W,p,rfl⟩⟩
  rw [Matrix.mul_sub, trace_sub, e, sub_zero, commutator_apply, Matrix.mul_sub, trace_sub,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle X W] at a
  rw [Matrix.sub_mul, trace_sub]
  exact a

def dartSkew (i j : V) : Matrix V V ℚ := Matrix.single i j 1 - Matrix.single j i 1

omit [Fintype V] [DecidableRel G.Adj] in
lemma dart_mem (e : G.Adj x y) : dartSkew x y ∈ skewEdges G := by
  refine ⟨by rw [dartSkew, transpose_sub, transpose_single, transpose_single, neg_sub],?_⟩
  intro i j n
  have a : ¬(x = i ∧ y = j) := by rintro ⟨rfl,rfl⟩; exact n e
  have b : ¬(y = i ∧ x = j) := by rintro ⟨rfl,rfl⟩; exact n e.symm
  rw [dartSkew, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply, ite_eq_right a,
    ite_eq_right b, sub_zero]

lemma residual_edge (h : G.IsSRGWith 99 14 1 2) (s : X ∈ residual c) (e : G.Adj x y) :
    (X * G.adjMatrix ℚ) x y = 0 := by
  have u := residual_signs h s
  have a := residual_pair h s (dart_mem e)
  rw [dartSkew, Matrix.mul_sub, trace_sub, trace_mul_comm _ (Matrix.single x y _),
    trace_mul_comm _ (Matrix.single y x _), trace_single_mul, trace_single_mul, one_smul,
    one_smul, Matrix.sub_apply, Matrix.sub_apply, symm_adj u.symm, symm_adj u.symm] at a
  have b := u.shift_edge h e
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply, u.edge e, symm_adj u.symm] at b
  linarith

lemma Opposed.balanced (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X)
    (e : ∀ ⦃i j⦄, G.Adj i j → (X * G.adjMatrix ℚ) i j = 0) : X * onesMatrix V = 0 := by
  ext i j
  have t : (X * G.adjMatrix ℚ * G.adjMatrix ℚ) i i = 0 := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply]
    exact sum_eq_zero fun _ m => e ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
  have s : (X * G.adjMatrix ℚ) i i = 0 := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply]
    exact sum_eq_zero fun _ m => p.edge ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
  rw [Matrix.mul_assoc, adjMatrix_sq_rat h, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, p.diag, s, smul_eq_mul, smul_eq_mul] at t
  change (X * onesMatrix V) i i = 0
  linarith

lemma residual_shift (h : G.IsSRGWith 99 14 1 2) (s : X ∈ residual c) :
    ∃ B ∈ closeSpace G, shift G X = shift G B := by
  have r := (residual_signs h s).balanced h (fun _ _ => residual_edge h s)
  obtain ⟨Y,p,_,⟨W,q,rfl⟩,rfl⟩ := Submodule.mem_sup.mp s.1
  rw [Matrix.add_mul, shift_centered h (X := Y) p.1.2.2, zero_add] at r
  have d := boundary_close h q
  have t := lift_rows h q (boundary_signs h W) r d
  refine ⟨_,(closeSpace G).neg_mem d,?_⟩
  rw [map_add, show shift G Y = 0 from p.1.2.2, zero_add, map_neg, map_sub,
    commutator_shift h q t, zero_sub, neg_neg]

lemma residual_equal (h : G.IsSRGWith 99 14 1 2) (s : X ∈ residual c) (q : circuit G x u y v) :
    shift G X x y = shift G X u v := by
  obtain ⟨B,p,e⟩ := residual_shift h s
  rw [e, shift_square h p q, shift_square h p q.rot]
  ring

structure Balanced (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ)
    : Prop extends Opposed G X where
  edge_sum : ∀ ⦃i j⦄, G.Adj i j → (X * G.adjMatrix ℚ) i j = 0
  equal : ∀ ⦃i u j v⦄, circuit G i u j v → shift G X i j = shift G X u v

def balancedSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | Balanced G X}
  add_mem' := by
    rintro X Y (p : Balanced G X) (q : Balanced G Y)
    exact ⟨(signs G).add_mem p.toOpposed q.toOpposed,fun _ _ e => by
      rw [Matrix.add_mul,Matrix.add_apply,p.edge_sum e,q.edge_sum e,add_zero],
      fun _ _ _ _ e => by rw [map_add,Matrix.add_apply,Matrix.add_apply,p.equal e,q.equal e]⟩
  zero_mem' := ⟨(signs G).zero_mem,fun _ _ _ => by simp,fun _ _ _ _ _ => by simp⟩
  smul_mem' := by
    rintro a X (p : Balanced G X)
    exact ⟨(signs G).smul_mem a p.toOpposed,fun _ _ e => by
      rw [Matrix.smul_mul,Matrix.smul_apply,p.edge_sum e,smul_zero],
      fun _ _ _ _ e => by rw [map_smul,Matrix.smul_apply,Matrix.smul_apply,p.equal e]⟩

theorem balanced_dimension (h : G.IsSRGWith 99 14 1 2) :
    41 ≤ Module.finrank ℚ (balancedSpace G) := by
  obtain ⟨c⟩ := corners_exist G
  have s : residual c ≤ balancedSpace G := fun _ p =>
    ⟨residual_signs h p,fun _ _ => residual_edge h p,fun _ _ _ _ => residual_equal h p⟩
  exact (residual_dimension h c).trans (Submodule.finrank_mono s)

end Conway99.Correspondence
