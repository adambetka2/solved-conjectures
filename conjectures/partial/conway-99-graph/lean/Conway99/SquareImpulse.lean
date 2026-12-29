module

public import Conway99.BoundaryRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y : Matrix V V ℚ} {c : Corners G}

def impulse (x y u v : V) : Matrix V V ℚ :=
  Matrix.single x y 1 + Matrix.single y x 1 - Matrix.single u v 1 - Matrix.single v u 1

omit [Fintype V] in
lemma impulse_turn (x y u v : V) : impulse u v y x = -impulse x y u v := by
  unfold impulse
  abel

omit [Fintype V] in
lemma impulse_symm (x y u v : V) : (impulse x y u v).IsSymm := by
  unfold impulse Matrix.IsSymm
  simp only [transpose_add, transpose_sub, transpose_single]
  abel

lemma common_pair (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (r : circuit G x i y j) : (u = i ∧ v = j) ∨ (v = i ∧ u = j) := by
  have t := (q.parents h).symm.trans (r.parents h)
  have f : i ∈ ({u,v} : Finset V) := by rw [t]; simp
  have g : j ∈ ({u,v} : Finset V) := by rw [t]; simp
  simp only [mem_insert, mem_singleton] at f g
  rcases f with f|f <;> rcases g with g|g
  · exact (r.2.1 (f.trans g.symm)).elim
  · exact .inl ⟨f.symm,g.symm⟩
  · exact .inr ⟨f.symm,g.symm⟩
  · exact (r.2.1 (f.trans g.symm)).elim

lemma impulse_projection (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (4 : ℚ) • signProjection G (Matrix.single x y 1) = impulse x y u v := by
  let X := signProjection G (Matrix.single x y 1)
  have p : Opposed G X := (sign_proj h).map_mem _
  have g : X x y = 1/4 := (sign_single h x y).trans
    (ite_eq_left (Diagonal.mem_across.mpr ⟨q.1,q.missing h⟩))
  have t : X u v = -(1/4) := by rw [p.square q.rot,p.symm.apply x y,g]
  ext i j
  change 4 * X i j = impulse x y u v i j
  by_cases f : x = i ∧ y = j
  · obtain ⟨rfl,rfl⟩ := f
    simp [impulse,g,q.1.symm,q.2.2.1.ne.symm,q.2.2.2.2.2.ne]
  by_cases e : y = i ∧ x = j
  · obtain ⟨rfl,rfl⟩ := e
    rw [p.symm.apply,g]
    simp [impulse,q.1,q.2.2.2.1.ne,q.2.2.2.2.1.ne.symm]
  by_cases l : u = i ∧ v = j
  · obtain ⟨rfl,rfl⟩ := l
    simp [impulse,t,q.2.1.symm,f,e]
  by_cases k : v = i ∧ u = j
  · obtain ⟨rfl,rfl⟩ := k
    rw [p.symm.apply,t]
    simp [impulse,f,e,l]
  have a : X i j = 0 := by
    by_cases m : j ∈ Diagonal.across G i
    · obtain ⟨a,b,r⟩ := circuit_of_across h m
      have n : ¬ (x = a ∧ y = b) := by
        rintro ⟨rfl,rfl⟩
        exact (not_or.mpr ⟨l,k⟩) (common_pair h q r.rot.rev)
      have w : ¬ (x = b ∧ y = a) := by
        rintro ⟨rfl,rfl⟩
        exact (not_or.mpr ⟨l,k⟩) (common_pair h q r.rot.rot.rot)
      unfold X
      rw [sign_circuit h _ r, Matrix.single_apply_of_ne _ _ _ _ _ f,
        Matrix.single_apply_of_ne _ _ _ _ _ (by tauto : ¬(x = j ∧ y = i)),
        Matrix.single_apply_of_ne _ _ _ _ _ n, Matrix.single_apply_of_ne _ _ _ _ _ w]
      norm_num
    unfold X
    rw [sign_apply, ite_eq_right m]
  simp [a, impulse,f,e,l,k]

lemma single_outside (h : G.IsSRGWith 99 14 1 2) (m : y ∉ Diagonal.across G x) :
    signProjection G (Matrix.single x y 1) = 0 := by
  ext i j
  by_cases e : j ∈ Diagonal.across G i
  · obtain ⟨a,b,q⟩ := circuit_of_across h e
    have t {u v : V} (n : u ≠ v) (s : ¬G.Adj u v) : (Matrix.single x y (1 : ℚ)) u v = 0 := by
      apply Matrix.single_apply_of_ne
      rintro ⟨rfl,rfl⟩
      exact m (Diagonal.mem_across.mpr ⟨n,s⟩)
    rw [sign_circuit h _ q, t q.1 (q.missing h), t q.1.symm (q.rot.rot.missing h),
      t q.2.1 (q.rot.missing h), t q.2.1.symm (q.rot.rot.rot.missing h)]
    norm_num
  rw [sign_apply, ite_eq_right e, Matrix.zero_apply]

lemma sign_test (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) (Y : Matrix V V ℚ) :
    (signProjection G Y * X).trace = (Y * X).trace := by
  have f (i j : V) : (signProjection G (Matrix.single i j 1) * X).trace =
      (Matrix.single i j 1 * X).trace := by
    by_cases m : j ∈ Diagonal.across G i
    · obtain ⟨a,b,q⟩ := circuit_of_across h m
      have t := congrArg (fun M => (M * X).trace) (impulse_projection h q)
      rw [Matrix.smul_mul, trace_smul, smul_eq_mul] at t
      simp only [impulse, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, trace_single_mul,
        one_smul, p.symm.apply i j, p.symm.apply a b, p.square q] at t
      rw [trace_single_mul,one_smul,p.symm.apply i j,p.square q]
      linarith
    rw [single_outside h m,Matrix.zero_mul,trace_zero,trace_single_mul,one_smul,p.symm.apply i j]
    by_cases n : i = j
    · subst j; exact (p.diag i).symm
    exact (p.edge (by_contra fun a => m (Diagonal.mem_across.mpr ⟨n,a⟩))).symm
  have t : Y = ∑ i, ∑ j, Y i j • Matrix.single i j (1 : ℚ) := by
    simpa only [smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single Y
  rw [t]
  simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, f]

lemma sign_adjoint (h : G.IsSRGWith 99 14 1 2) (X Y : Matrix V V ℚ) :
    (signProjection G X * Y).trace = (X * signProjection G Y).trace := by
  have p : Opposed G (signProjection G X) := (sign_proj h).map_mem X
  have q : Opposed G (signProjection G Y) := (sign_proj h).map_mem Y
  rw [trace_mul_comm, ← sign_test h p Y, trace_mul_comm, sign_test h q]

def contact (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (signProjection G).comp ((shift G).comp (signProjection G))

lemma contact_apply (X : Matrix V V ℚ) :
    contact G X = signProjection G (shift G (signProjection G X)) := rfl

lemma contact_signs (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    Opposed G (contact G X) := (sign_proj h).map_mem _

lemma contact_adjoint (h : G.IsSRGWith 99 14 1 2) (X Y : Matrix V V ℚ) :
    (contact G X * Y).trace = (X * contact G Y).trace := by
  rw [contact_apply, contact_apply, sign_adjoint h, shift_pairing, sign_adjoint h]

end Conway99.Correspondence
