module

public import Conway99.SquareImpulse

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y : Matrix V V ℚ} {c : Corners G}

lemma impulse_shift (q : circuit G x u y v) (m : z ∈ Diagonal.across G x) :
    shift G (impulse x y u v) x z =
      G.adjMatrix ℚ y z + if y = z then 1 else 0 := by
  obtain ⟨n,e⟩ := Diagonal.mem_across.mp m
  have i : z ≠ u := fun a => e (a.symm ▸ q.2.2.1)
  have j : z ≠ v := fun a => e (a.symm ▸ q.2.2.2.2.2.symm)
  have s (w : V) : impulse x y u v x w = if y = w then 1 else 0 := by
    simp [impulse,Matrix.single_apply,q.1.symm,q.2.2.1.ne.symm,q.2.2.2.2.2.ne]
  have t : (G.adjMatrix ℚ * impulse x y u v) x z = 0 := by
    rw [impulse, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_apply,
      Matrix.sub_apply, Matrix.add_apply, mul_single_apply_of_ne _ _ _ _ _ n.symm,
      mul_single_apply_of_ne _ _ _ _ _ j, mul_single_apply_of_ne _ _ _ _ _ i]
    by_cases b : z = y
    · subst z; simp
    rw [mul_single_apply_of_ne _ _ _ _ _ b]
    ring
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply,t,zero_add,s,Matrix.mul_apply]
  simp only [s, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

lemma impulse_nonpos (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (e : G.Adj x i) (f : G.Adj x j) : shift G (impulse x y u v) i j ≤ 0 := by
  have n {a : V} (t : G.Adj x a) (l : V) : impulse x y u v a l ≤ 0 := by
    have d : y ≠ a := fun g => q.missing h (g.symm ▸ t)
    simp only [impulse, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply, t.ne, d,
      false_and, ↓reduceIte]
    split <;> split <;> norm_num
  have k {a : V} (t : G.Adj x a) (b : V) : (impulse x y u v * G.adjMatrix ℚ) a b ≤ 0 := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply]
    exact sum_nonpos fun _ _ => n t _
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply, symm_adj (impulse_symm _ _ _ _)]
  exact add_nonpos (add_nonpos (k f i) (k e j)) (n e j)

lemma positive_contact (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (m : z ∈ Diagonal.across G x) :
    (G.adjMatrix ℚ y z + if y = z then 1 else 0) / 2 ≤
      signProjection G (shift G (impulse x y u v)) x z := by
  obtain ⟨i,j,r⟩ := circuit_of_across h m
  rw [sign_circuit h _ r, (shift_symm (G := G) (impulse_symm _ _ _ _)).apply x z,
    (shift_symm (G := G) (impulse_symm _ _ _ _)).apply i j, impulse_shift q m]
  linarith [impulse_nonpos h q r.2.2.1 r.2.2.2.2.2.symm]

lemma self_contact (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    signProjection G (shift G (impulse x y u v)) x y = 1 := by
  have t (x y u v : V) (q : circuit G x u y v) : shift G (impulse x y u v) x y = 1 := by
    rw [impulse_shift q (Diagonal.mem_across.mpr ⟨q.1,q.missing h⟩)]
    simp
  have v1 := t _ _ _ _ q.rot
  rw [impulse_turn, map_neg, Matrix.neg_apply] at v1
  rw [sign_circuit h _ q, (shift_symm (G := G) (impulse_symm _ _ _ _)).apply x y,
    (shift_symm (G := G) (impulse_symm _ _ _ _)).apply u v,t _ _ _ _ q]
  linarith

lemma contact_sum (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    6 ≤ (signProjection G (shift G (impulse x y u v)) * G.adjMatrix ℚ) x y := by
  let Z := signProjection G (shift G (impulse x y u v))
  have p : Opposed G Z := (sign_proj h).map_mem _
  have s (z : V) (m : z ∈ G.neighborFinset y) :
      (if z ∈ Diagonal.common G x y then 0 else (1/2 : ℚ)) ≤ Z x z := by
    have e := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
    split
    next t =>
      rw [p.edge (Diagonal.mem_common.mp t).1]
    next t =>
      have l : z ∈ Diagonal.across G x := Diagonal.mem_across.mpr
        ⟨fun i => q.missing h (i.symm ▸ e.symm),fun r => t (Diagonal.mem_common.mpr ⟨r,e⟩)⟩
      have r := positive_contact h q l
      rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_left e,ite_eq_right e.ne,add_zero] at r
      exact r
  have t := sum_le_sum s
  have l (z : V) : (if z ∈ Diagonal.common G x y then 0 else (1/2 : ℚ)) =
      (if z ∉ Diagonal.common G x y then (1/2 : ℚ) else 0) := by
    by_cases b : z ∈ Diagonal.common G x y <;> simp only [b,not_true_eq_false,not_false_eq_true,
      ↓reduceIte]
  simp_rw [l] at t
  rw [← sum_filter, filter_notMem_eq_sdiff, sum_const,
    card_sdiff_of_subset (show Diagonal.common G x y ⊆ G.neighborFinset y from inter_subset_right), q.parents h,
    card_pair q.2.1, _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular] at t
  rw [_root_.SimpleGraph.mul_adjMatrix_apply]
  norm_num at t
  exact t

lemma contact_return (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    13 ≤ shift G (signProjection G (shift G (impulse x y u v))) x y := by
  have p : Opposed G (signProjection G (shift G (impulse x y u v))) := (sign_proj h).map_mem _
  have t := contact_sum h q.rot.rot
  have f : impulse y x v u = impulse x y u v := by
    unfold impulse
    abel
  rw [f] at t
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply, symm_adj p.symm, self_contact h q]
  linarith [contact_sum h q]

lemma contact_square_entry (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    (if y ∈ Diagonal.across G x then 13/4 else 0) ≤
      contact G (contact G (Matrix.single x y 1)) x y := by
  split
  next m =>
    obtain ⟨u,v,q⟩ := circuit_of_across h m
    have r := contact_return h q.rot
    rw [impulse_turn, map_neg, map_neg, map_neg, Matrix.neg_apply] at r
    have s := contact_return h q
    have p : Opposed G (signProjection G (shift G (impulse x y u v))) := (sign_proj h).map_mem _
    have f := shift_symm (G := G) p.symm
    have t : 13 ≤ signProjection G (shift G (signProjection G (shift G (impulse x y u v)))) x y := by
      rw [sign_circuit h _ q, f.apply x y, f.apply u v]
      linarith
    have z := contact_signs (G := G) h (Matrix.single x y 1)
    rw [contact_apply, (sign_proj h).map_id _ z, contact_apply]
    rw [← impulse_projection h q, map_smul, map_smul, map_smul, map_smul, Matrix.smul_apply,
      smul_eq_mul] at t
    linarith
  next m =>
    rw [contact_apply,contact_apply,single_outside h m]
    simp

theorem contact_trace (h : G.IsSRGWith 99 14 1 2) :
    27027 ≤ LinearMap.trace ℚ _ ((contact G).comp (contact G)) := by
  rw [trace_entries]
  have t := sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun y _ => contact_square_entry h x y))
  simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, Diagonal.count_across h,
    nsmul_eq_mul, card_univ, h.card] at t
  norm_num at t
  exact t

end Conway99.Correspondence
