module

public import Conway99.CornerSpace

@[expose] public section
set_option autoImplicit false

namespace Conway99.CornerForms

open Finset Matrix Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v w a b c : V}

noncomputable def box (h : G.IsSRGWith 99 14 1 2) (k : Site V → ℚ) (x u v : V) : ℚ :=
  k (x,u,v) - k (x,u,mate h x v) - k (x,mate h x u,v) + k (x,mate h x u,mate h x v)

noncomputable def reduce (h : G.IsSRGWith 99 14 1 2) :
    (Site V → ℚ) →ₗ[ℚ] (Site V → ℚ) where
  toFun k t := if Corner G t.1 t.2.1 t.2.2 then
    (box h k t.1 t.2.1 t.2.2 - box h k t.1 t.2.2 t.2.1) / 8 else 0
  map_add' k l := by
    funext t
    simp only [Pi.add_apply,box]
    split <;> ring
  map_smul' a k := by
    funext t
    simp only [Pi.smul_apply,box,smul_eq_mul,RingHom.id_apply]
    split <;> ring

lemma reduce_apply (h : G.IsSRGWith 99 14 1 2) (k : Site V → ℚ) (x u v : V) :
    reduce h k (x,u,v) =
      if Corner G x u v then (box h k x u v - box h k x v u) / 8 else 0 := rfl

lemma reduce_signed (h : G.IsSRGWith 99 14 1 2) (k : Site V → ℚ) : Signed G (reduce h k) := by
  constructor
  · intro x u v e
    rw [reduce_apply,ite_eq_right e]
  · intro x u v
    rw [reduce_apply,reduce_apply]
    by_cases p : Corner G x u v
    · rw [ite_eq_left p,ite_eq_left p.swap]
      ring
    rw [ite_eq_right p,ite_eq_right (fun b => p b.swap),neg_zero]
  · intro x u v w p t b
    rw [← mate_eq h p.2.1 t b,reduce_apply,reduce_apply,ite_eq_left p,
      ite_eq_left (p.right h)]
    simp only [box,mate_mate h p.2.1]
    ring

lemma Signed.box_eq {k : Site V → ℚ} (p : Signed G k) (h : G.IsSRGWith 99 14 1 2)
    (t : Corner G x u v) : box h k x u v = 4 * k (x,u,v) := by
  obtain ⟨a,b⟩ := mate_adj h t.1
  obtain ⟨c,d⟩ := mate_adj h t.2.1
  unfold box
  linarith [p.turn (t.left h) c d, p.swap x (mate h x u) v, p.turn t.swap a b,
    p.turn t c d, p.swap x v u]

lemma reduce_fixed (h : G.IsSRGWith 99 14 1 2) {k : Site V → ℚ} (p : Signed G k) :
    reduce h k = k := by
  funext ⟨x,u,v⟩
  rw [reduce_apply]
  by_cases t : Corner G x u v
  · rw [ite_eq_left t, p.box_eq h t,p.box_eq h t.swap,p.swap x v u]
    ring
  rw [ite_eq_right t,p.support t]

lemma reduce_range (h : G.IsSRGWith 99 14 1 2) : (reduce h).range = forms G := by
  ext k
  constructor
  · rintro ⟨z,rfl⟩
    exact reduce_signed h z
  exact fun p => ⟨k,reduce_fixed h p⟩

lemma reduce_diag (h : G.IsSRGWith 99 14 1 2) (t : Site V) :
    reduce h (Pi.single t 1) t = if t ∈ sites G then 1 / 8 else 0 := by
  obtain ⟨x,u,v⟩ := t
  rw [reduce_apply,sites]
  simp only [Finset.mem_filter,mem_univ,true_and]
  split
  · next p =>
      have a := (mate_adj h p.1).2
      have b := (mate_adj h p.2.1).2
      have d := (p.right h).2.2.1
      simp [box,Ne.symm p.2.2.1, Ne.symm a.ne, Ne.symm b.ne,Ne.symm d]
  · rfl

theorem form_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (forms G) = 2079 := by
  have p : IsIdempotentElem (reduce h) := by
    change reduce h * reduce h = reduce h
    apply LinearMap.ext
    intro k
    exact reduce_fixed h (reduce_signed h k)
  have e := (LinearMap.IsIdempotentElem.isProj_range _ p).trace
  rw [reduce_range h, LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Site V))] at e
  have t : (LinearMap.toMatrix (Pi.basisFun ℚ (Site V)) (Pi.basisFun ℚ (Site V))
      (reduce h)).trace = 2079 := by
    simp only [Matrix.trace,diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_apply,
      Pi.basisFun_repr,reduce_diag,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const, sites_count h,nsmul_eq_mul]
    norm_num
  rw [t] at e
  exact_mod_cast e.symm

end Conway99.CornerForms
