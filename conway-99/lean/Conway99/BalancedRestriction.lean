module

public import Conway99.BalancedSurplus
public import Conway99.BalancedRadical

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

def farMixed (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  mixed G ⊓ LinearMap.ker (closeProjection G)

def faceImage (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (farMixed G).map (LinearMap.id - signProjection G)

omit [Fintype V] in
lemma close_entry (s : X.IsSymm) (e : x = y ∨ G.Adj x y) :
    closeProjection G X x y = X x y := by
  rw [close_apply,ite_eq_left e,symmetrize_proj.map_id _ s]

lemma mixed_trace_zero (h : G.IsSRGWith 99 14 1 2) (p : X ∈ mixed G) :
    (X * G.adjMatrix ℚ).trace = 0 := by
  have t := shift_trace (G := G) X
  have u := shift_adj_trace h X
  have v : shift G X = 0 := p.2
  rw [v,trace_zero] at t
  rw [v,shift_centered h v,Matrix.zero_mul,trace_zero] at u
  linarith

lemma close_mixed_trace (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ (mixed G).map (closeProjection G)) : (X * G.adjMatrix ℚ).trace = 0 := by
  obtain ⟨Y,m,rfl⟩ := p
  have q : ∀ ⦃i j⦄, G.Adj i j → (closeProjection G Y - Y) i j = 0 := by
    intro i j e
    rw [Matrix.sub_apply,close_entry m.1 (.inr e),sub_self]
  have s := vanishing_adj q
  rwa [Matrix.sub_mul,trace_sub,mixed_trace_zero h m,sub_zero] at s

lemma close_mixed_diagonal :
    (mixed G).map (closeProjection G) ⊓ LinearMap.range (diagonalLinearMap V ℚ ℚ) = ⊥ := by
  refine bot_unique ?_
  rintro X ⟨⟨Y,m,rfl⟩,⟨d,f⟩⟩
  change diagonal d = closeProjection G Y at f
  have e ⦃i j⦄ (p : G.Adj i j) : Y i j = 0 := by
    rw [← close_entry m.1 (.inr p),← f,diagonal_apply_ne _ p.ne]
  apply (Submodule.mem_bot ℚ).mpr
  rw [← f]
  ext i j
  by_cases q : i = j
  · subst j
    have a : (Y * G.adjMatrix ℚ) i i = 0 := by
      rw [_root_.SimpleGraph.mul_adjMatrix_apply]
      exact sum_eq_zero fun _ t => e (by simpa using t)
    have b : shift G Y i i = 0 := congrArg (fun M => M i i) (show shift G Y = 0 from m.2)
    rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj m.1,a,add_zero,zero_add] at b
    rw [f,close_entry (G := G) m.1 (.inl rfl),b,Matrix.zero_apply]
  rw [diagonal_apply_ne _ q,Matrix.zero_apply]

theorem close_mixed_bound (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ ((mixed G).map (closeProjection G)) ≤ 692 := by
  let D := LinearMap.range (diagonalLinearMap V ℚ ℚ)
  let C := (mixed G).map (closeProjection G)
  have d : Module.finrank ℚ D = 99 := by
    unfold D
    rw [LinearMap.finrank_range_of_inj (show Function.Injective (diagonalLinearMap V ℚ ℚ)
      from Matrix.diagonal_injective),Module.finrank_pi,h.card]
  have s : C ⊔ D < closeSpace G := by
    refine lt_of_le_of_ne (sup_le ?_ ?_) ?_
    · rintro _ ⟨X,_,rfl⟩
      exact close_proj.map_mem X
    · rintro _ ⟨f,rfl⟩
      exact ⟨isSymm_diagonal f,fun _ _ n _ => diagonal_apply_ne _ n⟩
    intro r
    have a : G.adjMatrix ℚ ∈ closeSpace G :=
      ⟨TriangleForest.adjMatrix_transpose,fun _ _ _ e => by simp [e]⟩
    rw [← r] at a
    obtain ⟨Y,m,_,⟨f,rfl⟩,u⟩ := Submodule.mem_sup.mp a
    change Y + diagonal f = G.adjMatrix ℚ at u
    have t : (G.adjMatrix ℚ * G.adjMatrix ℚ).trace = 0 := by
      have g : (diagonal f * G.adjMatrix ℚ).trace = 0 :=
        vanishing_adj (fun _ _ e => diagonal_apply_ne _ e.ne)
      rw [← u,Matrix.add_mul,trace_add,u,close_mixed_trace h m,g,add_zero]
    rw [adjMatrix_sq_rat h,trace_add,trace_sub,trace_smul,trace_smul,trace_one,
      h.card,onesMatrix_trace h,show (G.adjMatrix ℚ).trace = 0 by simp [Matrix.trace]] at t
    norm_num at t
  have a := Submodule.finrank_lt_finrank_of_lt s
  rw [close_dimension h] at a
  have b := Submodule.finrank_sup_add_finrank_inf_eq C D
  rw [d,show C ⊓ D = ⊥ from close_mixed_diagonal,finrank_bot] at b
  change Module.finrank ℚ C ≤ _
  omega

theorem far_mixed_bound (h : G.IsSRGWith 99 14 1 2) :
    1684 ≤ Module.finrank ℚ (farMixed G) := by
  have s := restrict_rank (mixed G) (closeProjection G)
  rw [mixed_dimension h] at s
  have a := close_mixed_bound h
  unfold farMixed
  omega

omit [Fintype V] in
lemma close_zero_iff (s : X.IsSymm) :
    closeProjection G X = 0 ↔
      (∀ i, X i i = 0) ∧ (∀ ⦃i j⦄, G.Adj i j → X i j = 0) := by
  constructor
  · intro p
    have d (i j : V) (q : i = j ∨ G.Adj i j) : X i j = 0 := by
      rw [← close_entry s q,p,Matrix.zero_apply]
    exact ⟨fun i => d i i (.inl rfl),fun i j e => d i j (.inr e)⟩
  rintro ⟨d,e⟩
  ext i j
  rw [close_apply,symmetrize_proj.map_id X s,Matrix.zero_apply]
  split
  next q => rcases q with rfl | a; exact d i; exact e a
  rfl

theorem face_kernel (h : G.IsSRGWith 99 14 1 2) :
    farMixed G ⊓ LinearMap.ker (LinearMap.id - signProjection G) = squareSpace G := by
  refine le_antisymm ?_ ?_
  · rintro X ⟨p,q⟩
    have e : X = signProjection G X := sub_eq_zero.mp q
    exact ⟨e.symm ▸ (sign_proj h).map_mem X,p.1⟩
  intro X p
  have t : Opposed G X := p.1
  exact ⟨⟨p.2,(close_zero_iff t.symm).mpr ⟨t.diag,t.edge⟩⟩,
    sub_eq_zero.mpr ((sign_proj h).map_id X p.1).symm⟩

theorem face_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (faceImage G) + Module.finrank ℚ (squareSpace G) =
      Module.finrank ℚ (farMixed G) := by
  have d := restrict_rank (farMixed G) (LinearMap.id - signProjection G)
  rwa [face_kernel h] at d

theorem face_balance (h : G.IsSRGWith 99 14 1 2) :
    1441 + Module.finrank ℚ (silent G) ≤
      Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (faceImage G) := by
  have a := face_rank h
  have b := far_mixed_bound h
  have c := square_lower h
  have d := surplus_kernel h
  omega

theorem face_threshold (h : G.IsSRGWith 99 14 1 2)
    (p : Module.finrank ℚ (faceImage G) ≤ 1341 + Module.finrank ℚ (silent G)) :
    100 ≤ Module.finrank ℚ (balancedSpace G) := by
  have a := face_balance h
  omega

end Conway99.Correspondence
