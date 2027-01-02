module

public import Conway99.BalancedTriangles

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

def negativeForms (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  symSpace V ⊓ LinearMap.ker (LinearMap.mulRight ℚ (G.adjMatrix ℚ) +
    (4 : ℚ) • LinearMap.id) ⊓ LinearMap.ker (signProjection G)

def negativeTests (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  negativeForms G ⊓ LinearMap.ker (traceLinearMap V ℚ ℚ)

lemma negative_right (p : X ∈ negativeForms G) :
    X * G.adjMatrix ℚ = (-4 : ℚ) • X := by
  have t : X * G.adjMatrix ℚ + (4 : ℚ) • X = 0 := p.1.2
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left t

lemma negative_shift (p : X ∈ negativeForms G) : shift G X = (-7 : ℚ) • X := by
  have s : X.IsSymm := p.1.1
  have n := negative_right p
  have d := congrArg transpose n
  rw [transpose_mul,TriangleForest.adjMatrix_transpose,s.eq,transpose_smul,s.eq] at d
  rw [shift_apply,d,n]
  module

theorem negative_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ negativeTests G ↔ X.IsSymm ∧ X.trace = 0 ∧ X * G.adjMatrix ℚ = (-4 : ℚ) • X ∧
      (∀ ⦃i a j b⦄, circuit G i a j b → X i j = X a b) := by
  constructor
  · intro p
    exact ⟨p.1.1.1,p.2,negative_right p.1,fun _ _ _ _ =>
      zero_projection_equal h p.1.1.1 p.1.2⟩
  rintro ⟨s,t,r,f⟩
  refine ⟨⟨⟨s,LinearMap.mem_ker.mpr ?_⟩,LinearMap.mem_ker.mpr ?_⟩,t⟩
  · change X * G.adjMatrix ℚ + (4 : ℚ) • X = 0
    rw [r,neg_smul,neg_add_cancel]
  ext i j
  by_cases m : j ∈ Diagonal.across G i
  · obtain ⟨a,b,c⟩ := circuit_of_across h m
    rw [sign_circuit h _ c,s.apply i j,s.apply a b,f c,Matrix.zero_apply]
    ring
  rw [sign_apply,ite_eq_right m,Matrix.zero_apply]

lemma negative_pair (h : G.IsSRGWith 99 14 1 2) (p : X ∈ negativeForms G)
    (q : Y ∈ signs G ⊔ mixed G) : (X * Y).trace = 0 := by
  obtain ⟨D,s,R,m,rfl⟩ := Submodule.mem_sup.mp q
  have a : (X * D).trace = 0 := by
    rw [← sign_test h (show Opposed G D from s),show signProjection G X = 0 from p.2,
      Matrix.zero_mul,trace_zero]
  have z := shift_pairing (G := G) X R
  rw [negative_shift p,show shift G R = 0 from m.2,Matrix.mul_zero,trace_zero,
    Matrix.smul_mul,trace_smul,smul_eq_mul] at z
  rw [Matrix.mul_add,trace_add,a]
  linarith

lemma negative_old (h : G.IsSRGWith 99 14 1 2) (p : X ∈ negativeTests G)
    (q : X ∈ tests G) : X = 0 := by
  obtain ⟨s,t,r,_⟩ := (negative_iff h).mp p
  have u := shift_total h X
  rw [negative_shift p.1,Matrix.smul_mul,trace_smul,smul_eq_mul] at u
  have a : (X * onesMatrix V).trace = 0 := by linarith
  obtain ⟨_,⟨Y,z,rfl⟩,_,w,e⟩ := Submodule.mem_sup.mp q
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp w
  have d := eq_sub_of_add_eq e
  have f := shift_trace (G := G) Y
  have g := shift_adj_trace h Y
  have k := shift_total h Y
  rw [d,trace_sub,trace_smul,smul_eq_mul,t,onesMatrix_trace h] at f
  rw [d,Matrix.sub_mul,Matrix.smul_mul,r,trace_sub,trace_smul,trace_smul,t,
    trace_mul_comm (onesMatrix V),adjMatrix_mul_ones h,trace_smul,onesMatrix_trace h] at g
  rw [d,Matrix.sub_mul,Matrix.smul_mul,ones_mul_ones h,trace_sub,a,trace_smul,
    trace_smul,onesMatrix_trace h] at k
  simp only [smul_eq_mul] at g k
  have y : c = 0 := by linarith [close_total z]
  rw [y,zero_smul,add_zero] at e
  rw [← e]
  apply negative_shift_zero h z
  rw [e,r]

lemma additional_tests (h : G.IsSRGWith 99 14 1 2)
    (S : Submodule ℚ (Matrix V V ℚ)) (s : S ≤ symSpace V)
    (p : ∀ ⦃X Y⦄, X ∈ S → Y ∈ signs G ⊔ mixed G → (X * Y).trace = 0)
    (d : ∀ ⦃X⦄, X ∈ S → X ∈ tests G → X = 0) :
    298 + Module.finrank ℚ S ≤ Module.finrank ℚ (squareSpace G) +
      Module.finrank ℚ (edgeKernel G) := by
  let T := S ⊔ tests G
  have v : T ≤ symSpace V := sup_le s tests_symm
  have e : (signs G ⊔ mixed G) ⊓ T = ⊥ := by
    refine bot_unique ?_
    rintro X ⟨a,b⟩
    apply (Submodule.mem_bot ℚ).mpr
    apply eq_zero_of_trace_squares
    rw [(show X.IsSymm from v b).eq]
    obtain ⟨Y,m,Z,n,f⟩ := Submodule.mem_sup.mp b
    calc
      _ = (X * (Y + Z)).trace := by rw [f]
      _ = 0 := by rw [Matrix.mul_add,trace_add,trace_mul_comm X Y,p m a,perpendicular h a n,add_zero]
  have i : S ⊓ tests G = ⊥ :=
    bot_unique fun _ q => (Submodule.mem_bot ℚ).mpr (d q.1 q.2)
  have f := Submodule.finrank_mono
    (show (signs G ⊔ mixed G) ⊔ T ≤ symSpace V from sup_le square_symm v)
  have a := Submodule.finrank_sup_add_finrank_inf_eq (signs G ⊔ mixed G) T
  have b := Submodule.finrank_sup_add_finrank_inf_eq S (tests G)
  have c := Submodule.finrank_sup_add_finrank_inf_eq (signs G) (mixed G)
  have t := tests_dimension h
  rw [sym_dimension h] at f
  rw [e,finrank_bot] at a
  rw [i,finrank_bot] at b
  rw [signs_dimension h,mixed_dimension h] at c
  unfold T at *
  unfold squareSpace
  omega

theorem negative_balance (h : G.IsSRGWith 99 14 1 2) :
    67 + Module.finrank ℚ (silent G) + Module.finrank ℚ (negativeTests G) ≤
      Module.finrank ℚ (balancedSpace G) + 2 * Module.finrank ℚ (edgeKernel G) := by
  have a := additional_tests h (negativeTests G) (fun _ q => q.1.1.1)
    (fun _ _ p q => negative_pair h p.1 q) (fun _ => negative_old h)
  have b := square_lower h
  omega

theorem negative_threshold (h : G.IsSRGWith 99 14 1 2)
    (p : 57 ≤ Module.finrank ℚ (negativeTests G) + Module.finrank ℚ (silent G)) :
    100 ≤ Module.finrank ℚ (balancedSpace G) := by
  have a := negative_balance h
  have c := surplus_kernel h
  omega

end Conway99.Correspondence
