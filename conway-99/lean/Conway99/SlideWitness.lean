module

public import Conway99.SlideLift
public import Conway99.ContactRange

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal Module Rigidity CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {i j x y z u v : V} {T : Finset V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V

def slideWitness (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ) :=
  (27 : ℚ) • slideLift G X - (63 : ℚ) • slideEdge G X -
    (315 : ℚ) • diagonal (slideMass V X) + (16 : ℚ) • endpoints V (slideMass V X)

lemma Slide.extension (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (i j : V) :
    (A * slideLift G X) i j = 3 * slideLift G X i j + slideMass V X j :=
  slide_extension h p i j

lemma Slide.shift_lift (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) :
    shift G (slideLift G X) = (7 : ℚ) • slideLift G X + endpoints V (slideMass V X) := by
  ext i j
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,← symm_adj p.symmetric,
    p.extension h,p.extension h,p.symmetric.apply i j,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  change _ = _ + (slideMass V X i + slideMass V X j)
  ring

lemma Slide.mass_adj (p : Slide G X) (h : G.IsSRGWith 99 14 1 2)
    (z : ∑ i, slideMass V X i = 0) (i : V) :
    ∑ j ∈ G.neighborFinset i, slideMass V X j = 3 * slideMass V X i := by
  have a : loads V (A * slideLift G X) i = 3 * loads V (slideLift G X) i := by
    rw [loads_apply,loads_apply]
    simp_rw [p.extension h]
    rw [sum_add_distrib,← mul_sum,z,add_zero]
  rw [loads_mul,_root_.SimpleGraph.adjMatrix_mulVec_apply] at a
  simp_rw [p.row h] at a
  rw [← mul_sum] at a
  linarith

lemma Slide.shift_mass (p : Slide G X) (h : G.IsSRGWith 99 14 1 2)
    (z : ∑ i, slideMass V X i = 0) :
    shift G (endpoints V (slideMass V X)) = (18 : ℚ) • endpoints V (slideMass V X) := by
  ext i j
  simp only [shift_apply,Matrix.add_apply,Matrix.smul_apply,
    _root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply,
    endpoints,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,sum_add_distrib,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,show ∀ x, G.degree x = 14 from h.regular,
    nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul,p.mass_adj h z]
  ring

lemma slide_edge_close (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ) :
    slideEdge G X ∈ closeSpace G :=
  ⟨slide_edge_symm G X,fun _ _ _ a => slide_edge_off _ a⟩

lemma Slide.shift_edge_diag (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (i : V) :
    shift G (slideEdge G X) i i = 8 * slideMass V X i := by
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj (slide_edge_symm G X),
    _root_.SimpleGraph.mul_adjMatrix_apply,p.near h,slide_edge_off _ (G.loopless.irrefl i)]
  ring

lemma Slide.shift_edge_adj (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i j) :
    shift G (slideEdge G X) i j = 3 * slideEdge G X i j := by
  obtain ⟨k,a,b⟩ := Diagonal.triangle h e
  have t := slide_edge_close G X
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj (slide_edge_symm G X),
    close_common t (fun _ => slide_edge_off _ (G.loopless.irrefl j)),
    close_common t (fun _ => slide_edge_off _ (G.loopless.irrefl i)),
    triangle_common h e a b, triangle_common h e.symm b a, sum_singleton, sum_singleton,
    ← p.triangle h e a b,← p.triangle h e.symm b a,(slide_edge_symm G X).apply i j]
  ring

lemma Slide.witness_diag (p : Slide G X) (h : G.IsSRGWith 99 14 1 2)
    (z : ∑ i, slideMass V X i = 0) (i : V) :
    shift G (slideWitness G X) i i = 0 := by
  have a : shift G (Matrix.diagonal (slideMass V X)) i i = slideMass V X i := by
    rw [shift_apply,Matrix.add_apply,Matrix.add_apply,mul_diagonal,diagonal_mul]
    simp
  simp only [slideWitness,map_add,map_sub,map_smul,p.shift_lift h,p.shift_mass h z,
    Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,p.diagonal,p.shift_edge_diag h,a,smul_eq_mul]
  simp only [endpoints,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
  ring

lemma Slide.witness_edge (p : Slide G X) (h : G.IsSRGWith 99 14 1 2)
    (z : ∑ i, slideMass V X i = 0) (e : G.Adj i j) :
    shift G (slideWitness G X) i j = 0 := by
  have a : shift G (Matrix.diagonal (slideMass V X)) i j = slideMass V X i + slideMass V X j := by
    rw [shift_apply,Matrix.add_apply,Matrix.add_apply,mul_diagonal,diagonal_mul]
    simp [e.ne,_root_.SimpleGraph.adjMatrix_apply,e,add_comm]
  simp only [slideWitness,map_add,map_sub,map_smul,p.shift_lift h,p.shift_mass h z,
    Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,p.adjacent e,p.shift_edge_adj h e,a,smul_eq_mul]
  simp only [endpoints,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
  ring

lemma Slide.witness_total (p : Slide G X) (h : G.IsSRGWith 99 14 1 2)
    (z : ∑ i, slideMass V X i = 0) : (slideWitness G X * J).trace = 0 := by
  have a : (slideLift G X * J).trace = 0 := by
    simp only [Matrix.trace,diag_apply,loads_ones,p.row h,← mul_sum,z,mul_zero]
  have b : (slideEdge G X * J).trace = 0 := by
    simp only [Matrix.trace,diag_apply,loads_ones,loads_apply,p.edge_sum h,← mul_sum,z,mul_zero]
  have c : (Matrix.diagonal (slideMass V X) * J).trace = 0 := by
    simp only [Matrix.trace,diag_apply,diagonal_mul,onesMatrix,Matrix.of_apply,mul_one,z]
  have e : (endpoints V (slideMass V X) * J).trace = 0 := by
    rw [endpoint_pair (show (onesMatrix V).IsSymm from onesMatrix_transpose)]
    simp only [dotProduct,loads_apply,onesMatrix,Matrix.of_apply,← sum_mul,z,zero_mul,mul_zero]
  simp only [slideWitness,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,trace_smul,trace_sub,
    trace_add,a,b,c,e,smul_zero,sub_zero,add_zero]

lemma Slide.witness_tests (p : Slide G X) (h : G.IsSRGWith 99 14 1 2)
    (z : ∑ i, slideMass V X i = 0) (q : Y ∈ tests G) :
    (slideWitness G X * Y).trace = 0 := by
  obtain ⟨_, ⟨B, k, rfl⟩, _, w, rfl⟩ := Submodule.mem_sup.mp q
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp w
  have a : (slideWitness G X * shift G B).trace = 0 := by
    rw [← shift_pairing]
    exact vanishing_pair (p.witness_diag h z) (fun _ _ e => p.witness_edge h z e) k
  rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, a, p.witness_total h z,
    smul_zero,add_zero]

lemma Slide.witness_pair (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (q : Slide G Y) :
    (slideWitness G X * slideLift G Y).trace = 9 * slidePair G X Y := by
  have a : (Matrix.diagonal (slideMass V X) * slideLift G Y).trace = slideMass V X ⬝ᵥ slideMass V Y := by
    simp only [Matrix.trace,diag_apply,diagonal_mul,q.diagonal,dotProduct]
  have b : (slideEdge G X * slideLift G Y).trace = (slideEdge G X * slideEdge G Y).trace := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases c : G.Adj i j
    · rw [q.adjacent c.symm]
    rw [slide_edge_off _ c,zero_mul,zero_mul]
  have c : (X * slideLift G Y).trace = (X * Y).trace := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases e : G.Adj i j
    · rw [p.edge e,zero_mul,zero_mul]
    by_cases n : j = i
    · subst j
      rw [p.diag,zero_mul,zero_mul]
    rw [slide_far Y n (fun a => e a.symm)]
  have l : (slideLift G X * slideLift G Y).trace =
      (X * Y).trace + (slideEdge G X * slideEdge G Y).trace + slideMass V X ⬝ᵥ slideMass V Y := by
    rw [slide_lift X,Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,a,b,c]
  have r : loads V (slideLift G Y) = (9 : ℚ) • slideMass V Y := funext (q.row h)
  simp only [slideWitness,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,trace_smul,trace_sub,
    trace_add,a,b,l,endpoint_pair q.symmetric,r,dotProduct_smul,smul_eq_mul,slidePair]
  ring

end Conway99.Correspondence
