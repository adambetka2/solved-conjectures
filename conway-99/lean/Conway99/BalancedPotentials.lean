module

public import Conway99.BalancedForms

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "F" => projF G

lemma weighted_square (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) (q : circuit G x u y v) :
    (A * diagonal f * A) x y = f u + f v := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply]
  have s : ∑ j ∈ G.neighborFinset y, (A * diagonal f) x j =
      ∑ j ∈ Diagonal.common G x y, (A * diagonal f) x j := by
    symm
    refine sum_subset (inter_subset_right (s₁ := G.neighborFinset x)) ?_
    intro z t n
    have e : ¬ G.Adj x z := fun a => n (Diagonal.mem_common.mpr ⟨a,by simpa using t⟩)
    simp [mul_diagonal,e]
  rw [s,q.parents h,sum_pair q.2.1]
  simp [mul_diagonal,q.2.2.1,q.2.2.2.2.2.symm]

lemma weighted_sum (f : V → ℚ) (x y : V) :
    (A * diagonal f * J) x y = (A *ᵥ f) x := by
  rw [Matrix.mul_apply]
  simp [mul_diagonal,onesMatrix,Matrix.mulVec,dotProduct]

lemma weighted_transpose (f : V → ℚ) (x y : V) :
    (J * diagonal f * A) x y = (A *ᵥ f) y := by
  rw [← weighted_sum (G := G) f y x,← transpose_apply (A * diagonal f * J),transpose_mul,
    transpose_mul,onesMatrix_transpose,(isSymm_diagonal f).eq,TriangleForest.adjMatrix_transpose,
    Matrix.mul_assoc]

lemma weighted_entry (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) (q : circuit G x u y v) :
    (F * diagonal f * F) x y =
      (f u + f v + (3 * f x + 3 * f y - (A *ᵥ f) x - (A *ᵥ f) y) / 9 +
        (∑ i, f i) / 81) / 49 := by
  have t : (J * diagonal f * J) x y = ∑ i, f i := by
    rw [Matrix.mul_apply]
    simp [mul_diagonal,onesMatrix]
  simp only [projF,Matrix.mul_smul,Matrix.smul_mul,Matrix.add_mul,Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,weighted_square h f q,
    weighted_sum,weighted_transpose,t]
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,diagonal_apply_ne _ q.1,
    _root_.SimpleGraph.adjMatrix_apply,ite_eq_right (q.missing h),onesMatrix,Matrix.of_apply]
  ring

def vertexForm (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (negativeProjector G).comp (diagonalLinearMap V ℚ ℚ)

lemma vertex_form (f : V → ℚ) :
    vertexForm G f = F * diagonal f * F := by
  rw [vertexForm,LinearMap.comp_apply,negative_projector]
  change (1/2 : ℚ) • (F * diagonal f * F + F * (diagonal f)ᵀ * F) = _
  rw [(isSymm_diagonal f).eq]
  module

theorem vertex_sign_projection (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    signProjection G (vertexForm G f) =
      (1/882 : ℚ) • potential G ((6 : ℚ) • f + A *ᵥ f) := by
  rw [vertex_form,potential_apply]
  ext i j
  by_cases n : j ∈ Diagonal.across G i
  · obtain ⟨a,b,c⟩ := circuit_of_across h n
    rw [sign_circuit h _ c,weighted_entry h _ c,weighted_entry h _ c.rot,
      weighted_entry h _ c.rot.rot,weighted_entry h _ c.rot.rot.rot,
      Matrix.smul_apply,Matrix.smul_apply,sign_circuit h _ c]
    simp only [endpoints,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [Matrix.smul_apply,Matrix.smul_apply,sign_apply,sign_apply,ite_eq_right n,ite_eq_right n,
    smul_zero,smul_zero]

lemma vertex_coefficient (h : G.IsSRGWith 99 14 1 2) {f : V → ℚ}
    (t : signProjection G (vertexForm G f) = 0) : f ∈ Submodule.span ℚ {onesVec V} := by
  let K := ((1/9 : ℚ) • projE G + (1/2 : ℚ) • projF G)
  let H := (6 : ℚ) • (1 : Matrix V V ℚ) + A
  have a : K * H = 1 - projOne V := by
    unfold K H
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,
      Matrix.smul_mul,projE_mul_adjMatrix h,projF_mul_adjMatrix h,
      ← projOne_add_projE_add_projF (G := G)]
    module
  have b : K * projOne V = 0 := by
    unfold K
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,projE_mul_projOne h,projF_mul_projOne h,
      smul_zero,smul_zero,add_zero]
  have u : H *ᵥ f ∈ Submodule.span ℚ {onesVec V} := by
    apply contact_potential_kernel h
    rw [vertex_sign_projection h f,smul_eq_zero] at t
    rw [LinearMap.mem_ker, LinearMap.comp_apply,show H = (6 : ℚ) • (1 : Matrix V V ℚ) + A from rfl,
      add_mulVec,smul_mulVec,one_mulVec,t.resolve_left (by norm_num),map_zero]
  rw [← range_projOne_eq_span_ones h] at u ⊢
  obtain ⟨g,e⟩ := u
  change projOne V *ᵥ g = H *ᵥ f at e
  have z := congrArg (fun x => K *ᵥ x) e
  rw [mulVec_mulVec,mulVec_mulVec,a,b,zero_mulVec,sub_mulVec,one_mulVec,eq_comm] at z
  exact ⟨f,(sub_eq_zero.mp z).symm⟩

lemma vertex_constant (h : G.IsSRGWith 99 14 1 2) :
    vertexForm G (onesVec V) = F := by
  rw [vertex_form,show diagonal (onesVec V) = (1 : Matrix V V ℚ) by
    ext i j; simp [diagonal_apply,onesVec,Matrix.one_apply],Matrix.mul_one,projF_mul_self h]

theorem vertex_negative (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (vertexForm G) ⊓ negativeTests G = ⊥ := by
  refine bot_unique ?_
  rintro X ⟨⟨f,rfl⟩,q⟩
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (vertex_coefficient h q.1.2)
  have t : (vertexForm G (a • onesVec V)).trace = 0 := q.2
  rw [map_smul,vertex_constant h,trace_smul,trace_projF h,smul_eq_mul] at t
  have z : a = 0 := by linarith
  rw [z,zero_smul,map_zero]
  exact Submodule.zero_mem _

def vertexDifferences (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  LinearMap.range ((signProjection G).comp (vertexForm G))

theorem vertex_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (vertexDifferences G) = 98 := by
  let M := (signProjection G).comp (vertexForm G)
  have k : LinearMap.ker M = Submodule.span ℚ {onesVec V} := by
    refine le_antisymm (fun _ q => vertex_coefficient h q) (Submodule.span_le.mpr ?_)
    rintro f t
    obtain rfl : f = onesVec V := t
    change signProjection G (vertexForm G (onesVec V)) = 0
    rw [vertex_constant h]
    ext i j
    by_cases m : j ∈ Diagonal.across G i
    · obtain ⟨a,b,c⟩ := circuit_of_across h m
      rw [sign_circuit h _ c]
      simp [projF,c.1,c.1.symm,c.2.1,c.2.1.symm,c.missing h,c.rot.missing h,
        c.rot.rot.missing h,c.rot.rot.rot.missing h,onesMatrix]
    rw [sign_apply,ite_eq_right m,Matrix.zero_apply]
  have d := M.finrank_range_add_finrank_ker
  rw [k,finrank_span_singleton (unit_direction h),Module.finrank_pi,h.card] at d
  change Module.finrank ℚ (LinearMap.range M) = _
  omega

end Conway99.Correspondence
