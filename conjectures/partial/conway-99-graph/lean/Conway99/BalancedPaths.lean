module

public import Conway99.BalancedPotentials

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "F" => projF G
local notation "P" => signProjection G
local notation "B" => potential G

lemma path_close_zero (h : G.IsSRGWith 99 14 1 2) (z : X ∈ closeSpace G) :
    P X = 0 := by
  ext i j
  by_cases n : j ∈ Diagonal.across G i
  · obtain ⟨a,b,c⟩ := circuit_of_across h n
    rw [sign_circuit h _ c,z.2 c.1 (c.missing h),z.2 c.2.1 (c.rot.missing h),
      z.2 c.1.symm (c.rot.rot.missing h),z.2 c.2.1.symm (c.rot.rot.rot.missing h)]
    norm_num
  rw [sign_apply,ite_eq_right n,Matrix.zero_apply]

lemma path_centered (h : G.IsSRGWith 99 14 1 2) (z : X ∈ closeSpace G)
    (r : X * J = 0) : (49 : ℚ) • P (F * X * F) = P (A * X * A) := by
  have t := congrArg transpose r
  rw [transpose_mul,onesMatrix_transpose,(show X.IsSymm from z.1).eq,transpose_zero] at t
  have f : (49 : ℚ) • (F * X * F) =
      A * X * A - (3 : ℚ) • shift G X + (12 : ℚ) • X := by
    simp only [projF,Matrix.mul_smul,Matrix.smul_mul,Matrix.add_mul,Matrix.sub_mul,
      Matrix.mul_add,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,t,
      Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_assoc A X J,r,
      shift_apply]
    module
  rw [← map_smul,f,map_add,map_sub,map_smul,map_smul,closed_shift h z,path_close_zero h z,
    smul_zero,smul_zero,sub_zero,add_zero]

lemma path_diagonal (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    P (A * diagonal f * A) = (1/2 : ℚ) • B f := by
  ext i j
  rw [potential_apply]
  by_cases n : j ∈ Diagonal.across G i
  · obtain ⟨a,b,c⟩ := circuit_of_across h n
    rw [sign_circuit h _ c,weighted_square h _ c,weighted_square h _ c.rot,
      weighted_square h _ c.rot.rot,weighted_square h _ c.rot.rot.rot,Matrix.smul_apply,
      Matrix.smul_apply,sign_circuit h _ c]
    simp only [endpoints,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,smul_eq_mul]
    ring
  rw [Matrix.smul_apply,Matrix.smul_apply,sign_apply,sign_apply,ite_eq_right n,ite_eq_right n,
    smul_zero,smul_zero]

theorem path_projection (h : G.IsSRGWith 99 14 1 2) (z : X ∈ closeSpace G) :
    (49 : ℚ) • P (F * X * F) =
      P (A * X * A) + (1/18 : ℚ) • B (A *ᵥ loads V X - (3 : ℚ) • loads V X) := by
  let f := loads V X
  have c : diagonal f ∈ closeSpace G :=
    ⟨isSymm_diagonal f,fun _ _ n _ => diagonal_apply_ne _ n⟩
  have r : (X - diagonal f) * J = 0 := by
    ext i j
    rw [Matrix.sub_mul,Matrix.sub_apply,loads_ones,diagonal_mul]
    simp [onesMatrix,f]
  have e := path_centered h ((closeSpace G).sub_mem z c) r
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,map_sub,map_sub,
    ← vertex_form,vertex_sign_projection h,path_diagonal h,map_add,map_smul] at e
  rw [map_sub,map_smul]
  unfold f at e
  linear_combination (norm := module) e
def triangleFlag (T : Face G) (i : V) : ℚ := if i ∈ T.val then 1 else 0

def flagSquare (T : Face G) : Matrix V V ℚ :=
  vecMulVec (triangleFlag T) (triangleFlag T)

def flagEdges (T : Face G) : Matrix V V ℚ :=
  flagSquare T - diagonal (triangleFlag T)

def flagForm (T : Face G) := F * flagSquare T * F

def middlePath (T : Face G) := P (A * flagEdges T * A)

lemma flag_close (T : Face G) : flagSquare T ∈ closeSpace G := by
  constructor
  · ext i j
    simp [flagSquare,vecMulVec_apply,mul_comm]
  intro i j n e
  have t : ¬(i ∈ T.val ∧ j ∈ T.val) := fun p => e ((triangle_face T).1 p.1 p.2 n)
  by_cases a : i ∈ T.val
  · have b : j ∉ T.val := fun b => t ⟨a,b⟩
    simp [flagSquare,vecMulVec_apply,triangleFlag,b]
  simp [flagSquare,vecMulVec_apply,triangleFlag,a]

lemma flag_load (T : Face G) :
    loads V (flagSquare T) = (3 : ℚ) • triangleFlag T := by
  have r : ∑ i, triangleFlag T i = 3 := by
    simp [triangleFlag,(triangle_face T).card_eq]
  ext i
  simp only [loads_apply,flagSquare,vecMulVec_apply,← mul_sum,r,Pi.smul_apply,smul_eq_mul]
  ring

theorem flag_projection (h : G.IsSRGWith 99 14 1 2) (T : Face G) :
    (49 : ℚ) • P (flagForm T) =
      middlePath T + (1/6 : ℚ) • B (A *ᵥ triangleFlag T) := by
  rw [flagForm,path_projection h (flag_close T),flag_load,middlePath,flagEdges,
    Matrix.mul_sub,Matrix.sub_mul,map_sub,map_sub,path_diagonal h,mulVec_smul,map_smul,
    map_smul,map_smul]
  module

lemma flag_side (T : Face G) (i j : V) :
    flagEdges T i j = (singleTriangle T.val i j : ℚ) := by
  by_cases a : i = j
  · subst j
    by_cases b : i ∈ T.val <;> simp [flagEdges,flagSquare,vecMulVec_apply,triangleFlag,singleTriangle,b]
  simp only [flagEdges,Matrix.sub_apply,diagonal_apply_ne _ a,sub_zero,flagSquare,
    vecMulVec_apply,triangleFlag,singleTriangle]
  by_cases b : i ∈ T.val <;> simp [b,a]

def triangleWalk (T : Face G) (i j : V) :=
  ∑ a ∈ G.neighborFinset i, ∑ b ∈ G.neighborFinset j, (singleTriangle T.val a b : ℚ)

lemma flag_walk (T : Face G) (i j : V) :
    (A * flagEdges T * A) i j = triangleWalk T i j := by
  rw [Matrix.mul_assoc,_root_.SimpleGraph.adjMatrix_mul_apply]
  simp only [_root_.SimpleGraph.mul_adjMatrix_apply,flag_side,triangleWalk]

theorem path_difference (h : G.IsSRGWith 99 14 1 2) (T : Face G) (q : circuit G x u y v) :
    2 * middlePath T x y = triangleWalk T x y - triangleWalk T u v := by
  have t : (flagEdges T).IsSymm :=
    (show (flagSquare T).IsSymm from (flag_close T).1).sub (isSymm_diagonal _)
  have s : (A * flagEdges T * A).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,TriangleForest.adjMatrix_transpose,t.eq,
      Matrix.mul_assoc]
  rw [middlePath,sign_circuit h _ q,s.apply x y,s.apply u v,flag_walk,flag_walk]
  ring

end Conway99.Correspondence
