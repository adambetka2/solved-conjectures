module

public import Conway99.CubicContact

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
local notation "T" => contact G
local notation "U" => reduced G
local notation "H" => halfLaplacian G

lemma half_first (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.trace ℚ _ H = 693 := by
  have t : (G.adjMatrix ℚ).trace = 0 := by simp [Matrix.trace]
  rw [halfLaplacian,Matrix.trace_mulVecLin_eq,trace_sub,trace_smul,trace_smul,t,trace_one,h.card]
  norm_num

lemma half_cube (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.trace ℚ _ (H ∘ₗ H ∘ₗ H) = 164241/4 := by
  have t : (G.adjMatrix ℚ).trace = 0 := by simp [Matrix.trace]
  have z := adjMatrix_mul_ones h
  rw [halfLaplacian,← mulVecLin_mul,← mulVecLin_mul,Matrix.trace_mulVecLin_eq]
  simp only [Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,adjMatrix_sq_rat h,z,trace_sub,trace_smul,trace_add,trace_one,
    t,onesMatrix_trace h,h.card,smul_eq_mul]
  norm_num

lemma reduced_first (h : G.IsSRGWith 99 14 1 2) : tr U = 1386 := by
  rw [reduced,map_sub,contact_first h,LinearMap.trace_comp_comm',load_potential h,half_first h]
  norm_num

lemma reduced_vanish (h : G.IsSRGWith 99 14 1 2) : U ∘ₗ potential G = 0 := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply,← slope_boundary h, reduced_boundary h (slope_mem _ _)]
  rfl

lemma layer_moments {E W : Type*} [AddCommGroup E] [Module ℚ E] [Module.Free ℚ E]
    [Module.Finite ℚ E] [AddCommGroup W] [Module ℚ W] [Module.Free ℚ W] [Module.Finite ℚ W]
    (M : Module.End ℚ E) (D : W →ₗ[ℚ] E) (R : E →ₗ[ℚ] W) (s : M ∘ₗ D = 0) :
    LinearMap.trace ℚ _ ((M+D ∘ₗ R) ∘ₗ (M+D ∘ₗ R)) =
      LinearMap.trace ℚ _ (M ∘ₗ M) + LinearMap.trace ℚ _ ((R ∘ₗ D) ∘ₗ (R ∘ₗ D)) ∧
    LinearMap.trace ℚ _ ((M+D ∘ₗ R) ∘ₗ (M+D ∘ₗ R) ∘ₗ (M+D ∘ₗ R)) =
      LinearMap.trace ℚ _ (M ∘ₗ M ∘ₗ M) + LinearMap.trace ℚ _ ((R ∘ₗ D) ∘ₗ (R ∘ₗ D) ∘ₗ (R ∘ₗ D)) := by
  let L := D ∘ₗ R
  have n : M ∘ₗ L = 0 := by
    change (M ∘ₗ D) ∘ₗ R = _
    rw [s,LinearMap.zero_comp]
  have z : LinearMap.trace ℚ _ (L ∘ₗ M) = 0 := by
    rw [LinearMap.trace_comp_comm',n,map_zero]
  have e : LinearMap.trace ℚ _ (L ∘ₗ M ∘ₗ M) = 0 := by
    rw [trace_rotate,← LinearMap.comp_assoc,n,LinearMap.zero_comp,map_zero]
  have f : LinearMap.trace ℚ _ (L ∘ₗ L ∘ₗ M) = 0 := by
    rw [trace_rotate,← LinearMap.comp_assoc,n,LinearMap.zero_comp,map_zero]
  constructor
  · have a : LinearMap.trace ℚ _ (L ∘ₗ L) =
        LinearMap.trace ℚ _ ((R ∘ₗ D) ∘ₗ (R ∘ₗ D)) := LinearMap.trace_comp_comm' R (D ∘ₗ R ∘ₗ D)
    change LinearMap.trace ℚ _ ((M+L) ∘ₗ (M+L)) = _
    simp only [LinearMap.add_comp,LinearMap.comp_add,map_add,z,n,a,add_zero,zero_add]
  have a : LinearMap.trace ℚ _ (L ∘ₗ L ∘ₗ L) =
      LinearMap.trace ℚ _ ((R ∘ₗ D) ∘ₗ (R ∘ₗ D) ∘ₗ (R ∘ₗ D)) :=
    LinearMap.trace_comp_comm' R (D ∘ₗ R ∘ₗ D ∘ₗ R ∘ₗ D)
  have t := trace_expand M L 1
  rw [one_smul,e,f,a] at t
  simpa only [one_pow,mul_zero,add_zero,one_mul] using t

lemma removed_moments (h : G.IsSRGWith 99 14 1 2) :
    tr (T ∘ₗ T) = tr (U ∘ₗ U) + 10395/2 ∧
    tr (T ∘ₗ T ∘ₗ T) = tr (U ∘ₗ U ∘ₗ U) + 164241/4 := by
  have t := layer_moments U (potential G) (liftLoad G) (reduced_vanish h)
  have a : U + potential G ∘ₗ liftLoad G = T := sub_add_cancel _ _
  rwa [a,load_potential h,half_trace h,half_cube h] at t

theorem reduced_cube (h : G.IsSRGWith 99 14 1 2) :
    tr (U ∘ₗ U ∘ₗ U) ≤ 3 * tr (U ∘ₗ U) - 64449/4 := by
  have t := contact_cube h
  rw [(removed_moments h).1,(removed_moments h).2] at t
  linarith

end Conway99.Correspondence
