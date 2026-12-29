module

public import Conway99.BalancedNegative

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

def negativeBlock (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  symSpace V ⊓ LinearMap.ker (LinearMap.mulRight ℚ (G.adjMatrix ℚ) +
    (4 : ℚ) • LinearMap.id)

def negativeProjector (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (LinearMap.mulRight ℚ (projF G)).comp ((LinearMap.mulLeft ℚ (projF G)).comp (symmetrize V))

lemma negative_projector (X : Matrix V V ℚ) :
    negativeProjector G X = (1/2 : ℚ) •
      (projF G * X * projF G + projF G * Xᵀ * projF G) := by
  change projF G * ((1/2 : ℚ) • (X + Xᵀ)) * projF G = _
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]

lemma negative_projection (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.IsProj (negativeBlock G) (negativeProjector G) := by
  constructor
  · intro X
    let B := symmetrize V X
    have t : B.IsSymm := symmetrize_proj.map_mem X
    refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
    · change (projF G * B * projF G)ᵀ = _
      rw [transpose_mul,transpose_mul,projF_transpose,t.eq,← Matrix.mul_assoc]
      rfl
    change projF G * B * projF G * G.adjMatrix ℚ + (4 : ℚ) • (projF G * B * projF G) = 0
    rw [Matrix.mul_assoc,projF_mul_adjMatrix h,Matrix.mul_smul,neg_smul,neg_add_cancel]
  intro X p
  have t : X.IsSymm := p.1
  have n : X * G.adjMatrix ℚ = (-4 : ℚ) • X := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left p.2
  have a : X * onesMatrix V = 0 := by
    have d := congrArg (fun M => M * onesMatrix V) n
    rw [Matrix.mul_assoc,adjMatrix_mul_ones h,Matrix.mul_smul,Matrix.smul_mul] at d
    ext i j
    have e := congrArg (fun M => M i j) d
    simp only [Matrix.smul_apply,smul_eq_mul] at e
    rw [Matrix.zero_apply]
    linarith
  have e : X * projF G = X := by
    rw [projF,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      Matrix.mul_smul,n,a]
    module
  have d := congrArg transpose e
  rw [transpose_mul,projF_transpose,t.eq] at d
  change projF G * symmetrize V X * projF G = _
  rw [symmetrize_proj.map_id X p.1,d,e]

theorem negative_block_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (negativeBlock G) = 990 := by
  apply rank_projector (negative_projection h)
  simp only [negative_projector,transpose_single,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
    product_single,← mul_sum,sum_add_distrib]
  have t : ∑ x, ∑ y, projF G x y * projF G x y = 44 := by
    change (projF G * (projF G)ᵀ).trace = _
    rw [projF_transpose,projF_mul_self h,trace_projF h]
  rw [t]
  simp only [← sum_mul]
  change 1 / 2 * ((projF G).trace * (projF G).trace + 44) = _
  rw [trace_projF h]
  norm_num

def negativeImage (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (negativeBlock G).map (signProjection G)

theorem negative_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (negativeImage G) + Module.finrank ℚ (negativeTests G) = 989 := by
  have t := restrict_rank (negativeBlock G) (signProjection G)
  rw [negative_block_rank h] at t
  change Module.finrank ℚ (negativeImage G) + Module.finrank ℚ (negativeForms G) = _ at t
  let L := traceLinearMap V ℚ ℚ
  have d := restrict_rank (negativeForms G) L
  have p : projF G ∈ negativeForms G := by
    refine ⟨⟨projF_transpose,LinearMap.mem_ker.mpr ?_⟩,LinearMap.mem_ker.mpr ?_⟩
    · change projF G * G.adjMatrix ℚ + (4 : ℚ) • projF G = 0
      rw [projF_mul_adjMatrix h,neg_smul,neg_add_cancel]
    ext i j
    by_cases m : j ∈ Diagonal.across G i
    · obtain ⟨a,b,c⟩ := circuit_of_across h m
      rw [sign_circuit h _ c]
      simp [projF,c.1,c.1.symm,c.2.1,c.2.1.symm,c.missing h,c.rot.missing h,
        c.rot.rot.missing h,c.rot.rot.rot.missing h,onesMatrix]
    rw [sign_apply,ite_eq_right m,Matrix.zero_apply]
  have g : (negativeForms G).map L ≠ ⊥ := by
    intro e
    have a : L (projF G) ∈ (negativeForms G).map L := ⟨_,p,rfl⟩
    rw [e,Submodule.mem_bot] at a
    change (projF G).trace = 0 at a
    rw [trace_projF h] at a
    norm_num at a
  have a := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr g)
  have b := ((negativeForms G).map L).finrank_le
  rw [finrank_bot] at a
  rw [Module.finrank_self] at b
  change _ + Module.finrank ℚ (negativeTests G) = _ at d
  omega

theorem negative_image_bound (h : G.IsSRGWith 99 14 1 2) :
    1032 + Module.finrank ℚ (silent G) ≤
      Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (negativeImage G) := by
  have a := negative_balance h
  have b := negative_rank h
  have c := surplus_kernel h
  omega

end Conway99.Correspondence
