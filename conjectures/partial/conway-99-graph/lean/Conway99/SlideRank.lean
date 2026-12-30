module

public import Conway99.SlideWitness

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal Module Rigidity CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {i j x y z u v : V} {T : Finset V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V

variable {H : Submodule ℚ (Matrix V V ℚ)}

lemma Slide.zero_sign (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) :
    signProjection G (slideLift G X) = 0 := by
  ext i j
  by_cases a : j ∈ across G i
  · obtain ⟨u,v,q⟩ := circuit_of_across h a
    rw [sign_circuit h _ q,p.symmetric.apply i j,p.symmetric.apply u v,
      slide_far X q.1 (q.missing h),slide_far X q.rot.1 (q.rot.missing h),
      p.square q,Matrix.zero_apply]
    ring
  rw [sign_apply,ite_eq_right a,Matrix.zero_apply]

lemma Slide.zero_mixed (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (q : Y ∈ mixed G) :
    (slideLift G X * Y).trace = 0 := by
  have e : shift G Y = 0 := q.2
  have a : loads V Y = 0 := by
    ext i
    rw [← loads_ones Y i i,shift_centered h e]
    rfl
  have r := shift_pairing (G := G) (slideLift G X) Y
  rw [e,Matrix.mul_zero,trace_zero,p.shift_lift h,Matrix.add_mul,Matrix.smul_mul,
    trace_add,trace_smul,endpoint_pair q.1,a,dotProduct_zero,smul_eq_mul] at r
  linarith

lemma Slide.zero_pair (p : Slide G X) (h : G.IsSRGWith 99 14 1 2)
    (q : Y ∈ signs G ⊔ mixed G) : (Y * slideLift G X).trace = 0 := by
  obtain ⟨D,s,R,r,rfl⟩ := Submodule.mem_sup.mp q
  rw [trace_mul_comm,Matrix.mul_add,trace_add,p.zero_mixed h r,← sign_test h s,
    p.zero_sign h,Matrix.zero_mul,trace_zero,zero_add]

lemma SlideFamily.test_zero (f : SlideFamily G H) (h : G.IsSRGWith 99 14 1 2)
    (m : X ∈ H) (a : slideLift G X ∈ tests G) : X = 0 := by
  refine f.2 X m fun Y r => ?_
  obtain ⟨p,z⟩ := f.1 Y r
  have b := p.witness_tests h z a
  rw [p.witness_pair h (f.1 X m).1,slidePair,trace_mul_comm Y X,
    trace_mul_comm (slideEdge G Y) (slideEdge G X)] at b
  unfold slidePair
  linarith

lemma SlideFamily.direct (f : SlideFamily G H) (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ↥(tests G ⊔ H.map (slideLift G)) = finrank ℚ (tests G) + finrank ℚ H := by
  have s : tests G ⊓ H.map (slideLift G) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨a,X,m,rfl⟩
    rw [f.test_zero h m a,map_zero]
    exact Submodule.zero_mem _
  have t : H ⊓ LinearMap.ker (slideLift G) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro X ⟨m,a⟩
    exact f.test_zero h m (by rw [LinearMap.mem_ker.mp a]; exact Submodule.zero_mem _)
  have a := Submodule.finrank_sup_add_finrank_inf_eq (tests G) (H.map (slideLift G))
  have b := restrict_rank H (slideLift G)
  rw [s,finrank_bot] at a
  rw [t,finrank_bot] at b
  omega

lemma SlideFamily.ceiling (f : SlideFamily G H) (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ↥(tests G ⊔ H.map (slideLift G)) ≤ finrank ℚ (squareSpace G) + 495 := by
  let S := tests G ⊔ H.map (slideLift G)
  have r : S ≤ symSpace V := by
    refine sup_le tests_symm ?_
    rintro _ ⟨X,m,rfl⟩
    exact (f.1 X m).1.symmetric
  have u : (signs G ⊔ mixed G) ⊓ S = ⊥ := by
    apply eq_bot_iff.mpr
    intro X p
    have s : X.IsSymm := r p.2
    have w : ∀ Y ∈ S, (X * Y).trace = 0 := by
      intro Y q
      obtain ⟨D,a,_,⟨B,m,rfl⟩,rfl⟩ := Submodule.mem_sup.mp q
      rw [Matrix.mul_add,trace_add,perpendicular h p.1 a,(f.1 B m).1.zero_pair h p.1,add_zero]
    exact eq_zero_of_trace_squares (by rw [s.eq]; exact w X p.2)
  have a := Submodule.finrank_mono (show (signs G ⊔ mixed G) ⊔ S ≤ symSpace V from
    sup_le square_symm r)
  have b := Submodule.finrank_sup_add_finrank_inf_eq (signs G ⊔ mixed G) S
  have c := Submodule.finrank_sup_add_finrank_inf_eq (signs G) (mixed G)
  rw [sym_dimension h] at a
  rw [u,finrank_bot] at b
  rw [signs_dimension h,mixed_dimension h] at c
  change finrank ℚ S ≤ finrank ℚ ↥(signs G ⊓ mixed G) + 495
  omega

theorem slide_rank : SlideRank := by
  intro V _ _ G _ h H f
  have a := f.ceiling h
  rw [f.direct h] at a
  have b := tests_dimension h
  have c := period_rank h
  omega

theorem slide_lower (h : G.IsSRGWith 99 14 1 2) (f : SlideFamily G H) :
    289 + finrank ℚ H ≤ finrank ℚ (squareSpace G) := by
  have a := slide_rank h f
  have b := edge_nine h
  have c := period_rank h
  omega

theorem slide_twelve (h : G.IsSRGWith 99 14 1 2) (f : SlideFamily G H)
    (s : 12 ≤ finrank ℚ H) : 301 ≤ finrank ℚ (squareSpace G) := by
  have a := slide_lower h f
  omega

end Conway99.Correspondence
