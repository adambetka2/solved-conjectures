module

public import Conway99.BalancedPositive

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "L" => shift G
local notation "P" => signProjection G
local notation "K" => commutator G

local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G

lemma negative_potentials (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (potential G) ≤ negativeImage G := by
  rw [← potential_span h]
  apply Submodule.map_mono
  rintro _ ⟨f,rfl⟩
  exact (negative_projection h).map_mem _

lemma mode_pair (q : X ∈ LinearMap.ker (pairing (modeImage G)))
    (y : Y ∈ modeImage G) : (Y * X).trace = 0 := by
  rw [trace_mul_comm]
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp q) ⟨Y,y⟩

lemma mode_center (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X)
    (q : X ∈ LinearMap.ker (pairing (modeImage G))) : X * J = 0 := by
  have a : potential G (loads V X) ∈ negativeImage G := negative_potentials h ⟨_,rfl⟩
  have b := mode_pair q (Submodule.mem_sup_right a)
  rw [potential_pair h p] at b
  have d : loads V X = 0 :=
    eq_zero_of_dotProduct_self_eq_zero ((mul_eq_zero.mp b).resolve_left (by norm_num))
  ext i j
  rw [loads_ones,d]
  rfl

lemma mode_negative_zero (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X)
    (q : X ∈ LinearMap.ker (pairing (modeImage G))) : F * X * F = 0 := by
  have s : (F * X * F).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,projF_transpose,p.symm.eq,← Matrix.mul_assoc]
  have a : P (F * X * F) ∈ negativeImage G :=
    ⟨_,negative_iff_block.mpr ⟨s,negative_sandwich h X⟩,rfl⟩
  have b := mode_pair q (Submodule.mem_sup_right a)
  rw [sign_test h p] at b
  apply eq_zero_of_trace_squares
  rw [s.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ F F,projF_mul_self h,
    trace_mul_cycle,← Matrix.mul_assoc,← Matrix.mul_assoc,projF_mul_self h]
  exact b

lemma mode_far_shift (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X)
    (q : X ∈ LinearMap.ker (pairing (modeImage G))) : L X ∈ farMode G 3 := by
  refine far_mode_iff.mpr ⟨shift_symm p.symm,p.shift_diag,fun _ _ => p.shift_edge h,?_⟩
  rw [shift_blocks p.symm (mode_center h p q),mode_negative_zero h p q,smul_zero,sub_zero,
    Matrix.smul_mul,Matrix.mul_assoc _ E,projE_mul_adjMatrix h,Matrix.mul_smul,smul_comm]

lemma mode_mixed (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X)
    (q : X ∈ LinearMap.ker (pairing (modeImage G))) : X ∈ mixed G := by
  have a := mode_far_shift h p q
  have b := mode_pair q (Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨_,a,rfl⟩))
  rw [sign_test h p,trace_mul_comm] at b
  refine ⟨p.symm,LinearMap.mem_ker.mpr ?_⟩
  apply eq_zero_of_trace_squares
  rw [(shift_symm (G := G) p.symm).eq,shift_pairing,(far_mode_shift a).1,
    Matrix.mul_smul,trace_smul,b,smul_zero]

omit [DecidableEq V] in
lemma shift_orthogonal {r : ℚ} (p : X ∈ mixed G) (s : Y.IsSymm) (y : Y * A = r • Y)
    (n : 2*r + 1 ≠ 0) : (Y * X).trace = 0 := by
  have t := congrArg transpose y
  rw [transpose_mul,TriangleForest.adjMatrix_transpose,s.eq,transpose_smul,s.eq] at t
  have z : L Y = (2*r + 1) • Y := by rw [shift_apply,t,y]; module
  have b := shift_pairing (G := G) Y X
  rw [z,show L X = 0 from p.2,Matrix.mul_zero,trace_zero,Matrix.smul_mul,trace_smul,
    smul_eq_mul] at b
  exact (mul_eq_zero.mp b).resolve_left n

theorem mode_orthogonal (h : G.IsSRGWith 99 14 1 2) :
    signs G ⊓ LinearMap.ker (pairing (modeImage G)) = squareSpace G := by
  refine le_antisymm (fun _ q => ⟨q.1,mode_mixed h q.1 q.2⟩) ?_
  rintro X ⟨p,m⟩
  refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  rintro ⟨Y,y⟩
  change (X * Y).trace = 0
  obtain ⟨_,⟨U,u,rfl⟩,_,⟨W,w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp y
  obtain ⟨s,_,_,e⟩ := far_mode_iff.mp u
  obtain ⟨v,f⟩ := negative_iff_block.mp w
  rw [trace_mul_comm,Matrix.add_mul,trace_add,sign_test h p,sign_test h p,
    shift_orthogonal m s e (by norm_num),shift_orthogonal m v f (by norm_num),add_zero]

theorem mode_image_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (modeImage G) + Module.finrank ℚ (squareSpace G) = 2079 := by
  have i : modeImage G ≤ signs G := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨X,_,rfl⟩ <;> exact (sign_proj h).map_mem X
  have a := trace_complement_dim i (show signs G ≤ symSpace V from fun _ p => p.symm)
  rwa [mode_orthogonal h,signs_dimension h,add_comm] at a

end Conway99.Correspondence
