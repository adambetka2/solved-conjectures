module

public import Conway99.JointRank
public import Conway99.SpectralRelations
public import Conway99.ThinMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j : V} {X Y W : Matrix V V ℚ}

def positiveLayer (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (-1/44 : ℚ) • (potential G ∘ₗ (projE G).mulVecLin ∘ₗ loads V ∘ₗ signProjection G)

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G
local notation "B" => potential G
local notation "H" => halfLaplacian G
local notation "Z" => doubleMove G
local notation "E" => projE G
local notation "F" => projF G
local notation "D_n" => negativeLayer G
local notation "D_p" => positiveLayer G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma positive_apply (X : Matrix V V ℚ) :
    D_p X = (-1/44 : ℚ) • B (E *ᵥ loads V (P X)) := rfl

lemma positive_signs (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    Opposed G (D_p X) := (signs G).smul_mem _ (potential_signs h _)

lemma positive_factor (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : D_p (P X) = D_p X := by
  rw [positive_apply,positive_apply,(sign_proj h).map_id _ ((sign_proj h).map_mem _)]

lemma positive_mixed (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareSpace G) :
    D_p X = 0 := by
  have t : loads V X = 0 := by
    funext x
    rw [← loads_ones X x x,shift_centered h p.2.2,Matrix.zero_apply,Pi.zero_apply]
  rw [positive_apply,(sign_proj h).map_id _ p.1,t,mulVec_zero,map_zero,smul_zero]

lemma positive_adjoint (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) (q : Opposed G Y) :
    (D_p X * Y).trace = (X * D_p Y).trace := by
  rw [positive_apply,positive_apply,(sign_proj h).map_id _ p,(sign_proj h).map_id _ q,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,trace_mul_comm X,potential_pair h q,
    potential_pair h p,dotProduct_comm (E *ᵥ loads V X),dotProduct_mulVec,← mulVec_transpose,
    projE_transpose]

lemma positive_dual (h : G.IsSRGWith 99 14 1 2) : dualMap (D_p) = D_p := by
  refine dual_unique fun X Y => ?_
  have a (W : Matrix V V ℚ) := (sign_proj h).map_mem W
  rw [← (sign_proj h).map_id _ (positive_signs h X),sign_dual h,← positive_factor h X,
    entry_trace (positive_signs h _).symm,positive_adjoint h (a X) (a Y),positive_factor h Y,
    ← entry_trace (a X).symm,sign_dual h,(sign_proj h).map_id _ (positive_signs h Y)]

lemma positive_half (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    H (E *ᵥ f) = (11/2 : ℚ) • E *ᵥ f := by
  rw [halfLaplacian,mulVecLin_apply,mulVec_mulVec,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,adjMatrix_mul_projE h,smul_smul,← sub_smul,smul_mulVec]
  norm_num

lemma load_positive (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    loads V (B (E *ᵥ f)) = (-44 : ℚ) • E *ᵥ f := by
  have t : liftLoad G (B (E *ᵥ f)) = H (E *ᵥ f) := LinearMap.congr_fun (load_potential h) _
  rw [liftLoad_apply h (potential_signs h _),positive_half h] at t
  have r : A * rowInverse G - (11 : ℚ) • rowInverse G = 1 := by
    have e := congrArg transpose (row_inverse h)
    have s : (rowInverse G)ᵀ = rowInverse G := by
      simp only [rowInverse,transpose_sub,transpose_smul,projOne_transpose,
        projE_transpose,projF_transpose]
    rw [transpose_sub,transpose_mul,s,adjMatrix_transpose,transpose_smul,s,transpose_one] at e
    exact e
  have w := congrArg (fun g => A *ᵥ g - (11 : ℚ) • g) t
  rw [mulVec_mulVec,← smul_mulVec,← sub_mulVec,r,one_mulVec,mulVec_smul,mulVec_mulVec,
    adjMatrix_mul_projE h,smul_mulVec,smul_smul,smul_smul,← sub_smul] at w
  norm_num at w ⊢
  exact w

lemma positive_fixed (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    D_p (B (E *ᵥ f)) = B (E *ᵥ f) := by
  rw [positive_apply,(sign_proj h).map_id _ (potential_signs h _),load_positive h,
    mulVec_smul,mulVec_mulVec,projE_mul_self h,map_smul,smul_smul]
  norm_num

lemma positive_id (h : G.IsSRGWith 99 14 1 2) : D_p ∘ₗ D_p = D_p := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply,positive_apply X,map_smul,positive_fixed h]

lemma positive_negative_zero (h : G.IsSRGWith 99 14 1 2) :
    D_p ∘ₗ D_n = 0 ∧ D_n ∘ₗ D_p = 0 := by
  constructor
  · apply LinearMap.ext
    intro X
    rw [LinearMap.comp_apply,LinearMap.zero_apply,negative_apply,map_smul,positive_apply,
      (sign_proj h).map_id _ (potential_signs h _),load_negative h,mulVec_smul,mulVec_mulVec,
      projE_mul_projF h,zero_mulVec,smul_zero,map_zero,smul_zero,smul_zero]
  · apply LinearMap.ext
    intro X
    rw [LinearMap.comp_apply,LinearMap.zero_apply,positive_apply,map_smul,negative_apply,
      (sign_proj h).map_id _ (potential_signs h _),load_positive h,mulVec_smul,mulVec_mulVec,
      projF_mul_projE h,zero_mulVec,smul_zero,map_zero,smul_zero,smul_zero]

lemma positive_trace (h : G.IsSRGWith 99 14 1 2) : tr D_p = 54 := by
  have t : (loads V ∘ₗ P) ∘ₗ (B ∘ₗ (projE G).mulVecLin) = (-44 : ℚ) • (projE G).mulVecLin := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply,mulVecLin_apply,LinearMap.smul_apply,
      (sign_proj h).map_id _ (potential_signs h _),load_positive h]
  rw [positiveLayer,map_smul,← LinearMap.comp_assoc,LinearMap.trace_comp_comm',
    t,map_smul,Matrix.trace_mulVecLin_eq,trace_projE h,smul_eq_mul,smul_eq_mul]
  norm_num

lemma positive_range (p : X ∈ LinearMap.range D_p) :
    ∃ f : V → ℚ, X = B (E *ᵥ f) := by
  obtain ⟨Y,rfl⟩ := p
  refine ⟨(-1/44 : ℚ) • loads V (P Y),?_⟩
  rw [positive_apply,mulVec_smul,map_smul]

lemma positive_proj (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.IsProj (LinearMap.range D_p) D_p := by
  constructor
  · intro X
    exact ⟨_,rfl⟩
  · intro X p
    obtain ⟨f,rfl⟩ := positive_range p
    exact positive_fixed h _

theorem positive_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range D_p) = 54 := by
  have t := (positive_proj h).trace
  rw [positive_trace h] at t
  exact_mod_cast t.symm

lemma contact_positive (h : G.IsSRGWith 99 14 1 2) : T ∘ₗ D_p = (11/2 : ℚ) • D_p := by
  apply LinearMap.ext
  intro X
  obtain ⟨f,w⟩ := positive_range (G := G) (X := D_p X) ⟨X,rfl⟩
  have a := LinearMap.congr_fun (contact_potential h) (E *ᵥ f)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,positive_half h,map_smul] at a
  rw [LinearMap.comp_apply,LinearMap.smul_apply,w,a]

lemma sign_ones (h : G.IsSRGWith 99 14 1 2) : P J = 0 := by
  ext i j
  by_cases e : j ∈ Diagonal.across G i
  · obtain ⟨u,v,q⟩ := circuit_of_across h e
    rw [sign_circuit h _ q]
    simp [onesMatrix]
  · rw [sign_apply,ite_eq_right e,Matrix.zero_apply]

lemma potential_proj_one (h : G.IsSRGWith 99 14 1 2) (g : V → ℚ) :
    B (projOne V *ᵥ g) = 0 := by
  have eq_j : endpoints V (projOne V *ᵥ g) = ((2 / 99 : ℚ) * ∑ k, g k) • J := by
    ext i j
    simp only [endpoints,LinearMap.coe_mk,AddHom.coe_mk,projOne,smul_mulVec,Pi.smul_apply,
      mulVec,dotProduct,onesMatrix,Matrix.of_apply,one_mul,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [potential_apply,eq_j,map_smul,sign_ones h,smul_zero,smul_zero]

def shiftDefect (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  signProjection G ∘ₗ shift G ∘ₗ shift G ∘ₗ signProjection G

lemma shift_defect_apply (X : Matrix V V ℚ) :
    shiftDefect G X = P (L (L (P X))) := rfl

lemma shift_defect_dual (h : G.IsSRGWith 99 14 1 2) :
    dualMap (shiftDefect G) = shiftDefect G := by
  have dp : dualMap (P) = P := dual_unique (sign_dual h)
  rw [shiftDefect,dual_comp,dual_comp,dual_comp,dp,shift_dual_map]
  rfl

lemma shift_defect_pair (h : G.IsSRGWith 99 14 1 2) (X Y : Matrix V V ℚ) :
    entryPair X (shiftDefect G Y) = entryPair (L (P X)) (L (P Y)) := by
  have dl (U W : Matrix V V ℚ) : entryPair (L U) W = entryPair U (L W) := by
    rw [dual_pair,shift_dual_map]
  rw [shift_defect_apply,← sign_dual h,← dl]

lemma shift_defect_nonneg (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    0 ≤ entryPair X (shiftDefect G X) := by
  rw [shift_defect_pair h]
  exact entry_nonneg _

theorem shift_defect_kernel (h : G.IsSRGWith 99 14 1 2) :
    signs G ⊓ LinearMap.ker (shiftDefect G) = squareSpace G := by
  refine le_antisymm ?_ ?_
  · rintro X ⟨p,k⟩
    have id_x : P X = X := (sign_proj h).map_id _ p
    have z : entryPair (L X) (L X) = 0 := by
      have pair_z := shift_defect_pair h X X
      rw [LinearMap.mem_ker.mp k,id_x] at pair_z
      have ez : entryPair X (0 : Matrix V V ℚ) = 0 := by simp [entryPair]
      linarith only [pair_z,ez]
    exact ⟨p,p.symm,LinearMap.mem_ker.mpr (entry_zero z)⟩
  · rintro X ⟨p,_,k⟩
    have lx : L X = 0 := k
    refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
    rw [shift_defect_apply,(sign_proj h).map_id _ p,lx,map_zero,map_zero]

theorem shift_defect_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range (shiftDefect G)) +
      Module.finrank ℚ (squareSpace G) = 2079 := by
  have map_eq : (signs G).map (shiftDefect G) = LinearMap.range (shiftDefect G) := by
    refine le_antisymm (fun _ ⟨X,_,hX⟩ => ⟨X,hX⟩) ?_
    rintro _ ⟨X,rfl⟩
    exact ⟨P X,(sign_proj h).map_mem X,by
      rw [shift_defect_apply,shift_defect_apply,(sign_proj h).map_id _ ((sign_proj h).map_mem X)]⟩
  have rk := restrict_rank (signs G) (shiftDefect G)
  rwa [map_eq,shift_defect_kernel h,signs_dimension h] at rk

theorem shift_defect_range (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (shiftDefect G) = modeImage G := by
  have sub_signs : modeImage G ≤ signs G := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨X,_,rfl⟩ <;> exact (sign_proj h).map_mem X
  have sub_orth : LinearMap.range (shiftDefect G) ≤
      signs G ⊓ LinearMap.ker (pairing (squareSpace G)) := by
    rintro _ ⟨W,rfl⟩
    refine ⟨(sign_proj h).map_mem _,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    rintro ⟨U,hu⟩
    change (shiftDefect G W * U).trace = 0
    rw [shift_defect_apply,← entry_trace ((sign_proj h).map_mem _).symm,entry_comm,
      ← shift_defect_apply,shift_defect_pair h]
    have lu : L U = 0 := hu.2.2
    rw [(sign_proj h).map_id _ hu.1,lu]
    simp [entryPair]
  have mode_sub_orth : modeImage G ≤ signs G ⊓ LinearMap.ker (pairing (squareSpace G)) := by
    intro Y hy
    refine ⟨sub_signs hy,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    rintro ⟨U,hu⟩
    change (Y * U).trace = 0
    have u_mem : U ∈ signs G ⊓ LinearMap.ker (pairing (modeImage G)) := by
      rwa [mode_orthogonal h]
    exact mode_pair u_mem.2 hy
  have orth_dim := trace_complement_dim (show squareSpace G ≤ signs G from fun _ p => p.1)
    (show signs G ≤ symSpace V from fun _ p => p.symm)
  rw [signs_dimension h] at orth_dim
  have d1 := shift_defect_rank h
  have d2 := mode_image_rank h
  have eq1 : LinearMap.range (shiftDefect G) =
      signs G ⊓ LinearMap.ker (pairing (squareSpace G)) :=
    Submodule.eq_of_le_of_finrank_eq sub_orth (by omega)
  have eq2 : modeImage G = signs G ⊓ LinearMap.ker (pairing (squareSpace G)) :=
    Submodule.eq_of_le_of_finrank_eq mode_sub_orth (by omega)
  exact eq1.trans eq2.symm

theorem shift_defect_eq (h : G.IsSRGWith 99 14 1 2) :
    shiftDefect G =
      (2 : ℚ) • (doubleMove G + (12 : ℚ) • signProjection G) + contact G +
        (135 : ℚ) • negativeLayer G + (44 : ℚ) • positiveLayer G := by
  apply LinearMap.ext
  intro X
  let Y := P X
  have py : Opposed G Y := (sign_proj h).map_mem X
  have l2 : L (L Y) = (24 : ℚ) • Y + L Y + (2 : ℚ) • (A * Y * A) + (2 : ℚ) • (J * Y + Y * J) := by
    rw [shift_apply,shift_apply]
    simp only [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc A A,
      Matrix.mul_assoc Y A A,adjMatrix_sq_rat h]
    simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.mul_one,Matrix.mul_assoc]
    module
  have j_end : J * Y + Y * J = endpoints V (loads V Y) := by
    have jy : (J * Y) = (Y * J)ᵀ := by
      rw [transpose_mul,onesMatrix_transpose,py.symm.eq]
    ext i j
    rw [Matrix.add_apply,jy,transpose_apply,loads_ones,loads_ones]
    simp only [endpoints,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
    ring
  have pot_split : (2 : ℚ) • P (endpoints V (loads V Y)) =
      (135 : ℚ) • D_n X + (44 : ℚ) • D_p X := by
    have decomp : loads V Y =
        projOne V *ᵥ loads V Y + E *ᵥ loads V Y + F *ᵥ loads V Y := by
      have u := congrArg (fun M => M *ᵥ loads V Y) (projOne_add_projE_add_projF (G := G))
      simpa only [add_mulVec,one_mulVec] using u.symm
    have b_eq : (2 : ℚ) • P (endpoints V (loads V Y)) = -B (loads V Y) := by
      rw [potential_apply]
      module
    rw [b_eq,decomp,map_add,map_add,potential_proj_one h,zero_add,negative_apply,positive_apply]
    change -(B (E *ᵥ loads V Y) + B (F *ᵥ loads V Y)) =
      (135 : ℚ) • ((-1 / 135 : ℚ) • B (F *ᵥ loads V Y)) +
        (44 : ℚ) • ((-1 / 44 : ℚ) • B (E *ᵥ loads V Y))
    module
  change P (L (L Y)) = _
  rw [l2,j_end,map_add,map_add,map_add,map_smul,map_smul,map_smul,pot_split]
  have cy : P (L Y) = T X := rfl
  have zy : P (A * Y * A) = Z X := rfl
  have sy : P Y = P X := (sign_proj h).map_id _ py
  rw [cy,zy,sy]
  simp only [LinearMap.add_apply,LinearMap.smul_apply]
  module

theorem shift_defect_trace (h : G.IsSRGWith 99 14 1 2) :
    tr (shiftDefect G) = 51975 := by
  rw [shift_defect_eq h]
  simp only [map_add,map_smul,double_trace h,sign_trace h,contact_first h,negative_trace h,
    positive_trace h,smul_eq_mul]
  norm_num

def spectralDefect (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (1/49 : ℚ) • shiftDefect G - (540/539 : ℚ) • negativeLayer G -
    (550/441 : ℚ) • positiveLayer G

theorem spectral_defect_move (h : G.IsSRGWith 99 14 1 2) :
    spectralDefect G =
      (2/49 : ℚ) • (doubleMove G + (12 : ℚ) • signProjection G) + (1/49 : ℚ) • contact G +
        (135/77 : ℚ) • negativeLayer G - (22/63 : ℚ) • positiveLayer G := by
  rw [spectralDefect,shift_defect_eq h]
  module

theorem spectral_defect_trace (h : G.IsSRGWith 99 14 1 2) :
    tr (spectralDefect G) = 6645 / 7 := by
  rw [spectralDefect,map_sub,map_sub,map_smul,map_smul,map_smul,shift_defect_trace h,
    negative_trace h,positive_trace h,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  norm_num

theorem spectral_defect_eq_proj (h : G.IsSRGWith 99 14 1 2) :
    spectralDefect G = P ∘ₗ (LinearMap.id - crossProjection G) ∘ₗ P := by
  apply LinearMap.ext
  intro X
  let Y := P X
  have py : Opposed G Y := (sign_proj h).map_mem X
  have sy : Y.IsSymm := py.symm
  have y1 : projOne V * Y * projOne V = 0 := by
    have tot : (∑ k, ∑ l, Y k l) = 0 := by
      have ej : entryPair Y J = 0 := by
        dsimp only [Y]
        rw [sign_dual h,sign_ones h]
        simp [entryPair]
      simpa only [entryPair,onesMatrix,Matrix.of_apply,mul_one] using ej
    have jyj : J * Y * J = 0 := by
      ext a b
      simp only [Matrix.mul_apply,onesMatrix,Matrix.of_apply,one_mul,mul_one,Matrix.zero_apply]
      rw [sum_comm]
      exact tot
    simp only [projOne,Matrix.smul_mul,Matrix.mul_smul,jyj,smul_zero]
  let M49 := E * Y * E + F * Y * F
  let M324 := projOne V * Y * E + E * Y * projOne V
  let M121 := projOne V * Y * F + F * Y * projOne V
  have cross_y : crossProjection G Y = E * Y * F + F * Y * E := by
    rw [cross_apply,transpose_mul,transpose_mul,projF_transpose,sy.eq,projE_transpose]
    simp only [Matrix.mul_assoc]
  have split_y : Y = crossProjection G Y + M49 + M324 + M121 := by
    have id1 := projOne_add_projE_add_projF (G := G)
    calc
      Y = (projOne V + E + F) * Y * (projOne V + E + F) := by rw [id1,Matrix.one_mul,Matrix.mul_one]
      _ = crossProjection G Y + M49 + M324 + M121 := by
        rw [cross_y]
        dsimp only [M49,M324,M121]
        simp only [Matrix.add_mul,Matrix.mul_add,y1]
        abel
  have l_cross : L (crossProjection G Y) = 0 := (cross_mem h Y).2
  have l2_49 : L (L M49) = (49 : ℚ) • M49 := by
    have l2e : L (E * Y * E) = (7 : ℚ) • (E * Y * E) := by
      rw [shift_apply]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A E,adjMatrix_mul_projE h,projE_mul_adjMatrix h]
      simp only [Matrix.smul_mul,Matrix.mul_smul]
      module
    have l2f : L (F * Y * F) = (-7 : ℚ) • (F * Y * F) := by
      rw [shift_apply]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A F,adjMatrix_mul_projF h,projF_mul_adjMatrix h]
      simp only [Matrix.smul_mul,Matrix.mul_smul]
      module
    dsimp only [M49]
    rw [map_add,l2e,l2f,map_add,map_smul,map_smul,l2e,l2f]
    module
  have l2_324 : L (L M324) = (324 : ℚ) • M324 := by
    have l1 : L M324 = (18 : ℚ) • M324 := by
      dsimp only [M324]
      rw [map_add,shift_apply,shift_apply]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A (projOne V),adjMatrix_mul_projOne h,← Matrix.mul_assoc A E,
        adjMatrix_mul_projE h,projE_mul_adjMatrix h,projOne_mul_adjMatrix h]
      simp only [Matrix.smul_mul,Matrix.mul_smul]
      module
    rw [l1,map_smul,l1]
    module
  have l2_121 : L (L M121) = (121 : ℚ) • M121 := by
    have l1 : L M121 = (11 : ℚ) • M121 := by
      dsimp only [M121]
      rw [map_add,shift_apply,shift_apply]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A (projOne V),adjMatrix_mul_projOne h,← Matrix.mul_assoc A F,
        adjMatrix_mul_projF h,projF_mul_adjMatrix h,projOne_mul_adjMatrix h]
      simp only [Matrix.smul_mul,Matrix.mul_smul]
      module
    rw [l1,map_smul,l1]
    module
  have pm_324 : P M324 = (2 / 9 : ℚ) • D_p X := by
    have end_e : M324 = (1 / 99 : ℚ) • endpoints V (E *ᵥ loads V Y) := by
      dsimp only [M324]
      have tr_eq : projOne V * Y * E = (E * Y * projOne V)ᵀ := by
        rw [transpose_mul,transpose_mul,projOne_transpose,sy.eq,projE_transpose,Matrix.mul_assoc]
      ext i j
      rw [Matrix.add_apply,tr_eq,transpose_apply,projOne,Matrix.mul_smul,Matrix.smul_apply,
        Matrix.smul_apply,loads_ones,loads_ones,loads_mul,Matrix.smul_apply]
      simp only [endpoints,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,smul_eq_mul]
      ring
    rw [end_e,map_smul,positive_apply]
    change (1 / 99 : ℚ) • P (endpoints V (E *ᵥ loads V Y)) =
      (2 / 9 : ℚ) • ((-1 / 44 : ℚ) • ((-2 : ℚ) • P (endpoints V (E *ᵥ loads V Y))))
    module
  have pm_121 : P M121 = (15 / 22 : ℚ) • D_n X := by
    have end_f : M121 = (1 / 99 : ℚ) • endpoints V (F *ᵥ loads V Y) := by
      dsimp only [M121]
      have tr_eq : projOne V * Y * F = (F * Y * projOne V)ᵀ := by
        rw [transpose_mul,transpose_mul,projOne_transpose,sy.eq,projF_transpose,Matrix.mul_assoc]
      ext i j
      rw [Matrix.add_apply,tr_eq,transpose_apply,projOne,Matrix.mul_smul,Matrix.smul_apply,
        Matrix.smul_apply,loads_ones,loads_ones,loads_mul,Matrix.smul_apply]
      simp only [endpoints,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,smul_eq_mul]
      ring
    rw [end_f,map_smul,negative_apply]
    change (1 / 99 : ℚ) • P (endpoints V (F *ᵥ loads V Y)) =
      (15 / 22 : ℚ) • ((-1 / 135 : ℚ) • ((-2 : ℚ) • P (endpoints V (F *ᵥ loads V Y))))
    module
  have pl2_eq : P (L (L Y)) =
      (49 : ℚ) • P M49 + (324 : ℚ) • P M324 + (121 : ℚ) • P M121 := by
    conv_lhs => rw [split_y]
    simp only [map_add,l_cross,zero_add,l2_49,l2_324,l2_121,map_smul]
  have diff_eq : P (Y - crossProjection G Y) = P M49 + P M324 + P M121 := by
    have sub_y : Y - crossProjection G Y = M49 + M324 + M121 := by
      calc
        Y - crossProjection G Y =
            (crossProjection G Y + M49 + M324 + M121) - crossProjection G Y := by
          nth_rw 1 [split_y]
        _ = M49 + M324 + M121 := by abel
    rw [sub_y,map_add,map_add]
  change (1 / 49 : ℚ) • P (L (L Y)) - (540 / 539 : ℚ) • D_n X - (550 / 441 : ℚ) • D_p X =
    P (Y - crossProjection G Y)
  rw [pl2_eq,diff_eq,pm_324,pm_121]
  module

lemma cross_symm_idem (h : G.IsSRGWith 99 14 1 2) (s : Y.IsSymm) :
    entryPair (crossProjection G Y) (crossProjection G Y) = entryPair Y (crossProjection G Y) := by
  have cy : crossProjection G Y = E * Y * F + F * Y * E := by
    rw [cross_apply,transpose_mul,transpose_mul,projF_transpose,s.eq,projE_transpose]
    simp only [Matrix.mul_assoc]
  have p1 : entryPair (E * Y * F) (E * Y * F) = entryPair Y (E * Y * F) := by
    rw [entry_right,entry_left,projE_transpose,projF_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E E,projE_mul_self h,projF_mul_self h]
  have p2 : entryPair (E * Y * F) (F * Y * E) = 0 := by
    rw [entry_right,entry_left,projE_transpose,projF_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E F,projE_mul_projF h,Matrix.zero_mul]
    simp [entryPair]
  have p3 : entryPair (F * Y * E) (E * Y * F) = 0 := by
    rw [entry_comm,p2]
  have p4 : entryPair (F * Y * E) (F * Y * E) = entryPair Y (F * Y * E) := by
    rw [entry_right,entry_left,projF_transpose,projE_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F F,projF_mul_self h,projE_mul_self h]
  rw [cy,entry_add,entry_add_right,entry_add_right,entry_add_right,p1,p2,p3,p4]
  ring

lemma spectral_defect_dual (h : G.IsSRGWith 99 14 1 2) :
    dualMap (spectralDefect G) = spectralDefect G := by
  refine dual_unique fun X Y => ?_
  rw [spectral_defect_eq_proj h]
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply]
  rw [sign_dual h,← sign_dual h X,entry_sub,entry_sub_right]
  congr 1
  have sx : (P X).IsSymm := ((sign_proj h).map_mem X).symm
  have sy : (P Y).IsSymm := ((sign_proj h).map_mem Y).symm
  have cx : crossProjection G (P X) = E * P X * F + F * P X * E := by
    rw [cross_apply,transpose_mul,transpose_mul,projF_transpose,sx.eq,projE_transpose]
    simp only [Matrix.mul_assoc]
  have cy : crossProjection G (P Y) = E * P Y * F + F * P Y * E := by
    rw [cross_apply,transpose_mul,transpose_mul,projF_transpose,sy.eq,projE_transpose]
    simp only [Matrix.mul_assoc]
  rw [cx,cy,entry_add,entry_add_right,entry_right,entry_left,entry_right,entry_left]
  simp only [projE_transpose,projF_transpose,Matrix.mul_assoc]

theorem spectral_defect_bounds (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    0 ≤ entryPair X (spectralDefect G X) ∧
      entryPair X (spectralDefect G X) ≤ entryPair (P X) (P X) := by
  let Y := P X
  have sy : Y.IsSymm := ((sign_proj h).map_mem X).symm
  have pair_eq : entryPair X (spectralDefect G X) =
      entryPair Y Y - entryPair (crossProjection G Y) (crossProjection G Y) := by
    rw [spectral_defect_eq_proj h]
    change entryPair X (P (Y - crossProjection G Y)) = _
    rw [← sign_dual h,entry_sub_right,← cross_symm_idem h sy]
  have diff_sq : entryPair (Y - crossProjection G Y) (Y - crossProjection G Y) =
      entryPair Y Y - entryPair (crossProjection G Y) (crossProjection G Y) := by
    rw [entry_sub,entry_sub_right,entry_sub_right,entry_comm (crossProjection G Y) Y,
      cross_symm_idem h sy]
    ring
  rw [pair_eq]
  exact ⟨by rw [← diff_sq]; exact entry_nonneg _,
    sub_le_self _ (entry_nonneg (crossProjection G Y))⟩

theorem spectral_defect_kernel (h : G.IsSRGWith 99 14 1 2) :
    signs G ⊓ LinearMap.ker (spectralDefect G) = squareSpace G := by
  refine le_antisymm ?_ ?_
  · rintro X ⟨p,k⟩
    have id_x : P X = X := (sign_proj h).map_id _ p
    have sx : X.IsSymm := p.symm
    have pair_z : entryPair X (spectralDefect G X) = 0 := by
      rw [LinearMap.mem_ker.mp k]
      simp [entryPair]
    rw [spectral_defect_eq_proj h,LinearMap.comp_apply,LinearMap.comp_apply,id_x,
      LinearMap.sub_apply,LinearMap.id_apply,← sign_dual h,id_x,entry_sub_right] at pair_z
    have diff_sq : entryPair (X - crossProjection G X) (X - crossProjection G X) = 0 := by
      rw [entry_sub,entry_sub_right,entry_sub_right,entry_comm (crossProjection G X) X,
        cross_symm_idem h sx]
      linarith only [pair_z]
    have eq_c : X = crossProjection G X := sub_eq_zero.mp (entry_zero diff_sq)
    refine ⟨p,?_⟩
    rw [eq_c]
    exact cross_mem h X
  · rintro X q
    refine ⟨q.1,LinearMap.mem_ker.mpr ?_⟩
    rw [spectral_defect_eq_proj h,LinearMap.comp_apply,LinearMap.comp_apply,
      (sign_proj h).map_id _ q.1,LinearMap.sub_apply,LinearMap.id_apply,
      (cross_proj h).map_id _ q.2,sub_self,map_zero]

theorem spectral_defect_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range (spectralDefect G)) +
      Module.finrank ℚ (squareSpace G) = 2079 := by
  have factor_p (X : Matrix V V ℚ) : spectralDefect G (P X) = spectralDefect G X := by
    rw [spectral_defect_eq_proj h]
    simp only [LinearMap.comp_apply,(sign_proj h).map_id _ ((sign_proj h).map_mem X)]
  have map_eq : (signs G).map (spectralDefect G) = LinearMap.range (spectralDefect G) := by
    refine le_antisymm (fun _ ⟨X,_,hX⟩ => ⟨X,hX⟩) ?_
    rintro _ ⟨X,rfl⟩
    exact ⟨P X,(sign_proj h).map_mem X,factor_p X⟩
  have rk := restrict_rank (signs G) (spectralDefect G)
  rwa [map_eq,spectral_defect_kernel h,signs_dimension h] at rk

theorem spectral_defect_range (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (spectralDefect G) = modeImage G := by
  have sub_orth : LinearMap.range (spectralDefect G) ≤
      signs G ⊓ LinearMap.ker (pairing (squareSpace G)) := by
    rintro _ ⟨W,rfl⟩
    have out_s : Opposed G (spectralDefect G W) := by
      rw [spectral_defect_eq_proj h]
      exact (sign_proj h).map_mem _
    refine ⟨out_s,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    rintro ⟨U,hu⟩
    change (spectralDefect G W * U).trace = 0
    rw [← entry_trace out_s.symm,dual_pair,spectral_defect_dual h]
    have u_ker : spectralDefect G U = 0 := by
      have um : U ∈ signs G ⊓ LinearMap.ker (spectralDefect G) := by
        rwa [spectral_defect_kernel h]
      exact um.2
    rw [u_ker]
    simp [entryPair]
  have mode_eq : modeImage G = signs G ⊓ LinearMap.ker (pairing (squareSpace G)) := by
    have sq_sub : squareSpace G ≤ signs G := fun _ p => p.1
    have orth_dim := trace_complement_dim sq_sub (show signs G ≤ symSpace V from fun _ p => p.symm)
    rw [signs_dimension h] at orth_dim
    have sub_signs : modeImage G ≤ signs G := by
      refine sup_le ?_ ?_ <;> rintro _ ⟨X,_,rfl⟩ <;> exact (sign_proj h).map_mem X
    have mode_sub : modeImage G ≤ signs G ⊓ LinearMap.ker (pairing (squareSpace G)) := by
      intro Y hy
      refine ⟨sub_signs hy,LinearMap.mem_ker.mpr ?_⟩
      apply LinearMap.ext
      rintro ⟨U,hu⟩
      change (Y * U).trace = 0
      have u_mem : U ∈ signs G ⊓ LinearMap.ker (pairing (modeImage G)) := by
        rwa [mode_orthogonal h]
      exact mode_pair u_mem.2 hy
    have d2 := mode_image_rank h
    exact Submodule.eq_of_le_of_finrank_eq mode_sub (by omega)
  have d1 := spectral_defect_rank h
  have d2 := mode_image_rank h
  rw [mode_eq] at d2 ⊢
  exact Submodule.eq_of_le_of_finrank_eq sub_orth (by omega)

omit [DecidableEq V] in
theorem range_rank_cap (R S : Module.End ℚ (Matrix V V ℚ))
    (p : ∀ X, (R X).IsSymm) (c : ℚ)
    (t : ∀ X ∈ LinearMap.range R, c * entryPair X X ≤ entryPair X (R (S X))) :
    c * (Module.finrank ℚ (LinearMap.range R) : ℚ) ≤ tr (R ∘ₗ S) := by
  have b := symmetric_range_bound R (-S) p (-c) fun X hx => by
    have sx : X.IsSymm := by obtain ⟨W,rfl⟩ := hx; exact p W
    rw [LinearMap.neg_apply,map_neg,Matrix.mul_neg,trace_neg,← entry_trace sx,
      ← entry_trace sx X]
    linarith only [t X hx]
  rw [LinearMap.comp_neg,map_neg] at b
  linarith only [b]

theorem square_lower_test (h : G.IsSRGWith 99 14 1 2)
    (R S : Module.End ℚ (Matrix V V ℚ)) {c : ℚ} (hc : 0 ≤ c)
    (p : ∀ X, (R X).IsSymm)
    (k : signs G ⊓ LinearMap.ker R ≤ squareSpace G)
    (t : ∀ X ∈ LinearMap.range R, c * entryPair X X ≤ entryPair X (R (S X))) :
    2079 * c - tr (R ∘ₗ S) ≤ c * (Module.finrank ℚ (squareSpace G) : ℚ) := by
  have rk := restrict_rank (signs G) R
  rw [signs_dimension h] at rk
  have map_le : Module.finrank ℚ ((signs G).map R) ≤ Module.finrank ℚ (LinearMap.range R) :=
    Submodule.finrank_mono (fun _ ⟨W,_,hW⟩ => ⟨W,hW⟩)
  have ker_le := Submodule.finrank_mono k
  have dim_ineq : (2079 : ℚ) - (Module.finrank ℚ (squareSpace G) : ℚ) ≤
      (Module.finrank ℚ (LinearMap.range R) : ℚ) := by
    have nat_ineq : 2079 ≤ Module.finrank ℚ (LinearMap.range R) +
        Module.finrank ℚ (squareSpace G) := by omega
    have q_ineq : (2079 : ℚ) ≤ (Module.finrank ℚ (LinearMap.range R) : ℚ) +
        (Module.finrank ℚ (squareSpace G) : ℚ) := by exact_mod_cast nat_ineq
    linarith only [q_ineq]
  have cap := range_rank_cap R S p c t
  have mul_dim := mul_le_mul_of_nonneg_left dim_ineq hc
  linarith only [cap,mul_dim]

theorem three_fifty_of_operator_cap (h : G.IsSRGWith 99 14 1 2)
    (R S : Module.End ℚ (Matrix V V ℚ)) {c : ℚ} (hc : 0 < c)
    (p : ∀ X, (R X).IsSymm)
    (k : signs G ⊓ LinearMap.ker R ≤ squareSpace G)
    (t : ∀ X ∈ LinearMap.range R, c * entryPair X X ≤ entryPair X (R (S X)))
    (tr_lt : tr (R ∘ₗ S) < 1730 * c) :
    350 ≤ Module.finrank ℚ (squareSpace G) := by
  have low := square_lower_test h R S (le_of_lt hc) p k t
  by_contra! lt_m
  have le_349 : (Module.finrank ℚ (squareSpace G) : ℚ) ≤ 349 := by
    exact_mod_cast Nat.le_of_lt_succ lt_m
  have mul_m := mul_le_mul_of_nonneg_left le_349 (le_of_lt hc)
  linarith only [low,mul_m,tr_lt]

theorem spectral_floor_lower (h : G.IsSRGWith 99 14 1 2) {c : ℚ} (hc : 0 ≤ c)
    (floor : ∀ X ∈ modeImage G, c * entryPair X X ≤ entryPair X (spectralDefect G X)) :
    2079 * c - 6645 / 7 ≤ c * (Module.finrank ℚ (squareSpace G) : ℚ) := by
  have low := square_lower_test h (spectralDefect G) LinearMap.id hc
    (fun W => by rw [spectral_defect_eq_proj h]; exact ((sign_proj h).map_mem _).symm)
    (spectral_defect_kernel h).le
    (fun X hx => by
      rw [LinearMap.id_apply]
      rw [spectral_defect_range h] at hx
      exact floor X hx)
  rwa [LinearMap.comp_id,spectral_defect_trace h] at low

theorem three_fifty_of_spectral_floor (h : G.IsSRGWith 99 14 1 2) {c : ℚ}
    (hc : 1329 / 2422 < c)
    (floor : ∀ X ∈ modeImage G, c * entryPair X X ≤ entryPair X (spectralDefect G X)) :
    350 ≤ Module.finrank ℚ (squareSpace G) := by
  have pos_c : 0 < c := lt_trans (by norm_num) hc
  refine three_fifty_of_operator_cap h (spectralDefect G) LinearMap.id pos_c
    (fun W => by rw [spectral_defect_eq_proj h]; exact ((sign_proj h).map_mem _).symm)
    (spectral_defect_kernel h).le
    (fun X hx => by
      rw [LinearMap.id_apply]
      rw [spectral_defect_range h] at hx
      exact floor X hx) ?_
  rw [LinearMap.comp_id,spectral_defect_trace h]
  linarith only [hc]

theorem shift_floor_lower (h : G.IsSRGWith 99 14 1 2) {c : ℚ} (hc : 0 ≤ c)
    (floor : ∀ X ∈ modeImage G, c * entryPair X X ≤ entryPair (L X) (L X)) :
    2079 * c - 51975 ≤ c * (Module.finrank ℚ (squareSpace G) : ℚ) := by
  have low := square_lower_test h (shiftDefect G) LinearMap.id hc
    (fun W => ((sign_proj h).map_mem _).symm)
    (shift_defect_kernel h).le
    (fun X hx => by
      rw [LinearMap.id_apply,shift_defect_pair h]
      have xs : Opposed G X := by
        obtain ⟨W,rfl⟩ := hx
        exact (sign_proj h).map_mem _
      rw [(sign_proj h).map_id _ xs]
      rw [shift_defect_range h] at hx
      exact floor X hx)
  rwa [LinearMap.comp_id,shift_defect_trace h] at low

theorem three_fifty_of_shift_floor (h : G.IsSRGWith 99 14 1 2) {c : ℚ}
    (hc : 10395 / 346 < c)
    (floor : ∀ X ∈ modeImage G, c * entryPair X X ≤ entryPair (L X) (L X)) :
    350 ≤ Module.finrank ℚ (squareSpace G) := by
  have pos_c : 0 < c := lt_trans (by norm_num) hc
  have low := shift_floor_lower h (le_of_lt pos_c) floor
  by_contra! lt_m
  have le_349 : (Module.finrank ℚ (squareSpace G) : ℚ) ≤ 349 := by
    exact_mod_cast Nat.le_of_lt_succ lt_m
  have mul_m := mul_le_mul_of_nonneg_left le_349 (le_of_lt pos_c)
  linarith only [low,mul_m,hc]

theorem quadratic_defect_lower (h : G.IsSRGWith 99 14 1 2) {a b c : ℚ} (hc : 0 ≤ c)
    (conc : ∀ X ∈ modeImage G,
      c * entryPair X X ≤
        (a + b) * entryPair X (spectralDefect G X) -
          entryPair (spectralDefect G X) (spectralDefect G X)) :
    2079 * c - ((a + b) * (6645 / 7) - tr (spectralDefect G ∘ₗ spectralDefect G)) ≤
      c * (Module.finrank ℚ (squareSpace G) : ℚ) := by
  let K := spectralDefect G
  let S : Module.End ℚ (Matrix V V ℚ) := (a + b) • LinearMap.id - K
  have low := square_lower_test h K S hc
    (fun W => by dsimp only [K]; rw [spectral_defect_eq_proj h]; exact ((sign_proj h).map_mem _).symm)
    (spectral_defect_kernel h).le
    (fun X hx => by
      have dk (U W : Matrix V V ℚ) : entryPair (K U) W = entryPair U (K W) := by
        dsimp only [K]
        rw [dual_pair,spectral_defect_dual h]
      dsimp only [K,S] at dk ⊢
      rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
        entry_sub_right,entry_smul_right,← dk X (spectralDefect G X)]
      rw [spectral_defect_range h] at hx
      exact conc X hx)
  have tr_ks : tr (K ∘ₗ S) = (a + b) * (6645 / 7) - tr (K ∘ₗ K) := by
    dsimp only [S]
    rw [LinearMap.comp_sub,LinearMap.comp_smul,LinearMap.comp_id,map_sub,map_smul,smul_eq_mul]
    dsimp only [K]
    rw [spectral_defect_trace h]
  rwa [tr_ks] at low

theorem three_fifty_of_defect_concentration (h : G.IsSRGWith 99 14 1 2) {a b c : ℚ}
    (hc : 0 < c)
    (conc : ∀ X ∈ modeImage G,
      c * entryPair X X ≤
        (a + b) * entryPair X (spectralDefect G X) -
          entryPair (spectralDefect G X) (spectralDefect G X))
    (tr_lt : (a + b) * (6645 / 7) - tr (spectralDefect G ∘ₗ spectralDefect G) < 1730 * c) :
    350 ≤ Module.finrank ℚ (squareSpace G) := by
  have low := quadratic_defect_lower h (le_of_lt hc) conc
  by_contra! lt_m
  have le_349 : (Module.finrank ℚ (squareSpace G) : ℚ) ≤ 349 := by
    exact_mod_cast Nat.le_of_lt_succ lt_m
  have mul_m := mul_le_mul_of_nonneg_left le_349 (le_of_lt hc)
  linarith only [low,mul_m,tr_lt]

lemma source_positive (h : G.IsSRGWith 99 14 1 2) (p : Thin G Y) :
    D_p (boundary G (edgeSection G Y)) = 0 := by
  have s := boundary_signs h (edgeSection G Y)
  rw [positive_apply,(sign_proj h).map_id _ s,boundary_loads h p,mulVec_zero,map_zero,smul_zero]

theorem spectral_defect_source_compress (h : G.IsSRGWith 99 14 1 2) :
    dualMap (thinSource G) ∘ₗ spectralDefect G ∘ₗ thinSource G =
      (2 / 49 : ℚ) • thinGap G := by
  have dp : D_p ∘ₗ thinSource G = 0 := by
    apply LinearMap.ext
    intro X
    rw [LinearMap.comp_apply,LinearMap.zero_apply,thinSource,LinearMap.comp_apply,
      LinearMap.comp_apply]
    exact source_positive h (thin_mem h X)
  have m : spectralDefect G =
      jointMove G (2 / 49) (1 / 49) (135 / 77) - (22 / 63 : ℚ) • D_p := by
    rw [spectral_defect_move h,jointMove]
  have eq_j : spectralDefect G ∘ₗ thinSource G =
      jointMove G (2 / 49) (1 / 49) (135 / 77) ∘ₗ thinSource G := by
    rw [m,LinearMap.sub_comp,LinearMap.smul_comp,dp,smul_zero,sub_zero]
  rw [eq_j,source_compress h,thin_sandwich h,thinGap]
  module

theorem spectral_defect_second_upper (h : G.IsSRGWith 99 14 1 2) :
    tr (spectralDefect G ∘ₗ spectralDefect G) ≤
      8564762 / 11319 + 33 / 4802 * ((Diagonal.prismPairs G).card : ℚ) ∧
    tr (spectralDefect G ∘ₗ spectralDefect G) ≤ 120831229 / 158466 := by
  let Q0 := jointMove G (2 / 49) (1 / 49) (135 / 77)
  have m : Q0 = spectralDefect G + (22 / 63 : ℚ) • D_p := by
    dsimp only [Q0]
    rw [spectral_defect_move h,jointMove]
    module
  have q_sq : tr (Q0 ∘ₗ Q0) =
      tr (spectralDefect G ∘ₗ spectralDefect G) +
        (44 / 63 : ℚ) * tr (D_p ∘ₗ spectralDefect G) + 968 / 147 := by
    have c1 : tr (spectralDefect G ∘ₗ D_p) = tr (D_p ∘ₗ spectralDefect G) :=
      LinearMap.trace_comp_comm' _ _
    rw [m]
    simp only [LinearMap.add_comp,LinearMap.comp_add,LinearMap.smul_comp,LinearMap.comp_smul,
      positive_id h,map_add,map_smul,positive_trace h,c1,smul_eq_mul]
    ring
  have pos_tr : 0 ≤ tr (D_p ∘ₗ spectralDefect G) := by
    have dp_sym (U W : Matrix V V ℚ) : entryPair (D_p U) W = entryPair U (D_p W) := by
      rw [dual_pair,positive_dual h]
    have cap := range_rank_cap D_p (spectralDefect G)
      (fun X => (positive_signs h X).symm) 0 fun X hx => by
        rw [zero_mul,← dp_sym,(positive_proj h).map_id _ hx]
        exact (spectral_defect_bounds h X).1
    simpa only [zero_mul] using cap
  have js := joint_second h (2 / 49) (1 / 49) (135 / 77)
  change tr (Q0 ∘ₗ Q0) = _ at js
  have b1 : tr (spectralDefect G ∘ₗ spectralDefect G) ≤
      8564762 / 11319 + 33 / 4802 * ((Diagonal.prismPairs G).card : ℚ) := by
    linarith only [q_sq,pos_tr,js,joint_trace h,contact_trace h,layer_trace h,square_moment h]
  have pcap : ((Diagonal.prismPairs G).card : ℚ) ≤ 849 := by
    exact_mod_cast Conway99.Cells.prism_cap h
  exact ⟨b1,by linarith only [b1,pcap]⟩

theorem spectral_defect_variance_lower (h : G.IsSRGWith 99 14 1 2) :
    29598281 / 158466 ≤
      tr (spectralDefect G) - tr (spectralDefect G ∘ₗ spectralDefect G) := by
  have t1 := spectral_defect_trace h
  have t2 := (spectral_defect_second_upper h).2
  linarith only [t1,t2]

theorem three_fifty_of_grids (h : G.IsSRGWith 99 14 1 2)
    (g : 53 + Module.finrank ℚ (edgeKernel G) ≤ (Diagonal.grids G).card) :
    350 ≤ Module.finrank ℚ (squareSpace G) := by
  have r := grids_spectral_relations h g
  have a := spectral_square_exact h
  omega

theorem three_fifty_period_barrier (h : G.IsSRGWith 99 14 1 2) :
    (Module.finrank ℚ (periodSpace G) ≤ 51 + Module.finrank ℚ (edgeKernel G) →
      Module.finrank ℚ (squareSpace G) ≤ 349) ∧
    (Module.finrank ℚ (periodSpace G) = 0 →
      Module.finrank ℚ (squareSpace G) ≤ 298) := by
  have pr := period_rank h
  constructor <;> omega

end Conway99.Correspondence
