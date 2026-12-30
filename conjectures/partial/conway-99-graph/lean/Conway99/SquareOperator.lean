module

public import Conway99.HigherMoments
public import Conway99.StarRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "B" => potential G
local notation "H" => halfLaplacian G
local notation "M" => edgeHalf G
local notation "ℓ" => loads V
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def loadInverse (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (-1/44 : ℚ) • projE G + (-1/135 : ℚ) • projF G

def vertexLayer (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  potential G ∘ₗ (loadInverse G).mulVecLin ∘ₗ loads V ∘ₗ signProjection G

def centeredSigns (G : _root_.SimpleGraph V) : Submodule ℚ (Matrix V V ℚ) :=
  signs G ⊓ LinearMap.ker (loads V)

def centeredSignProj (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  signProjection G - vertexLayer G

def squareOperator (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (1/49 : ℚ) • (centeredSignProj G ∘ₗ shift G ∘ₗ shift G ∘ₗ centeredSignProj G)

local notation "Rᵥ" => loadInverse G
local notation "Vₗ" => vertexLayer G
local notation "P₀" => centeredSignProj G
local notation "K₀" => squareOperator G

omit [Fintype V] in
lemma loadInverse_transpose : (Rᵥ)ᵀ = Rᵥ := by
  rw [loadInverse,transpose_add,transpose_smul,transpose_smul,projE_transpose,projF_transpose]

lemma positive_half (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    H (projE G *ᵥ f) = (11/2 : ℚ) • (projE G *ᵥ f) := by
  rw [halfLaplacian,mulVecLin_apply,mulVec_mulVec,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,adjMatrix_mul_projE h,smul_smul,← sub_smul,smul_mulVec]
  norm_num

lemma constant_half (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    H (projOne V *ᵥ f) = 0 := by
  rw [halfLaplacian,mulVecLin_apply,mulVec_mulVec,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,adjMatrix_mul_projOne h,smul_smul,← sub_smul]
  norm_num

lemma load_positive (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    ℓ (B (projE G *ᵥ f)) = (-44 : ℚ) • (projE G *ᵥ f) := by
  have t : liftLoad G (B (projE G *ᵥ f)) = H (projE G *ᵥ f) :=
    LinearMap.congr_fun (load_potential h) _
  have w := load_lift h (potential_signs h (projE G *ᵥ f))
  rw [t,positive_half h,mulVec_smul,mulVec_mulVec,adjMatrix_mul_projE h,smul_mulVec,smul_smul,
    smul_smul,← sub_smul] at w
  norm_num at w ⊢
  exact w.symm

lemma load_constant (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    ℓ (B (projOne V *ᵥ f)) = 0 := by
  have t : liftLoad G (B (projOne V *ᵥ f)) = H (projOne V *ᵥ f) :=
    LinearMap.congr_fun (load_potential h) _
  have w := load_lift h (potential_signs h (projOne V *ᵥ f))
  rw [t,constant_half h,mulVec_zero,smul_zero,sub_zero] at w
  exact w.symm

lemma sign_loads_total (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    projOne V *ᵥ ℓ (P X) = 0 := by
  have b : P (endpoints V fun _ => (1 : ℚ)) = 0 := by
    ext i j
    by_cases m : j ∈ Diagonal.across G i
    · obtain ⟨u,v,q⟩ := circuit_of_across h m
      rw [sign_circuit h _ q,Matrix.zero_apply]
      simp only [endpoints,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
      norm_num
    · rw [sign_apply,ite_eq_right m,Matrix.zero_apply]
  have a := endpoint_loads (fun _ => (1 : ℚ)) ((sign_proj h).map_mem X).symm
  rw [← sign_dual h,b] at a
  have z : entryPair (0 : Matrix V V ℚ) X = 0 := by simp [entryPair]
  rw [z] at a
  have s : (∑ j, ℓ (P X) j) = 0 := by
    simp only [dotProduct,one_mul] at a
    linarith only [a]
  funext i
  rw [projOne,smul_mulVec,Pi.smul_apply]
  change (1/99 : ℚ) • ∑ j, (1 : ℚ) * ℓ (P X) j = 0
  simp only [one_mul,s,smul_zero]

lemma vertexLayer_signs (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : Opposed G (Vₗ X) :=
  potential_signs h _

lemma vertexLayer_loads (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    ℓ (Vₗ X) = ℓ (P X) := by
  set v := ℓ (P X) with hv
  have f : projOne V *ᵥ v = 0 := sign_loads_total h X
  have g : (projE G + projF G) *ᵥ v = v := by
    have a := congrArg (fun U => U *ᵥ v) (projOne_add_projE_add_projF (G := G))
    rw [add_assoc,add_mulVec,f,zero_add,one_mulVec] at a
    exact a
  change ℓ (B (Rᵥ *ᵥ v)) = v
  rw [loadInverse,add_mulVec,smul_mulVec,smul_mulVec,map_add,map_smul,map_smul,map_add,map_smul,
    map_smul,load_positive h,load_negative h,smul_smul,smul_smul]
  norm_num
  rw [← add_mulVec,g]

lemma vertexLayer_dual (h : G.IsSRGWith 99 14 1 2) : dualMap (Vₗ) = Vₗ := by
  refine dual_unique fun X Y => ?_
  have px := (sign_proj h).map_mem X
  have py := (sign_proj h).map_mem Y
  have vx := vertexLayer_signs h X
  have vy := vertexLayer_signs h Y
  have a : entryPair (Vₗ X) Y = entryPair (Vₗ X) (P Y) := by
    rw [← sign_dual h,(sign_proj h).map_id _ vx]
  have b : entryPair X (Vₗ Y) = entryPair (P X) (Vₗ Y) := by
    rw [sign_dual h,(sign_proj h).map_id _ vy]
  rw [a,b,entry_trace vx.symm,entry_trace px.symm,trace_mul_comm (P X)]
  change (B (Rᵥ *ᵥ ℓ (P X)) * P Y).trace = (B (Rᵥ *ᵥ ℓ (P Y)) * P X).trace
  rw [potential_pair h py,potential_pair h px,dotProduct_comm (Rᵥ *ᵥ ℓ (P X)),dotProduct_mulVec,
    ← mulVec_transpose,loadInverse_transpose]

lemma vertexLayer_trace (h : G.IsSRGWith 99 14 1 2) : tr (Vₗ) = 98 := by
  have t : ((loadInverse G).mulVecLin ∘ₗ (loads V ∘ₗ signProjection G)) ∘ₗ potential G =
      (projE G + projF G).mulVecLin := by
    apply LinearMap.ext
    intro f
    have dec : f = projOne V *ᵥ f + projE G *ᵥ f + projF G *ᵥ f := by
      have a := congrArg (fun U => U *ᵥ f) (projOne_add_projE_add_projF (G := G))
      rw [add_mulVec,add_mulVec,one_mulVec] at a
      exact a.symm
    change Rᵥ *ᵥ ℓ (P (B f)) = (projE G + projF G) *ᵥ f
    rw [(sign_proj h).map_id _ (potential_signs h f)]
    conv_lhs => rw [dec]
    rw [map_add,map_add,map_add,map_add,load_constant h,zero_add,load_positive h,load_negative h,
      mulVec_add,mulVec_smul,mulVec_smul,mulVec_mulVec,mulVec_mulVec,loadInverse,Matrix.add_mul,
      Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
      projE_mul_self h,projF_mul_projE h,projE_mul_projF h,projF_mul_self h,smul_zero,add_zero,
      smul_zero,zero_add,smul_mulVec,smul_mulVec,smul_smul,smul_smul]
    norm_num
    rw [add_mulVec]
  have e : Vₗ = potential G ∘ₗ ((loadInverse G).mulVecLin ∘ₗ (loads V ∘ₗ signProjection G)) := rfl
  rw [e,LinearMap.trace_comp_comm',t,Matrix.trace_mulVecLin_eq,trace_add,trace_projE h,
    trace_projF h]
  norm_num

lemma centeredSign_proj (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.IsProj (centeredSigns G) (P₀) := by
  constructor
  · intro X
    refine ⟨(signs G).sub_mem ((sign_proj h).map_mem X) (vertexLayer_signs h X),?_⟩
    change ℓ (P X - Vₗ X) = 0
    rw [map_sub,vertexLayer_loads h,sub_self]
  · intro X p
    have s : Opposed G X := p.1
    have l : ℓ X = 0 := p.2
    change P X - B (Rᵥ *ᵥ ℓ (P X)) = X
    rw [(sign_proj h).map_id _ s,l,mulVec_zero,map_zero,sub_zero]

lemma centeredSign_twice (h : G.IsSRGWith 99 14 1 2) : P₀ ∘ₗ P₀ = P₀ :=
  LinearMap.ext fun X => (centeredSign_proj h).map_id _ ((centeredSign_proj h).map_mem X)

lemma centeredSign_dual (h : G.IsSRGWith 99 14 1 2) : dualMap (P₀) = P₀ := by
  refine dual_unique fun X Y => ?_
  have p (X Y : Matrix V V ℚ) : entryPair (P X) Y = entryPair X (P Y) := sign_dual h X Y
  have v (X Y : Matrix V V ℚ) : entryPair (Vₗ X) Y = entryPair X (Vₗ Y) := by
    rw [dual_pair,vertexLayer_dual h]
  simp only [centeredSignProj,LinearMap.sub_apply,entry_sub,entry_sub_right,p,v]

theorem centeredSigns_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (centeredSigns G) = 1981 := by
  have t := (centeredSign_proj h).trace
  rw [centeredSignProj,map_sub,sign_trace h,vertexLayer_trace h] at t
  norm_num at t
  exact_mod_cast t.symm

lemma squareOp_dual (h : G.IsSRGWith 99 14 1 2) : dualMap (K₀) = K₀ := by
  refine dual_unique fun X Y => ?_
  have p (X Y : Matrix V V ℚ) : entryPair (P₀ X) Y = entryPair X (P₀ Y) := by
    rw [dual_pair,centeredSign_dual h]
  have l (X Y : Matrix V V ℚ) : entryPair (L X) Y = entryPair X (L Y) := by
    rw [dual_pair,shift_dual_map]
  simp only [squareOperator,LinearMap.smul_apply,LinearMap.comp_apply,entry_smul,entry_smul_right,
    p,l]

lemma squareOp_energy (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    entryPair X (K₀ X) = (1/49 : ℚ) * entryPair (L (P₀ X)) (L (P₀ X)) := by
  have p (X Y : Matrix V V ℚ) : entryPair (P₀ X) Y = entryPair X (P₀ Y) := by
    rw [dual_pair,centeredSign_dual h]
  have l (X Y : Matrix V V ℚ) : entryPair (L X) Y = entryPair X (L Y) := by
    rw [dual_pair,shift_dual_map]
  simp only [squareOperator,LinearMap.smul_apply,LinearMap.comp_apply,entry_smul_right]
  rw [← p,← l]

lemma squareOp_nonneg (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    0 ≤ entryPair X (K₀ X) := by
  rw [squareOp_energy h]
  exact mul_nonneg (by norm_num) (entry_nonneg _)

lemma squareOp_le_one (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    entryPair X (K₀ X) ≤ entryPair X X := by
  have m := (centeredSign_proj h).map_mem X
  have s : (P₀ X).IsSymm := m.1.symm
  have l : ℓ (P₀ X) = 0 := m.2
  have b := shift_bound h s l
  rw [← entry_trace (shift_symm s),← entry_trace s] at b
  have q := projection_shrinks (centeredSign_twice h) (centeredSign_dual h) X
  rw [squareOp_energy h]
  linarith only [b,q]

lemma squareOp_factor (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : K₀ (P₀ X) = K₀ X := by
  have t := LinearMap.congr_fun (centeredSign_twice h) X
  rw [LinearMap.comp_apply] at t
  simp only [squareOperator,LinearMap.smul_apply,LinearMap.comp_apply,t]

lemma squareOp_ker_eq (h : G.IsSRGWith 99 14 1 2) :
    centeredSigns G ⊓ LinearMap.ker (K₀) = squareSpace G := by
  ext X
  simp only [Submodule.mem_inf,LinearMap.mem_ker]
  constructor
  · rintro ⟨m,z⟩
    have e : entryPair X (K₀ X) = 0 := by rw [z]; simp [entryPair]
    rw [squareOp_energy h,(centeredSign_proj h).map_id _ m] at e
    have lz : L X = 0 := entry_zero (by linarith only [e])
    exact ⟨m.1,m.1.symm,lz⟩
  · intro q
    have l : ℓ X = 0 := by
      funext x
      rw [← loads_ones X x x,shift_centered h q.2.2,Matrix.zero_apply,Pi.zero_apply]
    have m : X ∈ centeredSigns G := ⟨q.1,l⟩
    refine ⟨m,(psd_ker_iff (squareOp_dual h) (squareOp_nonneg h) X).mpr ?_⟩
    rw [squareOp_energy h,(centeredSign_proj h).map_id _ m,show L X = 0 from q.2.2]
    simp [entryPair]

theorem squareOp_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range (K₀)) + Module.finrank ℚ (squareSpace G) = 1981 := by
  have e : (centeredSigns G).map (K₀) = LinearMap.range (K₀) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,_,rfl⟩; exact ⟨X,rfl⟩
    · rintro _ ⟨X,rfl⟩; exact ⟨P₀ X,(centeredSign_proj h).map_mem X,squareOp_factor h X⟩
  have v := restrict_rank (centeredSigns G) (K₀)
  rw [e,squareOp_ker_eq h,centeredSigns_dimension h] at v
  exact v

theorem centered_sandwich_square (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) (e : ℓ X = 0) :
    entryPair X (A * X * A) = (-97/8 : ℚ) * entryPair X X +
      (1/2 : ℚ) * entryPair (A * X + X * A + (1/2 : ℚ) • X) (A * X + X * A + (1/2 : ℚ) • X) := by
  have xj : X * J = 0 := by
    ext i j
    rw [loads_ones,e,Pi.zero_apply,Matrix.zero_apply]
  have jx : J * X = 0 := by
    have t := congrArg transpose xj
    rwa [transpose_mul,onesMatrix_transpose,s.eq,transpose_zero] at t
  have h1 : entryPair (A * X) (A * X) = 12 * entryPair X X - entryPair X (A * X) := by
    rw [entry_left,adjMatrix_transpose,← Matrix.mul_assoc,adjMatrix_sq_rat h,Matrix.add_mul,
      Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,jx,smul_zero,add_zero,
      entry_sub_right,entry_smul_right]
  have h2 : entryPair (X * A) (X * A) = 12 * entryPair X X - entryPair X (X * A) := by
    rw [entry_right,adjMatrix_transpose,Matrix.mul_assoc,adjMatrix_sq_rat h,Matrix.mul_add,
      Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,xj,smul_zero,add_zero,
      entry_sub_right,entry_smul_right]
  have h3 : entryPair (A * X) (X * A) = entryPair X (A * X * A) := by
    rw [entry_left,adjMatrix_transpose,Matrix.mul_assoc]
  have h4 : entryPair (X * A) (A * X) = entryPair X (A * X * A) := by rw [entry_comm,h3]
  have h5 : entryPair (A * X) X = entryPair X (A * X) := entry_comm _ _
  have h6 : entryPair (X * A) X = entryPair X (X * A) := entry_comm _ _
  simp only [entry_add,entry_add_right,entry_smul,entry_smul_right,h1,h2,h3,h4,h5,h6]
  ring

theorem centered_shift_square (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) (e : ℓ X = 0) :
    entryPair (L X) (L X) = 24 * entryPair X X + entryPair X (L X) +
      2 * entryPair X (A * X * A) := by
  have xj : X * J = 0 := by
    ext i j
    rw [loads_ones,e,Pi.zero_apply,Matrix.zero_apply]
  have jx : J * X = 0 := by
    have t := congrArg transpose xj
    rwa [transpose_mul,onesMatrix_transpose,s.eq,transpose_zero] at t
  have h1 : entryPair (A * X) (A * X) = 12 * entryPair X X - entryPair X (A * X) := by
    rw [entry_left,adjMatrix_transpose,← Matrix.mul_assoc,adjMatrix_sq_rat h,Matrix.add_mul,
      Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,jx,smul_zero,add_zero,
      entry_sub_right,entry_smul_right]
  have h2 : entryPair (X * A) (X * A) = 12 * entryPair X X - entryPair X (X * A) := by
    rw [entry_right,adjMatrix_transpose,Matrix.mul_assoc,adjMatrix_sq_rat h,Matrix.mul_add,
      Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,xj,smul_zero,add_zero,
      entry_sub_right,entry_smul_right]
  have h3 : entryPair (A * X) (X * A) = entryPair X (A * X * A) := by
    rw [entry_left,adjMatrix_transpose,Matrix.mul_assoc]
  have h4 : entryPair (X * A) (A * X) = entryPair X (A * X * A) := by rw [entry_comm,h3]
  have h5 : entryPair (A * X) X = entryPair X (A * X) := entry_comm _ _
  have h6 : entryPair (X * A) X = entryPair X (X * A) := entry_comm _ _
  rw [shift_apply]
  simp only [entry_add,entry_add_right,h1,h2,h3,h4,h5,h6]
  ring

theorem edge_shift_opposed_zero (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    M (L X) = 0 := by
  ext i j
  by_cases e : G.Adj i j
  · rw [half_edge _ e,p.shift_edge h e,p.shift_edge h e.symm,Matrix.zero_apply]
    norm_num
  · rw [half_off _ e,Matrix.zero_apply]

theorem edge_shift_reflection (h : G.IsSRGWith 99 14 1 2) (Y : Matrix V V ℚ) :
    M (L (Y - (2 : ℚ) • P Y)) = M (L Y) := by
  rw [map_sub,map_smul,map_sub,map_smul,edge_shift_opposed_zero h ((sign_proj h).map_mem Y),
    smul_zero,sub_zero]

theorem squareOp_quadratic_form (h : G.IsSRGWith 99 14 1 2) (m : X ∈ centeredSigns G) :
    entryPair X (K₀ X) = (1/49 : ℚ) * (24 * entryPair X X + entryPair X (L X) +
      2 * entryPair X (A * X * A)) := by
  rw [squareOp_energy h,(centeredSign_proj h).map_id _ m,centered_shift_square h m.1.symm m.2]

theorem squareOp_quad_upper (h : G.IsSRGWith 99 14 1 2) (z : ℚ) :
    2 * z * tr (K₀) - tr (K₀ ∘ₗ K₀) ≤ z^2 * (1981 - Module.finrank ℚ (squareSpace G)) := by
  have q := quad_rank_bound (K₀) (squareOp_dual h) z
  have b : (Module.finrank ℚ (LinearMap.range (K₀)) : ℚ) =
      1981 - Module.finrank ℚ (squareSpace G) := by
    have c : (Module.finrank ℚ (LinearMap.range (K₀)) : ℚ) +
        Module.finrank ℚ (squareSpace G) = 1981 := by exact_mod_cast squareOp_rank h
    linarith only [c]
  rw [b] at q
  exact q

theorem squareOp_cubic_upper (h : G.IsSRGWith 99 14 1 2) (a : ℚ) :
    (1 + 2 * a) * tr (K₀) - (a^2 + 2 * a) * tr (K₀ ∘ₗ K₀) + a^2 * tr (K₀ ∘ₗ K₀ ∘ₗ K₀) ≤
      1981 - Module.finrank ℚ (squareSpace G) := by
  have c := cubic_rank_bound (K₀) (squareOp_dual h) (squareOp_le_one h) a
  have b : (Module.finrank ℚ (LinearMap.range (K₀)) : ℚ) =
      1981 - Module.finrank ℚ (squareSpace G) := by
    have d : (Module.finrank ℚ (LinearMap.range (K₀)) : ℚ) +
        Module.finrank ℚ (squareSpace G) = 1981 := by exact_mod_cast squareOp_rank h
    linarith only [d]
  rw [b] at c
  exact c

theorem squareOp_quartic_upper (h : G.IsSRGWith 99 14 1 2) (a b : ℚ) :
    2 * a * tr (K₀) - (a^2 - 2 * b) * tr (K₀ ∘ₗ K₀) - 2 * a * b * tr (K₀ ∘ₗ K₀ ∘ₗ K₀) -
      b^2 * tr (K₀ ∘ₗ K₀ ∘ₗ K₀ ∘ₗ K₀) ≤ 1981 - Module.finrank ℚ (squareSpace G) := by
  have c := quartic_rank_bound (K₀) (squareOp_dual h) a b
  have u : (Module.finrank ℚ (LinearMap.range (K₀)) : ℚ) =
      1981 - Module.finrank ℚ (squareSpace G) := by
    have d : (Module.finrank ℚ (LinearMap.range (K₀)) : ℚ) +
        Module.finrank ℚ (squareSpace G) = 1981 := by exact_mod_cast squareOp_rank h
    linarith only [d]
  rw [u] at c
  exact c

end Conway99.Correspondence
