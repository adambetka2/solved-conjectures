module

public import Conway99.LayerRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y B : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G
local notation "P" => signProjection G
local notation "S" => thinSource G
local notation "Θ" => thinProjection G
local notation "ℓ" => loads V
local notation "K" => layerMove G 2 1 (265/3) (1/4)
local notation "δ" => ((-(25/88) : ℚ) • projE G - (4/81 : ℚ) • projF G) *ᵥ loads V Y
local notation "σ" => ((49/88 : ℚ) • projE G - (98/81 : ℚ) • projF G) *ᵥ loads V Y

def zeroMixed (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (Matrix V V ℚ) :=
  mixed G ⊓ LinearMap.ker (Matrix.diagLinearMap V ℚ ℚ)

lemma cross_diagonal (f : V → ℚ) (i : V) : crossProjection G (diagonal f) i i =
    (((176/441 : ℚ) • E + (324/539 : ℚ) • F) *ᵥ f) i := by
  have t (j : V) : 2 * (E i j * F i j) = 176/441 * E i j + 324/539 * F i j := by
    simp only [projE,projF,onesMatrix,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.one_apply,Matrix.of_apply,_root_.SimpleGraph.adjMatrix_apply,smul_eq_mul]
    by_cases d : i = j
    · subst j
      norm_num
    by_cases e : G.Adj i j <;> simp only [d,e,↓reduceIte] <;> norm_num
  rw [cross_apply,Matrix.add_apply,transpose_apply,← two_mul,Matrix.mul_apply,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have s : F j i = F i j := congrFun (congrFun (projF_transpose (G := G)) i) j
  change 2 * ((E * diagonal f) i j * F j i) = (176/441 * E i j + 324/539 * F i j) * f j
  rw [Matrix.mul_diagonal,s,← t]
  ring

theorem zero_mixed_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (zeroMixed G) ≤ 2278 := by
  have a := restrict_rank (mixed G) (Matrix.diagLinearMap V ℚ ℚ)
  have t : LinearMap.IsProj (LinearMap.range (E + F).mulVecLin) (E + F).mulVecLin := by
    refine ⟨fun f => ⟨f,rfl⟩,?_⟩
    rintro _ ⟨f,rfl⟩
    simp only [mulVecLin_apply,mulVec_mulVec,Matrix.add_mul,Matrix.mul_add,projE_mul_self h,
      projF_mul_self h,projE_mul_projF h,projF_mul_projE h,add_zero,zero_add]
  have r := t.trace
  rw [Matrix.trace_mulVecLin_eq,trace_add,trace_projE h,trace_projF h] at r
  have s : LinearMap.range (E + F).mulVecLin ≤ (mixed G).map (Matrix.diagLinearMap V ℚ ℚ) := by
    rintro _ ⟨f,rfl⟩
    refine ⟨_,cross_mem h (diagonal (((441/176 : ℚ) • E + (539/324 : ℚ) • F) *ᵥ f)),
      funext fun i => (cross_diagonal _ i).trans ?_⟩
    rw [mulVec_mulVec,mulVecLin_apply]
    congr 2
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,projE_mul_self h,
      projF_mul_self h,projE_mul_projF h,projF_mul_projE h]
    module
  have b := Submodule.finrank_mono s
  have d : Module.finrank ℚ (LinearMap.range (E + F).mulVecLin) = 98 := by
    exact_mod_cast r.symm.trans (show (54 + 44 : ℚ) = 98 by norm_num)
  rw [mixed_dimension h] at a
  change _ + Module.finrank ℚ (zeroMixed G) = _ at a
  omega

lemma cross_expand (s : X.IsSymm) (r : projOne V *ᵥ ℓ X = 0) :
    (49 : ℚ) • crossProjection G X = (24 : ℚ) • X - (A * X + X * A) - (2 : ℚ) • (A * X * A) +
      endpoints V (((7/9 : ℚ) • E - (14/11 : ℚ) • F) *ᵥ ℓ X) := by
  have e : endpoints V (((7/9 : ℚ) • E - (14/11 : ℚ) • F) *ᵥ ℓ X) =
      ((7/9 : ℚ) • E - (14/11 : ℚ) • F) * X * J + J * X * ((7/9 : ℚ) • E - (14/11 : ℚ) • F) := by
    have t : J * X * ((7/9 : ℚ) • E - (14/11 : ℚ) • F) =
        (((7/9 : ℚ) • E - (14/11 : ℚ) • F) * X * J)ᵀ := by
      rw [transpose_mul,transpose_mul,onesMatrix_transpose,s.eq,transpose_sub,transpose_smul,
        transpose_smul,projE_transpose,projF_transpose,Matrix.mul_assoc]
    rw [t]
    ext i j
    rw [Matrix.add_apply,transpose_apply,loads_ones,loads_ones,loads_mul]
    rfl
  have a : J * (X * J) = 0 := by
    rw [projOne,smul_mulVec] at r
    ext i j
    rw [← Matrix.mul_assoc,loads_ones,loads_mul,(smul_eq_zero.mp r).resolve_left (by norm_num)]
    rfl
  rw [cross_apply,transpose_mul,transpose_mul,projE_transpose,projF_transpose,s.eq,e]
  simp only [projE,projF,Matrix.mul_smul,Matrix.smul_mul,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_add,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,a]
  module

lemma spread_diagonal (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) (i : V) :
    (A * X * A) i i = -2 * ℓ X i := by
  have a : entryPair (A * diagonal (Pi.single i 1) * A) X = -2 * ℓ X i := by
    rw [← (sign_proj h).map_id X p,← sign_dual h,path_diagonal h,entry_smul,
      entry_trace (potential_signs h _).symm,(sign_proj h).map_id X p,potential_pair h p,
      single_dotProduct]
    ring
  rw [← a,← entry_single i i (A * X * A),entry_right,entry_left,adjMatrix_transpose,
    Matrix.diagonal_single,Matrix.mul_assoc]

lemma thin_spread (h : G.IsSRGWith 99 14 1 2) (q : Thin G B) (i : V) : (A * B * A) i i = 0 := by
  have a := congrArg (fun M => M i i) (shift_sandwich_zero h (source_mixed h q))
  have b := spread_diagonal h (boundary_signs h (edgeSection G B)) i
  simp only [source_split h q,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Matrix.smul_apply,b,
    boundary_loads h q,(boundary_signs h _).diag i,q.diag i,Pi.zero_apply,smul_eq_mul] at a
  linarith only [a]

omit [DecidableEq V] in
lemma opposed_thin (p : Opposed G Y) (q : Thin G B) : entryPair Y B = 0 := by
  rw [entry_trace p.symm]
  exact vanishing_pair p.diag p.edge q.close

lemma opposed_twist (h : G.IsSRGWith 99 14 1 2) (p : Opposed G Y) (q : Thin G B) :
    entryPair Y (A * B + B * A) = 0 := by
  have a : entryPair Y (shift G B) = 0 := by
    rw [← (sign_proj h).map_id Y p,sign_dual h,closed_shift h q.close]
    simp [entryPair]
  rwa [shift_apply,entry_add_right,opposed_thin p q,add_zero] at a

lemma opposed_center (h : G.IsSRGWith 99 14 1 2) (p : Opposed G Y) : projOne V *ᵥ ℓ Y = 0 := by
  have t : (∑ i, ℓ Y i) = 0 := p.total h
  funext i
  rw [projOne,smul_mulVec,Pi.smul_apply]
  change (1/99 : ℚ) • ∑ j, (1 : ℚ) * ℓ Y j = 0
  simp only [one_mul,t,smul_zero]

lemma opposed_split (h : G.IsSRGWith 99 14 1 2) (p : Opposed G Y) (i : V) :
    ℓ Y i = (E *ᵥ ℓ Y) i + (F *ᵥ ℓ Y) i := by
  have a := congrArg (fun M => M *ᵥ ℓ Y) (projOne_add_projE_add_projF (G := G))
  rw [add_mulVec,add_mulVec,opposed_center h p,zero_add,one_mulVec] at a
  exact (congrFun a i).symm

lemma diagonal_loads (f : V → ℚ) : ℓ (diagonal f) = f := by
  funext i
  rw [loads_apply]
  simp [diagonal_apply]

lemma path_corner (f : V → ℚ) (i : V) : (A * diagonal f * A) i i = (A *ᵥ f) i := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]
  by_cases e : G.Adj i j
  · simp [e,e.symm]
  simp [e]

lemma pair_diagonal (X : Matrix V V ℚ) (f : V → ℚ) :
    entryPair X (diagonal f) = ∑ i, X i i * f i := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ e => by rw [diagonal_apply_ne _ e.symm,mul_zero]) (by simp),
    diagonal_apply_eq]

lemma repaired_expand (h : G.IsSRGWith 99 14 1 2) (p : Opposed G Y) :
    (49 : ℚ) • crossProjection G (Y + diagonal δ) = (24 : ℚ) • (Y + diagonal δ) -
      (A * (Y + diagonal δ) + (Y + diagonal δ) * A) -
      (2 : ℚ) • (A * (Y + diagonal δ) * A) + endpoints V σ := by
  have a : projOne V *ᵥ ℓ (Y + diagonal δ) = 0 := by
    rw [map_add,diagonal_loads,mulVec_add,opposed_center h p,mulVec_mulVec,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.mul_smul,projOne_mul_projE h,projOne_mul_projF h]
    simp
  rw [cross_expand (p.symm.add (isSymm_diagonal _)) a]
  congr 2
  rw [map_add,diagonal_loads,mulVec_add,mulVec_mulVec,← add_mulVec]
  congr 1
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,projE_mul_self h,
    projF_mul_self h,projE_mul_projF h,projF_mul_projE h]
  module

lemma repaired_mem (h : G.IsSRGWith 99 14 1 2) (p : Opposed G Y) :
    crossProjection G (Y + diagonal δ) ∈ zeroMixed G := by
  refine ⟨cross_mem h _,LinearMap.mem_ker.mpr (funext fun i => ?_)⟩
  have a := congrArg (fun M => M i i) (repaired_expand h p)
  have b := p.shift_diag i
  have c : (A *ᵥ δ) i = -(75/88) * (E *ᵥ ℓ Y) i + 16/81 * (F *ᵥ ℓ Y) i := by
    rw [mulVec_mulVec,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,adjMatrix_mul_projE h,
      adjMatrix_mul_projF h]
    simp only [sub_mulVec,smul_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have d : δ i = -(25/88) * (E *ᵥ ℓ Y) i - 4/81 * (F *ᵥ ℓ Y) i := by
    simp only [sub_mulVec,smul_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have e : σ i = 49/88 * (E *ᵥ ℓ Y) i - 98/81 * (F *ᵥ ℓ Y) i := by
    simp only [sub_mulVec,smul_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have r : endpoints V σ i i = σ i + σ i := rfl
  have z : A i i = 0 := by simp
  rw [shift_apply] at b
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_add,Matrix.add_mul,
    smul_eq_mul,p.diag,diagonal_apply_eq,spread_diagonal h p,path_corner,r,c,d,e,z,
    Matrix.mul_diagonal,Matrix.diagonal_mul] at a b
  change crossProjection G (Y + diagonal δ) i i = 0
  linarith only [a,b,opposed_split h p i]

lemma repaired_test (h : G.IsSRGWith 99 14 1 2) (p : Opposed G Y) (q : Opposed G X)
    (r : Thin G B) : 49 * entryPair (X - B) (crossProjection G (Y + diagonal δ)) =
      24 * entryPair X Y - entryPair (A * X + X * A) Y - 2 * entryPair (A * (X - B) * A) Y -
        1/44 * ((E *ᵥ ℓ Y) ⬝ᵥ ℓ X) - 212/81 * ((F *ᵥ ℓ Y) ⬝ᵥ ℓ X) := by
  have l (X Y : Matrix V V ℚ) : entryPair X (A * Y + Y * A) = entryPair (A * X + X * A) Y := by
    rw [entry_add_right,entry_add,entry_left,entry_right,adjMatrix_transpose]
  have m (X Y : Matrix V V ℚ) : entryPair X (A * Y * A) = entryPair (A * X * A) Y := by
    rw [entry_right,entry_left,adjMatrix_transpose,Matrix.mul_assoc]
  have a : entryPair (X - B) Y = entryPair X Y := by
    rw [entry_sub,entry_comm B,opposed_thin p r,sub_zero]
  have b : entryPair (X - B) (diagonal δ) = 0 := by
    rw [pair_diagonal]
    exact sum_eq_zero fun i _ => by rw [Matrix.sub_apply,q.diag,r.diag,sub_zero,zero_mul]
  have c : entryPair (X - B) (A * Y + Y * A) = entryPair (A * X + X * A) Y := by
    rw [entry_sub,l,l B,entry_comm (A * B + B * A),opposed_twist h p r,sub_zero]
  have d : entryPair (X - B) (A * diagonal δ + diagonal δ * A) = 0 := by
    rw [l,pair_diagonal]
    refine sum_eq_zero fun i _ => ?_
    have t : (A * X) i i + (X * A) i i + X i i = 0 := q.shift_diag i
    have u : (B * A) i i = 0 := by rw [_root_.SimpleGraph.mul_adjMatrix_apply,r.zero]
    rw [q.diag] at t
    rw [Matrix.add_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,Matrix.sub_apply,
      symm_adj r.close.1 i i,u]
    linear_combination δ i * t
  have e : entryPair (X - B) (A * diagonal δ * A) = -2 * (δ ⬝ᵥ ℓ X) := by
    rw [m,pair_diagonal,dotProduct,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,spread_diagonal h q,thin_spread h r]
    ring
  have g : entryPair (X - B) (endpoints V σ) = 2 * (σ ⬝ᵥ ℓ X) := by
    rw [entry_comm,endpoint_loads _ (q.symm.sub r.close.1),map_sub,thin_zero_loads r,sub_zero]
  have s (D : Matrix V V ℚ) : (24 : ℚ) • (Y + D) - (A * (Y + D) + (Y + D) * A) -
      (2 : ℚ) • (A * (Y + D) * A) = (24 : ℚ) • Y + (24 : ℚ) • D -
        ((A * Y + Y * A) + (A * D + D * A)) - (2 : ℚ) • (A * Y * A) - (2 : ℚ) • (A * D * A) := by
    simp only [Matrix.mul_add,Matrix.add_mul]
    module
  rw [← entry_smul_right,repaired_expand h p,s,entry_add_right,entry_sub_right,entry_sub_right,
    entry_sub_right,entry_add_right,entry_add_right,entry_smul_right,entry_smul_right,
    entry_smul_right,entry_smul_right,a,b,c,d,e,g,m]
  simp only [sub_mulVec,smul_mulVec,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

lemma source_dual (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : Thin G (dualMap (S) X) := by
  have a : dualMap (S) = Θ ∘ₗ dualMap (boundary G ∘ₗ edgeSection G) := by
    rw [thinSource,← LinearMap.comp_assoc,dual_comp,thin_dual]
  rw [a]
  exact thin_mem h _

lemma source_thin (h : G.IsSRGWith 99 14 1 2) (q : Thin G B) :
    S B = boundary G (edgeSection G B) := by
  change boundary G (edgeSection G (Θ B)) = _
  rw [thin_fixed h q]

lemma known_move (h : G.IsSRGWith 99 14 1 2) (q : Opposed G X) (r : Thin G B) :
    K (X + S B) = P ((2 : ℚ) • (A * (X - B) * A) + (25 : ℚ) • X + (A * X + X * A)) +
      (265/3 : ℚ) • negativeLayer G X + (1/4 : ℚ) • positiveLayer G X := by
  have a : K (S B) = (-2 : ℚ) • P (A * B * A) := by
    have s := LinearMap.congr_fun (layer_source h 2 1 (265/3) (1/4)) B
    rw [LinearMap.comp_apply,LinearMap.comp_apply] at s
    rw [s,source_thin h r,source_move h r]
  have b : K X = (2 : ℚ) • (P (A * X * A) + (12 : ℚ) • X) + (1 : ℚ) • P (A * X + X * A + X) +
      (265/3 : ℚ) • negativeLayer G X + (1/4 : ℚ) • positiveLayer G X := by
    simp only [layerMove,jointMove,LinearMap.add_apply,LinearMap.smul_apply,double_apply,
      contact_apply,shift_apply,(sign_proj h).map_id X q]
  rw [map_add,a,b,Matrix.mul_sub,Matrix.sub_mul]
  simp only [map_add,map_sub,map_smul,(sign_proj h).map_id X q]
  module

def zeroForm (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℚ →ₗ[ℚ] Module.Dual ℚ (zeroMixed G) :=
  LinearMap.mk₂ ℚ (fun X Y => entryPair X Y.val) (fun _ _ _ => entry_add _ _ _)
    (fun _ _ _ => entry_smul _ _ _) (fun _ _ _ => entry_add_right _ _ _)
    fun _ _ _ => entry_smul_right _ _ _

def knownSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (Matrix V V ℚ) :=
  signs G ⊓ LinearMap.ker (zeroForm G ∘ₗ (LinearMap.id - dualMap (thinSource G)))

theorem known_value (h : G.IsSRGWith 99 14 1 2) (q : X ∈ knownSpace G) :
    K (X + S (dualMap (S) X)) = (49 : ℚ) • X := by
  have r := source_dual h X
  have o (Y : Matrix V V ℚ) (y : Y ∈ zeroMixed G) : entryPair (X - dualMap (S) X) Y = 0 :=
    LinearMap.congr_fun q.2 ⟨Y,y⟩
  have d (Y : Matrix V V ℚ) (p : Opposed G Y) : entryPair (K (X + S (dualMap (S) X))) Y =
      entryPair ((49 : ℚ) • X) Y := by
    have t := repaired_test h p q.1 r
    rw [o _ (repaired_mem h p)] at t
    have a : entryPair (negativeLayer G X) Y = 4/135 * ((F *ᵥ ℓ Y) ⬝ᵥ ℓ X) := by
      rw [negative_apply,(sign_proj h).map_id X q.1,entry_smul,
        entry_trace (potential_signs h _).symm,potential_pair h p,dotProduct_comm (F *ᵥ ℓ X),
        dotProduct_mulVec,← mulVec_transpose,projF_transpose]
      ring
    have b : entryPair (positiveLayer G X) Y = 1/11 * ((E *ᵥ ℓ Y) ⬝ᵥ ℓ X) := by
      rw [positive_apply,(sign_proj h).map_id X q.1,entry_smul,
        entry_trace (potential_signs h _).symm,potential_pair h p,dotProduct_comm (E *ᵥ ℓ X),
        dotProduct_mulVec,← mulVec_transpose,projE_transpose]
      ring
    rw [known_move h q.1 r,entry_add,entry_add,sign_dual h,(sign_proj h).map_id Y p,entry_add,
      entry_add,entry_smul,entry_smul,entry_smul,entry_smul,entry_smul,a,b]
    linear_combination t
  have m : K (X + S (dualMap (S) X)) - (49 : ℚ) • X ∈ signs G := by
    rw [known_move h q.1 r]
    exact (signs G).sub_mem ((signs G).add_mem ((signs G).add_mem ((sign_proj h).map_mem _)
      ((signs G).smul_mem _ (negative_signs h X))) ((signs G).smul_mem _ (positive_signs h X)))
      ((signs G).smul_mem _ q.1)
  exact sub_eq_zero.mp (entry_zero (by rw [entry_sub,d _ m,sub_self]))

theorem known_dimension (h : G.IsSRGWith 99 14 1 2) :
    165 ≤ Module.finrank ℚ (knownSpace G) := by
  let c := commutator G ∘ₗ edgeSection G
  let φ := zeroForm G ∘ₗ (LinearMap.id - dualMap (S))
  have s (B : Matrix V V ℚ) (q : B ∈ thinEdges G) : c B = S B + B := by
    have r := thin_characterization h q
    rw [source_thin h r]
    exact source_split h r
  have b (B : Matrix V V ℚ) : Opposed G (S B) := boundary_signs h _
  have k : thinEdges G ⊓ LinearMap.ker c = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun B p => ?_
    have o := opposed_thin (b B) (thin_characterization h p.1)
    have t : S B + B = 0 := (s B p.1).symm.trans p.2
    refine entry_zero ?_
    rw [eq_neg_of_add_eq_zero_left t,← neg_one_smul ℚ B,entry_smul] at o
    linarith only [o]
  have l : (thinEdges G).map c ≤ zeroMixed G := by
    rintro _ ⟨B,p,rfl⟩
    have r := thin_characterization h p
    refine ⟨⟨?_,source_mixed h r⟩,LinearMap.mem_ker.mpr (funext fun i => ?_)⟩
    · rw [s B p]
      exact (b B).symm.add r.close.1
    change c B i i = 0
    rw [s B p,Matrix.add_apply,(b B).diag,r.diag,add_zero]
  let T := ((thinEdges G).map c).comap (zeroMixed G).subtype
  have t : (signs G).map φ ≤ T.dualAnnihilator := by
    rintro _ ⟨X,p,rfl⟩
    refine (Submodule.mem_dualAnnihilator _).mpr ?_
    rintro ⟨_,_⟩ ⟨B,q,rfl⟩
    change entryPair (X - dualMap (S) X) (c B) = 0
    rw [s B q,entry_sub,entry_add_right,entry_add_right,opposed_thin p (thin_characterization h q),
      entry_comm (dualMap (S) X),opposed_thin (b B) (source_dual h X),entry_comm (dualMap (S) X),
      ← dual_pair,entry_comm X]
    ring
  have a := restrict_rank (signs G) φ
  have e := restrict_rank (thinEdges G) c
  rw [k,finrank_bot,add_zero,thin_rank h] at e
  have u := Submodule.finrank_mono t
  have v : 364 + Module.finrank ℚ T.dualAnnihilator = Module.finrank ℚ (zeroMixed G) := by
    rw [← e,← (Submodule.comapSubtypeEquivOfLe l).finrank_eq]
    exact Subspace.finrank_add_finrank_dualAnnihilator_eq _
  have w := zero_mixed_rank h
  rw [signs_dimension h] at a
  change _ + Module.finrank ℚ (knownSpace G) = _ at a
  omega

end Conway99.Correspondence
