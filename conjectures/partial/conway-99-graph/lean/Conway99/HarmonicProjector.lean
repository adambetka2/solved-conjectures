module

public import Conway99.BalancedMatching
public import Conway99.ThinRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G
local notation "P" => signProjection G
local notation "L" => shift G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def harmonicSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule ℚ (Matrix V V ℚ) :=
  positiveBlock G ⊔ negativeBlock G

def harmonicProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  positiveProjector G + negativeProjector G

def nonedgeProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  symmetrize V - closeProjection G

def evenSignProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  nonedgeProjection G - signProjection G

def squareSwap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  evenSignProjection G - signProjection G

def centeredSym (V : Type*) [Fintype V] : Submodule ℚ (Matrix V V ℚ) :=
  symSpace V ⊓ LinearMap.ker (loads V)

def centeredSigns (G : _root_.SimpleGraph V) : Submodule ℚ (Matrix V V ℚ) :=
  signs G ⊓ LinearMap.ker (loads V)

def evenSigns (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (Matrix V V ℚ) :=
  LinearMap.range (evenSignProjection G)

lemma symmetrize_dual : dualMap (symmetrize V) = symmetrize V := by
  refine dual_unique fun X Y => ?_
  change entryPair ((1/2 : ℚ) • (X + Xᵀ)) Y = entryPair X ((1/2 : ℚ) • (Y + Yᵀ))
  rw [entry_smul,entry_smul_right,entry_add,entry_add_right,entry_transpose]

omit [Fintype V] [DecidableEq V] in
lemma symmetrize_twice : symmetrize V ∘ₗ symmetrize V = symmetrize V :=
  LinearMap.ext fun X => symmetrize_proj.map_id _ (symmetrize_proj.map_mem X)

lemma close_dual : dualMap (closeProjection G) = closeProjection G := by
  refine dual_unique fun X Y => ?_
  have a : entryPair (closeProjection G X) Y =
      ∑ i, ∑ j, if i = j ∨ G.Adj i j then symmetrize V X i j * Y i j else 0 := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [close_apply]
    split <;> simp
  have b : entryPair X (closeProjection G Y) =
      ∑ i, ∑ j, if i = j ∨ G.Adj i j then X i j * symmetrize V Y i j else 0 := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [close_apply]
    split <;> simp
  rw [a,b]
  have c : (∑ i, ∑ j, if i = j ∨ G.Adj i j then symmetrize V X i j * Y i j else 0) =
      ∑ i, ∑ j, if i = j ∨ G.Adj i j then (X i j * Y i j + X j i * Y i j) / 2 else 0 :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      split
      · rw [symmetrize_apply]; ring
      · rfl
  have d : (∑ i, ∑ j, if i = j ∨ G.Adj i j then X i j * symmetrize V Y i j else 0) =
      ∑ i, ∑ j, if i = j ∨ G.Adj i j then (X i j * Y i j + X i j * Y j i) / 2 else 0 :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      split
      · rw [symmetrize_apply]; ring
      · rfl
  rw [c,d]
  have e : (∑ i, ∑ j, if i = j ∨ G.Adj i j then X j i * Y i j else 0) =
      ∑ i, ∑ j, if i = j ∨ G.Adj i j then X i j * Y j i else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [eq_comm (a := j),G.adj_comm j i]
  have s1 : (∑ i, ∑ j, if i = j ∨ G.Adj i j then (X i j * Y i j + X j i * Y i j) / 2 else 0) =
      ((∑ i, ∑ j, if i = j ∨ G.Adj i j then X i j * Y i j else 0) +
       (∑ i, ∑ j, if i = j ∨ G.Adj i j then X j i * Y i j else 0)) / 2 := by
    rw [add_div,sum_div,sum_div,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div,sum_div,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split <;> ring
  have s2 : (∑ i, ∑ j, if i = j ∨ G.Adj i j then (X i j * Y i j + X i j * Y j i) / 2 else 0) =
      ((∑ i, ∑ j, if i = j ∨ G.Adj i j then X i j * Y i j else 0) +
       (∑ i, ∑ j, if i = j ∨ G.Adj i j then X i j * Y j i else 0)) / 2 := by
    rw [add_div,sum_div,sum_div,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div,sum_div,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split <;> ring
  rw [s1,s2,e]

omit [Fintype V] in
lemma close_twice : closeProjection G ∘ₗ closeProjection G = closeProjection G :=
  LinearMap.ext fun X => close_proj.map_id _ (close_proj.map_mem X)

omit [Fintype V] in
lemma symmetrize_comp_close : symmetrize V ∘ₗ closeProjection G = closeProjection G :=
  LinearMap.ext fun X => symmetrize_proj.map_id _ (close_proj.map_mem X).1

lemma close_comp_symmetrize : closeProjection G ∘ₗ symmetrize V = closeProjection G := by
  have t := congrArg dualMap (symmetrize_comp_close (G := G))
  rwa [dual_comp,close_dual,symmetrize_dual] at t

lemma sign_dual_eq (h : G.IsSRGWith 99 14 1 2) : dualMap P = P :=
  dual_unique (sign_dual h)

lemma sign_twice (h : G.IsSRGWith 99 14 1 2) : P ∘ₗ P = P :=
  LinearMap.ext fun X => (sign_proj h).map_id _ ((sign_proj h).map_mem X)

lemma symmetrize_comp_sign (h : G.IsSRGWith 99 14 1 2) : symmetrize V ∘ₗ P = P :=
  LinearMap.ext fun X => symmetrize_proj.map_id _ ((sign_proj h).map_mem X).symm

lemma sign_comp_symmetrize (h : G.IsSRGWith 99 14 1 2) : P ∘ₗ symmetrize V = P := by
  have t := congrArg dualMap (symmetrize_comp_sign h)
  rwa [dual_comp,sign_dual_eq h,symmetrize_dual] at t

lemma close_comp_sign (h : G.IsSRGWith 99 14 1 2) : closeProjection G ∘ₗ P = 0 := by
  apply LinearMap.ext
  intro X
  have o : Opposed G (P X) := (sign_proj h).map_mem X
  ext i j
  rw [LinearMap.comp_apply,close_apply,symmetrize_proj.map_id _ o.symm,LinearMap.zero_apply,
    Matrix.zero_apply]
  split
  · next m =>
      rcases m with rfl|e
      · exact o.diag i
      · exact o.edge e
  · rfl

lemma sign_comp_close (h : G.IsSRGWith 99 14 1 2) : P ∘ₗ closeProjection G = 0 := by
  have t := congrArg dualMap (close_comp_sign h)
  have z : dualMap (0 : Module.End ℚ (Matrix V V ℚ)) = 0 :=
    dual_unique fun _ _ => by simp [entryPair]
  rwa [dual_comp,sign_dual_eq h,close_dual,z] at t

lemma nonedge_proj_dual : dualMap (nonedgeProjection G) = nonedgeProjection G := by
  refine dual_unique fun X Y => ?_
  simp only [nonedgeProjection,LinearMap.sub_apply,entry_sub,entry_sub_right]
  rw [dual_pair (symmetrize V),symmetrize_dual,dual_pair (closeProjection G),close_dual]

lemma nonedge_twice : nonedgeProjection G ∘ₗ nonedgeProjection G = nonedgeProjection G := by
  simp only [nonedgeProjection,LinearMap.sub_comp,LinearMap.comp_sub,symmetrize_twice,
    symmetrize_comp_close,close_comp_symmetrize,close_twice]
  abel

lemma nonedge_comp_sign (h : G.IsSRGWith 99 14 1 2) : nonedgeProjection G ∘ₗ P = P := by
  simp only [nonedgeProjection,LinearMap.sub_comp,symmetrize_comp_sign h,close_comp_sign h,sub_zero]

lemma sign_comp_nonedge (h : G.IsSRGWith 99 14 1 2) : P ∘ₗ nonedgeProjection G = P := by
  simp only [nonedgeProjection,LinearMap.comp_sub,sign_comp_symmetrize h,sign_comp_close h,sub_zero]

omit [Fintype V] in
lemma nonedge_comp_close : nonedgeProjection G ∘ₗ closeProjection G = 0 := by
  simp only [nonedgeProjection,LinearMap.sub_comp,symmetrize_comp_close,close_twice,sub_self]

lemma close_comp_nonedge : closeProjection G ∘ₗ nonedgeProjection G = 0 := by
  simp only [nonedgeProjection,LinearMap.comp_sub,close_comp_symmetrize,close_twice,sub_self]

lemma even_dual (h : G.IsSRGWith 99 14 1 2) :
    dualMap (evenSignProjection G) = evenSignProjection G := by
  refine dual_unique fun X Y => ?_
  simp only [evenSignProjection,LinearMap.sub_apply,entry_sub,entry_sub_right]
  rw [dual_pair (nonedgeProjection G),nonedge_proj_dual,dual_pair P,sign_dual_eq h]

lemma even_twice (h : G.IsSRGWith 99 14 1 2) :
    evenSignProjection G ∘ₗ evenSignProjection G = evenSignProjection G := by
  simp only [evenSignProjection,LinearMap.sub_comp,LinearMap.comp_sub,nonedge_twice,
    nonedge_comp_sign h,sign_comp_nonedge h,sign_twice h]
  abel

lemma even_comp_sign (h : G.IsSRGWith 99 14 1 2) : evenSignProjection G ∘ₗ P = 0 := by
  simp only [evenSignProjection,LinearMap.sub_comp,nonedge_comp_sign h,sign_twice h,sub_self]

lemma sign_comp_even (h : G.IsSRGWith 99 14 1 2) : P ∘ₗ evenSignProjection G = 0 := by
  simp only [evenSignProjection,LinearMap.comp_sub,sign_comp_nonedge h,sign_twice h,sub_self]

lemma even_add_sign : evenSignProjection G + P = nonedgeProjection G := by
  simp only [evenSignProjection,sub_add_cancel]

lemma swap_dual (h : G.IsSRGWith 99 14 1 2) : dualMap (squareSwap G) = squareSwap G := by
  refine dual_unique fun X Y => ?_
  simp only [squareSwap,LinearMap.sub_apply,entry_sub,entry_sub_right]
  rw [dual_pair (evenSignProjection G),even_dual h,dual_pair P,sign_dual_eq h]

lemma swap_twice (h : G.IsSRGWith 99 14 1 2) :
    squareSwap G ∘ₗ squareSwap G = nonedgeProjection G := by
  simp only [squareSwap,LinearMap.sub_comp,LinearMap.comp_sub,even_twice h,even_comp_sign h,
    sign_comp_even h,sign_twice h,sub_zero,zero_sub,sub_neg_eq_add,even_add_sign]

lemma nonedge_comp_swap (h : G.IsSRGWith 99 14 1 2) :
    nonedgeProjection G ∘ₗ squareSwap G = squareSwap G := by
  have e : nonedgeProjection G ∘ₗ evenSignProjection G = evenSignProjection G := by
    simp only [evenSignProjection,LinearMap.comp_sub,nonedge_twice,nonedge_comp_sign h]
  simp only [squareSwap,LinearMap.comp_sub,e,nonedge_comp_sign h]

lemma swap_comp_nonedge (h : G.IsSRGWith 99 14 1 2) :
    squareSwap G ∘ₗ nonedgeProjection G = squareSwap G := by
  have e : evenSignProjection G ∘ₗ nonedgeProjection G = evenSignProjection G := by
    simp only [evenSignProjection,LinearMap.sub_comp,nonedge_twice,sign_comp_nonedge h]
  simp only [squareSwap,LinearMap.sub_comp,e,sign_comp_nonedge h]

lemma sign_eq_half_sub : P = (1/2 : ℚ) • (nonedgeProjection G - squareSwap G) := by
  ext X i j
  simp only [squareSwap,evenSignProjection,LinearMap.sub_apply,LinearMap.smul_apply,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

lemma even_eq_half_add :
    evenSignProjection G = (1/2 : ℚ) • (nonedgeProjection G + squareSwap G) := by
  ext X i j
  simp only [squareSwap,evenSignProjection,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

lemma positive_dual : dualMap (positiveProjector G) = positiveProjector G := by
  refine dual_unique fun X Y => ?_
  change entryPair (E * symmetrize V X * E) Y = entryPair X (E * symmetrize V Y * E)
  rw [entry_right,entry_left,projE_transpose,← Matrix.mul_assoc,dual_pair (symmetrize V),
    symmetrize_dual]
  have s : (E * Y * E)ᵀ = E * Yᵀ * E := by
    rw [transpose_mul,transpose_mul,projE_transpose,Matrix.mul_assoc]
  have a : symmetrize V (E * Y * E) = E * symmetrize V Y * E := by
    change (1/2 : ℚ) • (E * Y * E + (E * Y * E)ᵀ) = E * ((1/2 : ℚ) • (Y + Yᵀ)) * E
    rw [s,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  rw [a]

lemma negative_dual : dualMap (negativeProjector G) = negativeProjector G := by
  refine dual_unique fun X Y => ?_
  change entryPair (F * symmetrize V X * F) Y = entryPair X (F * symmetrize V Y * F)
  rw [entry_right,entry_left,projF_transpose,← Matrix.mul_assoc,dual_pair (symmetrize V),
    symmetrize_dual]
  have s : (F * Y * F)ᵀ = F * Yᵀ * F := by
    rw [transpose_mul,transpose_mul,projF_transpose,Matrix.mul_assoc]
  have a : symmetrize V (F * Y * F) = F * symmetrize V Y * F := by
    change (1/2 : ℚ) • (F * Y * F + (F * Y * F)ᵀ) = F * ((1/2 : ℚ) • (Y + Yᵀ)) * F
    rw [s,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  rw [a]

lemma harmonic_dual : dualMap (harmonicProjection G) = harmonicProjection G := by
  refine dual_unique fun X Y => ?_
  simp only [harmonicProjection,LinearMap.add_apply,entry_add,entry_add_right]
  rw [dual_pair (positiveProjector G),positive_dual,dual_pair (negativeProjector G),negative_dual]

lemma positive_comp_negative (h : G.IsSRGWith 99 14 1 2) :
    positiveProjector G ∘ₗ negativeProjector G = 0 := by
  apply LinearMap.ext
  intro X
  have s : (negativeProjector G X).IsSymm := ((negative_projection h).map_mem X).1
  change positiveProjector G (negativeProjector G X) = 0
  rw [positive_projector s]
  change E * (F * symmetrize V X * F) * E = 0
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,projE_mul_projF h,Matrix.zero_mul,Matrix.zero_mul,
    Matrix.zero_mul]

lemma negative_comp_positive (h : G.IsSRGWith 99 14 1 2) :
    negativeProjector G ∘ₗ positiveProjector G = 0 := by
  have t := congrArg dualMap (positive_comp_negative h)
  have z : dualMap (0 : Module.End ℚ (Matrix V V ℚ)) = 0 :=
    dual_unique fun _ _ => by simp [entryPair]
  rwa [dual_comp,positive_dual,negative_dual,z] at t

lemma positive_twice (h : G.IsSRGWith 99 14 1 2) :
    positiveProjector G ∘ₗ positiveProjector G = positiveProjector G :=
  LinearMap.ext fun X => (positive_projection h).map_id _ ((positive_projection h).map_mem X)

lemma negative_twice (h : G.IsSRGWith 99 14 1 2) :
    negativeProjector G ∘ₗ negativeProjector G = negativeProjector G :=
  LinearMap.ext fun X => (negative_projection h).map_id _ ((negative_projection h).map_mem X)

lemma harmonic_twice (h : G.IsSRGWith 99 14 1 2) :
    harmonicProjection G ∘ₗ harmonicProjection G = harmonicProjection G := by
  simp only [harmonicProjection,LinearMap.add_comp,LinearMap.comp_add,positive_twice h,
    negative_twice h,positive_comp_negative h,negative_comp_positive h,add_zero,zero_add]

lemma harmonic_proj (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.IsProj (harmonicSpace G) (harmonicProjection G) := by
  constructor
  · intro X
    exact Submodule.add_mem_sup ((positive_projection h).map_mem X)
      ((negative_projection h).map_mem X)
  · intro X p
    obtain ⟨U,u,W,w,rfl⟩ := Submodule.mem_sup.mp p
    have e1 : positiveProjector G W = 0 := by
      rw [← (negative_projection h).map_id W w]
      exact LinearMap.congr_fun (positive_comp_negative h) W
    have e2 : negativeProjector G U = 0 := by
      rw [← (positive_projection h).map_id U u]
      exact LinearMap.congr_fun (negative_comp_positive h) U
    simp only [harmonicProjection,LinearMap.add_apply,map_add,
      (positive_projection h).map_id U u,(negative_projection h).map_id W w,e1,e2,add_zero,zero_add]

lemma harmonic_apply_symm (s : X.IsSymm) :
    harmonicProjection G X = E * X * E + F * X * F := by
  change positiveProjector G X + negativeProjector G X = _
  rw [positive_projector s]
  change E * X * E + F * symmetrize V X * F = _
  rw [symmetrize_proj.map_id X s]

lemma symmetrize_comp_harmonic (h : G.IsSRGWith 99 14 1 2) :
    symmetrize V ∘ₗ harmonicProjection G = harmonicProjection G := by
  apply LinearMap.ext
  intro X
  have s : (harmonicProjection G X).IsSymm := by
    have p := (harmonic_proj h).map_mem X
    obtain ⟨U,u,W,w,e⟩ := Submodule.mem_sup.mp p
    rw [← e]
    exact u.1.add w.1
  exact symmetrize_proj.map_id _ s

lemma harmonic_comp_symmetrize (h : G.IsSRGWith 99 14 1 2) :
    harmonicProjection G ∘ₗ symmetrize V = harmonicProjection G := by
  have t := congrArg dualMap (symmetrize_comp_harmonic h)
  rwa [dual_comp,harmonic_dual,symmetrize_dual] at t

def symCrossProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  crossProjection G ∘ₗ symmetrize V

lemma symCross_apply_symm (s : X.IsSymm) :
    symCrossProjection G X = E * X * F + F * X * E := by
  change crossProjection G (symmetrize V X) = _
  rw [symmetrize_proj.map_id X s,cross_apply,transpose_mul,transpose_mul,projF_transpose,
    projE_transpose,s.eq,← Matrix.mul_assoc F X E]

lemma symCross_proj (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.IsProj (mixed G) (symCrossProjection G) := by
  constructor
  · intro X
    exact cross_mem h _
  · intro X p
    change crossProjection G (symmetrize V X) = X
    rw [symmetrize_proj.map_id X p.1,(cross_proj h).map_id X p]

lemma symCross_twice (h : G.IsSRGWith 99 14 1 2) :
    symCrossProjection G ∘ₗ symCrossProjection G = symCrossProjection G :=
  LinearMap.ext fun X => (symCross_proj h).map_id _ ((symCross_proj h).map_mem X)

lemma symCross_dual : dualMap (symCrossProjection G) = symCrossProjection G := by
  refine dual_unique fun X Y => ?_
  have sX : (symmetrize V X).IsSymm := symmetrize_proj.map_mem X
  have sY : (symmetrize V Y).IsSymm := symmetrize_proj.map_mem Y
  have a : symCrossProjection G X = E * symmetrize V X * F + F * symmetrize V X * E := by
    change crossProjection G (symmetrize V X) = _
    rw [cross_apply,transpose_mul,transpose_mul,projF_transpose,projE_transpose,sX.eq,
      ← Matrix.mul_assoc F (symmetrize V X) E]
  have b : symCrossProjection G Y = E * symmetrize V Y * F + F * symmetrize V Y * E := by
    change crossProjection G (symmetrize V Y) = _
    rw [cross_apply,transpose_mul,transpose_mul,projF_transpose,projE_transpose,sY.eq,
      ← Matrix.mul_assoc F (symmetrize V Y) E]
  have c : symmetrize V (E * Y * F + F * Y * E) = E * symmetrize V Y * F + F * symmetrize V Y * E := by
    change (1/2 : ℚ) • ((E * Y * F + F * Y * E) + (E * Y * F + F * Y * E)ᵀ) =
      E * ((1/2 : ℚ) • (Y + Yᵀ)) * F + F * ((1/2 : ℚ) • (Y + Yᵀ)) * E
    rw [transpose_add,transpose_mul,transpose_mul,transpose_mul,transpose_mul,projE_transpose,
      projF_transpose,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc F Yᵀ E,
      ← Matrix.mul_assoc E Yᵀ F]
    module
  rw [a,b,entry_add,entry_right,entry_left,entry_right,entry_left,projE_transpose,projF_transpose,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← entry_add_right,dual_pair (symmetrize V),
    symmetrize_dual,c]

lemma harmonic_comp_symCross (h : G.IsSRGWith 99 14 1 2) :
    harmonicProjection G ∘ₗ symCrossProjection G = 0 := by
  apply LinearMap.ext
  intro X
  have sX : (symmetrize V X).IsSymm := symmetrize_proj.map_mem X
  have s : (symCrossProjection G X).IsSymm := ((symCross_proj h).map_mem X).1
  rw [LinearMap.comp_apply,harmonic_apply_symm s,LinearMap.zero_apply]
  have a : symCrossProjection G X = E * symmetrize V X * F + F * symmetrize V X * E := by
    change crossProjection G (symmetrize V X) = _
    rw [cross_apply,transpose_mul,transpose_mul,projF_transpose,projE_transpose,sX.eq,
      ← Matrix.mul_assoc F (symmetrize V X) E]
  rw [a]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,projF_mul_projE h,projE_mul_projF h,
    Matrix.mul_zero]
  rw [← Matrix.mul_assoc E F,projE_mul_projF h,Matrix.zero_mul,
    ← Matrix.mul_assoc F E,projF_mul_projE h,Matrix.zero_mul]
  simp

lemma symCross_comp_harmonic (h : G.IsSRGWith 99 14 1 2) :
    symCrossProjection G ∘ₗ harmonicProjection G = 0 := by
  have t := congrArg dualMap (harmonic_comp_symCross h)
  have z : dualMap (0 : Module.End ℚ (Matrix V V ℚ)) = 0 :=
    dual_unique fun _ _ => by simp [entryPair]
  rwa [dual_comp,harmonic_dual,symCross_dual,z] at t

lemma centered_sym_split (p : X ∈ centeredSym V) :
    harmonicProjection G X + symCrossProjection G X = X := by
  have s : X.IsSymm := p.1
  have r : X * J = 0 := by
    ext i j
    rw [loads_ones,show loads V X = 0 from p.2,Pi.zero_apply,Matrix.zero_apply]
  have l : J * X = 0 := by
    have t := congrArg transpose r
    rwa [transpose_mul,onesMatrix_transpose,s.eq,transpose_zero] at t
  have o1 : projOne V * X = 0 := by rw [projOne,Matrix.smul_mul,l,smul_zero]
  have o2 : X * projOne V = 0 := by rw [projOne,Matrix.mul_smul,r,smul_zero]
  have e : (E + F) * X * (E + F) = X := by
    have u : E + F = 1 - projOne V := by
      have q := projOne_add_projE_add_projF (G := G)
      calc
        E + F = (projOne V + E + F) - projOne V := by abel
        _ = 1 - projOne V := by rw [q]
    rw [u,Matrix.sub_mul,Matrix.one_mul,o1,sub_zero,Matrix.mul_sub,Matrix.mul_one,o2,sub_zero]
  rw [harmonic_apply_symm s,symCross_apply_symm s]
  calc
    E * X * E + F * X * F + (E * X * F + F * X * E) = (E + F) * X * (E + F) := by
      simp only [Matrix.add_mul,Matrix.mul_add]; abel
    _ = X := e

lemma harmonic_centered (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    harmonicProjection G X ∈ centeredSym V := by
  have p := (harmonic_proj h).map_mem X
  obtain ⟨U,u,W,w,e⟩ := Submodule.mem_sup.mp p
  rw [← e]
  refine ⟨u.1.add w.1,LinearMap.mem_ker.mpr ?_⟩
  have rU : U * J = 0 := by
    have a := (positive_iff_block.mp u).2
    have d := congrArg (fun M => M * J) a
    rw [Matrix.mul_assoc,adjMatrix_mul_ones h,Matrix.mul_smul,Matrix.smul_mul] at d
    ext i j
    have f := congrArg (fun M => M i j) d
    simp only [Matrix.smul_apply,smul_eq_mul] at f
    rw [Matrix.zero_apply]
    linarith
  have rW : W * J = 0 := by
    have a := (negative_iff_block.mp w).2
    have d := congrArg (fun M => M * J) a
    rw [Matrix.mul_assoc,adjMatrix_mul_ones h,Matrix.mul_smul,Matrix.smul_mul] at d
    ext i j
    have f := congrArg (fun M => M i j) d
    simp only [Matrix.smul_apply,smul_eq_mul] at f
    rw [Matrix.zero_apply]
    linarith
  funext i
  rw [← loads_ones _ i i,Matrix.add_mul,rU,rW,add_zero,Matrix.zero_apply,Pi.zero_apply]

lemma mixed_le_centeredSym (h : G.IsSRGWith 99 14 1 2) :
    mixed G ≤ centeredSym V := by
  intro X p
  refine ⟨p.1,LinearMap.mem_ker.mpr ?_⟩
  funext i
  rw [← loads_ones _ i i,shift_centered h p.2,Matrix.zero_apply,Pi.zero_apply]

lemma squareSpace_le_centeredSigns (h : G.IsSRGWith 99 14 1 2) :
    squareSpace G ≤ centeredSigns G :=
  fun _ p => ⟨p.1,(mixed_le_centeredSym h p.2).2⟩

lemma centered_signs_ker_harmonic (h : G.IsSRGWith 99 14 1 2) :
    centeredSigns G ⊓ LinearMap.ker (harmonicProjection G) = squareSpace G := by
  refine le_antisymm ?_ ?_
  · rintro X ⟨p,q⟩
    have c : X ∈ centeredSym V := ⟨(show Opposed G X from p.1).symm,p.2⟩
    have s := centered_sym_split (G := G) c
    rw [show harmonicProjection G X = 0 from q,zero_add] at s
    exact ⟨p.1,s ▸ (symCross_proj h).map_mem X⟩
  · intro X p
    refine ⟨squareSpace_le_centeredSigns h p,LinearMap.mem_ker.mpr ?_⟩
    rw [← (symCross_proj h).map_id X p.2]
    exact LinearMap.congr_fun (harmonic_comp_symCross h) X

lemma centered_signs_dim (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (centeredSigns G) = 1981 := by
  have sub_sum (X : Matrix V V ℚ) (p : Opposed G X) : ∑ i, loads V X i = 0 := by
    simp only [loads_apply]
    have t : (∑ i, ∑ j, X i j) = (X * J).trace := by
      simp only [Matrix.trace,diag_apply,Matrix.mul_apply,onesMatrix,Matrix.of_apply,mul_one]
    have z : (X * J).trace = 0 := by
      have s : J = (1 : Matrix V V ℚ) + A + nonedgeUnit G := by
        simp [nonedgeUnit]
      rw [s,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,Matrix.mul_one,
        show X.trace = 0 by simp [Matrix.trace,p.diag],vanishing_adj p.edge,zero_add,zero_add]
      have u := dual_orthogonal (nonedge_dual h)
        (Submodule.mem_sup_left (Submodule.mem_sup_left (show X ∈ signs G from p)))
      rwa [trace_mul_comm] at u
    rw [t,z]
  let φ : (V → ℚ) →ₗ[ℚ] ℚ :=
    { toFun f := ∑ i, f i
      map_add' f g := by simp [sum_add_distrib]
      map_smul' c f := by simp [← mul_sum] }
  let S1 : Submodule ℚ (V → ℚ) := LinearMap.ker φ
  have hS1 : Module.finrank ℚ S1 = 98 := by
    have r := LinearMap.finrank_range_add_finrank_ker φ
    have surj : LinearMap.range φ = ⊤ := by
      refine eq_top_iff.mpr fun q _ => ?_
      refine ⟨fun _ => q / 99,?_⟩
      change (∑ _ : V, q / 99) = q
      rw [sum_const,card_univ,h.card,nsmul_eq_mul]
      ring
    rw [surj,finrank_top,Module.finrank_self,Module.finrank_pi,h.card] at r
    change Module.finrank ℚ (LinearMap.ker φ) = 98
    omega
  have map_le : (signs G).map (loads V) ≤ S1 := by
    rintro _ ⟨X,p,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_sum X p)
  have map_ge : S1 ≤ (signs G).map (loads V) := by
    have r_half : LinearMap.range (halfLaplacian G) = S1 := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨f,rfl⟩
        rw [← slope_load h]
        refine LinearMap.mem_ker.mpr ?_
        change (∑ i, loads V (slope G f) i) = 0
        have a : (∑ i, loads V (slope G f) i) = (slope G f * J).trace := by
          simp only [loads_apply,Matrix.trace,diag_apply,Matrix.mul_apply,onesMatrix,
            Matrix.of_apply,mul_one]
        have sk := (slope_mem G f).1
        have neg : (slope G f * J).trace = -(slope G f * J).trace := by
          calc
            (slope G f * J).trace = ((slope G f * J)ᵀ).trace := (trace_transpose _).symm
            _ = (J * (slope G f)ᵀ).trace := by rw [transpose_mul,onesMatrix_transpose]
            _ = (J * -slope G f).trace := by rw [sk]
            _ = -(slope G f * J).trace := by rw [Matrix.mul_neg,trace_neg,trace_mul_comm]
        rw [a]
        linarith
      · intro f hf
        have s0 : ∑ i, f i = 0 := hf
        have f1 : projOne V *ᵥ f = 0 := by
          funext i
          simp only [projOne,onesMatrix,mulVec,dotProduct,Matrix.smul_apply,Matrix.of_apply,
            smul_eq_mul,mul_one,Pi.zero_apply]
          rw [← mul_sum,s0,mul_zero]
        let g : V → ℚ := (2/11 : ℚ) • (projE G *ᵥ f) + (1/9 : ℚ) • (projF G *ᵥ f)
        refine ⟨g,?_⟩
        have hE : halfLaplacian G (projE G *ᵥ f) = (11/2 : ℚ) • (projE G *ᵥ f) := by
          rw [halfLaplacian,mulVecLin_apply,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,
            mulVec_mulVec,adjMatrix_mul_projE h,Matrix.smul_mulVec]
          module
        have hF : halfLaplacian G (projF G *ᵥ f) = (9 : ℚ) • (projF G *ᵥ f) := by
          rw [halfLaplacian,mulVecLin_apply,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,
            mulVec_mulVec,adjMatrix_mul_projF h,Matrix.smul_mulVec]
          module
        have sum_id : projE G *ᵥ f + projF G *ᵥ f = f := by
          have q := congrArg (fun M => M *ᵥ f) (projOne_add_projE_add_projF (G := G))
          rw [add_mulVec,add_mulVec,one_mulVec,f1,zero_add] at q
          exact q
        simp only [g,map_add,map_smul,hE,hF,smul_smul]
        norm_num
        exact sum_id
    have lift_ge : S1 ≤ ((signs G).map (loads V)).map (rowInverse G).mulVecLin := by
      rw [← r_half]
      rintro _ ⟨f,rfl⟩
      rw [← load_potential h,LinearMap.comp_apply]
      refine ⟨loads V (potential G f),⟨potential G f,potential_signs h f,rfl⟩,?_⟩
      exact (liftLoad_apply h (potential_signs h f)).symm
    have dim_ge : 98 ≤ Module.finrank ℚ ↥((signs G).map (loads V)) := by
      have a := Submodule.finrank_mono lift_ge
      have b := ((signs G).map (loads V)).finrank_map_le (rowInverse G).mulVecLin
      rw [hS1] at a
      omega
    exact Submodule.eq_of_le_of_finrank_le map_le (by rw [hS1]; exact dim_ge) |>.ge
  have eq_map : (signs G).map (loads V) = S1 := le_antisymm map_le map_ge
  have rr := restrict_rank (signs G) (loads V)
  rw [eq_map,hS1,signs_dimension h] at rr
  unfold centeredSigns
  omega

end Conway99.Correspondence
