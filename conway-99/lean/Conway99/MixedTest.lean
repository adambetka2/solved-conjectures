module

public import Conway99.CubicResidual
public import Conway99.MixedForm
public import Conway99.NeighborModeSpace
public import Conway99.ZeroDiagonal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v i j z : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "ℓ" => loads V
local notation "E₀" => extendedSquares G ⊓ mixed G

def mixedRaw (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  (25 : ℚ) • LinearMap.id - shift G - (2 : ℚ) • sandwich G

def mixedClass (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X.IsSymm ∧ (∀ i, X i i = 0) ∧
    ∀ i, (G.adjMatrix ℚ * X) i i + (G.adjMatrix ℚ * X * G.adjMatrix ℚ) i i = 2 * loads V X i}
  add_mem' := by
    rintro X Y ⟨p,d,e⟩ ⟨q,f,g⟩
    refine ⟨p.add q,fun i => by rw [Matrix.add_apply,d,f,add_zero],fun i => ?_⟩
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Matrix.add_apply,map_add,Pi.add_apply]
    linarith only [e i,g i]
  zero_mem' := ⟨Matrix.isSymm_zero,fun _ => rfl,fun i => by simp⟩
  smul_mem' := by
    rintro c X ⟨p,d,e⟩
    refine ⟨p.smul c,fun i => by rw [Matrix.smul_apply,d,smul_zero],fun i => ?_⟩
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Matrix.smul_apply,map_smul,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,smul_eq_mul]
    linear_combination c * e i

def mixedEven (f : V → ℚ) : V → ℚ := fun i => (∑ j, f j) / 19602 - f i / 99

def mixedTilt (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ) : V → ℚ :=
  fun i => f i / 6 - (G.adjMatrix ℚ *ᵥ f) i / 72

def mixedLift (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ) : Matrix V V ℚ :=
  mixedRaw G (X + (diagonal (mixedTilt G (loads V X)) +
    endpoints V (mixedEven (loads V X + mixedTilt G (loads V X)))))

omit [DecidableEq V] in
lemma mixed_zero_iff : X ∈ zeroMixed G ↔ X ∈ mixed G ∧ ∀ i, X i i = 0 := by
  rw [zeroMixed,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ => ⟨fun e i => congrFun e i,fun e => funext e⟩

lemma mixed_raw_apply (Y : Matrix V V ℚ) : mixedRaw G Y =
    (24 : ℚ) • Y - (A * Y + Y * A) - (2 : ℚ) • (A * Y * A) := by
  change (25 : ℚ) • Y - (A * Y + Y * A + Y) - (2 : ℚ) • sandwich G Y = _
  rw [sandwich_apply]
  module

lemma mixed_raw_pair (X Y : Matrix V V ℚ) :
    entryPair (mixedRaw G X) Y = entryPair X (mixedRaw G Y) := by
  have s (X Y : Matrix V V ℚ) : entryPair (shift G X) Y = entryPair X (shift G Y) := by
    rw [dual_pair,shift_dual_map]
  have t (X Y : Matrix V V ℚ) : entryPair (sandwich G X) Y = entryPair X (sandwich G Y) := by
    rw [dual_pair,sandwich_dual]
  change entryPair ((25 : ℚ) • X - shift G X - (2 : ℚ) • sandwich G X) Y =
    entryPair X ((25 : ℚ) • Y - shift G Y - (2 : ℚ) • sandwich G Y)
  simp only [entry_sub,entry_sub_right,entry_smul,entry_smul_right,s,t]

lemma mixed_raw_symm (s : Y.IsSymm) : (mixedRaw G Y).IsSymm := by
  have a : (A * Y + Y * A)ᵀ = A * Y + Y * A := by
    rw [transpose_add,transpose_mul,transpose_mul,s.eq,TriangleForest.adjMatrix_transpose,add_comm]
  have b : (A * Y * A)ᵀ = A * Y * A := by
    rw [transpose_mul,transpose_mul,s.eq,TriangleForest.adjMatrix_transpose,Matrix.mul_assoc]
  rw [Matrix.IsSymm,mixed_raw_apply,transpose_sub,transpose_sub,transpose_smul,transpose_smul,
    s.eq,a,b]

lemma mixed_raw_mem (h : G.IsSRGWith 99 14 1 2) (s : Y.IsSymm) (l : ℓ Y = 0) :
    mixedRaw G Y ∈ mixed G := by
  refine ⟨mixed_raw_symm s,LinearMap.mem_ker.mpr ?_⟩
  have r : Y * J = 0 := by
    ext i j
    rw [loads_ones,l,Pi.zero_apply,Matrix.zero_apply]
  have t : J * Y = 0 := by
    have e := congrArg transpose r
    rwa [transpose_mul,onesMatrix_transpose,s.eq,transpose_zero] at e
  have a : A * (A * Y) = (12 : ℚ) • Y - A * Y := by
    rw [← Matrix.mul_assoc,adjMatrix_sq_rat h,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.smul_mul,t,smul_zero,add_zero]
  have b : Y * (A * A) = (12 : ℚ) • Y - Y * A := by
    rw [adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      Matrix.mul_smul,r,smul_zero,add_zero]
  have c : A * (A * (Y * A)) = (12 : ℚ) • (Y * A) - A * (Y * A) := by
    rw [← Matrix.mul_assoc A Y A,← Matrix.mul_assoc A (A * Y) A,a,Matrix.sub_mul,Matrix.smul_mul,
      Matrix.mul_assoc]
  rw [mixed_raw_apply,shift_apply]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_assoc,a,b,c]
  module

lemma mixed_raw_fixed (h : G.IsSRGWith 99 14 1 2) (p : W ∈ mixed G) :
    mixedRaw G W = (49 : ℚ) • W := by
  have e : A * W + W * A + W = 0 := p.2
  have r : W * J = 0 := shift_centered h p.2
  have b : W * (A * A) = (12 : ℚ) • W - W * A := by
    rw [adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      Matrix.mul_smul,r,smul_zero,add_zero]
  have a : A * W = -(W * A) - W := by
    calc
      _ = (A * W + W * A + W) - W * A - W := by abel
      _ = _ := by rw [e,zero_sub]
  have c : A * W * A = -(12 : ℚ) • W := by
    rw [a,Matrix.sub_mul,Matrix.neg_mul,Matrix.mul_assoc,b]
    module
  rw [mixed_raw_apply,c,a]
  module

lemma mixed_adj_endpoints (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) (i j : V) :
    (A * endpoints V f) i j = (A *ᵥ f) i + 14 * f j := by
  rw [Matrix.mul_apply,← degree_sum h i,sum_mul]
  change (∑ k, A i k * (f k + f j)) = (∑ k, A i k * f k) + _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ => mul_add _ _ _

omit [Fintype V] [DecidableEq V] in
lemma mixed_endpoints_symm (f : V → ℚ) : (endpoints V f).IsSymm := by
  ext i j
  exact add_comm (f j) (f i)

lemma mixed_endpoints_adj (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) (i j : V) :
    (endpoints V f * A) i j = 14 * f i + (A *ᵥ f) j := by
  rw [← symm_adj (mixed_endpoints_symm f),mixed_adj_endpoints h,add_comm]

lemma mixed_raw_endpoints (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    mixedRaw G (endpoints V f) = endpoints V ((10 : ℚ) • f - (29 : ℚ) • (A *ᵥ f)) := by
  have t (i j : V) : (A * endpoints V f * A) i j = 14 * (A *ᵥ f) i + 14 * (A *ᵥ f) j := by
    have e : A * endpoints V f = (Matrix.of fun i j => (A *ᵥ f) i + 14 * f j : Matrix V V ℚ) :=
      Matrix.ext fun i j => mixed_adj_endpoints h f i j
    have r : ∑ k, A k j = 14 :=
      (sum_congr rfl fun k _ => adj_flip_rat k j).trans (degree_sum h j)
    have s : ∑ k, f k * A k j = (A *ᵥ f) j :=
      sum_congr rfl fun k _ => by rw [adj_flip_rat k j,mul_comm]
    rw [e,Matrix.mul_apply]
    simp only [Matrix.of_apply,add_mul,sum_add_distrib,← mul_sum,r,mul_assoc,s]
    ring
  ext i j
  rw [mixed_raw_apply,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.add_apply,mixed_adj_endpoints h,mixed_endpoints_adj h,t]
  change (24 : ℚ) * (f i + f j) - _ - 2 * _ =
    (10 * f i - 29 * (A *ᵥ f) i) + (10 * f j - 29 * (A *ᵥ f) j)
  ring

lemma mixed_raw_diagonal (f : V → ℚ) (i : V) :
    mixedRaw G (diagonal f) i i = 24 * f i - 2 * (A *ᵥ f) i := by
  have o : A i i = 0 := by simp
  rw [mixed_raw_apply,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.add_apply,mul_diagonal,diagonal_mul,path_corner,diagonal_apply_eq,o,smul_eq_mul,
    smul_eq_mul]
  ring

lemma mixed_sum_adj (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    ∑ i, (A *ᵥ f) i = 14 * ∑ i, f i := by
  change (∑ i, ∑ k, A i k * f k) = _
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_mul,← degree_sum h k]
  exact congrArg (· * f k) (sum_congr rfl fun i _ => adj_flip_rat i k)

lemma mixed_adj_twice (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) (i : V) :
    (A *ᵥ (A *ᵥ f)) i = 12 * f i - (A *ᵥ f) i + 2 * ∑ j, f j := by
  rw [mulVec_mulVec,adjMatrix_sq_rat h,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
  change 12 * f i - (A *ᵥ f) i + 2 * (∑ j, 1 * f j) = _
  simp only [one_mul]

omit [DecidableEq V] in
lemma mixed_even_load (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) (i : V) :
    ℓ (endpoints V (mixedEven f)) i = -f i := by
  rw [loads_apply]
  change (∑ j, (mixedEven f i + mixedEven f j)) = _
  simp only [mixedEven,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,h.card,nsmul_eq_mul,
    ← sum_div]
  norm_num
  ring

lemma mixed_adj_even (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) (i : V) :
    (A *ᵥ mixedEven f) i = 7/9801 * (∑ j, f j) - (A *ᵥ f) i / 99 := by
  change (∑ k, A i k * ((∑ j, f j) / 19602 - f k / 99)) = _ - (∑ k, A i k * f k) / 99
  have e (k : V) : A i k * ((∑ j, f j) / 19602 - f k / 99) =
      A i k * ((∑ j, f j) / 19602) - A i k * f k / 99 := by ring
  simp only [e,sum_sub_distrib,← sum_mul,← sum_div,degree_sum h]
  ring

lemma mixed_tilt_sum (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    ∑ i, mixedTilt G f i = -(1/36) * ∑ i, f i := by
  simp only [mixedTilt,sum_sub_distrib,← sum_div,mixed_sum_adj h]
  ring

lemma mixed_tilt_adj (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) (i : V) :
    (A *ᵥ mixedTilt G f) i = 13/72 * (A *ᵥ f) i - f i / 6 - (∑ j, f j) / 36 := by
  have e : mixedTilt G f = (1/6 : ℚ) • f - (1/72 : ℚ) • (A *ᵥ f) := by
    funext i
    change f i / 6 - (A *ᵥ f) i / 72 = 1/6 * f i - 1/72 * (A *ᵥ f) i
    ring
  rw [e,mulVec_sub,mulVec_smul,mulVec_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    mixed_adj_twice h,smul_eq_mul,smul_eq_mul]
  ring

lemma mixed_raw_load (p : X ∈ mixedClass G) (i : V) : mixedRaw G X i i = -4 * ℓ X i := by
  obtain ⟨s,d,e⟩ := p
  rw [mixed_raw_apply,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.add_apply,← symm_adj s,d,smul_eq_mul,smul_eq_mul]
  linear_combination -2 * e i

lemma mixed_lift_split (X : Matrix V V ℚ) : mixedLift G X = mixedRaw G X +
    (mixedRaw G (diagonal (mixedTilt G (ℓ X))) +
      mixedRaw G (endpoints V (mixedEven (ℓ X + mixedTilt G (ℓ X))))) := by
  rw [mixedLift,map_add,map_add]

lemma mixed_lift_zero (h : G.IsSRGWith 99 14 1 2) (p : X ∈ mixedClass G) :
    mixedLift G X ∈ zeroMixed G := by
  refine mixed_zero_iff.mpr ⟨mixed_raw_mem h (p.1.add ((isSymm_diagonal _).add
    (mixed_endpoints_symm _))) ?_,fun i => ?_⟩
  · funext i
    rw [map_add,map_add,diagonal_loads,Pi.add_apply,Pi.add_apply,mixed_even_load h,
      Pi.add_apply,Pi.zero_apply]
    ring
  rw [mixed_lift_split,Matrix.add_apply,Matrix.add_apply,mixed_raw_load p,mixed_raw_diagonal,
    mixed_raw_endpoints h]
  change _ + (_ + ((10 * _ - 29 * (A *ᵥ _) i) + (10 * _ - 29 * (A *ᵥ _) i))) = _
  rw [mixed_adj_even h,mulVec_add,Pi.add_apply,mixed_tilt_adj h,mixedEven]
  simp only [Pi.add_apply,sum_add_distrib,mixed_tilt_sum h]
  rw [mixedTilt]
  ring

lemma mixed_lift_pair (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) (p : W ∈ zeroMixed G) :
    entryPair (mixedLift G X) W = 49 * entryPair X W := by
  obtain ⟨m,d⟩ := mixed_zero_iff.mp p
  have l : ℓ W = 0 := by
    funext i
    rw [← loads_ones W i i,shift_centered h m.2,Matrix.zero_apply,Pi.zero_apply]
  rw [mixedLift,mixed_raw_pair,mixed_raw_fixed h m,entry_smul_right,entry_add,entry_add,
    entry_comm (diagonal _),pair_diagonal,endpoint_loads _ m.1,l,dotProduct_zero]
  simp only [d,zero_mul,mul_zero,sum_const_zero,add_zero]

lemma mixed_lift_form (h : G.IsSRGWith 99 14 1 2) (p : X ∈ mixedClass G) (Y : Matrix V V ℚ) :
    entryPair X (mixedLift G Y) = mixedForm G X Y := by
  have a : mixedImage G Y = mixedRaw G Y + endpoints V (loadForm G *ᵥ ℓ Y) := rfl
  rw [mixedForm,a,mixed_lift_split,entry_add_right,entry_add_right,entry_add_right,
    ← mixed_raw_pair X (diagonal _),pair_diagonal,mixed_raw_endpoints h,
    entry_comm X (endpoints V _),entry_comm X (endpoints V _),endpoint_loads _ p.1,
    endpoint_loads _ p.1]
  congr 1
  simp only [dotProduct,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mixed_raw_load p,mixed_load_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    mixed_adj_even h,mulVec_add,Pi.add_apply,mixed_tilt_adj h]
  simp only [mixedEven,Pi.add_apply,sum_add_distrib,mixed_tilt_sum h,smul_eq_mul]
  rw [mixedTilt]
  ring

lemma mixed_form_off (h : G.IsSRGWith 99 14 1 2) (p : X ∈ mixedClass G) (q : Y ∈ mixedClass G)
    (o : ∀ W ∈ zeroMixed G, entryPair Y W = 0) : mixedForm G X Y = 0 := by
  have m := mixed_lift_zero h q
  have e := mixed_lift_pair h Y m
  rw [o _ m,mul_zero] at e
  rw [← mixed_lift_form h p,entry_zero e,entry_comm]
  simp [entryPair]

lemma mixed_lift_square (h : G.IsSRGWith 99 14 1 2) (p : X ∈ mixedClass G)
    (q : Y ∈ mixedClass G) : entryPair (mixedLift G X) (mixedLift G Y) = 49 * mixedForm G X Y := by
  rw [mixed_lift_pair h X (mixed_lift_zero h q),mixed_lift_form h p]

lemma mixed_form_comm (h : G.IsSRGWith 99 14 1 2) (p : X ∈ mixedClass G)
    (q : Y ∈ mixedClass G) : mixedForm G X Y = mixedForm G Y X := by
  have a := mixed_lift_square h p q
  rw [entry_comm,mixed_lift_square h q p] at a
  linarith only [a]

def mixedSide (S : Submodule ℚ (Matrix V V ℚ)) : Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | ∀ W ∈ S, entryPair X W = 0}
  add_mem' p q W m := by rw [entry_add,p W m,q W m,add_zero]
  zero_mem' W _ := by simp [entryPair]
  smul_mem' c X p W m := by rw [entry_smul,p W m,mul_zero]

lemma mixed_common_two (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (i : V) :
    A i x * A i y = (if u = i then 1 else 0) + if v = i then 1 else 0 := by
  have m : i ∈ Diagonal.common G x y ↔ i = u ∨ i = v := by
    rw [w.parents h,mem_insert,mem_singleton]
  rw [Diagonal.mem_common] at m
  rw [adj_flip_rat i x,adj_flip_rat i y,_root_.SimpleGraph.adjMatrix_apply,
    _root_.SimpleGraph.adjMatrix_apply]
  have n := w.2.1
  by_cases a : u = i
  · subst a
    simp [n.symm,w.2.2.1,w.2.2.2.1.symm]
  by_cases b : v = i
  · subst b
    simp [n,w.2.2.2.2.1,w.2.2.2.2.2.symm]
  have t : ¬ (G.Adj x i ∧ G.Adj y i) := fun e =>
    (m.mp e).elim (fun e => a e.symm) fun e => b e.symm
  by_cases c : G.Adj x i
  · have d : ¬ G.Adj y i := fun e => t ⟨c,e⟩
    simp [a,b,d]
  · simp [a,b,c]

lemma mixed_common_one (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) (k : V) : A k i * A k j = if z = k then 1 else 0 := by
  rw [adj_flip_rat k i,adj_flip_rat k j,_root_.SimpleGraph.adjMatrix_apply,
    _root_.SimpleGraph.adjMatrix_apply]
  by_cases a : z = k
  · subst k
    simp [iz,jz]
  by_cases c : G.Adj i k
  · have d : ¬ G.Adj j k := fun e => a (Diagonal.unique h ij iz jz c e)
    simp [a,d]
  · simp [a,c]

lemma mixed_single_diag (i j k : V) : (A * Matrix.single i j (1 : ℚ)) k k =
    if j = k then A k i else 0 := by
  have t := product_single (A) 1 i j k k
  rw [Matrix.mul_one] at t
  rw [t,Matrix.one_apply]
  split <;> simp

lemma mixed_single_loads (i j k : V) : ℓ (Matrix.single i j (1 : ℚ)) k =
    if i = k then 1 else 0 := by
  rw [loads_apply]
  by_cases e : i = k
  · subst k; simp [Matrix.single_apply]
  · simp [e]

omit [Fintype V] in
lemma mixed_single_zero (n : i ≠ j) (k : V) : Matrix.single i j (1 : ℚ) k k = 0 := by
  rw [Matrix.single_apply]
  exact ite_eq_right fun e => n (e.1.trans e.2.symm)

lemma mixed_square_class (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    squareMark x u y v ∈ mixedClass G := by
  refine ⟨square_mark_symm x u y v,fun k => ?_,fun k => ?_⟩
  · simp only [squareMark,Matrix.add_apply,mixed_single_zero w.1,mixed_single_zero w.1.symm,
      mixed_single_zero w.2.1,mixed_single_zero w.2.1.symm,add_zero]
  have z {i j : V} (n : ¬ G.Adj i j) (k : V) : (if j = k then A k i else 0) = 0 := by
    split
    · next e =>
      subst k
      rw [_root_.SimpleGraph.adjMatrix_apply]
      exact ite_eq_right fun e => n e.symm
    · rfl
  have xy := w.missing h
  have uv := w.rot.missing h
  have a := mixed_common_two h w k
  have b := mixed_common_two h w.rot k
  simp only [squareMark,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,mixed_single_diag,
    product_single,map_add,Pi.add_apply,mixed_single_loads,z xy,z uv,z fun e => xy e.symm,
    z fun e => uv e.symm,adj_flip_rat _ k]
  linear_combination 2 * a + 2 * b

lemma mixed_face_class (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) : faceMark i j z ∈ mixedClass G := by
  refine ⟨face_mark_symm i j z,fun k => ?_,fun k => ?_⟩
  · simp only [faceMark,Matrix.add_apply,mixed_single_zero ij.ne,mixed_single_zero ij.ne.symm,
      mixed_single_zero iz.ne,mixed_single_zero iz.ne.symm,mixed_single_zero jz.ne,
      mixed_single_zero jz.ne.symm,add_zero]
  have z {i j : V} (n : G.Adj i j) (k : V) : (if j = k then A k i else 0) =
      if j = k then 1 else 0 := by
    split
    · next e =>
      subst k
      rw [_root_.SimpleGraph.adjMatrix_apply]
      exact ite_eq_left n.symm
    · rfl
  have a := mixed_common_one h ij iz jz k
  have b := mixed_common_one h iz ij jz.symm k
  have c := mixed_common_one h jz ij.symm iz.symm k
  simp only [faceMark,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,mixed_single_diag,
    product_single,map_add,Pi.add_apply,mixed_single_loads,z ij,z iz,z jz,z ij.symm,z iz.symm,
    z jz.symm,adj_flip_rat _ k]
  linear_combination 2 * a + 2 * b + 2 * c

lemma mixed_corner_sum (h : G.IsSRGWith 99 14 1 2) (x i : V) :
    ∑ j, A x i * A x j * A i j = A x i := by
  by_cases e : G.Adj x i
  · obtain ⟨r,a,b⟩ := Diagonal.triangle h e
    have o : A x i = 1 := by simp [e]
    rw [o]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (apex_sum h e a b fun _ => 1)
    rw [adj_flip_rat j x,adj_flip_rat j i]
    ring
  · have o : A x i = 0 := by simp [e]
    simp only [o,zero_mul,sum_const_zero]

lemma mixed_tip_faces (h : G.IsSRGWith 99 14 1 2) (x : V) : tipMark G x =
    (1/2 : ℚ) • ∑ i, ∑ j, (A x i * A x j * A i j) • faceMark x i j := by
  ext p q
  have c (i j : V) : A x i * A x j * A i j = A x j * A x i * A j i := by
    rw [adj_flip_rat i j]; ring
  have a (i : V) : ∑ j, A x j * A x i * A j i = A x i :=
    (sum_congr rfl fun j _ => c j i).trans (mixed_corner_sum h x i)
  have s1 : ∑ i, ∑ j, A x i * A x j * A i j * Matrix.single x i (1 : ℚ) p q =
      if x = p then A x q else 0 := by
    simp only [Matrix.single_apply,ite_and,mul_ite,mul_one,mul_zero]
    split
    · rw [sum_comm]
      simp only [sum_ite_eq',mem_univ,ite_true,mixed_corner_sum h]
    · simp only [sum_const_zero]
  have s2 : ∑ i, ∑ j, A x i * A x j * A i j * Matrix.single i x (1 : ℚ) p q =
      if x = q then A x p else 0 := by
    simp only [Matrix.single_apply,and_comm (b := x = q),ite_and,mul_ite,mul_one,mul_zero]
    split
    · rw [sum_comm]
      simp only [sum_ite_eq',mem_univ,ite_true,mixed_corner_sum h]
    · simp only [sum_const_zero]
  have s3 : ∑ i, ∑ j, A x i * A x j * A i j * Matrix.single x j (1 : ℚ) p q =
      if x = p then A x q else 0 := by
    simp only [Matrix.single_apply,ite_and,mul_ite,mul_one,mul_zero]
    split
    · simp only [sum_ite_eq',mem_univ,ite_true,a]
    · simp only [sum_const_zero]
  have s4 : ∑ i, ∑ j, A x i * A x j * A i j * Matrix.single j x (1 : ℚ) p q =
      if x = q then A x p else 0 := by
    simp only [Matrix.single_apply,and_comm (b := x = q),ite_and,mul_ite,mul_one,mul_zero]
    split
    · simp only [sum_ite_eq',mem_univ,ite_true,a]
    · simp only [sum_const_zero]
  have s5 : ∑ i, ∑ j, A x i * A x j * A i j * Matrix.single i j (1 : ℚ) p q =
      A x p * A x q * A p q := by
    simp only [Matrix.single_apply,ite_and,mul_ite,mul_one,mul_zero]
    rw [sum_eq_single p (fun i _ n => sum_eq_zero fun j _ => ite_eq_right n) (by simp)]
    simp only [ite_true,sum_ite_eq',mem_univ]
  have s6 : ∑ i, ∑ j, A x i * A x j * A i j * Matrix.single j i (1 : ℚ) p q =
      A x p * A x q * A p q := by
    rw [← s5,sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [c]
  rw [Matrix.smul_apply,Matrix.sum_apply]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,faceMark,Matrix.add_apply,mul_add,
    sum_add_distrib,s1,s2,s3,s4,s5,s6]
  change A p q * ((if p = x then 1 else 0) + (if q = x then 1 else 0) + A x p * A x q) = _
  have e : A p q * (if p = x then 1 else 0) = if x = p then A x q else 0 := by
    by_cases t : x = p
    · subst p; simp only [ite_true,mul_one]
    · rw [ite_eq_right t,ite_eq_right (Ne.symm t),mul_zero]
  have f : A p q * (if q = x then 1 else 0) = if x = q then A x p else 0 := by
    by_cases t : x = q
    · subst q; rw [ite_eq_left rfl,ite_eq_left rfl,mul_one,adj_flip_rat p x]
    · rw [ite_eq_right t,ite_eq_right (Ne.symm t),mul_zero]
  linear_combination e + f

lemma mixed_tip_mem (h : G.IsSRGWith 99 14 1 2) (x : V) {S : Submodule ℚ (Matrix V V ℚ)}
    (s : ∀ i j, G.Adj x i → G.Adj x j → G.Adj i j → faceMark x i j ∈ S) : tipMark G x ∈ S := by
  rw [mixed_tip_faces h]
  refine S.smul_mem _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)
  by_cases a : G.Adj x i
  · by_cases b : G.Adj x j
    · by_cases c : G.Adj i j
      · exact S.smul_mem _ (s i j a b c)
      · simp [c]
    · simp [b]
  · simp [a]

lemma mixed_tip_class (h : G.IsSRGWith 99 14 1 2) (x : V) : tipMark G x ∈ mixedClass G :=
  mixed_tip_mem h x fun _ _ a b c => mixed_face_class h a b c

lemma mixed_square_side (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    squareMark x u y v ∈ mixedSide (E₀) := by
  intro W m
  obtain ⟨s,-,-,q⟩ := neighborMode_extended h m
  simp only [squareMark,entry_add,entry_single]
  rw [s.apply x y,s.apply u v,q w]
  ring

lemma mixed_face_side (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) : faceMark i j z ∈ mixedSide (E₀) := by
  intro W m
  have s := (neighborMode_extended h m).1
  have t := pairCut_extended_triangle h m ij iz jz
  simp only [faceMark,entry_add,entry_single]
  rw [s.apply i j,s.apply j z,s.apply i z]
  rw [s.apply i z] at t
  linear_combination 2 * t

lemma mixed_tip_side (h : G.IsSRGWith 99 14 1 2) (x : V) : tipMark G x ∈ mixedSide (E₀) :=
  mixed_tip_mem h x fun _ _ a b c => mixed_face_side h a b c

lemma mixed_side_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ ↥(zeroMixed G ⊓ mixedSide (E₀)) + Module.finrank ℚ (squareSpace G) ≤
      1914 := by
  have d : (zeroMixed G ⊓ mixedSide (E₀)) ⊓ (E₀) = ⊥ :=
    bot_unique fun X p => (Submodule.mem_bot ℚ).mpr (entry_zero (p.1.2 X p.2))
  have l : (zeroMixed G ⊓ mixedSide (E₀)) ⊔ (E₀) ≤ zeroMixed G :=
    sup_le inf_le_left fun X p => mixed_zero_iff.mpr ⟨p.2,(neighborMode_extended h p).2.1⟩
  have a := Submodule.finrank_sup_add_finrank_inf_eq (zeroMixed G ⊓ mixedSide (E₀)) (E₀)
  rw [d,finrank_bot,neighborMode_extended_rank h] at a
  have b := (Submodule.finrank_mono l).trans (zero_mixed_rank h)
  omega

def mixedBeam (X : Matrix V V ℚ) : Module.End ℚ (Matrix V V ℚ) where
  toFun Y := entryPair X Y • X
  map_add' Y W := by rw [entry_add_right,add_smul]
  map_smul' c Y := by rw [entry_smul_right,mul_smul]; rfl

omit [DecidableEq V] in
lemma mixed_beam_apply (X Y : Matrix V V ℚ) : mixedBeam X Y = entryPair X Y • X := rfl

lemma mixed_beam_trace (X : Matrix V V ℚ) :
    LinearMap.trace ℚ _ (mixedBeam X) = entryPair X X := by
  rw [trace_entries]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mixed_beam_apply,entry_comm,entry_single,Matrix.smul_apply,smul_eq_mul]

lemma mixed_beam_pair (X Y : Matrix V V ℚ) :
    LinearMap.trace ℚ _ (mixedBeam X ∘ₗ mixedBeam Y) = entryPair X Y ^ 2 := by
  rw [trace_entries,pow_two]
  change _ = entryPair X Y * ∑ i, ∑ j, X i j * Y i j
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [LinearMap.comp_apply,mixed_beam_apply Y,entry_comm Y,entry_single,map_smul,mixed_beam_apply,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

omit [DecidableEq V] in
lemma mixed_entry_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix V V ℚ) (Y : Matrix V V ℚ) :
    entryPair (∑ i ∈ s, f i) Y = ∑ i ∈ s, entryPair (f i) Y :=
  map_sum (AddMonoidHom.mk' (fun X => entryPair X Y) fun X W => entry_add X W Y) f s

noncomputable def traceDelta (K : Module.End ℚ (Matrix V V ℚ)) (z : ℚ) : ℚ :=
  z * LinearMap.trace ℚ _ (K ∘ₗ K ∘ₗ K) - LinearMap.trace ℚ _ (K ∘ₗ K)

noncomputable def traceFourth (K : Module.End ℚ (Matrix V V ℚ)) : ℚ :=
  LinearMap.trace ℚ _ (K ∘ₗ K ∘ₗ K ∘ₗ K)

noncomputable def traceGain (K : Module.End ℚ (Matrix V V ℚ)) (z r : ℚ) : ℚ :=
  2 * r * traceDelta K z - r^2 * traceFourth K

noncomputable def frameRemainder (S : Submodule ℚ (Matrix V V ℚ)) (K : Module.End ℚ (Matrix V V ℚ))
    (z r : ℚ) : Module.End ℚ (Matrix V V ℚ) :=
  (exists_orth_proj S).choose - z • K + r • (K ∘ₗ K)

noncomputable def frameCredit (S : Submodule ℚ (Matrix V V ℚ)) (K : Module.End ℚ (Matrix V V ℚ))
    (z r : ℚ) : ℚ :=
  traceGain K z r + entryNorm (frameRemainder S K z r)

abbrev markSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  zeroMixed G ⊓ mixedSide (extendedSquares G ⊓ mixed G)

lemma frame_credit_zero (S : Submodule ℚ (Matrix V V ℚ)) (K : Module.End ℚ (Matrix V V ℚ))
    (z : ℚ) : 0 ≤ frameCredit S K z 0 := by
  simpa [frameCredit,traceGain] using entryNorm_nonneg (frameRemainder S K z 0)

theorem frame_fit {S : Submodule ℚ (Matrix V V ℚ)} {K : Module.End ℚ (Matrix V V ℚ)}
    (d : dualMap K = K) (l : LinearMap.range K ≤ S) (z r : ℚ) :
    2 * z * LinearMap.trace ℚ _ K - z^2 * LinearMap.trace ℚ _ (K ∘ₗ K) +
      frameCredit S K z r = Module.finrank ℚ S := by
  let P := (exists_orth_proj S).choose
  have p : LinearMap.IsProj S P := (exists_orth_proj S).choose_spec.1
  have a : dualMap P = P := (exists_orth_proj S).choose_spec.2
  have pp : P ∘ₗ P = P := LinearMap.ext fun X => p.map_id _ (p.map_mem X)
  have pk : P ∘ₗ K = K := LinearMap.ext fun X => p.map_id _ (l ⟨X,rfl⟩)
  have kp : K ∘ₗ P = K := by
    have e := congrArg dualMap pk
    rwa [dual_comp,a,d] at e
  have pkk : P ∘ₗ K ∘ₗ K = K ∘ₗ K := by rw [← LinearMap.comp_assoc,pk]
  unfold frameCredit traceGain traceDelta traceFourth
  rw [frameRemainder,norm_trace]
  change _ + (_ + LinearMap.trace ℚ _ (dualMap (P - z • K + r • (K ∘ₗ K)) ∘ₗ
    (P - z • K + r • (K ∘ₗ K)))) = _
  simp only [dual_add,dual_sub,dual_smul,dual_comp,d,a,LinearMap.add_comp,LinearMap.comp_add,
    LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.smul_comp,LinearMap.comp_smul,
    LinearMap.comp_assoc,pp,pk,kp,pkk,map_add,map_sub,map_smul,smul_eq_mul,p.trace]
  ring

def mixedFrame {ι : Type*} [Fintype ι] (n : ι → Matrix V V ℚ) (c : ι → ℚ) :
    Module.End ℚ (Matrix V V ℚ) :=
  ∑ i, c i • mixedBeam (n i)

lemma mixed_frame_dual {ι : Type*} [Fintype ι] (n : ι → Matrix V V ℚ) (c : ι → ℚ) :
    dualMap (mixedFrame n c) = mixedFrame n c := by
  refine dual_unique fun X Y => ?_
  simp only [mixedFrame,LinearMap.sum_apply,LinearMap.smul_apply,mixed_beam_apply]
  rw [mixed_entry_sum,entry_comm X,mixed_entry_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [entry_smul,entry_smul,entry_smul,entry_smul]
  ring

theorem mixed_gram_residual {ι : Type*} [Fintype ι] (n : ι → Matrix V V ℚ) (c : ι → ℚ)
    {S : Submodule ℚ (Matrix V V ℚ)} (s : ∀ i, n i ∈ S) (z r : ℚ) :
    2 * z * (∑ i, c i * entryPair (n i) (n i)) -
      z^2 * (∑ i, ∑ j, c i * c j * entryPair (n i) (n j) ^ 2) +
      frameCredit S (mixedFrame n c) z r ≤ Module.finrank ℚ S := by
  let K : Module.End ℚ (Matrix V V ℚ) := ∑ i, c i • mixedBeam (n i)
  have k (X : Matrix V V ℚ) : K X = ∑ i, c i • entryPair (n i) X • n i := by
    simp only [K,LinearMap.sum_apply,LinearMap.smul_apply,mixed_beam_apply]
  have d : dualMap K = K := mixed_frame_dual n c
  have ran : LinearMap.range K ≤ S := by
    rintro _ ⟨X,rfl⟩
    rw [k]
    exact Submodule.sum_mem _ fun i _ => S.smul_mem _ (S.smul_mem _ (s i))
  have t : LinearMap.trace ℚ _ K = ∑ i, c i * entryPair (n i) (n i) := by
    simp only [K,map_sum,map_smul,mixed_beam_trace,smul_eq_mul]
  have u : LinearMap.trace ℚ _ (K ∘ₗ K) = ∑ i, ∑ j, c i * c j * entryPair (n i) (n j) ^ 2 := by
    have e : K ∘ₗ K = ∑ i, ∑ j, (c i * c j) • (mixedBeam (n i) ∘ₗ mixedBeam (n j)) := by
      apply LinearMap.ext
      intro X
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]
      rw [k X,map_sum,sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [k]
      refine sum_congr rfl fun i _ => ?_
      rw [mixed_beam_apply,mixed_beam_apply,entry_smul_right (c j),mul_smul,mul_smul]
    simp only [e,map_sum,map_smul,mixed_beam_pair,smul_eq_mul]
  rw [← t,← u]
  exact (frame_fit d ran z r).le

theorem mixed_gram {ι : Type*} [Fintype ι] (n : ι → Matrix V V ℚ) (c : ι → ℚ)
    {S : Submodule ℚ (Matrix V V ℚ)} (s : ∀ i, n i ∈ S) (z : ℚ) :
    2 * z * (∑ i, c i * entryPair (n i) (n i)) -
      z^2 * (∑ i, ∑ j, c i * c j * entryPair (n i) (n j) ^ 2) ≤ Module.finrank ℚ S := by
  exact (le_add_of_nonneg_right (frame_credit_zero _ _ _)).trans (mixed_gram_residual n c s z 0)

theorem mixed_family_residual (h : G.IsSRGWith 99 14 1 2) {ι : Type*} [Fintype ι] (X : ι → Matrix V V ℚ)
    (c : ι → ℚ) (p : ∀ i, X i ∈ mixedClass G) (q : ∀ i, X i ∈ mixedSide (E₀)) (y r : ℚ) :
    2 * y * (∑ i, c i * mixedForm G (X i) (X i)) -
      y^2 * (∑ i, ∑ j, c i * c j * mixedForm G (X i) (X j) ^ 2) +
      frameCredit (markSpace G) (mixedFrame (fun i => mixedLift G (X i)) c) (y/49) r ≤
        1914 - Module.finrank ℚ (squareSpace G) := by
  have t := mixed_gram_residual (fun i => mixedLift G (X i)) c (S := zeroMixed G ⊓ mixedSide (E₀))
    (fun i => ⟨mixed_lift_zero h (p i),fun W m => by
      rw [mixed_lift_pair h _ (mixed_zero_iff.mpr ⟨m.2,(neighborMode_extended h m).2.1⟩),q i W m,
        mul_zero]⟩) (y / 49) r
  have r : (Module.finrank ℚ ↥(zeroMixed G ⊓ mixedSide (E₀)) : ℚ) +
      Module.finrank ℚ (squareSpace G) ≤ 1914 := by exact_mod_cast mixed_side_rank h
  have a : ∑ i, c i * entryPair (mixedLift G (X i)) (mixedLift G (X i)) =
      49 * ∑ i, c i * mixedForm G (X i) (X i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [mixed_lift_square h (p i) (p i)]; ring
  have b : ∑ i, ∑ j, c i * c j * entryPair (mixedLift G (X i)) (mixedLift G (X j)) ^ 2 =
      49^2 * ∑ i, ∑ j, c i * c j * mixedForm G (X i) (X j) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [mixed_lift_square h (p i) (p j)]; ring
  rw [a,b] at t
  linarith only [t,r]

theorem mixed_family (h : G.IsSRGWith 99 14 1 2) {ι : Type*} [Fintype ι] (X : ι → Matrix V V ℚ)
    (c : ι → ℚ) (p : ∀ i, X i ∈ mixedClass G) (q : ∀ i, X i ∈ mixedSide (E₀)) (y : ℚ) :
    2 * y * (∑ i, c i * mixedForm G (X i) (X i)) -
      y^2 * (∑ i, ∑ j, c i * c j * mixedForm G (X i) (X j) ^ 2) ≤
        1914 - Module.finrank ℚ (squareSpace G) := by
  exact (le_add_of_nonneg_right (frame_credit_zero _ _ _)).trans (mixed_family_residual h X c p q y 0)

abbrev MixedFace (G : _root_.SimpleGraph V) :=
  {q : V × V × V // G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2}

omit [DecidableEq V] in
lemma mixed_face_sum (F : V → V → V → ℚ) :
    triangleSum G F = ∑ q : MixedFace G, F q.1.1 q.1.2.1 q.1.2.2 := by
  have t : triangleSum G F = ∑ q : V × V × V,
      if G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2 then F q.1 q.2.1 q.2.2 else 0 := by
    simp only [triangleSum,Fintype.sum_prod_type]
  rw [t,← sum_filter]
  exact Finset.sum_subtype _ (by simp) fun q : V × V × V => F q.1 q.2.1 q.2.2

noncomputable def markFrame (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (a b : ℚ) :
    Module.End ℚ (Matrix V V ℚ) :=
  let S (w : Walk G) : Matrix V V ℚ := squareMark w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2
  let F (t : MixedFace G) : Matrix V V ℚ := faceMark t.1.1 t.1.2.1 t.1.2.2
  let X : Walk G ⊕ (MixedFace G ⊕ V) → Matrix V V ℚ := Sum.elim S (Sum.elim F (tipMark G))
  let c : Walk G ⊕ (MixedFace G ⊕ V) → ℚ :=
    Sum.elim (fun _ => 1/32) (Sum.elim (fun _ => a/6) fun _ => b)
  mixedFrame (fun i => mixedLift G (X i)) c

theorem mixed_residual (h : G.IsSRGWith 99 14 1 2) (a b y r : ℚ) :
    2 * y * (aroundSum G (fun x u z v =>
            mixedForm G (squareMark x u z v) (squareMark x u z v)) / 32 +
        a/6 * triangleSum G (fun i j z => mixedForm G (faceMark i j z) (faceMark i j z)) +
        b * ∑ x, mixedForm G (tipMark G x) (tipMark G x)) -
      y^2 * (aroundSum G (fun x u z v => aroundSum G (fun c d e f =>
            mixedForm G (squareMark x u z v) (squareMark c d e f) ^ 2)) / 1024 +
        a/96 * aroundSum G (fun x u z v => triangleSum G (fun i j k =>
            mixedForm G (squareMark x u z v) (faceMark i j k) ^ 2)) +
        b/16 * aroundSum G (fun x u z v => ∑ t,
            mixedForm G (squareMark x u z v) (tipMark G t) ^ 2) +
        (a/6)^2 * triangleSum G (fun i j k => triangleSum G (fun r s t =>
            mixedForm G (faceMark i j k) (faceMark r s t) ^ 2)) +
        a*b/3 * triangleSum G (fun i j k => ∑ t, mixedForm G (faceMark i j k) (tipMark G t) ^ 2) +
        b^2 * ∑ s, ∑ t, mixedForm G (tipMark G s) (tipMark G t) ^ 2) +
    frameCredit (markSpace G) (markFrame G a b) (y/49) r ≤
      1914 - Module.finrank ℚ (squareSpace G) := by
  let S (w : Walk G) : Matrix V V ℚ := squareMark w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2
  let F (t : MixedFace G) : Matrix V V ℚ := faceMark t.1.1 t.1.2.1 t.1.2.2
  let X : Walk G ⊕ (MixedFace G ⊕ V) → Matrix V V ℚ := Sum.elim S (Sum.elim F (tipMark G))
  let c : Walk G ⊕ (MixedFace G ⊕ V) → ℚ :=
    Sum.elim (fun _ => 1/32) (Sum.elim (fun _ => a/6) fun _ => b)
  have s1 (w : Walk G) : S w ∈ mixedClass G := mixed_square_class h w.2
  have s2 (t : MixedFace G) : F t ∈ mixedClass G := mixed_face_class h t.2.1 t.2.2.1 t.2.2.2
  have k := mixed_family_residual h X c
    (by
      rintro (w|t|x)
      · exact s1 w
      · exact s2 t
      · exact mixed_tip_class h x)
    (by
      rintro (w|t|x)
      · exact mixed_square_side h w.2
      · exact mixed_face_side h t.2.1 t.2.2.1 t.2.2.2
      · exact mixed_tip_side h x) y r
  simp only [Fintype.sum_sum_type,X,c,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,← mul_sum] at k
  have e1 : ∑ t : MixedFace G, ∑ w : Walk G, mixedForm G (F t) (S w) ^ 2 =
      ∑ w : Walk G, ∑ t : MixedFace G, mixedForm G (S w) (F t) ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun t _ => by
      rw [mixed_form_comm h (s2 t) (s1 w)]
  have e2 : ∑ x, ∑ w : Walk G, mixedForm G (tipMark G x) (S w) ^ 2 =
      ∑ w : Walk G, ∑ x, mixedForm G (S w) (tipMark G x) ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun x _ => by
      rw [mixed_form_comm h (mixed_tip_class h x) (s1 w)]
  have e3 : ∑ x, ∑ t : MixedFace G, mixedForm G (tipMark G x) (F t) ^ 2 =
      ∑ t : MixedFace G, ∑ x, mixedForm G (F t) (tipMark G x) ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun x _ => by
      rw [mixed_form_comm h (mixed_tip_class h x) (s2 t)]
  rw [e1,e2,e3] at k
  simp only [around_walks,mixed_face_sum]
  refine le_of_eq_of_le ?_ k
  simp only [S,F,markFrame]
  ring

theorem mixed_test (h : G.IsSRGWith 99 14 1 2) {a b : ℚ} (_p : 0 ≤ a) (_q : 0 ≤ b) (y : ℚ) :
    2 * y * (aroundSum G (fun x u z v =>
            mixedForm G (squareMark x u z v) (squareMark x u z v)) / 32 +
        a/6 * triangleSum G (fun i j z => mixedForm G (faceMark i j z) (faceMark i j z)) +
        b * ∑ x, mixedForm G (tipMark G x) (tipMark G x)) -
      y^2 * (aroundSum G (fun x u z v => aroundSum G (fun c d e f =>
            mixedForm G (squareMark x u z v) (squareMark c d e f) ^ 2)) / 1024 +
        a/96 * aroundSum G (fun x u z v => triangleSum G (fun i j k =>
            mixedForm G (squareMark x u z v) (faceMark i j k) ^ 2)) +
        b/16 * aroundSum G (fun x u z v => ∑ t,
            mixedForm G (squareMark x u z v) (tipMark G t) ^ 2) +
        (a/6)^2 * triangleSum G (fun i j k => triangleSum G (fun r s t =>
            mixedForm G (faceMark i j k) (faceMark r s t) ^ 2)) +
        a*b/3 * triangleSum G (fun i j k => ∑ t, mixedForm G (faceMark i j k) (tipMark G t) ^ 2) +
        b^2 * ∑ s, ∑ t, mixedForm G (tipMark G s) (tipMark G t) ^ 2) ≤
      1914 - Module.finrank ℚ (squareSpace G) := by
  exact (le_add_of_nonneg_right (frame_credit_zero _ _ _)).trans (mixed_residual h a b y 0)

end Conway99.Correspondence
