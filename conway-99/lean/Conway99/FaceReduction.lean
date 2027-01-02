module

public import Conway99.FaceBalance
public import Conway99.CommutingTrace
public import Conway99.SquareReduction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "𝔽" => ZMod 2
local notation "C₂" => (evenSpace G ⊓ LinearMap.ker (bracket G))
local notation "C₀" => (C₂ ⊓ LinearMap.ker (faceRowMap V))
local notation "π₄" => diagonalLiftReduce 2

def faceResidues (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    Submodule 𝔽 (Matrix V V 𝔽) where
  carrier := {u | ∃ Y : Matrix V V (ZMod (2*n)), DiagonalLiftEqual G Y ∧
    Y.map (diagonalLiftReduce n) = u}
  zero_mem' := ⟨0,by constructor <;> simp,by ext; simp⟩
  add_mem' := by
    rintro u v ⟨X,p,rfl⟩ ⟨Y,q,rfl⟩
    exact ⟨X+Y,p.add q,by ext; simp⟩
  smul_mem' := by
    rintro c u ⟨X,p,rfl⟩
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective c
    let a : ZMod (2*n) := z
    refine ⟨a • X,⟨fun i j => ?_,fun i => ?_,fun i j e => ?_,fun i u j v q => ?_,
      fun i j => ?_⟩,?_⟩
    · simp [p.symm i j]
    · simp [p.diag]
    · simp [p.edge e]
    · simp [p.square q]
    · simp only [Matrix.smul_apply,smul_eq_mul,← mul_sum,p.commutes]
    ext i j
    simp [a]

local notation "F" => faceResidues G

omit [DecidableEq V] in
lemma face_residue_anti {m n : ℕ} (e : m ∣ n) : F n ≤ F m := by
  rintro _ ⟨Y,p,rfl⟩
  let f := ZMod.castHom (Nat.mul_dvd_mul_left 2 e) (ZMod (2*m))
  refine ⟨_,p.map f,?_⟩
  ext i j
  exact diagonalLift_reduce_comp e _

omit [DecidableEq V] in
lemma face_equal_commute {R : Type*} [CommRing R] {Y : Matrix V V R}
    (p : DiagonalLiftEqual G Y) : G.adjMatrix R * Y = Y * G.adjMatrix R := by
  ext i j
  rw [_root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply,p.commutes]

theorem face_residue_centered (h : G.IsSRGWith 99 14 1 2) :
    F 2 ≤ C₀ := by
  rintro _ ⟨Y,p,rfl⟩
  have b := p.map (diagonalLiftReduce 2)
  have s : Y.IsSymm := Matrix.IsSymm.ext fun i j => p.symm j i
  have e := face_two_law h Y
  rw [face_equal_commute p,sub_self,Matrix.mul_zero,Matrix.zero_mul,zero_add,zero_add,
    face_j_rows s] at e
  have z (i j : V) : faceRows (Y.map π₄) j = faceRows (Y.map π₄) i := by
    have d := congrFun (congrFun e.symm i) j
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,faceDiff,of_apply] at d
    have t := commuting_half _ d
    rw [map_sub,sub_eq_zero] at t
    simpa only [faceRows,map_sum,Matrix.map_apply] using t
  refine ⟨b.binary,LinearMap.mem_ker.mpr ?_⟩
  have u := face_row_sum (Matrix.IsSymm.ext fun i j => b.symm j i) b.diag
  ext i
  rw [sum_congr rfl fun j _ => z i j,sum_const,card_univ,h.card,nsmul_eq_mul,
    show ((99 : ℕ) : 𝔽) = 1 by decide,one_mul] at u
  exact u

lemma face_integral_iff (h : G.IsSRGWith 99 14 1 2) (x : V × V → ℤ) :
    (fun i => (x i : ℚ)) ∈ (squareDual G).map (residueFlat V).toLinearMap ↔
      DiagonalLiftEqual G (Matrix.of fun i j => x (i,j)) := by
  let Y : Matrix V V ℚ := Matrix.of fun i j => (x (i,j) : ℚ)
  constructor
  · rintro ⟨X,p,e⟩
    have q : X = Y := (residueFlat V).injective e
    subst X
    have b := diagonalLift_equal_rules h p
    refine ⟨fun i j => ?_,fun i => ?_,fun i j t => ?_,fun i u j v c => ?_,fun i j => ?_⟩
    · exact Int.cast_injective (α := ℚ) (b.symm i j)
    · simpa [Y] using b.diag i
    · simpa [Y] using b.edge t
    · exact Int.cast_injective (α := ℚ) (b.square c)
    have z := b.commutes i j
    simp only [Y,Matrix.of_apply] at z ⊢
    exact_mod_cast z
  intro p
  have b : DiagonalLiftEqual G Y := p.map (Int.castRingHom ℚ)
  exact ⟨Y,(dual_iff h).mpr ⟨Matrix.IsSymm.ext (fun i j => b.symm j i),
    b.diag,b.edge,b.square,face_equal_commute b⟩,rfl⟩

theorem face_residue_integral (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (F 0) = finrank ℚ (squareSpace G) + 67 := by
  rw [← dual_square_identity h,← LinearEquiv.finrank_map_eq (residueFlat V) (squareDual G),
    ← LinearEquiv.finrank_map_eq (binaryFlat V) (F 0)]
  apply le_antisymm
  · apply binary_lift_bound
    rintro _ ⟨_,⟨Y,p,rfl⟩,rfl⟩
    let x (i : V × V) : ℤ := Y i.1 i.2
    refine ⟨x,(face_integral_iff h x).mpr p,?_⟩
    funext i
    change (x i : 𝔽) = diagonalLiftReduce 0 (Y i.1 i.2)
    exact (map_intCast (diagonalLiftReduce 0) (x i)).symm
  apply reduction_dimension 2
  intro x e
  have p := (face_integral_iff h x).mp e
  refine ⟨_,⟨_,p.map (Int.castRingHom (ZMod (2*0))),rfl⟩,?_⟩
  funext i
  exact map_intCast (diagonalLiftReduce 0) (x i)

theorem face_residue_losses (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (F 2) + 44 ≤ finrank 𝔽 ↥(C₂) ∧
    finrank 𝔽 ↥(C₀) - finrank 𝔽 (F 0) =
      finrank 𝔽 (paritySpace G) - finrank ℚ (squareSpace G) := by
  have a := Submodule.finrank_mono (face_residue_centered h)
  rw [face_centered_rank h] at a
  rw [boundaryTurn_commuting h,face_centered_rank h,face_residue_integral h]
  omega

def faceTop (k : ℕ) : 𝔽 →+ ZMod (2*k) :=
  ZMod.lift 2 ⟨{
    toFun := fun z : ℤ => (k : ZMod (2*k)) * z
    map_zero' := by simp
    map_add' := by intro x y; simp [mul_add] }, by
      change (k : ZMod (2*k)) * (((2 : ℕ) : ℤ) : ZMod (2*k)) = 0
      rw [mul_comm,Int.cast_natCast,← Nat.cast_mul,ZMod.natCast_self]⟩

variable {k : ℕ}

lemma face_top_cast (k : ℕ) (x : ℤ) :
    faceTop k (x : 𝔽) = (k : ZMod (2*k)) * x := ZMod.lift_coe _ _ _

lemma face_top_injective (a : 0 < k) : Function.Injective (faceTop k) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x e
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [face_top_cast,← Int.cast_natCast,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_mul,mul_comm _ (k : ℤ)] at e
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_pos.mpr a).ne' e

lemma face_top_preimage (x : ZMod (2*k)) (e : 2*x = 0) : ∃ t, faceTop k t = x := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  have t : (((2*k : ℕ) : ℤ)) ∣ 2*z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact e
  rw [Nat.cast_mul,Nat.cast_ofNat] at t
  obtain ⟨y,rfl⟩ := Int.dvd_of_mul_dvd_mul_left (by norm_num : (2 : ℤ) ≠ 0) t
  exact ⟨y,by rw [face_top_cast,Int.cast_mul,Int.cast_natCast]⟩

section Rows

variable {R : Type*} [CommRing R] {Y : Matrix V V R}

local notation "A" => G.adjMatrix R
local notation "J" => Matrix.of (fun _ _ : V => (1 : R))

lemma face_equal_total (h : G.IsSRGWith 99 14 1 2) (p : DiagonalLiftEqual G Y) :
    (4 : R) ∣ ∑ i, faceRows Y i := by
  have s : ∑ i, faceRows Y i = ∑ r ∈ separated G, Y r.1 r.2 := by
    unfold faceRows
    rw [← sum_product' (f := fun i j => Y i j)]
    symm
    refine sum_subset (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩) fun r _ n => ?_
    by_cases i : r.1 = r.2
    · rw [i,p.diag]
    by_cases e : G.Adj r.1 r.2
    · exact p.edge e
    exact (n (mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr ⟨i,e⟩⟩)).elim
  rw [s,← sum_fiberwise_of_maps_to (g := corners G) (t := (separated G).image (corners G))
    fun r m => mem_image_of_mem _ m]
  refine dvd_sum fun t m => ?_
  obtain ⟨⟨x,y⟩,mp,rfl⟩ := mem_image.mp m
  obtain ⟨u,v,c⟩ := corner_circuit h mp
  rw [corner_pairs h c]
  rw [sum_insert (by simp [c.1,c.2.2.1.ne,c.2.2.2.2.2.ne.symm]),
    sum_insert (by simp [c.2.2.2.1.ne.symm,c.2.2.2.2.1.ne]),sum_insert (by simp [c.2.1]),
    sum_singleton]
  change (4 : R) ∣ Y x y + (Y y x + (Y u v + Y v u))
  rw [p.symm y x,p.symm v u,← p.square c]
  exact ⟨Y x y,by ring⟩

omit [DecidableEq V] in
lemma face_equal_sum (h : G.IsSRGWith 99 14 1 2) (p : DiagonalLiftEqual G Y) (i : V) :
    ∑ j ∈ G.neighborFinset i, faceRows Y j = 14 * faceRows Y i := by
  simp only [faceRows]
  rw [sum_comm (f := fun i j => Y i j)]
  simp only [p.commutes]
  have s (j : V) : ∑ u ∈ G.neighborFinset j, Y i u = ∑ u, if G.Adj j u then Y i u else 0 := by
    rw [← sum_filter]
    congr 1
    ext u
    simp
  simp_rw [s]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [G.adj_comm _ j]
  rw [← sum_filter,sum_const]
  have e : univ.filter (G.Adj j) = G.neighborFinset j := by ext u; simp
  rw [e,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular j,nsmul_eq_mul,Nat.cast_ofNat]

def faceConstant (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : R) : Matrix V V R :=
  c • (Matrix.of (fun _ _ : V => (1 : R)) - 1 - G.adjMatrix R)

lemma face_constant (h : G.IsSRGWith 99 14 1 2) (c : R) :
    DiagonalLiftEqual G (faceConstant G c) ∧ ∀ i, faceRows (faceConstant G c) i = 84*c := by
  have e : A * J = J * A := by
    ext i j
    rw [_root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply]
    simp [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular i,h.regular j]
  have s : (faceConstant G c).IsSymm := by
    unfold Matrix.IsSymm faceConstant
    rw [transpose_smul,transpose_sub,transpose_sub,transpose_one,
      _root_.SimpleGraph.transpose_adjMatrix]
    rfl
  constructor
  · refine ⟨fun i j => s.apply j i,fun i => ?_,fun i j a => ?_,fun i u j v q => ?_,fun i j => ?_⟩
    · simp [faceConstant]
    · simp [faceConstant,a.ne,a]
    · simp [faceConstant,q.1,q.2.1,q.missing h,q.rot.missing h]
    rw [← _root_.SimpleGraph.adjMatrix_mul_apply,← _root_.SimpleGraph.mul_adjMatrix_apply]
    unfold faceConstant
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_one,Matrix.one_mul,e]
  intro i
  have a : ∑ j, A i j = (14 : R) := by
    have r := _root_.SimpleGraph.adjMatrix_mulVec_apply G i (1 : V → R)
    simpa [mulVec,dotProduct,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular i] using r
  unfold faceRows faceConstant
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.of_apply,← mul_sum,
    sum_sub_distrib,sum_const,card_univ,h.card,nsmul_eq_mul,a,Matrix.one_apply]
  simp
  ring

lemma face_row_differences (h : G.IsSRGWith 99 14 1 2) (p : DiagonalLiftEqual G Y)
    (i j : V) : 2 * faceRows Y i = 2 * faceRows Y j := by
  have e := face_two_law h Y
  rw [face_equal_commute p,sub_self,Matrix.mul_zero,Matrix.zero_mul,zero_add,zero_add,
    face_j_rows (Matrix.IsSymm.ext (fun i j => p.symm j i))] at e
  have d := congrFun (congrFun e.symm j) i
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,faceDiff,of_apply,mul_sub,sub_eq_zero] at d
  exact d

end Rows

private lemma face_top_matrix (h : G.IsSRGWith 99 14 1 2) {f : V → 𝔽} (e : f ∈ faceRowSpace G)
    (k : ℕ) :
    DiagonalLiftEqual G ((faceSection G f).map (faceTop k)) ∧
      ∀ i, faceRows ((faceSection G f).map (faceTop k)) i = faceTop k (f i) := by
  obtain ⟨⟨p,q⟩,r⟩ := face_balance_section h e
  let X := faceSection G f
  have t : bracket G X = 0 := q
  change DiagonalLiftEqual G (X.map (faceTop k)) ∧ ∀ i, faceRows (X.map (faceTop k)) i = _
  refine ⟨⟨fun i j => ?_,fun i => ?_,fun i j a => ?_,fun i u j v c => ?_,
    fun i j => ?_⟩,fun i => ?_⟩
  · exact congrArg (faceTop k) (p.1 i j)
  · simp [X,p.2.1]
  · simp [X,p.2.2.1 i j a]
  · exact congrArg (faceTop k) (p.2.2.2 i u j v c)
  · have z := congrFun (congrFun t i) j
    rw [bracket_value,Matrix.zero_apply,add_eq_zero_iff_eq_neg,CharTwo.neg_eq] at z
    simp only [Matrix.map_apply,← map_sum,z]
  rw [← r]
  simp [faceRows,X]

lemma face_top_section (h : G.IsSRGWith 99 14 1 2) {f : V → 𝔽} (e : f ∈ faceRowSpace G)
    (k : ℕ) :
    ∃ Y : Matrix V V (ZMod (2*k)), DiagonalLiftEqual G Y ∧
      ∀ i, faceRows Y i = faceTop k (f i) := ⟨_,face_top_matrix h e k⟩

lemma face_top_split (h : G.IsSRGWith 99 14 1 2) (a : 0 < k)
    (u : IsUnit (99 : ZMod (2*k))) {Y : Matrix V V (ZMod (2*k))}
    (p : DiagonalLiftEqual G Y) :
    ∃ c : ZMod (2*k), ∃ f ∈ faceRowSpace G, ∀ i, faceRows Y i = 4*c + faceTop k (f i) := by
  obtain ⟨z,t⟩ := face_equal_total h p
  obtain ⟨b,v⟩ := isUnit_iff_exists_inv.mp u
  let c := b*z
  let d (i : V) := faceRows Y i - 4*c
  have s : ∑ i, d i = 0 := by
    unfold d
    rw [sum_sub_distrib,t,sum_const,card_univ,h.card,nsmul_eq_mul,Nat.cast_ofNat]
    unfold c
    linear_combination -4*z*v
  have w (i : V) : 2*d i = 0 := by
    apply u.mul_left_cancel
    have r : ∑ j : V, 2*d j = ∑ _j : V, 2*d i :=
      sum_congr rfl fun j _ => by
        unfold d
        rw [mul_sub,mul_sub,face_row_differences h p j i]
    rw [← mul_sum,s,mul_zero,sum_const,card_univ,h.card,nsmul_eq_mul,Nat.cast_ofNat] at r
    rw [mul_zero,r]
  choose f q using fun i => face_top_preimage (d i) (w i)
  refine ⟨c,f,⟨LinearMap.mem_ker.mpr ?_,LinearMap.mem_ker.mpr ?_⟩,fun i => ?_⟩
  · ext i
    rw [mulVecLin_apply,_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.zero_apply]
    apply face_top_injective a
    rw [map_sum,map_zero]
    simp only [q,d,sum_sub_distrib,face_equal_sum h p,sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular i,nsmul_eq_mul,Nat.cast_ofNat]
    have b := w i
    unfold d at b
    linear_combination 7*b
  · apply face_top_injective a
    change faceTop k (∑ i, f i) = _
    rw [map_sum,map_zero]
    simp only [q,s]
  rw [q]
  unfold d
  abel

theorem face_rows_power (h : G.IsSRGWith 99 14 1 2) (s : ℕ)
    (g : V → ZMod (2*2^s)) :
    (∃ Y : Matrix V V (ZMod (2*2^s)), DiagonalLiftEqual G Y ∧ faceRows Y = g) ↔
      ∃ c : ZMod (2*2^s), ∃ f ∈ faceRowSpace G, ∀ i, g i = 4*c + faceTop (2^s) (f i) := by
  have u : IsUnit (99 : ZMod (2*2^s)) := by
    rw [← Nat.cast_ofNat (n := 99) (R := ZMod (2*2^s)),ZMod.isUnit_iff_coprime,← pow_succ']
    exact Nat.Coprime.pow_right _ (by decide)
  have v : IsUnit (21 : ZMod (2*2^s)) := by
    rw [← Nat.cast_ofNat (n := 21) (R := ZMod (2*2^s)),ZMod.isUnit_iff_coprime,← pow_succ']
    exact Nat.Coprime.pow_right _ (by decide)
  constructor
  · rintro ⟨Y,p,rfl⟩
    exact face_top_split h (by positivity) u p
  rintro ⟨c,f,e,r⟩
  obtain ⟨Y,p,q⟩ := face_top_section h e (2^s)
  obtain ⟨b,t⟩ := isUnit_iff_exists_inv.mp v
  obtain ⟨m,n⟩ := face_constant h (b*c)
  refine ⟨_,m.add p,?_⟩
  ext i
  rw [r]
  have z : faceRows (faceConstant G (b*c) + Y) i =
      faceRows (faceConstant G (b*c)) i + faceRows Y i := by
    simp only [faceRows,Matrix.add_apply,sum_add_distrib]
  rw [z,n,q]
  linear_combination 4*c*t

theorem face_four_centered (h : G.IsSRGWith 99 14 1 2) (u : Matrix V V 𝔽) :
    u ∈ F 2 ↔ ∃ Y : Matrix V V (ZMod 4), DiagonalLiftEqual G Y ∧
      faceRows Y = 0 ∧ Y.map π₄ = u := by
  constructor
  · rintro ⟨Y,p,rfl⟩
    obtain ⟨c,f,e,r⟩ := (face_rows_power h 1 (faceRows Y)).mp ⟨Y,p,rfl⟩
    obtain ⟨m,n⟩ := face_top_matrix h e 2
    let T := (faceSection G f).map (faceTop 2)
    refine ⟨Y+T,p.add m,?_,?_⟩
    · ext i
      have t : faceRows (Y+T) i = faceRows Y i + faceRows T i := by
        simp only [faceRows,Matrix.add_apply,sum_add_distrib]
      have a : faceRows Y i = faceTop 2 (f i) := by
        have b : faceRows Y i = 4*c + faceTop 2 (f i) := r i
        rw [show (4 : ZMod (2*2^1)) = 0 by decide,zero_mul,zero_add] at b
        exact b
      rw [t,a,show faceRows T i = faceTop 2 (f i) from n i,← map_add,two_same,map_zero]
      rfl
    ext i j
    have z : π₄ (T i j) = 0 := by
      apply commuting_half
      change 2 * faceTop 2 (faceSection G f i j) = 0
      rw [two_mul (faceTop 2 (faceSection G f i j)),← map_add,two_same,map_zero]
    rw [Matrix.map_apply,Matrix.add_apply,map_add,z,add_zero]
    rfl
  rintro ⟨Y,p,_,rfl⟩
  exact ⟨Y,p,rfl⟩

end Conway99.Correspondence
