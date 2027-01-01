module

public import Conway99.CommutingSaturation

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


abbrev RootOutput (V : Type*) := RootRows V → 𝔽

def rootParity (z : RootData V ℤ) := (z.1 + z.2).map (Int.castRingHom 𝔽)

def rootDefects (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) (k : ℕ) :
    Submodule 𝔽 (Matrix V V 𝔽 × RootOutput V) where
  carrier := {t | ∃ (z : RootData V ℤ) (v : RootRows V → ℤ),
    rootEquations G x z = ((2 : ℤ)^k) • v ∧ rootParity z = t.1 ∧ (fun r => (v r : 𝔽)) = t.2}
  zero_mem' := by
    refine ⟨0,0,by rw [map_zero,smul_zero],?_,?_⟩
    · ext i j; simp [rootParity]
    funext; simp
  add_mem' := by
    rintro a b ⟨z,v,d,p,q⟩ ⟨y,u,f,g,r⟩
    refine ⟨z+y,v+u,by rw [map_add,d,f,smul_add],?_,?_⟩
    · rw [Prod.fst_add,← p,← g,rootParity,Prod.fst_add,Prod.snd_add,
        add_add_add_comm z.1 y.1 z.2 y.2]
      ext; simp [rootParity]
    rw [Prod.snd_add,← q,← r]
    funext; simp
  smul_mem' := by
    rintro c a m
    rcases (show ∀ z : 𝔽, z = 0 ∨ z = 1 from by decide) c with rfl|rfl
    · rw [zero_smul]
      refine ⟨0,0,by rw [map_zero,smul_zero],?_,?_⟩
      · ext i j; simp [rootParity]
      funext; simp
    rwa [one_smul]

local notation "F" => LinearMap.fst 𝔽 (Matrix V V 𝔽) (RootOutput V)
local notation "S" => LinearMap.snd 𝔽 (Matrix V V 𝔽) (RootOutput V)
local notation "D" => rootDefects G x
local notation "L" => rootEquations (R := ℤ) G x

def dividedRows (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) (k : ℕ) :=
  (rootDefects G x k).map (LinearMap.snd 𝔽 _ _)

lemma dividedRows_iff {k : ℕ} {u : RootOutput V} :
    u ∈ dividedRows G x k ↔ ∃ (z : RootData V ℤ) (v : RootRows V → ℤ),
      L z = ((2 : ℤ)^k) • v ∧ (fun r => (v r : 𝔽)) = u := by
  constructor
  · rintro ⟨t,⟨z,v,d,_,e⟩,rfl⟩
    exact ⟨z,v,d,e⟩
  rintro ⟨z,v,d,e⟩
  exact ⟨(rootParity z,u),⟨z,v,d,rfl,e⟩,rfl⟩

lemma dividedRows_mono (k : ℕ) : dividedRows G x k ≤ dividedRows G x (k+1) := by
  intro u p
  obtain ⟨z,v,d,e⟩ := dividedRows_iff.mp p
  exact dividedRows_iff.mpr ⟨(2 : ℤ) • z,v,by rw [map_smul,d,pow_succ',mul_smul],e⟩

lemma commuting_defect_image (k : ℕ) :
    (D (k+1)).map F = rootResidues G x (2^k) := by
  ext Z
  constructor
  · rintro ⟨t,⟨z,v,d,e,_⟩,rfl⟩
    have q := (rootCast_iff G x (2^k) z).mpr ⟨v,by push_cast; rwa [pow_succ'] at d⟩
    refine ⟨_,_,q,?_⟩
    change _ = t.1
    rw [← e]
    ext i j
    exact rootCast_binary z i j
  rintro ⟨X,Y,p,rfl⟩
  obtain ⟨z,f⟩ := rootCast_surjective (2^k) (X,Y)
  obtain ⟨v,d⟩ := (rootCast_iff G x (2^k) z).mp (by rw [f]; exact p)
  push_cast at d
  refine ⟨(rootParity z,fun r => (v r : 𝔽)),⟨z,v,by rw [pow_succ',d],rfl,rfl⟩,?_⟩
  ext i j
  have t := rootCast_binary (n := 2^k) z i j
  rw [f] at t
  exact t.symm

omit [Fintype V] [DecidableEq V] in
lemma commuting_even_matrix {X : Matrix V V ℤ}
    (p : X.map (Int.castRingHom 𝔽) = 0) : ∃ Y : Matrix V V ℤ, X = (2 : ℤ) • Y := by
  have t (i j : V) : (2 : ℤ) ∣ X i j :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun (congrFun p i) j)
  choose Y q using t
  exact ⟨Matrix.of Y,by ext i j; exact q i j⟩

lemma commuting_even_data {k : ℕ} {z : RootData V ℤ} {v : RootRows V → ℤ}
    (d : L z = ((2 : ℤ)^(k+1)) • v) (e : rootParity z = 0) :
    ∃ y : RootData V ℤ, z = (2 : ℤ) • y := by
  have p := (rootCast_iff G x (2^k) z).mpr ⟨v,by push_cast; rwa [pow_succ'] at d⟩
  have b := p.map (diagonalLiftReduce (2^k))
  have a : RootPair G x (z.1.map (Int.castRingHom 𝔽)) (z.2.map (Int.castRingHom 𝔽)) := by
    simpa [rootCast,Matrix.map_map,Function.comp_def] using b
  have u : z.1.map (Int.castRingHom 𝔽) + z.2.map (Int.castRingHom 𝔽) = 0 := by
    rw [← e]
    ext; simp [rootParity]
  have s := congrArg (bracket G) u
  rw [map_add,a.signed.binary.2,a.other.binary.2,add_zero,map_zero] at s
  rw [s,zero_add] at u
  obtain ⟨X,r⟩ := commuting_even_matrix s
  obtain ⟨Y,t⟩ := commuting_even_matrix u
  exact ⟨(X,Y),Prod.ext r t⟩


lemma commuting_defect_kernel (k : ℕ) :
    (D (k+1) ⊓ LinearMap.ker F).map S = dividedRows G x k := by
  ext u
  constructor
  · rintro ⟨t,⟨⟨z,v,d,e,r⟩,a⟩,rfl⟩
    obtain ⟨y,rfl⟩ := commuting_even_data d (e.trans (LinearMap.mem_ker.mp a))
    rw [map_smul,pow_succ',mul_smul] at d
    refine dividedRows_iff.mpr ⟨y,v,?_,r⟩
    funext j
    exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) (congrFun d j)
  intro p
  obtain ⟨z,v,d,e⟩ := dividedRows_iff.mp p
  refine ⟨(0,u),⟨⟨(2 : ℤ) • z,v,by rw [map_smul,d,pow_succ',mul_smul],?_,e⟩,
    LinearMap.mem_ker.mpr rfl⟩,rfl⟩
  ext i j
  simp only [rootParity,Matrix.map_apply,Matrix.add_apply,Prod.smul_fst,Prod.smul_snd,
    Matrix.smul_apply,smul_eq_mul,Int.coe_castRingHom,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    show (2 : 𝔽) = 0 by decide,zero_mul,add_zero,Matrix.zero_apply]

lemma commuting_defect_next (k : ℕ) :
    (D (k+1) ⊓ LinearMap.ker S).map F = rootResidues G x (2^(k+1)) := by
  rw [← commuting_defect_image]
  ext Z
  constructor
  · rintro ⟨t,⟨⟨z,v,d,e,r⟩,a⟩,rfl⟩
    have q : ∀ i, (2 : ℤ) ∣ v i := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun (r.trans (LinearMap.mem_ker.mp a)) i)
    choose u f using q
    have w : v = (2 : ℤ) • u := funext f
    refine ⟨(t.1,fun i => (u i : 𝔽)),⟨z,u,?_,e,rfl⟩,rfl⟩
    rw [pow_succ _ (k+1),mul_smul,← w,d]
  rintro ⟨t,⟨z,v,d,e,_⟩,rfl⟩
  refine ⟨(t.1,0),⟨⟨z,(2 : ℤ) • v,?_,e,?_⟩,LinearMap.mem_ker.mpr rfl⟩,rfl⟩
  · rw [← mul_smul,← pow_succ,d]
  funext i
  simp [show (2 : 𝔽) = 0 by decide]

theorem commuting_defect_step (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (k : ℕ) :
    finrank 𝔽 (rootResidues G x (2^(k+1))) + finrank 𝔽 (dividedRows G x (k+1)) =
    finrank 𝔽 (rootResidues G x (2^k)) + finrank 𝔽 (dividedRows G x k) := by
  let T := rootDefects G x (k+1)
  have f := image_dimension T F
  have g := image_dimension T S
  have a := image_dimension (T ⊓ LinearMap.ker F) S
  have b := image_dimension (T ⊓ LinearMap.ker S) F
  rw [inf_right_comm] at b
  rw [commuting_defect_kernel] at a
  rw [commuting_defect_next] at b
  rw [commuting_defect_image] at f
  change finrank 𝔽 (dividedRows G x (k+1)) + _ = _ at g
  omega


noncomputable def defectGain (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (k : ℕ) := finrank 𝔽 (dividedRows G x k) - finrank 𝔽 (dividedRows G x 0)

theorem commuting_defect_rank (h : G.IsSRGWith 99 14 1 2) (x : V) (k : ℕ) :
    rootRank G x + defectGain G x k + finrank 𝔽 (rootResidues G x (2^k)) = 1071 := by
  induction k with
  | zero => simpa [defectGain] using commuting_rank h x
  | succ k ih =>
    have t := commuting_defect_step G x k
    have d : Monotone (fun j => dividedRows G x j) := monotone_nat_of_le_succ dividedRows_mono
    have e := Submodule.finrank_mono (d (Nat.zero_le k))
    dsimp only at e
    have u := Submodule.finrank_mono (dividedRows_mono (G := G) (x := x) k)
    unfold defectGain at ih ⊢
    omega

theorem commuting_defect_iff (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ (commutingPairs G x) ≤ 90 ↔ ∃ k, 981 ≤ rootRank G x + defectGain G x k := by
  rw [commuting_limit_iff h x]
  refine exists_congr fun k => ?_
  have t := commuting_defect_rank h x k
  omega

theorem commuting_defect_target (h : G.IsSRGWith 99 14 1 2) {k : ℕ}
    (e : 981 ≤ rootRank G x + defectGain G x k) :
    finrank ℚ (commutingPairs G x) ≤ 90 ∧ finrank ℚ (squareSpace G) ≤ 550 := by
  have t := (commuting_defect_iff h x).mpr ⟨k,e⟩
  exact ⟨t,commuting_threshold h t⟩


theorem commuting_correction {k : ℕ} {Z : Matrix V V 𝔽} {u : RootOutput V}
    (m : (Z,u) ∈ D (k+1)) :
    Z ∈ rootResidues G x (2^(k+1)) ↔ u ∈ dividedRows G x k := by
  rw [← commuting_defect_kernel,← commuting_defect_next]
  constructor
  · rintro ⟨t,⟨a,d⟩,rfl⟩
    have e : t.2 = 0 := LinearMap.mem_ker.mp d
    refine ⟨_,⟨(D _).sub_mem m a,LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · exact sub_self t.1
    change u - t.2 = u
    rw [e,sub_zero]
  rintro ⟨t,⟨a,d⟩,rfl⟩
  have e : t.1 = 0 := LinearMap.mem_ker.mp d
  refine ⟨_,⟨(D _).sub_mem m a,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · exact sub_self t.2
  change Z - t.1 = Z
  rw [e,sub_zero]

theorem commuting_errors_binary (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    dividedRows G x 0 = LinearMap.range (rootEquations (R := 𝔽) G x) := by
  ext u
  rw [dividedRows_iff]
  constructor
  · rintro ⟨z,v,d,rfl⟩
    rw [pow_zero,one_smul] at d
    refine ⟨(z.1.map (Int.castRingHom 𝔽),z.2.map (Int.castRingHom 𝔽)),?_⟩
    rw [← d]
    funext j
    exact (rootError_map (G := G) (x := x) (X := z.1) (Y := z.2) (Int.castRingHom 𝔽) j).symm
  rintro ⟨⟨X,Y⟩,rfl⟩
  choose i a using fun u v => ZMod.intCast_surjective (X u v)
  choose j b using fun u v => ZMod.intCast_surjective (Y u v)
  let A := Matrix.of i
  let B := Matrix.of j
  refine ⟨(A,B),_,by rw [pow_zero,one_smul],?_⟩
  have e : A.map (Int.castRingHom 𝔽) = X := by ext u v; exact a u v
  have f : B.map (Int.castRingHom 𝔽) = Y := by ext u v; exact b u v
  funext r
  have t := rootError_map (G := G) (x := x) (X := A) (Y := B) (Int.castRingHom 𝔽) r
  rw [e,f] at t
  exact t

end Conway99.Correspondence
