module

public import Conway99.PeriodPairing
public import Conway99.BinarySaturation
public import Conway99.ResidueSquares
public import Conway99.CommutingResidues

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

local notation "𝔽" => ZMod 2

section IntegerMap

variable {ι κ : Type*}

def binaryRead (x : ι → ℤ) : ι → 𝔽 := fun i => x i

variable (D : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (n : ℕ)

def binaryPairs : Submodule 𝔽 ((ι → 𝔽) × (κ → 𝔽)) where
  carrier := {u | ∃ x z, D x = (n : ℤ) • z ∧ binaryRead x = u.1 ∧ binaryRead z = u.2}
  zero_mem' := ⟨0,0,by simp,by ext; simp [binaryRead],by ext; simp [binaryRead]⟩
  add_mem' := by
    rintro u v ⟨x,z,e,a,b⟩ ⟨y,w,f,c,d⟩
    refine ⟨x+y,z+w,by rw [map_add,e,f,smul_add],?_,?_⟩
    · rw [Prod.fst_add,← a,← c]
      ext i
      simp [binaryRead]
    rw [Prod.snd_add,← b,← d]
    ext i
    simp [binaryRead]
  smul_mem' := by
    rintro r u ⟨x,z,e,a,b⟩
    obtain ⟨c,rfl⟩ := ZMod.intCast_surjective r
    refine ⟨c • x,c • z,by rw [map_smul,e,smul_comm c],?_,?_⟩
    · change binaryRead _ = (c : 𝔽) • u.1
      rw [← a]
      ext i
      simp [binaryRead]
    change binaryRead _ = (c : 𝔽) • u.2
    rw [← b]
    ext i
    simp [binaryRead]

def binaryInput := (binaryPairs D n).map (LinearMap.fst 𝔽 _ _)

def binaryOutput := (binaryPairs D n).map (LinearMap.snd 𝔽 _ _)

lemma binary_input_iff (u : ι → 𝔽) :
    u ∈ binaryInput D n ↔ ∃ x z, D x = (n : ℤ) • z ∧ binaryRead x = u := by
  constructor
  · rintro ⟨p,⟨x,z,e,a,_⟩,rfl⟩
    exact ⟨x,z,e,a⟩
  rintro ⟨x,z,e,rfl⟩
  exact ⟨(binaryRead x,binaryRead z),⟨x,z,e,rfl,rfl⟩,rfl⟩

lemma binary_output_iff (v : κ → 𝔽) :
    v ∈ binaryOutput D n ↔ ∃ x z, D x = (n : ℤ) • z ∧ binaryRead z = v := by
  constructor
  · rintro ⟨p,⟨x,z,e,_,a⟩,rfl⟩
    exact ⟨x,z,e,a⟩
  rintro ⟨x,z,e,rfl⟩
  exact ⟨(binaryRead x,binaryRead z),⟨x,z,e,rfl,rfl⟩,rfl⟩

lemma binary_input_zero (u : ι → 𝔽) :
    u ∈ binaryInput D 0 ↔ ∃ x, D x = 0 ∧ binaryRead x = u := by
  simp only [binary_input_iff,Nat.cast_zero,zero_smul,exists_const]

lemma binary_input_anti {m n : ℕ} (a : m ∣ n) : binaryInput D n ≤ binaryInput D m := by
  intro u e
  obtain ⟨x,z,t,rfl⟩ := (binary_input_iff D n u).mp e
  obtain ⟨q,rfl⟩ := a
  exact (binary_input_iff D m _).mpr ⟨x,(q : ℤ) • z,by rw [t,Nat.cast_mul,mul_smul],rfl⟩

lemma binary_read_even (x : ι → ℤ) : binaryRead x = 0 ↔ ∃ y, x = (2 : ℤ) • y := by
  constructor
  · intro p
    have d (i : ι) : (2 : ℤ) ∣ x i := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) 2).mp (congrFun p i)
    choose y e using d
    exact ⟨y,funext e⟩
  rintro ⟨y,rfl⟩
  ext i
  simp [binaryRead,CharTwo.two_eq_zero]

local notation "pr₁" => LinearMap.fst 𝔽 (ι → 𝔽) (κ → 𝔽)
local notation "pr₂" => LinearMap.snd 𝔽 (ι → 𝔽) (κ → 𝔽)
local notation "ι₁" => LinearMap.inl 𝔽 (ι → 𝔽) (κ → 𝔽)
local notation "ι₂" => LinearMap.inr 𝔽 (ι → 𝔽) (κ → 𝔽)

lemma binary_fst_kernel :
    binaryPairs D (2*n) ⊓ LinearMap.ker pr₁ = (binaryOutput D n).map ι₂ := by
  ext ⟨u,v⟩
  constructor
  · rintro ⟨⟨x,z,e,a,b⟩,k⟩
    change u = 0 at k
    subst u
    obtain ⟨y,rfl⟩ := (binary_read_even x).mp a
    rw [map_smul,Nat.cast_mul,Nat.cast_ofNat,mul_smul] at e
    have r : D y = (n : ℤ) • z := smul_right_injective _ (by norm_num : (2 : ℤ) ≠ 0) e
    exact ⟨v,(binary_output_iff D n v).mpr ⟨y,z,r,b⟩,rfl⟩
  rintro ⟨w,p,e⟩
  obtain ⟨x,z,t,rfl⟩ := (binary_output_iff D n w).mp p
  rw [← e]
  exact ⟨⟨(2 : ℤ) • x,z,by rw [map_smul,t,Nat.cast_mul,Nat.cast_ofNat,mul_smul],
    (binary_read_even _).mpr ⟨x,rfl⟩,rfl⟩,rfl⟩

lemma binary_snd_kernel :
    binaryPairs D n ⊓ LinearMap.ker pr₂ = (binaryInput D (2*n)).map ι₁ := by
  ext ⟨u,v⟩
  constructor
  · rintro ⟨⟨x,z,e,a,b⟩,k⟩
    change v = 0 at k
    subst v
    obtain ⟨y,rfl⟩ := (binary_read_even z).mp b
    have r : D x = ((↑(2*n)) : ℤ) • y := by
      rw [e,Nat.cast_mul,Nat.cast_ofNat,mul_comm,mul_smul]
    exact ⟨u,(binary_input_iff D _ u).mpr ⟨x,y,r,a⟩,rfl⟩
  rintro ⟨w,p,e⟩
  obtain ⟨x,z,t,rfl⟩ := (binary_input_iff D _ w).mp p
  rw [← e]
  exact ⟨⟨x,(2 : ℤ) • z,by rw [t,Nat.cast_mul,Nat.cast_ofNat,mul_comm,mul_smul],
    rfl,(binary_read_even _).mpr ⟨z,rfl⟩⟩,rfl⟩

theorem binary_defect [Fintype ι] [Fintype κ] :
    finrank 𝔽 (binaryInput D (2*n)) + finrank 𝔽 (binaryOutput D n) =
    finrank 𝔽 (binaryOutput D (2*n)) + finrank 𝔽 (binaryInput D (4*n)) := by
  have a := image_dimension (binaryPairs D (2*n)) pr₁
  have b := image_dimension (binaryPairs D (2*n)) pr₂
  rw [binary_fst_kernel,← (Submodule.equivMapOfInjective ι₂ LinearMap.inr_injective _).finrank_eq] at a
  rw [binary_snd_kernel,← (Submodule.equivMapOfInjective ι₁ LinearMap.inl_injective _).finrank_eq,
    show 2*(2*n) = 4*n by ring] at b
  exact a.trans b.symm

theorem binary_stable [Fintype κ] :
    ∃ b : ℕ, ∀ k ≥ b, binaryInput D (2*2^k) = binaryInput D 0 := by
  obtain ⟨b,t⟩ := binary_correction D
  refine ⟨b,fun k p => le_antisymm ?_ (binary_input_anti D (Nat.dvd_zero _))⟩
  intro u e
  obtain ⟨x,z,r,rfl⟩ := (binary_input_iff D _ u).mp e
  push_cast at r
  obtain ⟨y,g⟩ := t k p x z r
  refine (binary_input_zero D _).mpr ⟨_,g,?_⟩
  ext i
  simp [binaryRead,CharTwo.two_eq_zero]

theorem binary_dimension [Fintype ι] [Fintype κ] (k : ℕ) :
    finrank 𝔽 (binaryInput D (2*2^k)) + finrank 𝔽 (binaryOutput D (2^k)) = Fintype.card ι := by
  induction k with
  | zero =>
    have fk : binaryPairs D 1 ⊓ LinearMap.ker pr₁ = ⊥ := by
      refine bot_unique ?_
      rintro ⟨u,v⟩ ⟨⟨x,z,e,a,b⟩,k⟩
      change u = 0 at k
      subst u
      obtain ⟨y,rfl⟩ := (binary_read_even x).mp a
      rw [Nat.cast_one,one_smul,map_smul] at e
      have t : v = 0 := b.symm.trans ((binary_read_even z).mpr ⟨D y,e.symm⟩)
      subst v
      exact Submodule.zero_mem _
    have full : binaryInput D 1 = ⊤ := by
      refine top_unique fun u _ => ?_
      choose x a using fun i => ZMod.intCast_surjective (u i)
      exact (binary_input_iff D _ _).mpr ⟨x,D x,by simp,funext a⟩
    have a := image_dimension (binaryPairs D 1) pr₁
    have b := image_dimension (binaryPairs D 1) pr₂
    change finrank 𝔽 (binaryInput D 1) + _ = _ at a
    rw [full,fk,finrank_bot,finrank_top,finrank_pi,add_zero] at a
    rw [binary_snd_kernel,← (Submodule.equivMapOfInjective ι₁ LinearMap.inl_injective _).finrank_eq] at b
    rw [pow_zero,add_comm]
    exact b.trans a.symm
  | succ k ih =>
    have t := binary_defect D (2^k)
    rw [pow_succ',show 2*(2*2^k) = 4*2^k by ring,add_comm,← t,ih]

end IntegerMap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

abbrev SquareRows (V : Type*) := V × V × V × V × Fin 5

def squareError (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (x : V × V → R) : SquareRows V → R
  | (i,j,a,b,r) => ![x (i,j) - x (j,i),x (i,i),if G.Adj i j then x (i,j) else 0,
    if circuit G i a j b then x (i,j) + x (a,b) else 0,
    (∑ k ∈ G.neighborFinset i, x (k,j)) + (∑ k ∈ G.neighborFinset j, x (i,k)) + x (i,j)] r

def squareEquations (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (V × V → ℤ) →ₗ[ℤ] (SquareRows V → ℤ) where
  toFun := squareError G
  map_add' x y := by
    funext ⟨i,j,a,b,r⟩
    revert r
    simp [Fin.forall_fin_succ,squareError,sum_add_distrib,ite_add_zero,← sub_add_sub_comm]
    split_ands <;> abel
  map_smul' c x := by
    funext ⟨i,j,a,b,r⟩
    revert r
    simp [Fin.forall_fin_succ,squareError,Finset.mul_sum,mul_sub,mul_add,mul_ite]

local notation "D" => squareEquations G
local notation "U" => binaryInput (squareEquations G)
local notation "R₀" => binaryOutput (squareEquations G)

lemma square_error_iff {R : Type*} [CommRing R] (x : V × V → R) :
    squareError G x = 0 ↔ DiagonalLiftSigned G (Matrix.of fun i j => x (i,j)) := by
  simp only [funext_iff,Prod.forall,Fin.forall_fin_succ,squareError,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Pi.zero_apply,Fin.forall_fin_zero,and_true,ite_eq_right_iff,
    sub_eq_zero,add_eq_zero_iff_eq_neg]
  constructor
  · simp only [forall_and]
    rintro ⟨s,d,e,q,t⟩
    exact ⟨fun i j => s i j i j,fun i => d i i i i,fun i j => e i j i j,
      fun i a j b => q i j a b,fun i j => add_eq_zero_iff_eq_neg.mpr (t i j i j)⟩
  intro p i j a b
  exact ⟨p.symm i j,p.diag i,fun e => p.edge e,fun t => p.square t,
    add_eq_zero_iff_eq_neg.mp (p.shift i j)⟩

lemma square_error_cast {R : Type*} [CommRing R] (x : V × V → ℤ) (r : SquareRows V) :
    (D x r : R) = squareError G (fun i => (x i : R)) r := by
  change (squareError G (R := ℤ) x r : R) = _
  rcases r with ⟨i,j,a,b,r⟩
  revert r
  simp [Fin.forall_fin_succ,squareError,apply_ite Int.cast]

theorem square_reduction_iff (n : ℕ) (u : V × V → 𝔽) :
    u ∈ U n ↔ ∃ x : V × V → ℤ, binaryRead x = u ∧
      DiagonalLiftSigned G (Matrix.of fun i j => (x (i,j) : ZMod n)) := by
  rw [binary_input_iff]
  have e (x : V × V → ℤ) :
      DiagonalLiftSigned G (Matrix.of fun i j => (x (i,j) : ZMod n)) ↔
      ∃ z, D x = (n : ℤ) • z := by
    rw [← square_error_iff (x := fun i => (x i : ZMod n)),funext_iff]
    simp only [← square_error_cast,Pi.zero_apply,ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro p
      choose z t using p
      exact ⟨z,funext t⟩
    rintro ⟨z,t⟩ r
    exact ⟨z r,congrFun t r⟩
  simp only [e]
  constructor
  · rintro ⟨x,z,t,a⟩
    exact ⟨x,a,z,t⟩
  rintro ⟨x,a,z,t⟩
  exact ⟨x,z,t,a⟩

theorem square_reduction_parity :
    U 2 = paritySpace G := by
  have p (u : V × V → 𝔽) :
      DiagonalLiftSigned G (Matrix.of fun i j => u (i,j)) ↔ u ∈ paritySpace G := by
    rw [← square_error_iff (x := u)]
    simp only [funext_iff,Prod.forall,Fin.forall_fin_succ,squareError,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Pi.zero_apply,Fin.forall_fin_zero,and_true,ite_eq_right_iff,
      sub_eq_zero,add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
    constructor
    · simp only [forall_and]
      rintro ⟨s,d,e,q,t⟩
      exact ⟨fun i j => s i j i j,fun i => d i i i i,fun i j => e i j i j,
        fun i a j b => q i j a b,fun i j => t i j i j⟩
    rintro ⟨s,d,e,q,t⟩ i j a b
    exact ⟨s i j,d i,e i j,q i a j b,t i j⟩
  ext u
  rw [square_reduction_iff,← p]
  constructor
  · rintro ⟨x,rfl,t⟩
    exact t
  intro t
  choose x e using fun i => ZMod.intCast_surjective (u i)
  have q : binaryRead x = u := funext e
  rw [← q] at t
  exact ⟨x,q,t⟩

lemma square_equations_zero (x : V × V → ℤ) :
    D x = 0 ↔ (fun i => (x i : ℚ)) ∈ (squareSpace G).map (residueFlat V).toLinearMap := by
  let X : Matrix V V ℚ := Matrix.of fun i j => (x (i,j) : ℚ)
  have e : D x = 0 ↔ DiagonalLiftSigned G X := by
    rw [← square_error_iff (x := fun i => (x i : ℚ)),funext_iff,funext_iff]
    simp only [← square_error_cast,Pi.zero_apply,Int.cast_eq_zero]
  rw [e]
  constructor
  · intro p
    have s : X.IsSymm := Matrix.IsSymm.ext fun i j => p.symm j i
    refine ⟨X,⟨⟨s,p.diag,p.edge,p.square⟩,s,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    ext i j
    rw [shift_apply,Matrix.add_apply,Matrix.add_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
      _root_.SimpleGraph.mul_adjMatrix_apply,Matrix.zero_apply]
    exact p.shift i j
  rintro ⟨Y,y,t⟩
  have q : Y = X := (residueFlat V).injective t
  exact diagonalLift_signed_rules (q ▸ y)

theorem square_reduction_integral :
    finrank 𝔽 (U 0) = finrank ℚ (squareSpace G) := by
  rw [← LinearEquiv.finrank_map_eq (residueFlat V) (squareSpace G)]
  apply le_antisymm
  · apply binary_lift_bound
    intro w t
    obtain ⟨x,e,a⟩ := (binary_input_zero D w).mp t
    exact ⟨x,(square_equations_zero x).mp e,a⟩
  apply reduction_dimension 2
  intro x e
  exact (binary_input_zero D _).mpr ⟨x,(square_equations_zero x).mpr e,rfl⟩

theorem period_lift_formula (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (periodSpace G) + 45 + finrank 𝔽 (firstClasses G) +
      (finrank 𝔽 (R₀ 2) - finrank 𝔽 (R₀ 1)) + (finrank 𝔽 (U 4) - finrank 𝔽 (U 0)) =
    finrank ℚ (edgeKernel G) + finrank 𝔽 (secondClasses G) := by
  have a : finrank 𝔽 (U 2) + finrank 𝔽 (R₀ 1) =
      finrank 𝔽 (R₀ 2) + finrank 𝔽 (U 4) := binary_defect D 1
  rw [square_reduction_parity] at a
  have b := surface_identity h
  have c := period_rank h
  have d := Submodule.finrank_mono (binary_input_anti D (show 2 ∣ 4 by norm_num))
  have e := Submodule.finrank_mono (binary_input_anti D (Nat.dvd_zero 4))
  rw [square_reduction_parity] at d
  rw [square_reduction_integral] at e ⊢
  omega

theorem period_stable_iff (h : G.IsSRGWith 99 14 1 2) :
    periodEdgeEquality G ↔ ∃ b : ℕ, ∀ k ≥ b, finrank 𝔽 (U (2*2^k)) = 298 := by
  obtain ⟨b,t⟩ := binary_stable D
  rw [period_edge_iff h,← square_reduction_integral]
  constructor
  · exact fun a => ⟨b,fun k e => by rw [t k e,a]⟩
  rintro ⟨c,q⟩
  rw [← t (max b c) (le_max_left _ _)]
  exact q _ (le_max_right _ _)

theorem period_four_iff (h : G.IsSRGWith 99 14 1 2) (t : finrank 𝔽 (U 4) = 298) :
    finrank ℚ (periodSpace G) ≤ finrank ℚ (edgeKernel G) ∧
      (periodEdgeEquality G ↔ ∀ u ∈ U 4, ∃ x, D x = 0 ∧ binaryRead x = u) := by
  have a := binary_input_anti D (Nat.dvd_zero 4)
  have b := Submodule.finrank_mono a
  have c := period_rank h
  rw [square_reduction_integral] at b
  refine ⟨by omega,?_⟩
  rw [period_edge_iff h,← square_reduction_integral,← t]
  constructor
  · intro e u p
    rw [← Submodule.eq_of_le_of_finrank_eq a e] at p
    exact (binary_input_zero D u).mp p
  intro e
  have r : U 4 ≤ U 0 := fun u p => (binary_input_zero D u).mpr (e u p)
  rw [le_antisymm a r]

abbrev EdgeRows (V : Type*) := V × V × Fin 3

def edgeError (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (x : V × V → R) : EdgeRows V → R
  | (i,j,r) => ![x (i,j) - x (j,i),if G.Adj i j then 0 else x (i,j),
    (∑ k ∈ G.neighborFinset i, x (k,j)) + (∑ k ∈ G.neighborFinset j, x (i,k)) + x (i,j)] r

def edgeEquations (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (V × V → ℤ) →ₗ[ℤ] (EdgeRows V → ℤ) where
  toFun := edgeError G
  map_add' x y := by
    funext ⟨i,j,r⟩
    revert r
    simp [Fin.forall_fin_succ,edgeError,sum_add_distrib,← sub_add_sub_comm]
    split_ands
    · split <;> simp
    · abel
  map_smul' c x := by
    funext ⟨i,j,r⟩
    revert r
    simp [Fin.forall_fin_succ,edgeError,Finset.mul_sum,mul_sub,mul_add,mul_ite]

local notation "E" => edgeEquations G
local notation "W" => binaryInput (edgeEquations G)
local notation "R₁" => binaryOutput (edgeEquations G)

omit [DecidableEq V] in
lemma edge_error_iff {R : Type*} [CommRing R] (x : V × V → R) :
    edgeError G x = 0 ↔ (∀ i j, x (i,j) = x (j,i)) ∧ (∀ i j, ¬ G.Adj i j → x (i,j) = 0) ∧
      ∀ i j, (∑ k ∈ G.neighborFinset i, x (k,j)) +
        (∑ k ∈ G.neighborFinset j, x (i,k)) + x (i,j) = 0 := by
  simp only [funext_iff,Prod.forall,Fin.forall_fin_succ,edgeError,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Pi.zero_apply,Fin.forall_fin_zero,and_true,ite_eq_left_iff,
    sub_eq_zero,forall_and]

omit [DecidableEq V] in
lemma edge_error_cast {R : Type*} [CommRing R] (x : V × V → ℤ) (r : EdgeRows V) :
    (E x r : R) = edgeError G (fun i => (x i : R)) r := by
  change (edgeError G (R := ℤ) x r : R) = _
  rcases r with ⟨i,j,r⟩
  revert r
  simp [Fin.forall_fin_succ,edgeError,apply_ite Int.cast]

omit [DecidableEq V] in
theorem edge_reduction_binary :
    W 2 = (firstCocycles G).map (binaryFlat V).toLinearMap := by
  have t (u : V × V → 𝔽) : u ∈ W 2 ↔ edgeError G u = 0 := by
    rw [binary_input_iff]
    constructor
    · rintro ⟨x,z,e,rfl⟩
      funext r
      change edgeError G (fun i => (x i : 𝔽)) r = 0
      rw [← edge_error_cast,e]
      simp [CharTwo.two_eq_zero]
    intro a
    choose x b using fun i => ZMod.intCast_surjective (u i)
    have c : (fun i => (x i : 𝔽)) = u := funext b
    have d (r : EdgeRows V) : ((2 : ℕ) : ℤ) ∣ E x r := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,edge_error_cast,c,a,Pi.zero_apply]
    choose z e using d
    exact ⟨x,z,funext e,c⟩
  ext u
  rw [t,edge_error_iff]
  constructor
  · rintro ⟨s,a,b⟩
    refine ⟨Matrix.of fun i j => u (i,j),⟨⟨s,a⟩,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    ext i j
    rw [perimeter,LinearMap.add_apply,LinearMap.id_apply,Matrix.add_apply,bracket_value,add_comm]
    exact b i j
  rintro ⟨X,⟨⟨s,a⟩,b⟩,rfl⟩
  refine ⟨s,a,fun i j => ?_⟩
  have m : perimeter G X = 0 := b
  have e := congrFun (congrFun m i) j
  rw [perimeter,LinearMap.add_apply,LinearMap.id_apply,Matrix.add_apply,bracket_value,add_comm] at e
  exact e

lemma edge_equations_zero (h : G.IsSRGWith 99 14 1 2) (x : V × V → ℤ) :
    E x = 0 ↔ (fun i => (x i : ℚ)) ∈ (edgeKernel G).map (residueFlat V).toLinearMap := by
  let X : Matrix V V ℚ := Matrix.of fun i j => (x (i,j) : ℚ)
  have e : E x = 0 ↔ edgeError G (fun i => (x i : ℚ)) = 0 := by
    rw [funext_iff,funext_iff]
    simp only [← edge_error_cast,Pi.zero_apply,Int.cast_eq_zero]
  rw [e,edge_error_iff]
  constructor
  · rintro ⟨s,a,b⟩
    refine ⟨X,⟨⟨Matrix.IsSymm.ext (fun i j => s j i),fun i j _ => a i j⟩,
      LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    ext i j
    rw [shift_apply,Matrix.add_apply,Matrix.add_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
      _root_.SimpleGraph.mul_adjMatrix_apply,Matrix.zero_apply]
    exact b i j
  rintro ⟨Y,y,t⟩
  have q : Y = X := (residueFlat V).injective t
  subst Y
  refine ⟨fun i j => y.1.1.apply j i,fun _ _ => thin_off_zero (kernel_thin h y),fun i j => ?_⟩
  have m : shift G X = 0 := y.2
  have w := congrFun (congrFun m i) j
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
    _root_.SimpleGraph.mul_adjMatrix_apply,Matrix.zero_apply] at w
  exact w

theorem edge_reduction_integral (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (W 0) = finrank ℚ (edgeKernel G) := by
  rw [← LinearEquiv.finrank_map_eq (residueFlat V) (edgeKernel G)]
  apply le_antisymm
  · apply binary_lift_bound
    intro w t
    obtain ⟨x,e,a⟩ := (binary_input_zero E w).mp t
    exact ⟨x,(edge_equations_zero h x).mp e,a⟩
  apply reduction_dimension 2
  intro x e
  exact (binary_input_zero E _).mpr ⟨x,(edge_equations_zero h x).mpr e,rfl⟩

theorem period_two_losses (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (periodSpace G) + (finrank 𝔽 (U 2) - finrank 𝔽 (U 0)) +
      (finrank 𝔽 (W 2) - finrank 𝔽 (W 0)) = 53 + finrank 𝔽 (secondClasses G) := by
  have a := Submodule.finrank_mono (binary_input_anti D (Nat.dvd_zero 2))
  have b := Submodule.finrank_mono (binary_input_anti E (Nat.dvd_zero 2))
  have c := period_rank h
  have d := surface_identity h
  have e := quotient_dimension (cuts_first h)
  rw [cut_dimension h] at e
  rw [square_reduction_parity,square_reduction_integral] at a ⊢
  rw [edge_reduction_binary,LinearEquiv.finrank_map_eq,edge_reduction_integral h] at b ⊢
  unfold firstClasses at d
  omega

theorem period_rank_test (h : G.IsSRGWith 99 14 1 2) :
    periodEdgeEquality G ↔ IsGreatest (Set.range fun k : ℕ => finrank 𝔽 (R₀ (2^k))) 9503 := by
  rw [period_edge_iff h]
  have d (k : ℕ) : finrank 𝔽 (U (2*2^k)) + finrank 𝔽 (R₀ (2^k)) = 9801 := by
    rw [binary_dimension,Fintype.card_prod,h.card]
  obtain ⟨b,t⟩ := binary_stable D
  have a := d b
  rw [t b le_rfl,square_reduction_integral] at a
  constructor
  · intro e
    refine ⟨⟨b,by dsimp; omega⟩,?_⟩
    rintro _ ⟨k,rfl⟩
    have q := Submodule.finrank_mono (binary_input_anti D (Nat.dvd_zero (2*2^k)))
    rw [square_reduction_integral] at q
    have r := d k
    dsimp
    omega
  rintro ⟨⟨k,w⟩,u⟩
  have q := Submodule.finrank_mono (binary_input_anti D (Nat.dvd_zero (2*2^k)))
  rw [square_reduction_integral] at q
  have r := d k
  have s : finrank 𝔽 (R₀ (2^b)) ≤ 9503 := u ⟨b,rfl⟩
  dsimp at w
  omega

theorem period_joint_test (h : G.IsSRGWith 99 14 1 2) :
    (finrank ℚ (periodSpace G) = 0 ∧ finrank ℚ (edgeKernel G) = 0) ↔
      ∃ k : ℕ, 9503 ≤ finrank 𝔽 (R₀ (2^k)) ∧ 9801 ≤ finrank 𝔽 (R₁ (2^k)) := by
  have p := period_rank h
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨a,t⟩ := binary_stable D
    obtain ⟨b,r⟩ := binary_stable E
    have c := binary_dimension D (max a b)
    have d := binary_dimension E (max a b)
    rw [t _ (le_max_left _ _),square_reduction_integral,Fintype.card_prod,h.card] at c
    rw [r _ (le_max_right _ _),edge_reduction_integral h,Fintype.card_prod,h.card] at d
    exact ⟨max a b,by omega⟩
  rintro ⟨k,u,v⟩
  have c := binary_dimension D k
  have d := binary_dimension E k
  rw [Fintype.card_prod,h.card] at c d
  have a := Submodule.finrank_mono (binary_input_anti D (Nat.dvd_zero (2*2^k)))
  have b := Submodule.finrank_mono (binary_input_anti E (Nat.dvd_zero (2*2^k)))
  rw [square_reduction_integral] at a
  rw [edge_reduction_integral h] at b
  omega

end Conway99.Correspondence
