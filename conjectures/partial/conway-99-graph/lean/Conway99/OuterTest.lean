module

public import Conway99.NegativeColumns
public import Conway99.OuterGram
public import Conway99.ReadingSpace
public import Conway99.RunTotal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T E F : Finset V} {X Y : Matrix V V ℚ}

def outerTest (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T E F : Finset V) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X ∈ signs G ∧
    (∀ i ∉ outerPoints G T, ∀ j, shift G X j i = 0) ∧
    (∀ i ∈ E, ∀ j ∈ E, i ≠ j →
      ((G.adjMatrix ℚ + (4 : ℚ) • (1 : Matrix V V ℚ)) * shift G X) i j = 0) ∧
    ∀ i ∈ F, ∀ j, shift G X j i = 0}
  zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
  add_mem' := fun p q => ⟨Submodule.add_mem _ p.1 q.1,
    fun i a j => by simp [p.2.1 i a j,q.2.1 i a j],
    fun i a j b n => by simp [Matrix.mul_add,p.2.2.1 i a j b n,q.2.2.1 i a j b n],
    fun i a j => by simp [p.2.2.2 i a j,q.2.2.2 i a j]⟩
  smul_mem' := fun c _ p => ⟨Submodule.smul_mem _ c p.1,
    fun i a j => by simp [p.2.1 i a j],
    fun i a j b n => by simp [p.2.2.1 i a j b n],
    fun i a j => by simp [p.2.2.2 i a j]⟩

def OuterSamples (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T E F : Finset V) : Prop :=
  E ⊆ outerPoints G T ∧ F ⊆ outerPoints G T ∧ E.card = 18 ∧
    Function.Injective (siteValues (siteModes (eigenspaceE G) (outerPoints G T)) E) ∧
    F.card = finrank ℚ (fringeConstants G T) ∧
    Function.Surjective (siteValues (siteModes (eigenspaceF G) (outerPoints G T)) F)

def OuterTestBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T E F : Finset V, G.IsNClique 3 T → OuterSamples G T E F →
      finrank ℚ (outerTest G T E F) ≤ finrank ℚ (squareSpace G) + 15 ∧
      finrank ℚ (squareSpace G) ≤ finrank ℚ (outerTest G T E F)

def OuterTestCeiling (u : ℕ) : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∃ T E F : Finset V, G.IsNClique 3 T ∧ OuterSamples G T E F ∧
      finrank ℚ (outerTest G T E F) ≤ u

def OuterTestInterval : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∃ T E F : Finset V, G.IsNClique 3 T ∧ OuterSamples G T E F ∧
      465 ≤ finrank ℚ (outerTest G T E F) ∧ finrank ℚ (outerTest G T E F) ≤ 550

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "L" => shift G

lemma outer_test_center (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : X ∈ outerTest G T E F) : X * J = 0 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by rw [t.2]; decide)
  have s : Opposed G X := p.1
  have y := shift_symm (G := G) s.symm
  have row (i : V) (hi : i ∉ outerPoints G T) (j : V) : L X i j = 0 := by
    rw [y.apply j i]
    exact p.2.1 i hi j
  have eq (j : V) : (J * X) a j = (X * J) a j := by
    have e := congrArg (fun M => M a j)
      ((shift_commutator (G := G) X).trans (commutator_difference h X))
    have z : a ∉ outerPoints G T := fun m => (outer_mem.mp m).1 ha
    have b : (A * L X) a j = 0 := by
      rw [_root_.SimpleGraph.adjMatrix_mul_apply]
      refine sum_eq_zero fun i hi => row i (fun m => ?_) j
      exact (outer_mem.mp m).2 a ha (show G.Adj a i by simpa using hi).symm
    have c : (L X * A) a j = 0 := by
      rw [_root_.SimpleGraph.mul_adjMatrix_apply]
      exact sum_eq_zero fun i _ => row a z i
    rw [commutator_apply,Matrix.sub_apply,b,c,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] at e
    linarith
  apply constant_total h _ (s.total h)
  ext i j
  have z : (J * X) a i = (X * J) i a := by
    change (J * X)ᵀ i a = _
    rw [transpose_mul,s.symm.eq,TriangleForest.onesMatrix_transpose]
  calc
    (J * X) i j = (J * X) a j := rfl
    _ = (X * J) a j := eq j
    _ = (X * J) a i := rfl
    _ = (J * X) a i := (eq i).symm
    _ = (X * J) i a := z
    _ = (X * J) i j := rfl

lemma outer_test_block (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : X ∈ outerTest G T E F) :
    let B := (A + (4 : ℚ) • (1 : Matrix V V ℚ)) * L X
    B.IsSymm ∧ (∀ i, B i i = 0) ∧
      ∀ j, B.col j ∈ siteModes (eigenspaceE G) (outerPoints G T) := by
  intro B
  have s : Opposed G X := p.1
  have sym := shift_symm (G := G) s.symm
  have a := outer_test_center h t p
  have b : A * L X = L X * A := sub_eq_zero.mp (reading_commute h s.symm a)
  have c := congrArg Matrix.transpose (reading_shift_center h a)
  rw [transpose_mul,TriangleForest.onesMatrix_transpose,sym.eq,transpose_zero] at c
  have form : B = A * L X + (4 : ℚ) • L X := by
    unfold B; rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul]
  have sb : B.IsSymm := by
    rw [Matrix.IsSymm,form,transpose_add,transpose_smul,transpose_mul,sym.eq,
      TriangleForest.adjMatrix_transpose,b]
  have u : A * B = (3 : ℚ) • B := by
    rw [form,Matrix.mul_add,← Matrix.mul_assoc,adjMatrix_sq_rat h,Matrix.add_mul,
      Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,c,Matrix.mul_smul]
    module
  refine ⟨sb,fun i => ?_,fun j => ⟨(mem_eigenspaceE_iff _).mpr ?_,fun i hi => ?_⟩⟩
  · rw [form,Matrix.add_apply,Matrix.smul_apply,s.shift_diag,smul_zero,add_zero,
      _root_.SimpleGraph.adjMatrix_mul_apply]
    exact sum_eq_zero fun j hj => s.shift_edge h (show G.Adj i j by simpa using hj).symm
  · rw [← Matrix.mulVec_single_one,mulVec_mulVec,u,smul_mulVec]
  · rw [Matrix.col_apply,sb.apply j i,form,Matrix.add_apply,Matrix.smul_apply,
      p.2.1 i hi j,smul_zero,add_zero,_root_.SimpleGraph.adjMatrix_mul_apply]
    exact sum_eq_zero fun k _ => p.2.1 i hi k

lemma outer_test_negative (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (e : Function.Injective (siteValues (siteModes (eigenspaceE G) (outerPoints G T)) E))
    (p : X ∈ outerTest G T E F) (j : V) :
    (L X).col j ∈ siteModes (eigenspaceF G) (outerPoints G T \ F) := by
  let B := (A + (4 : ℚ) • (1 : Matrix V V ℚ)) * L X
  obtain ⟨sym,d,m⟩ := outer_test_block h t p
  have extB (k : V) (z : ∀ i ∈ E, B i k = 0) : B.col k = 0 := by
    have r : siteValues (siteModes (eigenspaceE G) (outerPoints G T)) E ⟨B.col k,m k⟩ = 0 :=
      funext fun i => z i i.property
    rw [← map_zero (siteValues (siteModes (eigenspaceE G) (outerPoints G T)) E)] at r
    exact congrArg Subtype.val (e r)
  have sub (k : V) (hk : k ∈ E) : B.col k = 0 := by
    apply extB
    intro i hi
    by_cases q : i = k
    · subst i; exact d k
    exact p.2.2.1 i hi k hk q
  have z : B.col j = 0 := extB j (fun i hi => (sym.apply j i).trans (congrFun (sub i hi) j))
  refine ⟨(mem_eigenspaceF_iff _).mpr ?_,fun i hi => ?_⟩
  · rw [← Matrix.mulVec_single_one,mulVec_mulVec]
    have w : (A + (4 : ℚ) • (1 : Matrix V V ℚ)) *ᵥ (L X *ᵥ Pi.single j (1 : ℚ)) = 0 := by
      rw [mulVec_mulVec,Matrix.mulVec_single_one]
      exact z
    rw [add_mulVec,smul_mulVec,one_mulVec,mulVec_mulVec] at w
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left w
  · have s : Opposed G X := p.1
    rw [Matrix.col_apply,(shift_symm (G := G) s.symm).apply j i]
    by_cases a : i ∈ F
    · exact p.2.2.2 i a j
    exact p.2.1 i (fun m => hi (mem_sdiff.mpr ⟨m,a⟩)) j

def outerRemainder (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {Y | Y.IsSymm ∧ (∀ i, Y i i = 0) ∧ (∀ i j, G.Adj i j → Y i j = 0) ∧
    ∀ j, Y.col j ∈ siteModes (eigenspaceF G) S}
  zero_mem' := ⟨Matrix.isSymm_zero,fun _ => rfl,fun _ _ _ => rfl,fun _ => Submodule.zero_mem _⟩
  add_mem' := fun p q => ⟨p.1.add q.1,fun i => by simp [p.2.1 i,q.2.1 i],
    fun i j a => by simp [p.2.2.1 i j a,q.2.2.1 i j a],
    fun j => Submodule.add_mem _ (p.2.2.2 j) (q.2.2.2 j)⟩
  smul_mem' := fun c _ p => ⟨p.1.smul c,fun i => by simp [p.2.1 i],
    fun i j a => by simp [p.2.2.1 i j a],fun j => Submodule.smul_mem _ c (p.2.2.2 j)⟩

lemma outer_remainder_mem (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (e : Function.Injective (siteValues (siteModes (eigenspaceE G) (outerPoints G T)) E))
    (p : X ∈ outerTest G T E F) : L X ∈ outerRemainder G (outerPoints G T \ F) := by
  have s : Opposed G X := p.1
  exact ⟨shift_symm s.symm,s.shift_diag,fun _ _ => s.shift_edge h,outer_test_negative h t e p⟩

theorem outer_remainder_bound (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    finrank ℚ (outerRemainder G S) ≤ (finrank ℚ (siteModes (eigenspaceF G) S) - 2).choose 2 :=
  negative_column_bound h (siteModes (eigenspaceF G) S) (fun _ q => q.1)
    (outerRemainder G S) (fun _ q => q)

lemma square_le_outer (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T E F : Finset V) :
    squareSpace G ≤ outerTest G T E F := by
  intro X p
  have u : shift G X = 0 := p.2.2
  exact ⟨p.1,by simp [u]⟩

theorem outer_test_exact (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (e : Function.Injective (siteValues (siteModes (eigenspaceE G) (outerPoints G T)) E))
    (F : Finset V) :
    outerTest G T E F = signs G ⊓ (outerRemainder G (outerPoints G T \ F)).comap L := by
  ext Z
  constructor
  · exact fun p => ⟨p.1,outer_remainder_mem h t e p⟩
  rintro ⟨s,m⟩
  have r : L Z ∈ outerRemainder G (outerPoints G T \ F) := m
  have zero (i) (p : i ∉ outerPoints G T \ F) (j) : L Z j i = 0 :=
    (r.1.apply i j).trans ((r.2.2.2 j).2 i p)
  refine ⟨s,fun i a => zero i (fun v => a (mem_sdiff.mp v).1),?_,
    fun i a => zero i (fun v => (mem_sdiff.mp v).2 a)⟩
  intro i _ j _ _
  have f := (mem_eigenspaceF_iff _).mp (r.2.2.2 j).1
  have z : (A + (4 : ℚ) • (1 : Matrix V V ℚ)) *ᵥ (L Z).col j = 0 := by
    rw [add_mulVec,smul_mulVec,one_mulVec,f,neg_smul,neg_add_cancel]
  rw [← Matrix.mulVec_single_one,mulVec_mulVec,Matrix.mulVec_single_one] at z
  exact congrFun z i

lemma outer_test_loss (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T E F : Finset V) :
    finrank ℚ ((outerTest G T E F).map (shift G)) + finrank ℚ (squareSpace G) =
      finrank ℚ (outerTest G T E F) := by
  have k : outerTest G T E F ⊓ LinearMap.ker (shift G) = squareSpace G := by
    ext Z
    constructor
    · rintro ⟨p,q⟩
      have s : Opposed G Z := p.1
      exact ⟨s,s.symm,q⟩
    · exact fun p => ⟨square_le_outer G T E F p,p.2.2⟩
  have a := restrict_rank (outerTest G T E F) (shift G)
  rwa [k] at a

theorem outer_test_excess (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (e : Function.Injective (siteValues (siteModes (eigenspaceE G) (outerPoints G T)) E))
    (F : Finset V) :
    finrank ℚ (outerTest G T E F) = finrank ℚ (squareSpace G) +
      finrank ℚ ↥((signs G).map L ⊓ outerRemainder G (outerPoints G T \ F)) := by
  have a := outer_test_loss G T E F
  have b : (outerTest G T E F).map L =
      (signs G).map L ⊓ outerRemainder G (outerPoints G T \ F) := by
    rw [outer_test_exact h t e F]
    ext Y
    constructor
    · rintro ⟨Z,⟨p,q⟩,rfl⟩
      exact ⟨⟨Z,p,rfl⟩,q⟩
    · rintro ⟨⟨Z,p,rfl⟩,q⟩
      exact ⟨Z,⟨p,q⟩,rfl⟩
  rw [b,add_comm] at a
  exact a.symm

lemma outer_test_error (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (e : Function.Injective (siteValues (siteModes (eigenspaceE G) (outerPoints G T)) E))
    (F : Finset V) :
    finrank ℚ (outerTest G T E F) ≤ finrank ℚ (squareSpace G) +
      (finrank ℚ (siteModes (eigenspaceF G) (outerPoints G T \ F)) - 2).choose 2 ∧
    finrank ℚ (squareSpace G) ≤ finrank ℚ (outerTest G T E F) := by
  have b := outer_remainder_bound h (outerPoints G T \ F)
  have c := Submodule.finrank_mono (show (signs G).map L ⊓
    outerRemainder G (outerPoints G T \ F) ≤ outerRemainder G (outerPoints G T \ F) from inf_le_right)
  rw [outer_test_excess h t e F]
  omega

lemma sites_delete_rank (H : Submodule ℚ (V → ℚ)) (S D : Finset V) :
    finrank ℚ (LinearMap.range (siteValues (siteModes H S) D)) +
      finrank ℚ (siteModes H (S \ D)) = finrank ℚ (siteModes H S) := by
  let U := siteModes H S
  let r := siteValues U D
  have eq : (LinearMap.ker r).map U.subtype = siteModes H (S \ D) := by
    ext f
    constructor
    · rintro ⟨⟨f,m⟩,k,rfl⟩
      refine ⟨m.1,fun i hi => ?_⟩
      by_cases d : i ∈ D
      · exact congrFun (LinearMap.mem_ker.mp k) ⟨i,d⟩
      exact m.2 i (fun v => hi (mem_sdiff.mpr ⟨v,d⟩))
    · intro m
      have a : f ∈ U := ⟨m.1,fun i hi => m.2 i (fun v => hi (mem_sdiff.mp v).1)⟩
      exact ⟨⟨f,a⟩,LinearMap.mem_ker.mpr
        (funext fun i => m.2 i (fun v => (mem_sdiff.mp v).2 i.property)),rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq]
  exact r.finrank_range_add_finrank_ker

lemma sites_choose (H : Submodule ℚ (V → ℚ)) (S : Finset V) (n : ℕ)
    (p : n ≤ finrank ℚ (siteModes H S)) :
    ∃ D ⊆ S, D.card = n ∧ Function.Surjective (siteValues (siteModes H S) D) := by
  induction n with
  | zero =>
    exact ⟨∅,empty_subset _,card_empty,fun y => ⟨0,funext fun i => (notMem_empty _ i.property).elim⟩⟩
  | succ n ih =>
    obtain ⟨D,s,c,a⟩ := ih (by omega)
    have z := sites_delete_rank H S D
    rw [LinearMap.range_eq_top.mpr a,finrank_top,finrank_pi,Fintype.card_coe,c] at z
    let R := siteModes H (S \ D)
    have b : R ≠ ⊥ := by
      intro q
      change n + finrank ℚ R = _ at z
      rw [q,finrank_bot] at z
      omega
    obtain ⟨f,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
    obtain ⟨i,fi⟩ := Function.ne_iff.mp ne
    have j : i ∈ S \ D := by
      by_contra v
      exact fi (m.2 i v)
    obtain ⟨is,nd⟩ := mem_sdiff.mp j
    have drop : siteModes H (S \ insert i D) < R := by
      refine lt_of_le_not_ge (fun x hx => ⟨hx.1,fun k hk => hx.2 k (fun w => hk ?_)⟩) ?_
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp w).1,fun v => (mem_sdiff.mp w).2 (mem_insert_of_mem v)⟩
      · intro le
        exact fi ((le m).2 i (by simp))
    have r := Submodule.finrank_lt_finrank_of_lt drop
    have a' := sites_delete_rank H S (insert i D)
    have d : (insert i D).card = n+1 := by rw [card_insert_of_notMem nd,c]
    refine ⟨insert i D,insert_subset is s,d,LinearMap.range_eq_top.mp ?_⟩
    apply Submodule.eq_top_of_finrank_eq
    have bound := (LinearMap.range (siteValues (siteModes H S) (insert i D))).finrank_le
    rw [finrank_pi,Fintype.card_coe,d] at bound ⊢
    change n + finrank ℚ R = _ at z
    omega

theorem outer_samples_exist (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    ∃ E F : Finset V, OuterSamples G T E F := by
  obtain ⟨_,a,b⟩ := outer_mode_ranks h T t
  obtain ⟨E,s,c,e⟩ := sites_choose (eigenspaceE G) (outerPoints G T) 18 a.ge
  obtain ⟨F,u,d,f⟩ := sites_choose (eigenspaceF G) (outerPoints G T)
    (finrank ℚ (fringeConstants G T)) (by omega)
  refine ⟨E,F,s,u,c,?_,d,f⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [a,finrank_pi,Fintype.card_coe,c])).mpr e

lemma outer_samples_remaining (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (f : Function.Surjective (siteValues (siteModes (eigenspaceF G) (outerPoints G T)) F)) :
    finrank ℚ (siteModes (eigenspaceF G) (outerPoints G T \ F)) =
      8 + finrank ℚ (fringeConstants G T) - F.card := by
  have a := sites_delete_rank (eigenspaceF G) (outerPoints G T) F
  rw [LinearMap.range_eq_top.mpr f,finrank_top,finrank_pi,Fintype.card_coe,
    (outer_mode_ranks h T t).2.2] at a
  omega

theorem outer_test_general (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (e : Function.Injective (siteValues (siteModes (eigenspaceE G) (outerPoints G T)) E))
    (f : Function.Surjective (siteValues (siteModes (eigenspaceF G) (outerPoints G T)) F)) :
    finrank ℚ (outerTest G T E F) ≤ finrank ℚ (squareSpace G) +
      (8 + finrank ℚ (fringeConstants G T) - F.card - 2).choose 2 ∧
    finrank ℚ (squareSpace G) ≤ finrank ℚ (outerTest G T E F) := by
  rw [← outer_samples_remaining h t f]
  exact outer_test_error h t e F

lemma outer_samples_left (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) :
    finrank ℚ (siteModes (eigenspaceF G) (outerPoints G T \ F)) = 8 := by
  rw [outer_samples_remaining h t p.2.2.2.2.2,p.2.2.2.2.1,Nat.add_sub_cancel]

theorem outer_test_bound : OuterTestBound := by
  intro V _ _ G _ h T E F t p
  have d := outer_samples_left h t p
  have r := outer_test_error h t p.2.2.2.1 F
  rw [d,show (8-2 : ℕ).choose 2 = 15 by decide] at r
  exact r

theorem outer_test_size (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) :
    (univ \ outerPoints G T).card = 39 ∧ E.card.choose 2 = 153 ∧ F.card ≤ 5 := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,h.card,outer_size h t,p.2.2.1,p.2.2.2.2.1]
  exact ⟨by decide,by decide,fringe_constants_five h t⟩

def OuterTestCompletion : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T E F : Finset V, G.IsNClique 3 T → OuterSamples G T E F →
      ∃ D ⊆ outerPoints G T \ F, D.card = 5 ∧
        outerTest G T E (F ∪ D) = squareSpace G

def OuterScalarCompletion : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T E F : Finset V, G.IsNClique 3 T → OuterSamples G T E F →
      ∃ D : Finset (V × V), D.card ≤ 15 ∧
        (∀ a ∈ D, a.1 ∈ outerPoints G T \ F ∧ a.2 ∈ outerPoints G T \ F ∧
          a.1 ≠ a.2 ∧ ¬ G.Adj a.1 a.2) ∧
        ∀ X ∈ outerTest G T E F,
          X ∈ squareSpace G ↔ ∀ a ∈ D, shift G X a.1 a.2 = 0

theorem outer_test_steps (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) (n : ℕ) (hn : n ≤ 5) :
    ∃ D ⊆ outerPoints G T \ F, D.card = n ∧
      finrank ℚ (outerTest G T E (F ∪ D)) ≤ finrank ℚ (squareSpace G) + (6-n).choose 2 ∧
      finrank ℚ (squareSpace G) ≤ finrank ℚ (outerTest G T E (F ∪ D)) := by
  have d := outer_samples_left h t p
  obtain ⟨D,s,c,a⟩ := sites_choose (eigenspaceF G) (outerPoints G T \ F) n (by omega)
  have r := sites_delete_rank (eigenspaceF G) (outerPoints G T \ F) D
  rw [LinearMap.range_eq_top.mpr a,finrank_top,finrank_pi,Fintype.card_coe,c,d] at r
  have u : outerPoints G T \ (F ∪ D) = (outerPoints G T \ F) \ D := by
    ext i
    simp only [mem_sdiff,mem_union]
    tauto
  have f : finrank ℚ (siteModes (eigenspaceF G) (outerPoints G T \ (F ∪ D))) - 2 = 6-n := by
    rw [u]; omega
  have b := outer_test_error h t p.2.2.2.1 (F ∪ D)
  rw [f] at b
  exact ⟨D,s,c,b⟩

theorem outer_test_completion : OuterTestCompletion := by
  intro V _ _ G _ h T E F t p
  obtain ⟨D,s,c,b,_⟩ := outer_test_steps h t p 5 le_rfl
  rw [show (6-5 : ℕ).choose 2 = 0 by decide,add_zero] at b
  exact ⟨D,s,c,(Submodule.eq_of_le_of_finrank_le (square_le_outer G T E (F ∪ D)) b).symm⟩

theorem outer_test_limits (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) :
    289 ≤ finrank ℚ (outerTest G T E F) ∧ finrank ℚ (outerTest G T E F) ≤ 738 := by
  have a := outer_test_bound h T E F t p
  have l := square_lower_nine h
  have u := gap_ceiling h
  omega

theorem outer_test_ceiling : OuterTestCeiling 738 := by
  intro V _ _ G _ h
  obtain ⟨T⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (Transport.Face G) by rw [Transport.face_count h]; decide)
  have t := Transport.triangle_face T
  obtain ⟨E,F,p⟩ := outer_samples_exist h t
  exact ⟨T.val,E,F,t,p,(outer_test_limits h t p).2⟩

theorem outer_ceiling_transfer (h : G.IsSRGWith 99 14 1 2)
    (p : OuterTestCeiling.{u} 600) : finrank ℚ (squareSpace G) ≤ 600 := by
  obtain ⟨T,E,F,t,q,b⟩ := p h
  exact (outer_test_bound h T E F t q).2.trans b

theorem outer_interval_transfer (h : G.IsSRGWith 99 14 1 2)
    (p : OuterTestInterval.{u}) :
    450 ≤ finrank ℚ (squareSpace G) ∧ finrank ℚ (squareSpace G) ≤ 550 := by
  obtain ⟨T,E,F,t,q,b⟩ := p h
  have a := outer_test_bound h T E F t q
  omega

lemma matrix_samples (R : Submodule ℚ (Matrix V V ℚ)) (U : Finset (V × V))
    (s : ∀ X ∈ R, ∀ a : V × V, a ∉ U → X a.1 a.2 = 0) :
    ∃ D ⊆ U, D.card = finrank ℚ R ∧
      ∀ X ∈ R, (∀ a ∈ D, X a.1 a.2 = 0) → X = 0 := by
  let w : Matrix V V ℚ ≃ₗ[ℚ] (V × V → ℚ) :=
    (Matrix.ofLinearEquiv ℚ).symm.trans (LinearEquiv.curry ℚ ℚ V V).symm
  let H := R.map w.toLinearMap
  have eq : siteModes H U = H := by
    refine le_antisymm (fun _ q => q.1) ?_
    rintro _ ⟨X,p,rfl⟩
    exact ⟨⟨X,p,rfl⟩,s X p⟩
  have d : finrank ℚ (siteModes H U) = finrank ℚ R := by
    rw [eq]
    have r := LinearMap.finrank_range_of_inj
      (f := w.toLinearMap.domRestrict R) (fun _ _ a => Subtype.ext (w.injective a))
    rw [LinearMap.range_domRestrict] at r
    exact r
  obtain ⟨D,m,c,b⟩ := sites_choose H U (finrank ℚ R) d.ge
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [d,finrank_pi,Fintype.card_coe,c])).mpr b
  refine ⟨D,m,c,fun X p z => w.injective ?_⟩
  have a : w X ∈ siteModes H U := by rw [eq]; exact ⟨X,p,rfl⟩
  have q : siteValues (siteModes H U) D ⟨w X,a⟩ = 0 := funext fun i => z i i.property
  rw [← map_zero (siteValues (siteModes H U) D)] at q
  rw [map_zero]
  exact congrArg Subtype.val (inj q)

lemma far_form_samples (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (R : Submodule ℚ (Matrix V V ℚ))
    (f : ∀ Y ∈ R, Y.IsSymm ∧ (∀ i, Y i i = 0) ∧ (∀ i j, G.Adj i j → Y i j = 0) ∧
      ∀ j, ∀ i ∉ S, Y i j = 0) :
    ∃ D : Finset (V × V), D.card = finrank ℚ R ∧
      (∀ a ∈ D, a.1 ∈ S ∧ a.2 ∈ S ∧ a.1 ≠ a.2 ∧ ¬ G.Adj a.1 a.2) ∧
      ∀ Y ∈ R, (∀ a ∈ D, Y a.1 a.2 = 0) → Y = 0 := by
  let U := univ.filter (fun a : V × V => a.1 ∈ S ∧ a.2 ∈ S ∧ a.1 ≠ a.2 ∧ ¬ G.Adj a.1 a.2)
  obtain ⟨D,m,c,b⟩ := matrix_samples R U (by
    rintro Y p ⟨i,j⟩ a
    have p := f Y p
    by_contra v
    apply a
    exact mem_filter.mpr ⟨mem_univ _,of_not_not fun n => v (p.2.2.2 j i n),
      of_not_not fun n => v ((p.1.apply j i).trans (p.2.2.2 i j n)),
      fun e => v (by change i = j at e; subst j; exact p.2.1 i),fun e => v (p.2.2.1 i j e)⟩)
  exact ⟨D,c,fun _ a => (mem_filter.mp (m a)).2,b⟩

theorem outer_remainder_samples (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    ∃ D : Finset (V × V), D.card ≤ (finrank ℚ (siteModes (eigenspaceF G) S) - 2).choose 2 ∧
      (∀ a ∈ D, a.1 ∈ S ∧ a.2 ∈ S ∧ a.1 ≠ a.2 ∧ ¬ G.Adj a.1 a.2) ∧
      ∀ Y ∈ outerRemainder G S, (∀ a ∈ D, Y a.1 a.2 = 0) → Y = 0 := by
  obtain ⟨D,c,m,b⟩ := far_form_samples G S (outerRemainder G S)
    (fun _ p => ⟨p.1,p.2.1,p.2.2.1,fun j => (p.2.2.2 j).2⟩)
  exact ⟨D,c.le.trans (outer_remainder_bound h S),m,b⟩

theorem outer_scalar_completion : OuterScalarCompletion := by
  intro V _ _ G _ h T E F t p
  obtain ⟨D,c,m,b⟩ := outer_remainder_samples h (outerPoints G T \ F)
  rw [outer_samples_left h t p,show (8-2 : ℕ).choose 2 = 15 by decide] at c
  refine ⟨D,c,m,fun X q => ⟨fun z a _ => ?_,fun v => ?_⟩⟩
  · rw [show shift G X = 0 from z.2.2]; rfl
  · have s : Opposed G X := q.1
    exact ⟨s,s.symm,b _ (outer_remainder_mem h t p.2.2.2.1 q) v⟩

def outerPairRead (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (E : Finset V) :
    Matrix V V ℚ →ₗ[ℚ] (↥(E.powersetCard 2) → ℚ) where
  toFun X a := ∑ i ∈ a.val, ∑ j ∈ a.val,
    ((G.adjMatrix ℚ + (4 : ℚ) • (1 : Matrix V V ℚ)) * shift G X) i j
  map_add' X Z := by
    funext a
    simp [Matrix.mul_add,sum_add_distrib]
  map_smul' c X := by
    funext a
    simp [mul_sum]

theorem outer_pair_kernel (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (E F : Finset V) :
    outerTest G T ∅ F ⊓ LinearMap.ker (outerPairRead G E) = outerTest G T E F := by
  ext Z
  let B := (A + (4 : ℚ) • (1 : Matrix V V ℚ)) * L Z
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨s,d,_⟩ := outer_test_block h t p
    refine ⟨p.1,p.2.1,fun i a j b n => ?_,p.2.2.2⟩
    have m : ({i,j} : Finset V) ∈ E.powersetCard 2 := mem_powersetCard.mpr
      ⟨insert_subset a (singleton_subset_iff.mpr b),by simp [n]⟩
    have z := congrFun (LinearMap.mem_ker.mp q) ⟨_,m⟩
    change ∑ x ∈ ({i,j} : Finset V), ∑ y ∈ ({i,j} : Finset V), B x y = 0 at z
    change B.IsSymm at s
    change ∀ x, B x x = 0 at d
    simp [n,d,s.apply i j] at z
    change B i j = 0
    linarith
  · intro p
    have d := (outer_test_block h t p).2.1
    refine ⟨⟨p.1,p.2.1,by simp,p.2.2.2⟩,LinearMap.mem_ker.mpr ?_⟩
    funext a
    have m := (mem_powersetCard.mp a.property).1
    refine sum_eq_zero fun i x => sum_eq_zero fun j y => ?_
    by_cases b : i = j
    · subst j; exact d i
    exact p.2.2.1 i (m x) j (m y) b

theorem outer_pair_cost (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) (E F : Finset V) :
    finrank ℚ (outerTest G T ∅ F) ≤ E.card.choose 2 + finrank ℚ (outerTest G T E F) := by
  have a := restrict_rank (outerTest G T ∅ F) (outerPairRead G E)
  have b := ((outerTest G T ∅ F).map (outerPairRead G E)).finrank_le
  rw [finrank_pi,Fintype.card_coe,card_powersetCard] at b
  rw [outer_pair_kernel h t] at a
  omega

theorem outer_test_no_extra (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (e : Function.Injective (siteValues (siteModes (eigenspaceE G) (outerPoints G T)) E)) :
    finrank ℚ (outerTest G T E ∅) ≤ finrank ℚ (squareSpace G) + 55 := by
  have b := (outer_test_error h t e ∅).1
  rw [sdiff_empty,(outer_mode_ranks h T t).2.2] at b
  exact b.trans (Nat.add_le_add_left (Nat.choose_le_choose 2
    (show 8 + finrank ℚ (fringeConstants G T) - 2 ≤ 11 by
      have := fringe_constants_five h t; omega)) _)

theorem outer_bare_bound (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    finrank ℚ (outerTest G T ∅ ∅) ≤ finrank ℚ (squareSpace G) + 208 ∧
    finrank ℚ (squareSpace G) ≤ finrank ℚ (outerTest G T ∅ ∅) := by
  obtain ⟨E,F,p⟩ := outer_samples_exist h t
  have a := outer_test_no_extra h t p.2.2.2.1
  have b := outer_pair_cost h t E ∅
  rw [(outer_test_size h t p).2.1] at b
  exact ⟨by omega,Submodule.finrank_mono (square_le_outer G T ∅ ∅)⟩

theorem outer_bare_completion (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    ∃ D : Finset (V × V), D.card ≤ 208 ∧
      D.card + finrank ℚ (squareSpace G) = finrank ℚ (outerTest G T ∅ ∅) ∧
      (∀ a ∈ D, a.1 ∈ outerPoints G T ∧ a.2 ∈ outerPoints G T ∧ a.1 ≠ a.2 ∧ ¬ G.Adj a.1 a.2) ∧
      ∀ X ∈ outerTest G T ∅ ∅, X ∈ squareSpace G ↔ ∀ a ∈ D, L X a.1 a.2 = 0 := by
  obtain ⟨D,c,m,b⟩ := far_form_samples G (outerPoints G T) ((outerTest G T ∅ ∅).map L) (by
    rintro _ ⟨X,p,rfl⟩
    have s : Opposed G X := p.1
    have y := shift_symm (G := G) s.symm
    exact ⟨y,s.shift_diag,fun _ _ => s.shift_edge h,fun j i n => (y.apply j i).trans (p.2.1 i n j)⟩)
  have l := outer_test_loss G T ∅ ∅
  have u := (outer_bare_bound h t).1
  refine ⟨D,by omega,by omega,m,fun X q => ⟨fun z a _ => ?_,fun v => ?_⟩⟩
  · rw [show L X = 0 from z.2.2]; rfl
  · have s : Opposed G X := q.1
    exact ⟨s,s.symm,b _ ⟨X,q,rfl⟩ v⟩

theorem outer_test_fringe (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) :
    let a := finrank ℚ ((outerTest G T E F).map (readColumns (triangleFringe G T)))
    a ≤ finrank ℚ (squareSpace G) + 15 ∧
      finrank ℚ (squareSpace G) ≤ a + finrank ℚ (siteSquares G (outerPoints G T)) ∧
      finrank ℚ (squareSpace G) ≤ a + 45 := by
  intro a
  have r : fringeRank G T ≤ a := Submodule.finrank_mono
    (Submodule.map_mono (square_le_outer G T E F))
  have s := fringe_rank_exact h t
  have b := outer_gram_bound h T t
  have l := (outer_test_bound h T E F t p).1
  have k := restrict_rank (outerTest G T E F) (readColumns (triangleFringe G T))
  change a + _ = _ at k
  omega

noncomputable def outerTestRank (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (T E F : Finset V) := finrank ℚ ((signs G).map (outerTest G T E F).mkQ)

theorem outer_test_rank (h : G.IsSRGWith 99 14 1 2) (T E F : Finset V) :
    outerTestRank G T E F + finrank ℚ (outerTest G T E F) = 2079 := by
  have a := restrict_rank (signs G) (outerTest G T E F).mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (show outerTest G T E F ≤ signs G from fun _ p => p.1),
    signs_dimension h] at a
  exact a

theorem outer_rank_targets (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) :
    (1479 ≤ outerTestRank G T E F → finrank ℚ (squareSpace G) ≤ 600) ∧
    (1529 ≤ outerTestRank G T E F → outerTestRank G T E F ≤ 1614 →
      450 ≤ finrank ℚ (squareSpace G) ∧ finrank ℚ (squareSpace G) ≤ 550) := by
  have b := outer_test_bound h T E F t p
  have r := outer_test_rank h T E F
  omega

end Conway99.Correspondence
