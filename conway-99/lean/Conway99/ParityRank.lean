module

public import Conway99.PrimeReduction
public import Conway99.BinaryImage
public import Conway99.OppositeSigns
public import Conway99.FaceWeights

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

section Dimensions

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup F] [Module K F]

lemma image_dimension (S : Submodule K E) (f : E →ₗ[K] F) :
    finrank K (S.map f) + finrank K ↥(S ⊓ LinearMap.ker f) = finrank K S := by
  have t := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have a : LinearMap.range (f.domRestrict S) = S.map f := LinearMap.range_domRestrict S f
  have b : (LinearMap.ker (f.domRestrict S)).map S.subtype = S ⊓ LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_map,LinearMap.mem_ker,Submodule.mem_inf]
    constructor
    · rintro ⟨y,z,rfl⟩; exact ⟨y.2,z⟩
    · rintro ⟨m,z⟩; exact ⟨⟨x,m⟩,z,rfl⟩
  rw [a] at t
  rw [← b,Submodule.finrank_map_subtype_eq]
  exact t

lemma annihilator_dimension (S M C : Submodule K E) (p : E →ₗ[K] E →ₗ[K] K) (m : M ≤ S)
    (z : ∀ x ∈ C, ∀ y ∈ M, p x y = 0) :
    finrank K C + finrank K M ≤
      finrank K ↥(C ⊓ LinearMap.ker (LinearMap.lcomp K K S.subtype ∘ₗ p)) + finrank K S := by
  have t := image_dimension C (LinearMap.lcomp K K S.subtype ∘ₗ p)
  let N : Submodule K S := M.comap S.subtype
  have n : finrank K N = finrank K M := by
    rw [← Submodule.finrank_map_subtype_eq S N,Submodule.map_comap_subtype,inf_eq_right.mpr m]
  have a : finrank K N + finrank K N.dualAnnihilator = finrank K S :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq N
  have l : C.map (LinearMap.lcomp K K S.subtype ∘ₗ p) ≤ N.dualAnnihilator := by
    rintro _ ⟨x,mx,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    exact fun y my => z x mx y my
  have k : finrank K (C.map (LinearMap.lcomp K K S.subtype ∘ₗ p)) ≤ finrank K N.dualAnnihilator :=
    Submodule.finrank_mono l
  omega

end Dimensions

section Factors

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V]

lemma column_factor (M : Matrix V V K) :
    ∃ (B : Matrix V (Fin (finrank K (LinearMap.range M.mulVecLin))) K)
      (C : Matrix (Fin (finrank K (LinearMap.range M.mulVecLin))) V K), M = B * C := by
  let b := finBasis K (LinearMap.range M.mulVecLin)
  refine ⟨Matrix.of fun i j => (b j : V → K) i,
    Matrix.of fun j k => b.repr ⟨M *ᵥ Pi.single k 1,⟨_,rfl⟩⟩ j,?_⟩
  ext i k
  have t := congrArg (fun z : LinearMap.range M.mulVecLin => (z : V → K) i)
    (b.sum_repr ⟨M *ᵥ Pi.single k 1,⟨_,rfl⟩⟩)
  have s : (M *ᵥ Pi.single k 1) i = M i k := by rw [mulVec_single_one]; rfl
  rw [← s,Matrix.mul_apply]
  refine t.symm.trans ?_
  change ((∑ j, b.repr _ j • b j : LinearMap.range M.mulVecLin) : V → K) i = _
  rw [Submodule.coe_sum,Finset.sum_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

def between (P Q : Matrix V V K) : Matrix V V K →ₗ[K] Matrix V V K where
  toFun X := P * X * Q
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

lemma between_rank (P Q : Matrix V V K) :
    finrank K (LinearMap.range (between P Q)) ≤
      finrank K (LinearMap.range P.mulVecLin) * finrank K (LinearMap.range Q.mulVecLin) := by
  obtain ⟨B,C,p⟩ := column_factor P
  obtain ⟨R,S,q⟩ := column_factor Q
  let f : Matrix (Fin (finrank K (LinearMap.range P.mulVecLin)))
      (Fin (finrank K (LinearMap.range Q.mulVecLin))) K →ₗ[K] Matrix V V K :=
    { toFun := fun X => B * X * S
      map_add' := fun X Y => by rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := fun c X => by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl }
  have l : LinearMap.range (between P Q) ≤ LinearMap.range f := by
    rintro _ ⟨X,rfl⟩
    refine ⟨C * X * R,?_⟩
    change B * (C * X * R) * S = P * X * Q
    conv_rhs => rw [p,q]
    simp only [Matrix.mul_assoc]
  refine (Submodule.finrank_mono l).trans ((LinearMap.finrank_range_le f).trans ?_)
  rw [Module.finrank_matrix]
  simp

end Factors

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b k : V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix (ZMod 2)

lemma two_same (t : 𝔽) : t + t = 0 := CharTwo.add_self_eq_zero t

omit [Fintype V] [DecidableEq V] in
lemma matrix_same (X : Matrix V V 𝔽) : X + X = 0 := by
  ext i j
  exact two_same _

def bracket (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V (ZMod 2) →ₗ[ZMod 2] Matrix V V (ZMod 2) where
  toFun X := G.adjMatrix (ZMod 2) * X + X * G.adjMatrix (ZMod 2)
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add]; rfl

def evenSpace (G : _root_.SimpleGraph V) : Submodule (ZMod 2) (Matrix V V (ZMod 2)) where
  carrier := {X | (∀ x y, X x y = X y x) ∧ (∀ x, X x x = 0) ∧
    (∀ x y, G.Adj x y → X x y = 0) ∧ ∀ x u y v, circuit G x u y v → X x y = X u v}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩
    exact ⟨fun x y => by simp [a x y,a' x y],fun x => by simp [b,b'],
      fun x y k => by simp [c x y k,c' x y k],fun x u y v k => by simp [d x u y v k,d' x u y v k]⟩
  smul_mem' := by
    rintro r X ⟨a,b,c,d⟩
    exact ⟨fun x y => by simp [a x y],fun x => by simp [b],fun x y k => by simp [c x y k],
      fun x u y v k => by simp [d x u y v k]⟩

def turning (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V (ZMod 2) →ₗ[ZMod 2] (V × V × V × V → ZMod 2) where
  toFun X p := if circuit G p.1 p.2.1 p.2.2.1 p.2.2.2 then
    bracket G X p.1 p.2.2.1 + bracket G X p.2.1 p.2.2.2 else 0
  map_add' X Y := by
    funext p
    simp only [map_add,Matrix.add_apply,Pi.add_apply]
    split
    · ring
    · rw [add_zero]
  map_smul' c X := by
    funext p
    simp only [map_smul,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split
    · ring
    · rw [mul_zero]

local notation "D" => bracket G
local notation "S" => evenSpace G
local notation "I₂" => (evenSpace G ⊓ LinearMap.ker (bracket G - LinearMap.id))
local notation "C₂" => (evenSpace G ⊓ LinearMap.ker (bracket G))

omit [DecidableEq V] in
lemma parity_even : finrank 𝔽 (paritySpace G) = finrank 𝔽 ↥(I₂) := by
  let q : Matrix V V 𝔽 ≃ₗ[𝔽] (V × V → 𝔽) :=
    { toFun := fun X i => X i.1 i.2
      invFun := fun f => Matrix.of fun i j => f (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e (X : Matrix V V 𝔽) (x y : V) : (∑ z ∈ G.neighborFinset x, X z y) +
      (∑ z ∈ G.neighborFinset y, X x z) = D X x y := by
    change _ = (A * X + X * A) x y
    rw [Matrix.add_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
      _root_.SimpleGraph.mul_adjMatrix_apply]
  have t : paritySpace G = (I₂).map q.toLinearMap := by
    ext f
    constructor
    · rintro ⟨a,b,c,d,s⟩
      refine ⟨Matrix.of fun i j => f (i,j),⟨⟨a,b,c,d⟩,?_⟩,rfl⟩
      refine LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
      exact Matrix.ext fun x y => (e _ x y).symm.trans (s x y)
    · rintro ⟨X,⟨⟨a,b,c,d⟩,s⟩,rfl⟩
      have s' : D X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp s)
      exact ⟨a,b,c,d,fun x y => (e X x y).trans (congrFun (congrFun s' x) y)⟩
  rw [t]
  exact LinearEquiv.finrank_map_eq q _

lemma turning_split : finrank 𝔽 ↥(I₂) + finrank 𝔽 ↥(C₂) + finrank 𝔽 ((S).map (turning G)) ≤
    finrank 𝔽 (S) := by
  have t := image_dimension (S) (turning G)
  have d := Submodule.finrank_sup_add_finrank_inf_eq (I₂) (C₂)
  have z : (I₂) ⊓ (C₂) = ⊥ := by
    rw [eq_bot_iff]
    rintro X ⟨⟨_,m⟩,⟨_,n⟩⟩
    have a : D X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp m)
    exact a.symm.trans (LinearMap.mem_ker.mp n)
  rw [z,finrank_bot] at d
  have l : (I₂) ⊔ (C₂) ≤ (S) ⊓ LinearMap.ker (turning G) := by
    refine sup_le ?_ ?_
    · rintro X ⟨m,n⟩
      refine ⟨m,LinearMap.mem_ker.mpr ?_⟩
      have n' : D X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp n)
      funext p
      change (if circuit G p.1 p.2.1 p.2.2.1 p.2.2.2 then D X _ _ + D X _ _ else 0) = 0
      split
      · next c =>
        rw [n',m.2.2.2 _ _ _ _ c,two_same]
      · rfl
    · rintro X ⟨m,n⟩
      refine ⟨m,LinearMap.mem_ker.mpr ?_⟩
      funext p
      change (if circuit G p.1 p.2.1 p.2.2.1 p.2.2.2 then D X _ _ + D X _ _ else 0) = 0
      rw [LinearMap.mem_ker.mp n]
      simp
  have k := Submodule.finrank_mono l
  omega

def transposeSum (V : Type*) : Matrix V V (ZMod 2) →ₗ[ZMod 2] Matrix V V (ZMod 2) :=
  LinearMap.id + (transposeLinearEquiv V V (ZMod 2) (ZMod 2)).toLinearMap

local notation "Φ" => transposeSum V

omit [Fintype V] [DecidableEq V] in
lemma transpose_sum_apply (X : Matrix V V 𝔽) (i j : V) : Φ X i j = X i j + X j i := rfl

omit [DecidableEq V] in
lemma bracket_transpose_sum (X : Matrix V V 𝔽) : D (Φ X) = Φ (D X) := by
  change A * (X + Xᵀ) + (X + Xᵀ) * A = A * X + X * A + (A * X + X * A)ᵀ
  rw [transpose_add,transpose_mul,transpose_mul,_root_.SimpleGraph.transpose_adjMatrix]
  simp only [Matrix.mul_add,Matrix.add_mul]
  abel

lemma bracket_twice (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V 𝔽) : D (D X) = D X := by
  change A * (A * X + X * A) + (A * X + X * A) * A = A * X + X * A
  have a := binaryAdj_sq h
  have t : A * (A * X + X * A) + (A * X + X * A) * A =
      A * A * X + X * (A * A) + (A * X * A + A * X * A) := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
    abel
  rw [t,a,matrix_same,add_zero]

lemma binary_corank (h : G.IsSRGWith 99 14 1 2) : finrank 𝔽 (LinearMap.range (1 + A).mulVecLin) ≤ 45 := by
  have a := LinearMap.finrank_range_add_finrank_ker (A).mulVecLin
  have b := finrank_binaryImage h
  change finrank 𝔽 (LinearMap.range (A).mulVecLin) = 54 at b
  have l : LinearMap.range (1 + A).mulVecLin ≤ LinearMap.ker (A).mulVecLin := by
    rintro _ ⟨f,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,Matrix.mul_add,
      Matrix.mul_one,binaryAdj_sq h,matrix_same,zero_mulVec]
  have k := Submodule.finrank_mono l
  rw [Module.finrank_fintype_fun_eq_card,h.card] at a
  omega

omit [DecidableEq V] in
lemma transpose_sum_range : 4851 ≤ finrank 𝔽 (LinearMap.range (Φ)) ∨ Fintype.card V ≠ 99 := by
  by_cases c : Fintype.card V = 99
  · left
    let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    let g : Matrix V V 𝔽 →ₗ[𝔽] (V → 𝔽) :=
      { toFun := fun X i => X i i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have a := LinearMap.finrank_range_add_finrank_ker (Φ)
    have b := image_dimension (LinearMap.ker (Φ)) g
    have l : LinearMap.ker (Φ) ⊓ LinearMap.ker g ≤ LinearMap.range (Φ) := by
      rintro X ⟨m,n⟩
      have s (i j : V) : X i j = X j i := by
        have z : Φ X = 0 := LinearMap.mem_ker.mp m
        have t := congrFun (congrFun z i) j
        rw [transpose_sum_apply,Matrix.zero_apply] at t
        exact CharTwo.add_eq_zero.mp t
      have d (i : V) : X i i = 0 := congrFun (LinearMap.mem_ker.mp n) i
      refine ⟨Matrix.of fun i j => if i < j then X i j else 0,?_⟩
      ext i j
      rw [transpose_sum_apply]
      simp only [Matrix.of_apply]
      rcases lt_trichotomy i j with r|r|r
      · rw [ite_eq_left r,ite_eq_right r.asymm,add_zero]
      · subst r; simp [d]
      · rw [ite_eq_right r.asymm,ite_eq_left r,zero_add,s]
    have k := Submodule.finrank_mono l
    have r := Submodule.finrank_le ((LinearMap.ker (Φ)).map g)
    rw [Module.finrank_fintype_fun_eq_card,c] at r
    rw [Module.finrank_matrix,c] at a
    simp only [Module.finrank_self,mul_one] at a
    omega
  exact .inr c

lemma fixed_dimension (h : G.IsSRGWith 99 14 1 2) :
    2421 ≤ finrank 𝔽 ((LinearMap.ker (D)).map (Φ)) := by
  have a := (transpose_sum_range (V := V)).resolve_right (not_not.mpr h.card)
  have b := between_rank (A) (1 + A)
  have c : finrank 𝔽 (LinearMap.range (A).mulVecLin) *
      finrank 𝔽 (LinearMap.range (1 + A).mulVecLin) ≤ 2430 := by
    have r : finrank 𝔽 (LinearMap.range (A).mulVecLin) = 54 := finrank_binaryImage h
    rw [r]
    have := binary_corank h
    omega
  have e := LinearMap.finrank_range_le ((Φ).domRestrict (LinearMap.range (between (A) (1 + A))))
  have f : LinearMap.range ((Φ).domRestrict (LinearMap.range (between (A) (1 + A)))) =
      (LinearMap.range (between (A) (1 + A))).map (Φ) := LinearMap.range_domRestrict _ _
  rw [f] at e
  have l : LinearMap.range (Φ) ≤ (LinearMap.ker (D)).map (Φ) ⊔
      (LinearMap.range (between (A) (1 + A))).map (Φ) := by
    rintro _ ⟨X,rfl⟩
    have t : Φ X = Φ (X + D X) + D (Φ X) := by
      rw [map_add,bracket_transpose_sum,add_assoc,matrix_same,add_zero]
    rw [t]
    refine Submodule.add_mem_sup ⟨_,?_,rfl⟩ ⟨_,⟨Φ X,rfl⟩,?_⟩
    · change D (X + D X) = 0
      rw [map_add,bracket_twice h,matrix_same]
    · have s : (Φ X)ᵀ = Φ X := by
        change (X + Xᵀ)ᵀ = X + Xᵀ
        rw [transpose_add,transpose_transpose,add_comm]
      change A * Φ X * (1 + A) + (A * Φ X * (1 + A))ᵀ = A * Φ X + Φ X * A
      rw [transpose_mul,transpose_mul,transpose_add,transpose_one,
        _root_.SimpleGraph.transpose_adjMatrix,s]
      have r : A * Φ X * (1 + A) + (1 + A) * (Φ X * A) =
          A * Φ X + Φ X * A + (A * Φ X * A + A * Φ X * A) := by
        simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
        abel
      rw [r,matrix_same,add_zero]
  have k := Submodule.finrank_mono l
  have m := Submodule.finrank_sup_add_finrank_inf_eq ((LinearMap.ker (D)).map (Φ))
    ((LinearMap.range (between (A) (1 + A))).map (Φ))
  omega

def entryForm (V : Type*) [Fintype V] :
    Matrix V V (ZMod 2) →ₗ[ZMod 2] Matrix V V (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun X Y => (X * Yᵀ).trace)
    (fun X Y Z => by rw [Matrix.add_mul,trace_add])
    (fun c X Y => by rw [Matrix.smul_mul,trace_smul])
    (fun X Y Z => by rw [transpose_add,Matrix.mul_add,trace_add])
    (fun c X Y => by rw [transpose_smul,Matrix.mul_smul,trace_smul])

omit [DecidableEq V] in
lemma form_apply (X Y : Matrix V V 𝔽) : entryForm V X Y = ∑ i, ∑ j, X i j * Y i j := by
  change (X * Yᵀ).trace = _
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply]

omit [DecidableEq V] in
lemma bracket_form (X Y : Matrix V V 𝔽) : entryForm V (D X) Y = entryForm V X (D Y) := by
  change ((A * X + X * A) * Yᵀ).trace = (X * (A * Y + Y * A)ᵀ).trace
  rw [transpose_add,transpose_mul,transpose_mul,_root_.SimpleGraph.transpose_adjMatrix,
    Matrix.add_mul,Matrix.mul_add,trace_add,trace_add,Matrix.mul_assoc,trace_mul_comm A,
    Matrix.mul_assoc X A,Matrix.mul_assoc X Yᵀ]

def evenImpulse (x y u v : V) : Matrix V V (ZMod 2) :=
  Matrix.single x y 1 + Matrix.single y x 1 + (Matrix.single u v 1 + Matrix.single v u 1)

lemma impulse_form (X : Matrix V V 𝔽) (x y u v : V) : entryForm V X (evenImpulse x y u v) =
    X x y + X y x + (X u v + X v u) := by
  have t (a b : V) : entryForm V X (Matrix.single a b 1) = X a b := by
    rw [form_apply,sum_eq_single a,sum_eq_single b]
    · simp
    · intro j _ n; simp [n.symm]
    · simp
    · intro i _ n
      exact sum_eq_zero fun j _ => by simp [n.symm]
    · simp
  simp only [evenImpulse,map_add,t]

lemma impulse_even (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    evenImpulse x y u v ∈ S := by
  have e (i j : V) : evenImpulse x y u v i j = (if x = i ∧ y = j then 1 else 0) +
      (if y = i ∧ x = j then 1 else 0) + ((if u = i ∧ v = j then 1 else 0) +
        (if v = i ∧ u = j then 1 else 0)) := by
    simp only [evenImpulse,Matrix.add_apply,Matrix.single_apply]
  have n1 := q.missing h
  have n2 := q.rot.missing h
  have d1 := q.1
  have d2 := q.2.1
  have d3 := q.2.2.1.ne
  have d4 := q.2.2.2.1.ne
  have d5 := q.2.2.2.2.1.ne
  have d6 := q.2.2.2.2.2.ne
  refine ⟨fun i j => ?_,fun i => ?_,fun i j r => ?_,fun i a j b r => ?_⟩
  · simp only [e,and_comm]
    ring
  · have a1 : ¬ (x = i ∧ y = i) := fun s => q.1 (s.1.trans s.2.symm)
    have a2 : ¬ (y = i ∧ x = i) := fun s => q.1 (s.2.trans s.1.symm)
    have a3 : ¬ (u = i ∧ v = i) := fun s => q.2.1 (s.1.trans s.2.symm)
    have a4 : ¬ (v = i ∧ u = i) := fun s => q.2.1 (s.2.trans s.1.symm)
    simp [e,a1,a2,a3,a4]
  · have a1 : ¬ (x = i ∧ y = j) := by rintro ⟨rfl,rfl⟩; exact n1 r
    have a2 : ¬ (y = i ∧ x = j) := by rintro ⟨rfl,rfl⟩; exact n1 r.symm
    have a3 : ¬ (u = i ∧ v = j) := by rintro ⟨rfl,rfl⟩; exact n2 r
    have a4 : ¬ (v = i ∧ u = j) := by rintro ⟨rfl,rfl⟩; exact n2 r.symm
    simp only [e,a1,a2,a3,a4,ite_false,add_zero]
  · have key {x u y v i a j b : V} (q : circuit G x u y v) (r : circuit G i a j b)
        (s : x = i ∧ y = j) : (u = a ∧ v = b) ∨ (v = a ∧ u = b) := by
      obtain ⟨rfl,rfl⟩ := s
      exact common_pair h q r
    by_cases a1 : x = i ∧ y = j
    · rcases key q r a1 with s|s
      · obtain ⟨rfl,rfl⟩ := a1
        obtain ⟨rfl,rfl⟩ := s
        simp [e,d1,d2,d3,d4,d5,d6,d1.symm,d2.symm,d3.symm,d4.symm,d5.symm,d6.symm]
      · obtain ⟨rfl,rfl⟩ := a1
        obtain ⟨rfl,rfl⟩ := s
        simp [e,d1,d2,d3,d4,d5,d6,d1.symm,d2.symm,d3.symm,d4.symm,d5.symm,d6.symm]
    by_cases a2 : y = i ∧ x = j
    · rcases key q.rot.rot r a2 with s|s
      · obtain ⟨rfl,rfl⟩ := a2
        obtain ⟨rfl,rfl⟩ := s
        simp [e,d1,d2,d3,d4,d5,d6,d1.symm,d2.symm,d3.symm,d4.symm,d5.symm,d6.symm]
      · obtain ⟨rfl,rfl⟩ := a2
        obtain ⟨rfl,rfl⟩ := s
        simp [e,d1,d2,d3,d4,d5,d6,d1.symm,d2.symm,d3.symm,d4.symm,d5.symm,d6.symm]
    by_cases a3 : u = i ∧ v = j
    · rcases key q.rot r a3 with s|s
      · obtain ⟨rfl,rfl⟩ := a3
        obtain ⟨rfl,rfl⟩ := s
        simp [e,d1,d2,d3,d4,d5,d6,d1.symm,d2.symm,d3.symm,d4.symm,d5.symm,d6.symm]
      · obtain ⟨rfl,rfl⟩ := a3
        obtain ⟨rfl,rfl⟩ := s
        simp [e,d1,d2,d3,d4,d5,d6,d1.symm,d2.symm,d3.symm,d4.symm,d5.symm,d6.symm]
    by_cases a4 : v = i ∧ u = j
    · rcases key q.rot.rot.rot r a4 with s|s
      · obtain ⟨rfl,rfl⟩ := a4
        obtain ⟨rfl,rfl⟩ := s
        simp [e,d1,d2,d3,d4,d5,d6,d1.symm,d2.symm,d3.symm,d4.symm,d5.symm,d6.symm]
      · obtain ⟨rfl,rfl⟩ := a4
        obtain ⟨rfl,rfl⟩ := s
        simp [e,d1,d2,d3,d4,d5,d6,d1.symm,d2.symm,d3.symm,d4.symm,d5.symm,d6.symm]
    have b1 : ¬ (x = a ∧ y = b) := fun s => by
      rcases key q r.rot s with t|t
      · exact a4 ⟨t.2,t.1⟩
      · exact a3 ⟨t.2,t.1⟩
    have b2 : ¬ (y = a ∧ x = b) := fun s => by
      rcases key q.rot.rot r.rot s with t|t
      · exact a3 ⟨t.2,t.1⟩
      · exact a4 ⟨t.2,t.1⟩
    have b3 : ¬ (u = a ∧ v = b) := fun s => by
      rcases key q.rot r.rot s with t|t
      · exact a1 ⟨t.2,t.1⟩
      · exact a2 ⟨t.2,t.1⟩
    have b4 : ¬ (v = a ∧ u = b) := fun s => by
      rcases key q.rot.rot.rot r.rot s with t|t
      · exact a2 ⟨t.2,t.1⟩
      · exact a1 ⟨t.2,t.1⟩
    simp only [e,a1,a2,a3,a4,b1,b2,b3,b4]

def balancedPairs (G : _root_.SimpleGraph V) : Submodule (ZMod 2) (Matrix V V (ZMod 2)) where
  carrier := {X | (∀ x y, X x y = X y x) ∧ (∀ x, X x x = 0) ∧
    ∀ x u y v, circuit G x u y v → X x y = X u v}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨a,b,d⟩ ⟨a',b',d'⟩
    exact ⟨fun x y => by simp [a x y,a' x y],fun x => by simp [b,b'],
      fun x u y v k => by simp [d x u y v k,d' x u y v k]⟩
  smul_mem' := by
    rintro r X ⟨a,b,d⟩
    exact ⟨fun x y => by simp [a x y],fun x => by simp [b],
      fun x u y v k => by simp [d x u y v k]⟩

local notation "R" => (balancedPairs G ⊓ LinearMap.ker (bracket G))

lemma commuting_dimension (h : G.IsSRGWith 99 14 1 2) :
    2421 + finrank 𝔽 ↥(I₂) ≤ finrank 𝔽 ↥(R) + finrank 𝔽 (S) := by
  have a := annihilator_dimension (S) (I₂) (LinearMap.ker (D)) (entryForm V) inf_le_left (by
    rintro X m Y ⟨_,n⟩
    have n' : D Y = Y := sub_eq_zero.mp (LinearMap.mem_ker.mp n)
    rw [← n',← bracket_form,LinearMap.mem_ker.mp m,map_zero,LinearMap.zero_apply])
  let N := LinearMap.ker (D) ⊓
    LinearMap.ker (LinearMap.lcomp 𝔽 𝔽 (S).subtype ∘ₗ entryForm V)
  have b := image_dimension N (Φ)
  have c := image_dimension (LinearMap.ker (D)) (Φ)
  have l : N ⊓ LinearMap.ker (Φ) ≤ LinearMap.ker (D) ⊓ LinearMap.ker (Φ) :=
    inf_le_inf_right _ inf_le_left
  have k := Submodule.finrank_mono l
  have m : N.map (Φ) ≤ (R) := by
    rintro _ ⟨X,⟨n,o⟩,rfl⟩
    refine ⟨⟨fun x y => add_comm _ _,fun x => two_same _,fun x u y v q => ?_⟩,?_⟩
    · have t : entryForm V X (evenImpulse x y u v) = 0 :=
        LinearMap.congr_fun (LinearMap.mem_ker.mp o) ⟨_,impulse_even h q⟩
      rw [impulse_form] at t
      exact CharTwo.add_eq_zero.mp t
    · change D (Φ X) = 0
      rw [bracket_transpose_sum,LinearMap.mem_ker.mp n,map_zero]
  have r := Submodule.finrank_mono m
  have s := fixed_dimension h
  change _ ≤ finrank 𝔽 N + _ at a
  omega

lemma exterior_exchange (h : G.IsSRGWith 99 14 1 2) {Y : Matrix V V 𝔽} (p : Y ∈ balancedPairs G)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (∑ u ∈ exterior G x y z, Y u y) = ∑ v ∈ exterior G y x z, Y x v := by
  choose f hf uf using fun u (m : u ∈ exterior G x y z) => other_corner h e a b m
  choose g hg ug using fun v (m : v ∈ exterior G y x z) => other_corner h e.symm b a m
  refine sum_bij' f g (fun u m => (hf u m).1) (fun v m => (hg v m).1) ?_ ?_ ?_
  · intro u m
    exact (ug (f u m) (hf u m).1 u ⟨m,(hf u m).2.symm⟩).symm
  · intro v m
    exact (uf (g v m) (hg v m).1 v ⟨m,(hg v m).2.symm⟩).symm
  · intro u m
    obtain ⟨mv,uv⟩ := hf u m
    have l := m
    simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at l mv
    exact p.2.2 _ _ _ _ ⟨l.2.1,mv.2.1.symm,l.2.2.symm,e,mv.2.2,uv.symm⟩

lemma triangle_constant (h : G.IsSRGWith 99 14 1 2) {Y : Matrix V V 𝔽} (p : Y ∈ R)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) : Y y z = Y x z := by
  have o : D Y = 0 := LinearMap.mem_ker.mp p.2
  have t := congrFun (congrFun o x) y
  change (A * Y + Y * A) x y = 0 at t
  rw [Matrix.add_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
    _root_.SimpleGraph.mul_adjMatrix_apply] at t
  have split (x y z : V) (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) (f : V → 𝔽) :
      ∑ w ∈ G.neighborFinset x, f w = f y + f z + ∑ w ∈ exterior G x y z, f w := by
    have m : y ∈ G.neighborFinset x := by simpa using e
    have n : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm,by simpa using a⟩
    rw [← add_sum_erase _ f m,← add_sum_erase _ f n,add_assoc]
    rfl
  rw [split x y z e a b,split y x z e.symm b a,exterior_exchange h p.1 e a b,p.1.2.1 x,
    p.1.2.1 y,zero_add,zero_add] at t
  have s : Y z y + Y x z + (∑ v ∈ exterior G y x z, Y x v + ∑ v ∈ exterior G y x z, Y x v) = 0 := by
    rw [← t]; ring
  rw [two_same,add_zero] at s
  rw [p.1.1 y z]
  exact CharTwo.add_eq_zero.mp s

lemma triangle_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 ↥(R) ≤ finrank 𝔽 ↥(C₂) + 231 := by
  obtain ⟨c⟩ := corners_exist G
  let f : Matrix V V 𝔽 →ₗ[𝔽] (Face G → 𝔽) :=
    { toFun := fun X L => X (c.x L) (c.y L), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  have a := image_dimension (R) f
  have b := Submodule.finrank_le ((R).map f)
  rw [Module.finrank_fintype_fun_eq_card,face_count h] at b
  have l : (R) ⊓ LinearMap.ker f ≤ (C₂) := by
    rintro Y ⟨p,m⟩
    refine ⟨⟨p.1.1,p.1.2.1,fun x y e => ?_,p.1.2.2⟩,p.2⟩
    obtain ⟨z,i,j⟩ := Diagonal.triangle h e
    let L : Face G := ⟨{x,y,z},_root_.SimpleGraph.mem_cliqueFinset_iff.mpr
      (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨e,i,j⟩)⟩
    have o : Y (c.x L) (c.y L) = 0 := congrFun (LinearMap.mem_ker.mp m) L
    have r1 := triangle_constant h p e i j
    have r2 := triangle_constant h p i e j.symm
    have s := p.1.1
    have k : c.x L ∈ ({x,y,z} : Finset V) ∧ c.y L ∈ ({x,y,z} : Finset V) := by
      have w := c.points L
      change ({x,y,z} : Finset V) = _ at w
      rw [w]
      simp
    have n := (c.sides L).1.ne
    simp only [mem_insert,mem_singleton] at k
    rw [s z y] at r2
    rcases k with ⟨k1|k1|k1,k2|k2|k2⟩ <;> rw [k1,k2] at o n
    · exact (n rfl).elim
    · exact o
    · rw [← r2,r1]; exact o
    · rw [s]; exact o
    · exact (n rfl).elim
    · rw [← r2]; exact o
    · rw [← r2,r1,s]; exact o
    · rw [← r2,s]; exact o
    · exact (n rfl).elim
  have k := Submodule.finrank_mono l
  omega

def corners (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (p : V × V) : Finset V :=
  {p.1,p.2} ∪ Diagonal.common G p.1 p.2

def separated (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  univ.filter fun p => p.2 ∈ Diagonal.across G p.1

lemma separated_card (h : G.IsSRGWith 99 14 1 2) : (separated G).card = 8316 := by
  rw [separated,card_filter,Fintype.sum_prod_type]
  have t (x : V) : (∑ y, if y ∈ Diagonal.across G x then 1 else 0) = 84 := by
    rw [← card_filter,filter_mem_eq_inter,univ_inter,Diagonal.count_across h]
  simp only [t,sum_const,card_univ,h.card,smul_eq_mul]

lemma corners_circuit (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    corners G (x,y) = {x,y,u,v} := by
  change {x,y} ∪ Diagonal.common G x y = _
  rw [q.parents h]
  ext i
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

lemma corners_fibre (h : G.IsSRGWith 99 14 1 2) {p : V × V} (m : p ∈ separated G) :
    4 ≤ ((separated G).filter fun r => corners G r = corners G p).card := by
  obtain ⟨x,y⟩ := p
  have n : y ∈ Diagonal.across G x := (mem_filter.mp m).2
  obtain ⟨u,v,q⟩ := circuit_of_across h n
  have s {x u y v : V} (q : circuit G x u y v) : (x,y) ∈ separated G :=
    mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr ⟨q.1,q.missing h⟩⟩
  have l : ({(x,y),(y,x),(u,v),(v,u)} : Finset (V × V)) ⊆
      (separated G).filter fun r => corners G r = corners G (x,y) := by
    intro r t
    simp only [mem_insert,mem_singleton] at t
    rw [mem_filter,corners_circuit h q]
    rcases t with rfl|rfl|rfl|rfl
    · exact ⟨s q,corners_circuit h q⟩
    · refine ⟨s q.rot.rot,(corners_circuit h q.rot.rot).trans ?_⟩
      ext i; simp only [mem_insert,mem_singleton]; tauto
    · refine ⟨s q.rot,(corners_circuit h q.rot).trans ?_⟩
      ext i; simp only [mem_insert,mem_singleton]; tauto
    · refine ⟨s q.rot.rot.rot,(corners_circuit h q.rot.rot.rot).trans ?_⟩
      ext i; simp only [mem_insert,mem_singleton]; tauto
  refine le_trans (le_of_eq ?_) (card_le_card l)
  have d1 := q.1
  have d2 := q.2.1
  have d3 := q.2.2.1.ne
  have d4 := q.2.2.2.1.ne
  have d5 := q.2.2.2.2.1.ne
  have d6 := q.2.2.2.2.2.ne
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;>
    simp [d1,d2,d3,d5,d1.symm,d2.symm,d4.symm,d6.symm]

lemma corners_value (h : G.IsSRGWith 99 14 1 2) {X : Matrix V V 𝔽} (m : X ∈ S) {p r : V × V}
    (a : p ∈ separated G) (b : r ∈ separated G) (e : corners G p = corners G r) :
    X p.1 p.2 = X r.1 r.2 := by
  obtain ⟨x,y⟩ := p
  obtain ⟨i,j⟩ := r
  obtain ⟨u,v,q⟩ := circuit_of_across h (mem_filter.mp a).2
  have n := Diagonal.mem_across.mp (mem_filter.mp b).2
  have k : i ∈ corners G (x,y) ∧ j ∈ corners G (x,y) := by
    rw [e]
    simp [corners]
  rw [corners_circuit h q] at k
  simp only [mem_insert,mem_singleton] at k
  obtain ⟨d,g⟩ := n
  have s := m.2.2.2 _ _ _ _ q
  obtain ⟨_,_,e1,e2,e3,e4⟩ := q
  change X x y = X i j
  change i ≠ j at d
  change ¬ G.Adj i j at g
  rcases k with ⟨rfl|rfl|rfl|rfl,rfl|rfl|rfl|rfl⟩
  · exact (d rfl).elim
  · rfl
  · exact (g e1).elim
  · exact (g e4.symm).elim
  · exact m.1 _ _
  · exact (d rfl).elim
  · exact (g e2.symm).elim
  · exact (g e3).elim
  · exact (g e1.symm).elim
  · exact (g e2).elim
  · exact (d rfl).elim
  · exact s
  · exact (g e4).elim
  · exact (g e3.symm).elim
  · rw [s]; exact m.1 _ _
  · exact (d rfl).elim

lemma even_dimension (h : G.IsSRGWith 99 14 1 2) : finrank 𝔽 (S) ≤ 2079 := by
  let T := (separated G).image (corners G)
  have c : T.card * 4 ≤ 8316 := by
    rw [← separated_card h,card_eq_sum_card_image (corners G),← smul_eq_mul,← sum_const]
    refine sum_le_sum fun t m => ?_
    obtain ⟨p,mp,rfl⟩ := mem_image.mp m
    exact corners_fibre h mp
  choose g mg vg using fun t : T => mem_image.mp t.2
  let f : S →ₗ[𝔽] (T → 𝔽) :=
    { toFun := fun X t => X.1 (g t).1 (g t).2, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  have i : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    rintro ⟨X,m⟩ z
    rw [Submodule.mem_bot]
    apply Subtype.ext
    ext x y
    change X x y = 0
    by_cases a : x = y
    · subst a; exact m.2.1 x
    by_cases b : G.Adj x y
    · exact m.2.2.1 x y b
    have s : (x,y) ∈ separated G := mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr ⟨a,b⟩⟩
    let t : T := ⟨corners G (x,y),mem_image_of_mem _ s⟩
    have o : X (g t).1 (g t).2 = 0 := congrFun (LinearMap.mem_ker.mp z) t
    rw [← o]
    exact corners_value h m s (mg t) (vg t).symm
  have d := LinearMap.finrank_le_finrank_of_injective i
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at d
  omega

theorem parity_rank (h : G.IsSRGWith 99 14 1 2) :
    2 * finrank (ZMod 2) (paritySpace G) +
      finrank (ZMod 2) ((evenSpace G).map (turning G)) ≤ 1968 := by
  have a := turning_split (G := G)
  have b := commuting_dimension h
  have c := triangle_dimension h
  have d := even_dimension h
  rw [parity_even]
  omega

theorem square_rank (h : G.IsSRGWith 99 14 1 2) :
    2 * finrank ℚ (squareSpace G) +
      finrank (ZMod 2) ((evenSpace G).map (turning G)) ≤ 1968 := by
  have a := parity_dimension G
  have b := parity_rank h
  omega

end Conway99.Correspondence
