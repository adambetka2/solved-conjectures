module

public import Conway99.BoundaryTurnBalance

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix (ZMod 2)
local notation "D" => bracket G
local notation "S" => evenSpace G
local notation "T" => turning G
local notation "I₂" => (evenSpace G ⊓ LinearMap.ker (bracket G - LinearMap.id))
local notation "C₂" => (evenSpace G ⊓ LinearMap.ker (bracket G))
local notation "R" => (balancedPairs G ⊓ LinearMap.ker (bracket G))

variable {X Y : Matrix V V 𝔽} {f g : V → 𝔽}

def boundaryTurnMask (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V (ZMod 2) →ₗ[ZMod 2] Matrix V V (ZMod 2) where
  toFun X := Matrix.of fun i j => if i = j ∨ G.Adj i j then 0 else X i j
  map_add' X Y := by ext i j; simp only [Matrix.of_apply,Matrix.add_apply]; split <;> simp
  map_smul' c X := by ext i j; simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]; split <;> simp

lemma boundaryTurnMask_apply (q : circuit G x u y v) (h : G.IsSRGWith 99 14 1 2) :
    boundaryTurnMask G X x y = X x y := by
  exact ite_eq_right (not_or.mpr ⟨q.1,q.missing h⟩)

lemma boundaryTurnMask_mem (h : G.IsSRGWith 99 14 1 2)
    (s : ∀ i j, X i j = X j i) (e : ∀ i a j b, circuit G i a j b → X i j = X a b) :
    boundaryTurnMask G X ∈ S := by
  refine ⟨?_,fun i => ite_eq_left (Or.inl rfl),fun i j a => ite_eq_left (Or.inr a),?_⟩
  · intro i j
    simp only [boundaryTurnMask,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
    by_cases n : i = j
    · rw [n]
    by_cases a : G.Adj i j
    · rw [ite_eq_left (Or.inr a),ite_eq_left (Or.inr a.symm)]
    rw [ite_eq_right (not_or.mpr ⟨n,a⟩),
      ite_eq_right (not_or.mpr ⟨Ne.symm n,fun f => a f.symm⟩),s]
  intro i a j b q
  rw [boundaryTurnMask_apply q h,boundaryTurnMask_apply q.rot h,e i a j b q]

lemma boundaryTurn_edges (h : G.IsSRGWith 99 14 1 2) (e : X ∈ edgeChains G) :
    T X = 0 := by
  rw [boundaryTurn_eq_zero]
  intro i a j b q
  have t := (perimeter_face h e).2.2.2 i a j b q
  change X i j + D X i j = X a b + D X a b at t
  rwa [e.2 i j (q.missing h),e.2 a b (q.rot.missing h),zero_add,zero_add] at t

lemma boundaryTurn_diagonal (h : G.IsSRGWith 99 14 1 2) (f : V → 𝔽) :
    T (Matrix.diagonal f) = 0 := by
  have z (x y : V) (e : ¬ G.Adj x y) : D (Matrix.diagonal f) x y = 0 := by
    change (A * Matrix.diagonal f + Matrix.diagonal f * A) x y = 0
    rw [Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
    have w : A x y = 0 := ite_eq_right e
    rw [w,zero_mul,mul_zero,zero_add]
  rw [boundaryTurn_eq_zero]
  exact fun i a j b q => (z i j (q.missing h)).trans (z a b (q.rot.missing h)).symm

theorem boundaryTurn_mask (h : G.IsSRGWith 99 14 1 2) (s : ∀ i j, X i j = X j i) :
    T (boundaryTurnMask G X) = T X := by
  let W : Matrix V V 𝔽 := Matrix.of fun i j => if G.Adj i j then X i j else 0
  have w : W ∈ edgeChains G := by
    refine ⟨fun i j => ?_,fun i j e => ite_eq_right e⟩
    change (if G.Adj i j then X i j else 0) = if G.Adj j i then X j i else 0
    by_cases e : G.Adj i j
    · rw [ite_eq_left e,ite_eq_left e.symm,s]
    rw [ite_eq_right e,ite_eq_right fun a => e a.symm]
  have dec : X = boundaryTurnMask G X + W + Matrix.diagonal (fun i => X i i) := by
    ext i j
    rw [Matrix.add_apply,Matrix.add_apply]
    change X i j = (if i = j ∨ G.Adj i j then 0 else X i j) +
      (if G.Adj i j then X i j else 0) + _
    by_cases n : i = j
    · subst j
      simp
    rw [Matrix.diagonal_apply_ne _ n,add_zero]
    by_cases e : G.Adj i j <;> simp [e,n]
  exact ((congrArg (T) dec).trans (by
    rw [map_add,map_add,boundaryTurn_edges h w,boundaryTurn_diagonal h,add_zero,add_zero])).symm

end Conway99.Correspondence
