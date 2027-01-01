module

public import Conway99.BoundaryTurnSites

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

variable {H K : Finset V}

local notation "N" => G.neighborFinset
local notation "F" => Diagonal.across G

local notation "B" => boundaryTurnInternal G

def boundaryTurnLocal (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    Submodule (ZMod 2) (Matrix V V (ZMod 2)) where
  carrier := {X | X ∈ evenSpace G ∧ ∀ i j, Disjoint (corners G (i,j)) H → X i j = 0}
  zero_mem' := ⟨zero_mem _,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨a,b⟩ ⟨p,q⟩
    exact ⟨add_mem a p,fun i j e => by rw [Matrix.add_apply,b i j e,q i j e,add_zero]⟩
  smul_mem' := by
    rintro r X ⟨a,b⟩
    exact ⟨Submodule.smul_mem _ r a,fun i j e => by rw [Matrix.smul_apply,b i j e,smul_zero]⟩

lemma boundaryTurn_impulse (h : G.IsSRGWith 99 14 1 2)
    (q : circuit G x u y v) (m : x ∈ H) : evenImpulse x y u v ∈ boundaryTurnLocal G H := by
  refine ⟨impulse_even h q,fun i j d => ?_⟩
  have n : x ∉ corners G (i,j) := fun a => disjoint_left.mp d a m
  have a : x ≠ i := fun e => n (by simp [corners,e])
  have b : x ≠ j := fun e => n (by simp [corners,e])
  have c : ¬ (u = i ∧ v = j) := by
    rintro ⟨rfl,rfl⟩
    exact n (mem_union_right _ (Diagonal.mem_common.mpr ⟨q.2.2.1.symm,q.2.2.2.2.2⟩))
  have e : ¬ (v = i ∧ u = j) := by
    rintro ⟨rfl,rfl⟩
    exact n (mem_union_right _ (Diagonal.mem_common.mpr ⟨q.2.2.2.2.2,q.2.2.1.symm⟩))
  simp [evenImpulse,a,b,c,e]

omit [Fintype V] [DecidableRel G.Adj] in
lemma boundaryTurn_impulse_row (q : circuit G x u y v) (j : V) :
    evenImpulse x y u v x j = if y = j then 1 else 0 := by
  simp [evenImpulse,Matrix.single_apply,q.1.symm,q.2.2.1.ne.symm,q.2.2.2.2.2.ne]

lemma boundaryTurn_row_rank (h : G.IsSRGWith 99 14 1 2) (H : Finset V) (x : V) :
    finrank 𝔽 (boundaryTurnLocal G H) + (boundaryTurnFresh G H x).card ≤
    finrank 𝔽 (boundaryTurnLocal G (insert x H)) := by
  let U := boundaryTurnFresh G H x
  let f : Matrix V V 𝔽 →ₗ[𝔽] (U → 𝔽) :=
    { toFun := fun Y y => Y x y.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have le : boundaryTurnLocal G H ≤ boundaryTurnLocal G (insert x H) ⊓ LinearMap.ker f := by
    rintro Y ⟨p,q⟩
    refine ⟨⟨p,fun i j d => q i j (d.mono_right (subset_insert _ _))⟩,
      LinearMap.mem_ker.mpr ?_⟩
    funext y
    exact q x y.val (mem_filter.mp y.property).2
  have r : (boundaryTurnLocal G (insert x H)).map f = ⊤ := by
    refine top_unique ?_
    intro g _
    have c : ∀ y : U, ∃ u v, circuit G x u y.val v :=
      fun y => circuit_of_across h (mem_filter.mp y.property).1
    choose u v w using c
    let W := fun y : U => evenImpulse x y.val (u y) (v y)
    refine ⟨∑ y : U, g y • W y,Submodule.sum_mem _ (fun y _ =>
      Submodule.smul_mem _ _ (boundaryTurn_impulse h (w y) (mem_insert_self _ _))),?_⟩
    funext z
    change (∑ y : U, g y • W y) x z.val = g z
    unfold W
    rw [Matrix.sum_apply,sum_eq_single z]
    · rw [Matrix.smul_apply,boundaryTurn_impulse_row (w z),ite_eq_left rfl,smul_eq_mul,mul_one]
    · intro y _ n
      rw [Matrix.smul_apply,boundaryTurn_impulse_row (w y),
        ite_eq_right (fun a => n (Subtype.ext a)),smul_zero]
    · simp
  have a := Submodule.finrank_mono le
  have b := image_dimension (boundaryTurnLocal G (insert x H)) f
  rw [r,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe] at b
  exact (Nat.add_le_add_right a _).trans (by rw [add_comm]; exact b.le)

theorem boundaryTurn_local_size (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    84 * H.card ≤ finrank 𝔽 (boundaryTurnLocal G H) + H.card.choose 2 + 11 * B H := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert x H m ih =>
    have a := boundaryTurn_row_rank h H x
    have b := boundaryTurn_fresh_count h m
    rw [card_insert_of_notMem m,Nat.choose_succ_succ,Nat.choose_one_right,
      show Nat.succ 1 = 2 from rfl,boundaryTurn_insert_internal m]
    omega

end Conway99.Correspondence
