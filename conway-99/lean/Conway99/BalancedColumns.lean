module

public import Conway99.BalancedExchange

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "L" => shift G
local notation "P" => signProjection G
local notation "K" => commutator G

def localModes (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (r : ℚ) (x : V) :=
  Module.End.eigenspace (G.adjMatrix ℚ).mulVecLin r ⊓ LinearMap.ker (atNeighbors G x)

def orderedModes (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (r : ℚ) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | ∀ i, X.col i ∈ localModes G r i}
  add_mem' := fun p q i => (localModes G r i).add_mem (p i) (q i)
  smul_mem' := fun a _ p i => (localModes G r i).smul_mem a (p i)
  zero_mem' := fun i => (localModes G r i).zero_mem

def joinedModes (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  orderedModes G 3 ⊓ (orderedModes G (-4)).comap (exchangeDiagonals G)

def orderedEquiv (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (r : ℚ) :
    orderedModes G r ≃ₗ[ℚ] (∀ i, localModes G r i) where
  toFun X i := ⟨X.val.col i,X.property i⟩
  invFun v := ⟨Matrix.of fun i j => (v j).val i,fun i => (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq V] in
lemma ordered_iff {r : ℚ} : X ∈ orderedModes G r ↔
    A * X = r • X ∧ ∀ ⦃i j⦄, G.Adj i j → X i j = 0 := by
  change (∀ i, X.col i ∈ localModes G r i) ↔ _
  constructor
  · intro p
    constructor
    · ext i j
      exact congrFun (Module.End.mem_eigenspace_iff.mp (p j).1) i
    intro i j e
    have d := LinearMap.mem_ker.mp (p j).2
    exact congrFun d ⟨i,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e.symm⟩
  rintro ⟨t,a⟩ i
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    funext j
    exact congrArg (fun M => M j i) t
  apply LinearMap.mem_ker.mpr
  funext j
  exact a ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp j.property).symm

theorem ordered_ranks (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (orderedModes G 3) = 3960 ∧
      Module.finrank ℚ (orderedModes G (-4)) = 2970 := by
  have t (i : V) : Module.finrank ℚ (localModes G 3 i) = 40 := (local_dimensions h i).1
  have s (i : V) : Module.finrank ℚ (localModes G (-4) i) = 30 := (local_dimensions h i).2
  rw [(orderedEquiv G 3).finrank_eq,(orderedEquiv G (-4)).finrank_eq,
    Module.finrank_pi_fintype,Module.finrank_pi_fintype]
  simp [t,s,h.card]

theorem joined_recovery (p : X ∈ joinedModes G) :
    (2 : ℚ) • (A * P X + (4 : ℚ) • P X) = (7 : ℚ) • X := by
  have t := (ordered_iff.mp p.1).1
  have z := (ordered_iff.mp (show X - (2 : ℚ) • P X ∈ orderedModes G (-4) from p.2)).1
  rw [Matrix.mul_sub,Matrix.mul_smul,t] at z
  linear_combination (norm := module) -z

lemma sign_transposed (h : G.IsSRGWith 99 14 1 2) (Y : Matrix V V ℚ) :
    P Yᵀ = P Y := by
  ext i j
  by_cases n : j ∈ Diagonal.across G i
  · obtain ⟨a,b,c⟩ := circuit_of_across h n
    rw [sign_circuit h _ c,sign_circuit h _ c]
    simp only [transpose_apply]
    ring
  rw [sign_apply,sign_apply,ite_eq_right n,ite_eq_right n]

lemma sign_left (h : G.IsSRGWith 99 14 1 2) (s : Opposed G X) :
    P (L X) = (2 : ℚ) • P (A * X) + X := by
  have a := sign_transposed (G := G) h (A * X)
  rw [transpose_mul,s.symm.eq,TriangleForest.adjMatrix_transpose] at a
  rw [shift_apply,map_add,map_add,a,(sign_proj h).map_id _ s]
  module

theorem joined_projection (h : G.IsSRGWith 99 14 1 2) (p : X ∈ joinedModes G) :
    P X ∈ balancedSpace G := by
  have s : Opposed G (P X) := (sign_proj h).map_mem X
  have t := joined_recovery p
  have z : P (L (P X)) = 0 := by
    have q := congrArg P t
    rw [map_smul,map_add,map_smul,(sign_proj h).map_id _ s,map_smul] at q
    rw [sign_left h s]
    linear_combination (norm := module) q
  refine ⟨s,?_,fun _ _ _ _ => zero_projection_equal h (shift_symm s.symm) z⟩
  intro i j e
  have a := congrArg (fun M => M j i) t
  rw [Matrix.smul_apply,Matrix.add_apply,symm_adj s.symm,Matrix.smul_apply,s.edge e.symm,
    Matrix.smul_apply,(ordered_iff.mp p.1).2 e.symm,smul_zero,smul_zero,add_zero,smul_eq_mul] at a
  linarith
lemma balanced_sign_zero (h : G.IsSRGWith 99 14 1 2) (p : Balanced G X) :
    P (L X) = 0 := by
  have t := shift_symm (G := G) p.symm
  ext i j
  by_cases n : j ∈ Diagonal.across G i
  · obtain ⟨a,b,c⟩ := circuit_of_across h n
    rw [sign_circuit h _ c,t.apply i j,t.apply a b,p.equal c,Matrix.zero_apply]
    ring
  rw [sign_apply,ite_eq_right n,Matrix.zero_apply]

theorem joined_image (h : G.IsSRGWith 99 14 1 2) :
    (joinedModes G).map P = balancedSpace G := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨X,p,rfl⟩
    exact joined_projection h p
  intro X p
  have t : Balanced G X := p
  let Y := A * X - (-4 : ℚ) • X
  have s : Y ∈ orderedModes G 3 :=
    fun i => balanced_column h t i (by norm_num) (by norm_num)
  have f : A * X - (3 : ℚ) • X ∈ orderedModes G (-4) :=
    fun i => balanced_column h t i (by norm_num) (by norm_num)
  have a : P Y = (7/2 : ℚ) • X := by
    have d := balanced_sign_zero h t
    rw [sign_left h t.toOpposed] at d
    unfold Y
    rw [map_sub,map_smul,(sign_proj h).map_id _ t.toOpposed]
    linear_combination (norm := module) (1/2 : ℚ) • d
  have e : exchangeDiagonals G Y = A * X - (3 : ℚ) • X := by
    change Y - (2 : ℚ) • P Y = _
    rw [a]
    unfold Y
    module
  have m : Y ∈ joinedModes G := ⟨s,Submodule.mem_comap.mpr (by rwa [e])⟩
  refine ⟨_,(joinedModes G).smul_mem (2/7 : ℚ) m,?_⟩
  rw [map_smul,a]
  module

theorem joined_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (joinedModes G) = Module.finrank ℚ (balancedSpace G) := by
  have i : joinedModes G ⊓ LinearMap.ker P = ⊥ := by
    refine bot_unique ?_
    rintro X ⟨p,q⟩
    have d := joined_recovery p
    rw [show P X = 0 from q,Matrix.mul_zero,smul_zero,add_zero,smul_zero,eq_comm,smul_eq_zero] at d
    exact (Submodule.mem_bot ℚ).mpr (d.resolve_left (by norm_num))
  have a := restrict_rank (joinedModes G) P
  rw [joined_image h,i,finrank_bot,add_zero] at a
  exact a.symm

def jointSpan (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  orderedModes G 3 ⊔ (orderedModes G (-4)).map (exchangeDiagonals G)

lemma exchange_twice (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    exchangeDiagonals G (exchangeDiagonals G X) = X := by
  change X - (2 : ℚ) • P X - (2 : ℚ) • P (X - (2 : ℚ) • P X) = _
  rw [map_sub,map_smul,(sign_proj h).map_id _ ((sign_proj h).map_mem X)]
  module

theorem joint_identity (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (jointSpan G) + Module.finrank ℚ (balancedSpace G) = 6930 := by
  have i : Function.Injective (exchangeDiagonals G) :=
    Function.LeftInverse.injective (exchange_twice h)
  have e : (orderedModes G (-4)).map (exchangeDiagonals G) =
      (orderedModes G (-4)).comap (exchangeDiagonals G) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,p,rfl⟩
      exact Submodule.mem_comap.mpr (by rwa [exchange_twice h])
    intro X p
    exact ⟨_,p,exchange_twice h X⟩
  have a := Submodule.finrank_sup_add_finrank_inf_eq (orderedModes G 3)
    ((orderedModes G (-4)).map (exchangeDiagonals G))
  have b := restrict_rank (orderedModes G (-4)) (exchangeDiagonals G)
  rw [LinearMap.ker_eq_bot.mpr i,inf_bot_eq,finrank_bot,add_zero,(ordered_ranks h).2] at b
  rw [(ordered_ranks h).1,b] at a
  rw [← joined_rank h,jointSpan,joinedModes,← e]
  exact a

end Conway99.Correspondence
