module

public import Conway99.BalancedReflection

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

local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G

variable {i j l : V} {M : Matrix V V ℚ}

def squareFields (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (farMode G 3 ⊔ negativeBlock G) ⊓ LinearMap.ker (signProjection G)

def fieldColumn (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Matrix V V ℚ →ₗ[ℚ] (Diagonal.across G x → ℚ) where
  toFun M y := M x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def blankFields (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  squareFields G ⊓ LinearMap.ker (fieldColumn G x)

def FieldObservation : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∃ x : V, blankFields G x = ⊥

def BalancedCeiling : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → Module.finrank ℚ (balancedSpace G) ≤ 233

def BalancedCrossing : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → Module.finrank ℚ (balancedSpace G) ≤ 99
lemma field_iff : M ∈ squareFields G ↔
    ∃ X ∈ farMode G 3, ∃ Y ∈ negativeBlock G, P X = P Y ∧ X - Y = M := by
  constructor
  · rintro ⟨m,z⟩
    obtain ⟨X,p,Y,q,rfl⟩ := Submodule.mem_sup.mp m
    refine ⟨X,p,-Y,(negativeBlock G).neg_mem q,?_,by rw [sub_neg_eq_add]⟩
    have d := LinearMap.mem_ker.mp z
    rw [map_add] at d
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left d
  rintro ⟨X,p,Y,q,t,rfl⟩
  refine ⟨Submodule.sub_mem _ (Submodule.mem_sup_left p)
    (Submodule.mem_sup_right q),LinearMap.mem_ker.mpr ?_⟩
  rw [map_sub,t,sub_self]

lemma field_image :
    (squareFields G).map (firstPart G) = matchingSpace G := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨M,p,rfl⟩
    obtain ⟨X,a,Y,b,t,rfl⟩ := field_iff.mp p
    rw [first_part_apply a b]
    exact ⟨a,Submodule.mem_comap.mpr ⟨_,b,t.symm⟩⟩
  rintro X ⟨p,q⟩
  obtain ⟨Y,y,e⟩ := Submodule.mem_comap.mp q
  exact ⟨X-Y,field_iff.mpr ⟨_,p,_,y,e.symm,rfl⟩,first_part_apply p y⟩

lemma field_kernel :
    squareFields G ⊓ LinearMap.ker (firstPart G) = negativeForms G := by
  refine le_antisymm ?_ ?_
  · rintro M ⟨p,z⟩
    obtain ⟨X,a,Y,b,t,rfl⟩ := field_iff.mp p
    have e := LinearMap.mem_ker.mp z
    rw [first_part_apply a b] at e
    rw [e,zero_sub]
    rw [e,map_zero] at t
    exact (negativeForms G).neg_mem ⟨b,LinearMap.mem_ker.mpr t.symm⟩
  intro M p
  refine ⟨⟨Submodule.mem_sup_right p.1,p.2⟩,LinearMap.mem_ker.mpr ?_⟩
  change (1/14 : ℚ) • (L M + (7 : ℚ) • M) = 0
  rw [negative_shift p,neg_smul,neg_add_cancel,smul_zero]

theorem field_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareFields G) = Module.finrank ℚ (periodSpace G) + 1 := by
  have a := restrict_rank (squareFields G) (firstPart G)
  rw [field_image,field_kernel] at a
  have b := restrict_rank (negativeBlock G) P
  rw [negative_block_rank h] at b
  change Module.finrank ℚ (negativeImage G) + Module.finrank ℚ (negativeForms G) = _ at b
  have c := negative_rank h
  have d := matching_periods h
  omega

theorem field_dimension (h : G.IsSRGWith 99 14 1 2) (x : V) :
    Module.finrank ℚ ((squareFields G).map (fieldColumn G x)) +
      Module.finrank ℚ (blankFields G x) = Module.finrank ℚ (periodSpace G) + 1 := by
  rw [← field_rank h]
  exact restrict_rank (squareFields G) (fieldColumn G x)

theorem observation_bound (h : G.IsSRGWith 99 14 1 2) (x : V) :
    Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (edgeKernel G) +
      Module.finrank ℚ (negativeTests G) ≤ 233 + 2 * Module.finrank ℚ (blankFields G x) := by
  have a := field_dimension h x
  have b := ((squareFields G).map (fieldColumn G x)).finrank_le
  rw [Module.finrank_pi,Fintype.card_coe,Diagonal.count_across h] at b
  have c := (matching_interval h).2
  have d := matching_periods h
  omega

theorem observation_ceiling.{w} : FieldObservation.{w} → BalancedCeiling.{w} := by
  intro f V _ _ G _ h
  obtain ⟨x,b⟩ := f h
  have a := observation_bound h x
  rw [b,finrank_bot] at a
  omega

end Conway99.Correspondence
