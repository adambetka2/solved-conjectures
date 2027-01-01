module

public import Conway99.ChannelBoundary
public import Conway99.TripleCounts

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal Module

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X : Matrix V V ℚ} {x : V}

def channelColumn (x : V) : Matrix V V ℚ →ₗ[ℚ] (V → ℚ) where
  toFun X i := X i x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def commutingPairs (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | squareChannel G X = X ∧ ∀ j, j ∉ across G x → ∀ i, X i j = 0}
  zero_mem' := ⟨map_zero _,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨by rw [map_add,a,c],fun j n i => by rw [Matrix.add_apply,b j n,d j n,add_zero]⟩
  smul_mem' := by
    rintro t X ⟨a,b⟩
    exact ⟨by rw [map_smul,a],fun j n i => by rw [Matrix.smul_apply,b j n,smul_zero]⟩

def CommutingBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ x : V,
    2 * finrank ℚ (squareSpace G) ≤ 1011 + finrank ℚ (commutingPairs G x)

def CommutingSite : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ x p : V, p ∈ across G x →
    2 * finrank ℚ (squareSpace G) ≤ 1081 +
      finrank ℚ ↥(commutingPairs G x ⊓ LinearMap.ker (channelColumn p))

def ExteriorReading : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ (x : V) (X : Matrix V V ℚ), X ∈ commutingPairs G x →
    (∀ i u j v, circuit G i u j v → i ∈ across G x → u ∈ across G x →
      j ∈ across G x → v ∈ across G x → X i j = 0 ∨ X u v = 0) → X = 0

local notation "F" => squareChannel G
local notation "S" => channelSwap G
local notation "T" => channelTurn G
local notation "A" => G.adjMatrix ℚ

lemma fixed_data (h : G.IsSRGWith 99 14 1 2) (p : F X = X) :
    X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ ⦃i j⦄, G.Adj i j → X i j = 0) ∧
    onesMatrix V * X = 0 ∧ X * onesMatrix V = 0 := by
  obtain ⟨a,_,b⟩ := channel_fixed h p
  have t := channel_far_props (G := G) X
  rw [b] at t
  have z := channel_turn_rows h (T X)
  rw [a] at z
  exact ⟨t.1,t.2.1,t.2.2,channel_symmetric_center t.1 z,z⟩

lemma fixed_swap (h : G.IsSRGWith 99 14 1 2) (p : F X = X) : F (S X) = S X := by
  obtain ⟨a,b,_⟩ := channel_fixed h p
  change S (T (S X)) = S X
  rw [b,a,b]

omit [DecidableEq V] in
lemma channel_total (c : onesMatrix V * X = 0) (j : V) : ∑ i, X i j = 0 := by
  simpa [Matrix.mul_apply,onesMatrix] using congrFun (congrFun c j) j

lemma column_budget (U : Submodule ℚ (Matrix V V ℚ)) (L : Matrix V V ℚ →ₗ[ℚ] (V → ℚ))
    (s : Finset V) (hs : s.Nonempty)
    (a : ∀ X ∈ U, ∑ i, L X i = 0) (b : ∀ X ∈ U, ∀ i ∉ s, L X i = 0) :
    finrank ℚ (U.map L) ≤ s.card - 1 := by
  obtain ⟨p,hp⟩ := hs
  let R : U.map L →ₗ[ℚ] (↥(s.erase p) → ℚ) :=
    { toFun := fun f i => f.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective R := by
    apply (injective_iff_map_eq_zero R).mpr
    rintro ⟨_,X,m,rfl⟩ z
    have d (i : V) (n : i ≠ p) : L X i = 0 := by
      by_cases t : i ∈ s
      · exact congrFun z ⟨i,mem_erase.mpr ⟨n,t⟩⟩
      exact b X m i t
    apply Subtype.ext
    funext i
    by_cases n : i = p
    · subst i
      have q := a X m
      rw [sum_eq_single_of_mem p (mem_univ _) (fun j _ => d j)] at q
      exact q
    exact d i n
  simpa only [finrank_pi,Fintype.card_coe,card_erase_of_mem hp] using
    LinearMap.finrank_le_finrank_of_injective inj

lemma root_budget (h : G.IsSRGWith 99 14 1 2) (x : V)
    (U : Submodule ℚ (Matrix V V ℚ)) (L : Module.End ℚ (Matrix V V ℚ))
    (a : ∀ X ∈ U, F (L X) = L X) :
    finrank ℚ (U.map ((channelColumn x).comp L)) ≤ 83 := by
  have d := count_across h x
  have t := column_budget U ((channelColumn x).comp L) (across G x)
    (card_pos.mp (by omega)) (fun X m => channel_total (fixed_data h (a X m)).2.2.2.1 x)
  rw [d] at t
  apply t
  intro X m i n
  obtain ⟨_,q,e,_⟩ := fixed_data h (a X m)
  by_cases r : x = i
  · subst i; exact q x
  exact e (show G.Adj x i from by_contra fun y => n (mem_across.mpr ⟨r,y⟩)).symm

lemma fixed_boundary (h : G.IsSRGWith 99 14 1 2) (p : F X = X)
    (a : ∀ i, X i x = 0) (b : ∀ i, S X i x = 0) :
    (∀ j ∈ G.neighborFinset x, ∀ i ∉ across G x, X i j = 0) ∧
    boundaryRead G x X ∈ LinearMap.ker (boundaryIncidence G x)ᵀ.mulVecLin := by
  obtain ⟨s,d,e,c,r⟩ := fixed_data h p
  have n (j : V) (hj : j ∈ G.neighborFinset x) (i : V) (hi : i ∉ across G x) :
      X i j = 0 := by
    by_cases q : i = j
    · subst i; exact d j
    by_cases u : G.Adj i j
    · exact e u
    by_cases v : x = i
    · subst i; rw [s.apply j x,a]
    have xi : G.Adj x i := by_contra fun t => hi (mem_across.mpr ⟨v,t⟩)
    obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset V).card < (common G i j).card by
        rw [card_singleton,two h (mem_across.mpr ⟨q,u⟩)]; decide)
    obtain ⟨iy,jy⟩ := mem_common.mp hy
    have l : circuit G y i x j :=
      ⟨by simpa using ny,q,iy.symm,xi.symm,(G.mem_neighborFinset _ _).mp hj,jy⟩
    have w := channel_swap_circuit h X l
    rw [b,s.apply i j] at w
    linarith
  refine ⟨n,boundary_margins e ?_ ?_⟩
  · intro i
    obtain ⟨t,z,_⟩ := channel_fixed h p
    have f := fixed_data h (fixed_swap h p)
    have l := channel_turn_right h f.2.2.2.2
    rw [show T (S X) = X by rw [z,t],channel_root_right r,channel_root_left f.2.2.2.1] at l
    have w := congrFun (congrFun l i) x
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      _root_.SimpleGraph.mul_adjMatrix_apply,_root_.SimpleGraph.adjMatrix_mul_apply,a,b,
      sum_const_zero] at w
    linarith
  · intro j hj
    rw [← channel_total c j]
    exact sum_subset (subset_univ _) fun i _ => n j hj i

theorem commuting_bound : CommutingBound := by
  intro V _ _ G _ h x
  let U := LinearMap.ker ((squareChannel G) - LinearMap.id)
  let L := (channelColumn x).comp (LinearMap.id (M := Matrix V V ℚ) (R := ℚ))
  let D := (channelColumn x).comp (channelSwap G)
  let H := U ⊓ LinearMap.ker L
  let K := H ⊓ LinearMap.ker D
  have fix (X : Matrix V V ℚ) (m : X ∈ U) : (squareChannel G) X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp m)
  have f (X : Matrix V V ℚ) (m : X ∈ K) := fixed_boundary (x := x) h (fix X m.1.1)
    (congrFun (LinearMap.mem_ker.mp m.1.2)) (congrFun (LinearMap.mem_ker.mp m.2))
  have g : K.map (boundaryRead G x) ≤ LinearMap.ker (boundaryIncidence G x)ᵀ.mulVecLin := by
    rintro _ ⟨X,m,rfl⟩
    exact (f X m).2
  have k : K ⊓ LinearMap.ker (boundaryRead G x) ≤ commutingPairs G x := by
    rintro X ⟨m,z⟩
    refine ⟨fix X m.1.1,?_⟩
    intro j n i
    by_cases t : x = j
    · subst j; exact congrFun (LinearMap.mem_ker.mp m.1.2) i
    have hj := (G.mem_neighborFinset x j).mpr (by_contra fun e => n (mem_across.mpr ⟨t,e⟩))
    by_cases u : i ∈ across G x
    · by_cases e : G.Adj i j
      · exact (fixed_data h (fix X m.1.1)).2.2.1 e
      exact congrFun (LinearMap.mem_ker.mp z) ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨u,hj⟩,e⟩⟩
    exact (f X m).1 j hj i u
  have a : finrank ℚ (U.map L) ≤ 83 := root_budget h x U LinearMap.id fix
  have b : finrank ℚ (H.map D) ≤ 83 := root_budget h x H (channelSwap G) fun X m => fixed_swap h (fix X m.1)
  have c := Submodule.finrank_mono g
  rw [boundary_budget h x] at c
  have d := Submodule.finrank_mono k
  have r := restrict_rank U L
  have s := restrict_rank H D
  have t := restrict_rank K (boundaryRead G x)
  have u : finrank ℚ U = 2 * finrank ℚ (squareSpace G) + 66 := channel_dimension h
  unfold K H at *
  omega

theorem commuting_site : CommutingSite := by
  intro V _ _ G _ h x p hp
  have d := Independent.pair_size h hp
  have t := column_budget (commutingPairs G x) (channelColumn p)
    (Independent.remnant G (across G x) p) (card_pos.mp (by omega))
    (fun X m => channel_total (fixed_data h m.1).2.2.2.1 p)
  rw [d] at t
  have a : finrank ℚ ((commutingPairs G x).map (channelColumn p)) ≤ 70 := by
    apply t
    intro X m i n
    obtain ⟨s,q,e,_⟩ := fixed_data h m.1
    change X i p = 0
    rw [s.apply p i]
    by_cases b : i ∈ across G x
    · by_cases r : i = p
      · subst i; exact q p
      exact e (by_contra fun y => n (mem_filter.mpr ⟨b,r,y⟩))
    exact m.2 i b p
  have b := commuting_bound h x
  have c := restrict_rank (commutingPairs G x) (channelColumn p)
  omega

theorem commuting_threshold (h : G.IsSRGWith 99 14 1 2)
    (w : finrank ℚ (commutingPairs G x) ≤ 90) : finrank ℚ (squareSpace G) ≤ 550 := by
  have t := commuting_bound h x
  omega

theorem commuting_survivors (h : G.IsSRGWith 99 14 1 2)
    (m : 551 ≤ finrank ℚ (squareSpace G)) (x : V) :
    91 ≤ finrank ℚ (commutingPairs G x) ∧ ∀ p ∈ across G x,
      21 ≤ finrank ℚ ↥(commutingPairs G x ⊓ LinearMap.ker (channelColumn p)) := by
  have t := commuting_bound h x
  refine ⟨by omega,fun p hp => ?_⟩
  have a := commuting_site h x p hp
  omega

end Conway99.Correspondence
