module

public import Conway99.MirrorRestriction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


variable {W : Matrix V V ℚ}
local notation "A" => G.adjMatrix ℚ
local notation "Z" => channelSwap G W
local notation "U" => commutingPairs G x
local notation "O" => across G x

def mirrorPair (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x p q : V) :=
  commutingPairs G x ⊓ LinearMap.ker (swapColumn G p) ⊓ LinearMap.ker (mirrorProjection G q)

theorem mirror_eigen (h : G.IsSRGWith 99 14 1 2) (c : W ∈ U) (q : V) :
    mirrorProjection G q W = 0 ↔ ((Z).col q) ∈ eigenspaceE G := by
  rw [mem_eigenspaceE_iff]
  constructor
  · intro l
    funext j
    have d := mirror_project h c q j
    rw [l,Pi.zero_apply] at d
    change (A * Z) j q = 3 * Z j q
    linarith
  intro l
  funext j
  have d : (A * Z) j q = 3 * Z j q := congrFun l j
  rw [mirror_project h c,d,sub_self,zero_div,Pi.zero_apply]

theorem mirror_support (h : G.IsSRGWith 99 14 1 2) (c : W ∈ U)
    (l : mirrorProjection G q W = 0) (t : Z i q ≠ 0) : i ∈ far G x q := by
  refine commuting_mirror_far h c (by_contra fun n => t ?_) t
  have r := commuting_mirror h c n q
  have e := (mem_eigenspaceE_iff _).mp ((mirror_eigen h c q).mp l)
  have f : (A * Z) i q = 3 * Z i q := congrFun e i
  linarith

theorem mirror_pair_iff (h : G.IsSRGWith 99 14 1 2) :
    W ∈ mirrorPair G x p q ↔ W ∈ U ∧ (Z).col p = 0 ∧ (Z).col q ∈ eigenspaceE G ∧
      ∀ i ∉ far G x q, Z i q = 0 := by
  constructor
  · rintro ⟨⟨c,f⟩,s⟩
    have t := LinearMap.mem_ker.mp s
    exact ⟨c,LinearMap.mem_ker.mp f,(mirror_eigen h c q).mp t,fun i n =>
      by_contra fun z => n (mirror_support h c t z)⟩
  rintro ⟨c,f,t,_⟩
  exact ⟨⟨c,LinearMap.mem_ker.mpr f⟩,LinearMap.mem_ker.mpr ((mirror_eigen h c q).mpr t)⟩

theorem mirror_pair_bound (h : G.IsSRGWith 99 14 1 2) (m : p ∈ O) (n : q ∈ O) :
    finrank ℚ U ≤ 86 + finrank ℚ (mirrorPair G x p q) := by
  have r := image_dimension U (swapColumn G p)
  have s := image_dimension (U ⊓ LinearMap.ker (swapColumn G p)) (mirrorProjection G q)
  have t := commuting_mirror_rank h m
  have u := (Submodule.finrank_mono (Submodule.map_mono (f := mirrorProjection G q)
    (show U ⊓ LinearMap.ker (swapColumn G p) ≤ U from inf_le_left))).trans (mirror_rank h n)
  unfold mirrorPair
  omega

theorem mirror_survivors (h : G.IsSRGWith 99 14 1 2) (m : p ∈ O) (n : q ∈ O)
    (d : 91 ≤ finrank ℚ U ∨ 551 ≤ finrank ℚ (squareSpace G)) :
    5 ≤ finrank ℚ (mirrorPair G x p q) := by
  have t := commuting_bound h x
  have e := mirror_pair_bound h m n
  omega

theorem mirror_target (h : G.IsSRGWith 99 14 1 2) (m : p ∈ O) (n : q ∈ O)
    (e : finrank ℚ (mirrorPair G x p q) ≤ 4) :
    finrank ℚ U ≤ 90 ∧ finrank ℚ (squareSpace G) ≤ 550 := by
  have t := mirror_pair_bound h m n
  have u : finrank ℚ U ≤ 90 := by omega
  exact ⟨u,commuting_threshold h u⟩

end Conway99.Correspondence
