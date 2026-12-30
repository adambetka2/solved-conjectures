module

public import Conway99.ResidueCorners

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "E₇" => residuePlus G
local notation "F₇" => residueMinus G
local notation "P₇" => residueForms (residuePlus G) (residueMinus G)
local notation "T₇" => residueKernel G

variable {X : Matrix V V 𝔽} {x y u v : V}

local notation "S₇" => PrismRank.seidel G
local notation "A₇" => G.adjMatrix 𝔽
local notation "H₇" => residueMerged G
local notation "U₇" => residueOverlap G

variable {w : ↥(residueSites G) → 𝔽}

local notation "Y₇" => residueMatrix G w
local notation "C₇" => residueCompatible G
local notation "B₇" => residueObstruction G

def residueReadStar (G : _root_.SimpleGraph V) (x : V) :
    (V → 𝔽) →ₗ[𝔽] (↥(G.neighborSet x) → 𝔽) where
  toFun z i := z i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def residueReadColumn (x : V) : Matrix V V 𝔽 →ₗ[𝔽] (V → 𝔽) where
  toFun Z i := Z i x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def residuePin (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  residueKernel G ⊓ LinearMap.ker (residueReadColumn x)

def residueDouble (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  residuePin G x ⊓ LinearMap.ker (residueReadColumn y)

lemma residue_star_range (h : G.IsSRGWith 99 14 1 2) (x : V)
    {K : Submodule 𝔽 (V → 𝔽)} (e : U₇ ≤ K) :
    K.map (residueReadStar G x) = ⊤ := by
  refine eq_top_iff.mpr fun u _ => ?_
  obtain ⟨z,m,a⟩ := residue_interpolate h x u
  exact ⟨z,e m,funext a⟩

lemma residue_star_dimensions (h : G.IsSRGWith 99 14 1 2) (x : V)
    {K : Submodule 𝔽 (V → 𝔽)} (e : U₇ ≤ K) :
    14 + finrank 𝔽 ↥(K ⊓ LinearMap.ker (residueReadStar G x)) = finrank 𝔽 K := by
  have t := residue_restrict_rank K (residueReadStar G x)
  rw [residue_star_range h x e,finrank_top,finrank_pi,
    _root_.SimpleGraph.card_neighborSet_eq_degree,h.regular] at t
  exact t

omit [DecidableEq V] in
lemma residue_overlap_merged : U₇ ≤ H₇ :=
  fun _ m => residue_sup_le (Submodule.mem_sup_left m.1)

theorem residue_pin_block (h : G.IsSRGWith 99 14 1 2) (m : X ∈ residuePin G x)
    (a : G.Adj x u) (b : G.Adj x v) : X u v = 0 := by
  have t := residue_law h m.1
  have c (i : V) : X i x = 0 := congrFun (LinearMap.mem_ker.mp m.2) i
  have d (i : V) : X x i = 0 := (t.symm.apply i x).trans (c i)
  by_cases f : u = v
  · rw [f,t.diagonal h]
  by_cases g : G.Adj u v
  · simpa only [c,d,zero_add,add_zero] using (t.thin h).2.2 a b g
  obtain ⟨i,j,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨f,g⟩)
  have k := t.opposed q
  have w : x ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨a.symm,b.symm⟩
  rw [q.parents h,mem_insert,mem_singleton] at w
  rcases w with rfl | rfl
  · simpa only [d,add_zero] using k
  · simpa only [c,add_zero] using k

theorem residue_pin_first (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank 𝔽 T₇ + finrank 𝔽 U₇ ≤ 97 + finrank 𝔽 (residuePin G x) := by
  have s : (T₇).map (residueReadColumn x) < H₇ := by
    refine lt_of_le_of_ne ?_ ?_
    · rintro _ ⟨Y,p,rfl⟩
      exact residue_column_mem p.1 x
    intro e
    have d : 0 < (G.neighborFinset x).card := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]
      decide
    obtain ⟨y,a⟩ := card_pos.mp d
    have b : G.Adj x y := by simpa using a
    have c := residue_overlap_merged (residue_seidel_column h y)
    rw [← e] at c
    obtain ⟨Y,m,n⟩ := c
    have t : (S₇).col y x = 0 := (congrFun n x).symm.trans ((residue_law h m).diagonal h x)
    simp only [Matrix.col_apply,PrismRank.seidel,Matrix.of_apply,Rigidity.edge,
      ite_eq_left b,ite_eq_right b.ne,Int.cast_one] at t
    exact (by decide : (0 : 𝔽) + 2 * 1 - 1 ≠ 0) t
  have a := Submodule.finrank_lt_finrank_of_lt s
  have b := residue_restrict_rank T₇ (residueReadColumn x)
  have c := residue_dimensions h
  unfold residuePin
  omega

theorem residue_pin_second (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank 𝔽 (residuePin G x) + finrank 𝔽 U₇ ≤ 84 + finrank 𝔽 (residueDouble G x y) := by
  have s : (residuePin G x).map (residueReadColumn y) ≤
      H₇ ⊓ LinearMap.ker (residueReadStar G x) := by
    rintro _ ⟨Y,m,rfl⟩
    exact ⟨residue_column_mem m.1.1 y,LinearMap.mem_ker.mpr
      (funext fun i => residue_pin_block h m i.2 e)⟩
  have a := Submodule.finrank_mono s
  have b := residue_restrict_rank (residuePin G x) (residueReadColumn y)
  have c := residue_star_dimensions h x residue_overlap_merged
  have d := residue_dimensions h
  unfold residueDouble
  omega

theorem residue_pin_pair (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank 𝔽 T₇ + 2 * finrank 𝔽 U₇ ≤ 181 + finrank 𝔽 (residueDouble G x y) := by
  have a := residue_pin_first h x
  have b := residue_pin_second h e
  omega

theorem residue_pair_bound (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ (squareSpace G) + 183 + 2 * finrank 𝔽 U₇ + finrank 𝔽 B₇ ≤
      (finrank 𝔽 U₇).choose 2 + finrank 𝔽 (residueDouble G x y) := by
  have a := residue_pin_pair h e
  have b := residue_commutator_bound h
  omega

lemma residue_choose_pair {a b : ℕ} (u : a ≤ b) (v : 5 ≤ b) :
    a.choose 2 + 2 * b ≤ b.choose 2 + 2 * a := by
  rw [Nat.choose_two_right,Nat.choose_two_right]
  have z : a * (a - 1) + 4 * b ≤ b * (b - 1) + 4 * a := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one]
    have m : a * a + 4 * b + b ≤ b * b + 4 * a + a := by
      zify at u v ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr u) (show (0 : ℤ) ≤ a + (b : ℤ) - 5 by omega)]
    have s : a ≤ a * a := Nat.le_mul_self a
    have t : b ≤ b * b := Nat.le_mul_self b
    omega
  omega

theorem residue_pair_uniform (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ (squareSpace G) + finrank 𝔽 B₇ ≤ 594 + finrank 𝔽 (residueDouble G x y) := by
  have a := residue_pair_bound h e
  have b := residue_choose_pair (residue_overlap_bound h) (by decide)
  rw [Nat.choose_two_right 42] at b
  omega

theorem residue_pair_target (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (b : 44 + finrank 𝔽 (residueDouble G x y) ≤ finrank 𝔽 B₇) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  have a := residue_pair_uniform h e
  omega

theorem residue_pair_cross (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (b : 145 + finrank 𝔽 (residueDouble G x y) ≤ finrank 𝔽 B₇) :
    finrank ℚ (squareSpace G) < 450 := by
  have a := residue_pair_uniform h e
  omega

theorem residue_pair_forty (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (u : finrank 𝔽 U₇ ≤ 40) :
    finrank ℚ (squareSpace G) + finrank 𝔽 B₇ ≤ 517 + finrank 𝔽 (residueDouble G x y) := by
  have a := residue_pair_bound h e
  have b := residue_choose_pair u (by decide)
  rw [Nat.choose_two_right 40] at b
  omega

end Conway99.Correspondence
