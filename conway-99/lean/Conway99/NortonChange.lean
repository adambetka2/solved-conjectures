module

public import Conway99.NortonValues

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "H" => pairCutPair
local notation "Z₀" => pairCutProbe G

local notation "B" => nortonBlock G
local notation "U" => nortonProduct G
local notation "D" => nortonJoint G

def nortonChange (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : ℚ) :
    Matrix V V ℚ →ₗ[ℚ] Matrix V V ℚ :=
  c • LinearMap.id + (commutator G).comp (pairCutProbe G)

local notation "T" => nortonChange G

omit [DecidableEq V] in
lemma norton_change (c : ℚ) (X : Matrix V V ℚ) :
    T c X = c • X + C₀ (Z₀ X) := rfl

lemma norton_change_mem (h : G.IsSRGWith 99 14 1 2) (c : ℚ) (p : X ∈ E₀) :
    T c X ∈ E₀ := by
  have v := pairCut_probe_range h (show Z₀ X ∈ (E₀).map (Z₀) from ⟨X,p,rfl⟩)
  exact (E₀).add_mem ((E₀).smul_mem _ p) (pairCut_bracket_mem h v)

omit [DecidableEq V] in
lemma norton_pair_nonneg (X : Matrix V V ℚ) : 0 ≤ H X X :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg (X i j)

omit [DecidableEq V] in
lemma norton_probe_pair (s : X.IsSymm) :
    H (C₀ (Z₀ X)) X = H (Z₀ X) (Z₀ X) := by
  have w : Z₀ X ∈ skewEdges G := skew_proj.map_mem (C₀ X)
  rw [pairCut_bracket_pair (G := G)]
  unfold pairCutPair
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : G.Adj i j
  · rw [pairCut_commute_edge s e]
  rw [w.2 e,zero_mul,zero_mul]

lemma norton_change_injective {c : ℚ} (a : 0 < c) :
    Function.Injective ((T c).domRestrict (E₀)) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨X,p⟩ e
  have s : X.IsSymm := p.2.1
  change T c X = 0 at e
  have z : H (T c X) X = 0 := by rw [e]; simp [pairCutPair]
  rw [norton_change,(pairCut_pair_add _ _ _).1,(pairCut_pair_smul _ _ _).1,
    norton_probe_pair s] at z
  apply Subtype.ext
  apply pairCut_faithful
  by_contra f
  have pos := mul_pos a (lt_of_le_of_ne (norton_pair_nonneg X) (Ne.symm f))
  linarith [norton_pair_nonneg (Z₀ X)]

theorem norton_change_onto (h : G.IsSRGWith 99 14 1 2) {c : ℚ} (a : 0 < c) :
    (E₀).map (T c) = E₀ := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨X,p,rfl⟩
    exact norton_change_mem h c p
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (norton_change_injective (G := G) a)]

end Conway99.Correspondence
