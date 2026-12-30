module

public import Conway99.NeighborModeSupport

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
local notation "Γ" => pairCutOperator G
local notation "H" => pairCutPair
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "L₊" => pairCutFiber G 33
local notation "O" => Diagonal.across G
local notation "N" => G.neighborFinset
local notation "U" => advances G

variable {B D S T : Finset V} {x y z a₁ a₂ b₁ b₂ : V}
variable {r s : ℚ}
local notation "M₀" => neighborModeRoot G
local notation "D₀" => neighborMode G
local notation "T₀" => neighborModeSites G

lemma neighborMode_independent (W : Matrix V V ℚ) (u : Wᵀ = W)
    (t : ∀ a : V → ℚ, (∀ i ∉ S, a i = 0) → W *ᵥ a = 0 → a = 0) :
    finrank ℚ ((LinearMap.range W.mulVecLin).map (pairCutPointEval S)) = S.card := by
  let f : ↥S → V := fun i => i.val
  have a : (LinearMap.range W.mulVecLin).map (pairCutPointEval S) =
      LinearMap.range (W.submatrix f id).mulVecLin := by
    ext y
    constructor
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨w,rfl⟩
    rintro ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,rfl⟩
  have b : Function.Injective (W.submatrix id f).mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w d
    let v : V → ℚ := fun i => if m : i ∈ S then w ⟨i,m⟩ else 0
    have z : ∀ i ∉ S, v i = 0 := fun i m => dite_eq_right m
    have g : W *ᵥ v = 0 := by
      funext i
      change ∑ j, W i j * v j = 0
      rw [← sum_subset (subset_univ S) (f := fun j => W i j * v j)
        (fun j _ n => by rw [z _ n,mul_zero]),← sum_coe_sort S (fun j => W i j * v j)]
      have q := congrFun d i
      simpa [mulVecLin_apply,Matrix.mulVec,dotProduct,f,v] using q
    have s := t _ z g
    funext j
    simpa [v] using congrFun s j.val
  rw [a,finrank_range_mulVecLin,← rank_transpose,transpose_submatrix,u,
    ← finrank_range_mulVecLin,LinearMap.finrank_range_of_inj b,finrank_pi,Fintype.card_coe]

theorem neighborMode_site_rank (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ ((eigenspaceE G).map (pairCutPointEval (T₀ x y))) = 25 ∧
    finrank ℚ ((eigenspaceF G).map (pairCutPointEval (T₀ x y))) = 25 := by
  rw [← range_projE_eq_eigenspaceE h,← range_projF_eq_eigenspaceF h,← neighborMode_size h e]
  exact ⟨neighborMode_independent _ projE_transpose fun _ p b =>
    neighborMode_projection_zero h e p (.inl b),
    neighborMode_independent _ projF_transpose fun _ p b =>
    neighborMode_projection_zero h e p (.inr b)⟩

theorem neighborMode_site_kernel (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ ↥(eigenspaceE G ⊓ LinearMap.ker (pairCutPointEval (T₀ x y))) = 29 ∧
    finrank ℚ ↥(eigenspaceF G ⊓ LinearMap.ker (pairCutPointEval (T₀ x y))) = 19 := by
  have b := restrict_rank (eigenspaceE G) (pairCutPointEval (T₀ x y))
  have a := restrict_rank (eigenspaceF G) (pairCutPointEval (T₀ x y))
  rw [(neighborMode_site_rank h e).1,finrank_eigenspaceE h] at b
  rw [(neighborMode_site_rank h e).2,finrank_eigenspaceF h] at a
  omega

end Conway99.Correspondence
