module

public import Conway99.SquareSyzygyDifferences

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

local notation "M" => squareSpace G
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "Q" => signs G
local notation "U" => modeImage G

variable {P : Submodule ℚ (Matrix V V ℚ)}
local notation "T" => squareSyzygyTriples G
local notation "L" => squareSyzygyAt H P
local notation "B" => squareSyzygyMap G H P
local notation "B₁" => squareSyzygyMap G H (U)
local notation "B₂" => squareSyzygyMap G H (Q)

variable {X : ↥H → P}

local notation "τ" => squareSyzygyTerm H P

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "e₀" => squareSyzygyNullity G H
local notation "c₀" => squareSyzygyCorank G H
local notation "e₁" => squareSyzygyNullity G univ
local notation "c₁" => squareSyzygyCorank G univ

variable {C : Corners G}

local notation "π₀" => signProjection G
local notation "Σ₀" => squareSyzygySide G

variable {W : Matrix V V ℚ}

local notation "L₁" => squareSyzygyAt H (U)

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)

local notation "D₁" => squareSyzygyDual G H
local notation "Z₀" => squareSyzygySlice G
local notation "δ₀" => squareSyzygyExtend G

local notation "J₀" => symSpace V ⊓ LinearMap.ker (Matrix.diagLinearMap V ℚ ℚ)

lemma squareSyzygy_hollow (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ↥(J₀) = 4851 := by
  have t := restrict_rank (symSpace V) (Matrix.diagLinearMap V ℚ ℚ)
  have f : (symSpace V).map (Matrix.diagLinearMap V ℚ ℚ) = ⊤ :=
    top_unique fun w _ => ⟨Matrix.diagonal w,Matrix.isSymm_diagonal w,Matrix.diag_diagonal w⟩
  rw [sym_dimension h,f,finrank_top,finrank_pi,h.card] at t
  omega

lemma squareSyzygy_unsigned (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ↥((J₀) ⊓ LinearMap.ker (π₀)) = 2772 := by
  have t := restrict_rank (J₀) (π₀)
  have f : (J₀).map (π₀) = Q := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨W,_,rfl⟩
      exact (sign_proj h).map_mem W
    intro W p
    have d : Opposed G W := p
    exact ⟨W,⟨d.symm,LinearMap.mem_ker.mpr (funext d.diag)⟩,(sign_proj h).map_id W p⟩
  rw [squareSyzygy_hollow h,f,signs_dimension h] at t
  omega

def squareSyzygyObservation (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (f : V → ℚ) :
    (↥(squareSyzygyTriples G) → ℚ) →ₗ[ℚ] Matrix V V ℚ :=
  ∑ i ∈ H, f i • squareSyzygySlice G i

variable {f : V → ℚ}

local notation "O₁" => squareSyzygyObservation G H f

lemma squareSyzygy_obs_hollow (H : Finset V) (f : V → ℚ) (g : Ω) :
    squareSyzygyObservation G H f g ∈ (J₀) := by
  simp only [squareSyzygyObservation,LinearMap.sum_apply,LinearMap.smul_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact ⟨squareSyzygy_slice_symm g i,LinearMap.mem_ker.mpr (funext (squareSyzygy_slice_diag g i))⟩

lemma squareSyzygy_obs_signed (h : G.IsSRGWith 99 14 1 2) {g : Ω}
    (d : g ∈ D₁) (f : V → ℚ) : (π₀) (squareSyzygyObservation G H f g) ∈ M := by
  simp only [squareSyzygyObservation,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact Submodule.sum_mem _ fun i e =>
    Submodule.smul_mem _ _ (squareSyzygy_focus h d e)

theorem squareSyzygy_obs_dimension (h : G.IsSRGWith 99 14 1 2) (H : Finset V) (f : V → ℚ) :
    finrank ℚ ((squareSyzygyDual G H).map (squareSyzygyObservation G H f)) ≤ 2772 + m₀ := by
  let R := (squareSyzygyDual G H).map (squareSyzygyObservation G H f)
  have a : R ≤ (J₀) := by
    rintro _ ⟨g,_,rfl⟩
    exact squareSyzygy_obs_hollow H f g
  have b : R.map (π₀) ≤ M := by
    rintro _ ⟨_,⟨g,d,rfl⟩,rfl⟩
    exact squareSyzygy_obs_signed h d f
  have v := restrict_rank R (π₀)
  have c := Submodule.finrank_mono (inf_le_inf a (le_refl (LinearMap.ker (π₀))))
  change finrank ℚ R ≤ _
  rw [squareSyzygy_unsigned h] at c
  have t := Submodule.finrank_mono b
  omega

noncomputable def squareSyzygyUnseen (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (f : V → ℚ) :=
  finrank ℚ ↥(squareSyzygyDual G H ⊓ LinearMap.ker (squareSyzygyObservation G H f))

theorem squareSyzygy_unseen (h : G.IsSRGWith 99 14 1 2) (H : Finset V) (f : V → ℚ) :
    H.card * m₀ + squareSyzygyNullity G H + 153846 ≤
      2079 * H.card + m₀ + squareSyzygyUnseen G H f := by
  have t := restrict_rank (squareSyzygyDual G H) (squareSyzygyObservation G H f)
  rw [squareSyzygy_dual_dimension] at t
  have b := squareSyzygy_balance h H
  have a := squareSyzygy_obs_dimension h H f
  unfold squareSyzygyUnseen
  omega

theorem squareSyzygy_obs_upper (h : G.IsSRGWith 99 14 1 2)
    (b : squareSyzygyUnseen G univ f ≤ 2022 + e₁) : m₀ ≤ 550 := by
  have t := squareSyzygy_unseen h univ f
  rw [card_univ,h.card] at t
  omega

theorem squareSyzygy_obs_below (h : G.IsSRGWith 99 14 1 2) (c : H.card = 93)
    (b : squareSyzygyUnseen G H f ≤ 1898 + e₀) : m₀ < 450 := by
  have t := squareSyzygy_unseen h H f
  rw [c] at t
  omega

end Conway99.Correspondence
