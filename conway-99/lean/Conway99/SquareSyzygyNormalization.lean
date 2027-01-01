module

public import Conway99.SquareSyzygyEdgeLift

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

local notation "E₀" => closeSpace G ⊓ LinearMap.ker (Matrix.diagLinearMap V ℚ ℚ)
local notation "ω₀" => squareSyzygyWeight G
local notation "O" => squareSyzygyObservation G univ (fun _ => 1)

local notation "ω₁" => squareSyzygyWeights G
local notation "W₀" => Submodule.map (ω₁) (E₀)
local notation "R₀" => LinearMap.range (B₁) ⊔ (W₀)

local notation "O₀" => squareSyzygyObservation G univ (fun _ => 1)

noncomputable def squareSyzygyNormalized (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :=
  (LinearMap.range (squareSyzygyMap G H (modeImage G)) ⊔
    Submodule.map (squareSyzygyWeights G)
      (closeSpace G ⊓ LinearMap.ker (Matrix.diagLinearMap V ℚ ℚ))).dualAnnihilator.comap
    (dotProductEquiv ℚ ↥(squareSyzygyTriples G)).toLinearMap

local notation "N₀" => squareSyzygyNormalized G H

theorem squareSyzygy_normalized (h : G.IsSRGWith 99 14 1 2) {g : Ω} :
    g ∈ N₀ ↔ (∀ i ∈ H, (π₀) ((Z₀) i g) ∈ M) ∧ (∀ ⦃j k⦄, G.Adj j k → (O) g j k = 0) := by
  rw [← squareSyzygy_differences h,← squareSyzygy_weight_orthogonal]
  rw [squareSyzygyNormalized,Submodule.mem_comap,Submodule.mem_dualAnnihilator,
    squareSyzygyDual,Submodule.mem_comap,Submodule.mem_dualAnnihilator]
  constructor
  · intro p
    exact ⟨fun x a => p x (Submodule.mem_sup_left a),fun W w =>
      p _ (Submodule.mem_sup_right ⟨W,w,rfl⟩)⟩
  rintro ⟨a,b⟩ g' m
  obtain ⟨x,u,_,⟨W,w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp m
  rw [map_add,a x u,zero_add]
  exact b W w

theorem squareSyzygy_normalized_dimension (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    finrank ℚ (squareSyzygyNormalized G H) = squareSyzygyRemainder G H := by
  let L₀ := LinearMap.range (squareSyzygyMap G H (U)) ⊔ (W₀)
  let r := dotProductEquiv ℚ ↥(squareSyzygyTriples G)
  have f : squareSyzygyNormalized G H = L₀.dualAnnihilator.map r.symm.toLinearMap := by
    ext x
    change r x ∈ L₀.dualAnnihilator ↔ _
    exact ⟨fun e => ⟨r x,e,r.symm_apply_apply _⟩, by
      rintro ⟨y,e,rfl⟩
      exact (r.apply_symm_apply y).symm ▸ e⟩
  rw [f,r.symm.finrank_map_eq]
  have v := Subspace.finrank_add_finrank_dualAnnihilator_eq L₀
  have t := (LinearMap.range (squareSyzygyMap G H (U))).finrank_quotient_add_finrank
  have d : finrank ℚ L₀ = _ := squareSyzygy_lift_dimension h H
  unfold squareSyzygyRemainder squareSyzygyCorank
  omega

theorem squareSyzygy_normalized_balance (h : G.IsSRGWith 99 14 1 2) :
    99 * m₀ + e₁ = 49896 + finrank ℚ (squareSyzygyNormalized G univ) := by
  rw [squareSyzygy_normalized_dimension h,squareSyzygy_remainder h]

theorem squareSyzygy_normalized_kernel (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    squareSyzygyDual G H ⊓ LinearMap.ker (O) =
      squareSyzygyNormalized G H ⊓ LinearMap.ker (O) := by
  ext g
  simp only [Submodule.mem_inf,squareSyzygy_normalized h,LinearMap.mem_ker,
    squareSyzygy_differences h]
  exact ⟨fun p => ⟨⟨p.1,fun j k _ => by rw [p.2]; rfl⟩,p.2⟩,fun p => ⟨p.1.1,p.2⟩⟩


lemma squareSyzygy_rank_transfer {P₁ P₂ : Submodule ℚ (Ω)} {o : (Ω) →ₗ[ℚ] Matrix V V ℚ}
    (d : finrank ℚ P₁ = 693 + finrank ℚ P₂)
    (q : P₁ ⊓ LinearMap.ker o = P₂ ⊓ LinearMap.ker o) :
    finrank ℚ (P₁.map o) = 693 + finrank ℚ (P₂.map o) := by
  have t := restrict_rank P₁ o
  have a := restrict_rank P₂ o
  rw [q,d] at t
  omega

theorem squareSyzygy_normalized_rank (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    finrank ℚ ((squareSyzygyDual G H).map (O)) =
      693 + finrank ℚ ((squareSyzygyNormalized G H).map (O)) := by
  have a : finrank ℚ (squareSyzygyDual G H) =
      693 + finrank ℚ (squareSyzygyNormalized G H) := by
    exact (squareSyzygy_dual_dimension G H).trans
      ((Nat.add_sub_of_le (squareSyzygy_three_corank h H)).symm.trans
        (congrArg (693 + ·) (squareSyzygy_normalized_dimension h H).symm))
  exact squareSyzygy_rank_transfer (G:=G) (P₁:=squareSyzygyDual G H)
    (P₂:=squareSyzygyNormalized G H) (o:=(O)) a (squareSyzygy_normalized_kernel h H)

end Conway99.Correspondence
