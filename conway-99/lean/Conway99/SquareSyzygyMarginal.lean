module

public import Conway99.SquareSyzygyObservation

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

lemma squareSyzygy_third (s : ↥(T)) (a : j ∈ s.val) (b : k ∈ s.val) (d : j ≠ k) :
    ∃! i : V, s.val = {i,j,k} := by
  have t := (mem_powersetCard.mp (mem_sdiff.mp s.property).1).2
  have h : ((s.val.erase j).erase k).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨d.symm,b⟩),card_erase_of_mem a,t]
  obtain ⟨i,f⟩ := card_eq_one.mp h
  have u : i ∈ (s.val.erase j).erase k := by rw [f]; simp
  obtain ⟨e,g⟩ := mem_erase.mp u
  obtain ⟨l,m⟩ := mem_erase.mp g
  refine ⟨i,(squareSyzygy_triplet s m a b).mpr (by tauto),?_⟩
  intro r v
  have y : r ∈ s.val := by rw [v]; simp
  have z := (squareSyzygy_triplet s y a b).mp v
  have p : r ∈ (s.val.erase j).erase k :=
    mem_erase.mpr ⟨by tauto,mem_erase.mpr ⟨by tauto,y⟩⟩
  rwa [f,mem_singleton] at p

lemma squareSyzygy_marginal (g : Ω) (a : j ≠ k) :
    (O) g j k = ∑ s : ↥(T), if j ∈ s.val ∧ k ∈ s.val then g s else 0 := by
  simp only [squareSyzygyObservation,one_smul,LinearMap.sum_apply,Matrix.sum_apply,
    squareSyzygy_slice_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  split
  next b =>
    obtain ⟨i,e,d⟩ := squareSyzygy_third s b.1 b.2 a
    rw [sum_eq_single i,ite_eq_left e]
    · exact fun y _ u => ite_eq_right fun q => u (d y q)
    simp
  next b =>
    exact sum_eq_zero fun i _ =>
      ite_eq_right fun (q : s.val = {i,j,k}) => b (by rw [q]; simp)

def squareSyzygyWeights (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℚ →ₗ[ℚ] (↥(squareSyzygyTriples G) → ℚ) where
  toFun := squareSyzygyWeight G
  map_add' X Y := by funext s; simp [squareSyzygyWeight,sum_add_distrib,add_div]
  map_smul' c X := by
    funext s
    simp [squareSyzygyWeight,← mul_sum,mul_div_assoc]

lemma squareSyzygy_weight_pair (g : Ω) (d : ∀ i, W i i = 0) :
    ∑ j, ∑ k, W j k * (O) g j k = 48 * ∑ s, g s * (ω₀) W s := by
  have t (j k : V) :
      W j k * (O) g j k = ∑ s : ↥(T), if j ∈ s.val ∧ k ∈ s.val then W j k * g s else 0 := by
    by_cases m : j = k
    · simp [m,d]
    rw [squareSyzygy_marginal g m,mul_sum]
    simp only [mul_ite,mul_zero]
  simp only [t]
  simp_rw [sum_comm (t := (univ : Finset ↥(T)))]
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [ite_and, sum_ite_irrel, sum_const_zero, ← sum_filter,
    filter_mem_eq_inter,univ_inter,← sum_mul,squareSyzygyWeight]
  ring

lemma squareSyzygy_edge_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ↥(E₀) = 693 := by
  have a := restrict_rank (closeSpace G) (Matrix.diagLinearMap V ℚ ℚ)
  have f : (closeSpace G).map (Matrix.diagLinearMap V ℚ ℚ) = ⊤ :=
    top_unique fun w _ => ⟨Matrix.diagonal w,
      ⟨Matrix.isSymm_diagonal w,fun i j d _ => Matrix.diagonal_apply_ne _ d⟩,
      Matrix.diag_diagonal w⟩
  rw [close_dimension h,f,finrank_top,finrank_pi,h.card] at a
  omega

end Conway99.Correspondence
