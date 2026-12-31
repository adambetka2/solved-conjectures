module

public import Conway99.SquareSyzygyMarginal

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

omit [Fintype V] [DecidableRel G.Adj] in
lemma squareSyzygy_edge_zero (w : W ∈ E₀) (e : ¬ G.Adj i j) : W i j = 0 := by
  by_cases a : i = j
  · subst j
    exact congrFun (LinearMap.mem_ker.mp w.2) i
  exact w.1.2 a e

theorem squareSyzygy_lift_free (h : G.IsSRGWith 99 14 1 2) (w : W ∈ E₀)
    (b : (ω₁) W ∈ LinearMap.range (B₁)) : W = 0 := by
  obtain ⟨X,p⟩ := b
  change _ = (ω₀) W at p
  have v : ∀ ⦃i j⦄, ¬ G.Adj i j → W i j = 0 := fun _ _ e => squareSyzygy_edge_zero w e
  have t : W.IsSymm := w.1.1
  ext i j
  by_cases e : G.Adj i j
  · obtain ⟨k,a,c⟩ := Diagonal.triangle h e
    have q := squareSyzygy_correct_zero h a e c.symm X
    have r := squareSyzygy_correct_zero h c e.symm a.symm X
    rw [p,squareSyzygy_correct_weight h t v a e c.symm,t.apply j k] at q
    rw [p,squareSyzygy_correct_weight h t v c e.symm a.symm,t.apply i k,t.apply i j] at r
    change W i j = 0
    linarith only [q,r]
  exact v e

theorem squareSyzygy_lift_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ↥(W₀) = 693 := by
  have t := restrict_rank (E₀) (ω₁)
  have f : (E₀) ⊓ LinearMap.ker (ω₁) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun X p => squareSyzygy_lift_free (H:=univ) h p.1 ?_
    rw [LinearMap.mem_ker.mp p.2]
    exact Submodule.zero_mem _
  rw [squareSyzygy_edge_dimension h,f,finrank_bot,add_zero] at t
  exact t

theorem squareSyzygy_lift_dimension (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    finrank ℚ ↥(LinearMap.range (squareSyzygyMap G H (U)) ⊔ (W₀)) =
      finrank ℚ (LinearMap.range (squareSyzygyMap G H (U))) + 693 := by
  let L₀ := LinearMap.range (squareSyzygyMap G H (U))
  have a : L₀ ⊓ (W₀) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro _ ⟨p,W,w,rfl⟩
    rw [squareSyzygy_lift_free h w p,map_zero]
  have u := Submodule.finrank_sup_add_finrank_inf_eq L₀ (W₀)
  rw [a,finrank_bot,add_zero,squareSyzygy_lift_rank h] at u
  exact u

lemma squareSyzygy_weight_orthogonal (g : Ω) :
    (∀ W ∈ (E₀), ∑ s, g s * (ω₀) W s = 0) ↔
      ∀ ⦃j k⦄, G.Adj j k → (O) g j k = 0 := by
  constructor
  · intro p j k e
    let W := (Matrix.single j k 1 + Matrix.single k j 1 : Matrix V V ℚ)
    have w : W ∈ E₀ := by
      refine ⟨⟨?_,?_⟩,LinearMap.mem_ker.mpr ?_⟩
      · change Wᵀ = W
        simp [W,add_comm]
      · intro i l _ a
        have b : ¬ (j = i ∧ k = l) := by rintro ⟨rfl,rfl⟩; exact a e
        have c : ¬ (k = i ∧ j = l) := by rintro ⟨rfl,rfl⟩; exact a e.symm
        simp [W,b,c]
      funext i
      change W i i = 0
      have b : ¬ (j = i ∧ k = i) := fun r => e.ne (r.1.trans r.2.symm)
      have c : ¬ (k = i ∧ j = i) := fun r => e.ne (r.2.trans r.1.symm)
      simp [W,b,c]
    have a := squareSyzygy_weight_pair g (W:=W)
      (fun i => squareSyzygy_edge_zero w (G.loopless.irrefl i))
    rw [p W w,mul_zero] at a
    have d : ((O) g).IsSymm := (squareSyzygy_obs_hollow univ _ g).1
    simp only [W,Matrix.add_apply,Matrix.single_apply,add_mul,sum_add_distrib,ite_mul,
      zero_mul,one_mul,ite_and,sum_ite_irrel,sum_ite_eq,mem_univ,sum_const_zero,↓reduceIte] at a
    rw [d.apply j k] at a
    linarith
  intro p W w
  apply mul_left_cancel₀ (show (48 : ℚ) ≠ 0 from by norm_num)
  rw [mul_zero,← squareSyzygy_weight_pair g (fun i => squareSyzygy_edge_zero w
    (G.loopless.irrefl i))]
  refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  by_cases e : G.Adj j k
  · rw [p e,mul_zero]
  rw [squareSyzygy_edge_zero w e,zero_mul]

end Conway99.Correspondence
