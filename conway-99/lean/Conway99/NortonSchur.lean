module

public import Conway99.NortonRegular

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
local notation "M" => nortonMask G
local notation "L" => nortonSchur G
local notation "w" => nortonRow G

variable {t r s : ℚ}

theorem norton_schur_action (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareSpace G)
    (t : ℚ) : L t X = (t ^ 2 - 16) • X := by
  have m : X ∈ mixed G := p.2
  have s : Opposed G X := p.1
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases n : i = j
  · subst j
    have d := norton_schur_diagonal h m t i
    rw [s.diag] at d ⊢
    linarith
  by_cases e : G.Adj i j
  · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
    rw [norton_schur_edge h m s.diag e a b,s.edge e,s.edge a,s.edge b]
    ring
  obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,e⟩)
  rw [norton_schur_far h m s.diag s.edge q,s.square q]
  ring

theorem norton_schur_iff (h : G.IsSRGWith 99 14 1 2) (a : NortonRegular t)
    (m : X ∈ mixed G) :
    L t X = 0 ↔ X ∈ squareSpace G ∧ (t ^ 2 - 16) • X = 0 := by
  constructor
  · intro p
    have q := norton_schur_near h m a p
    have s : X ∈ squareSpace G :=
      ⟨⟨m.1,q.1,q.2,fun _ _ _ _ c => (norton_schur_diagonals h m a p c).1⟩,m⟩
    exact ⟨s,(norton_schur_action h s t).symm.trans p⟩
  rintro ⟨s,e⟩
  exact (norton_schur_action h s t).trans e

theorem norton_schur_exact (h : G.IsSRGWith 99 14 1 2) (q : t ^ 2 = 16) :
    mixed G ⊓ LinearMap.ker (L t) = squareSpace G := by
  have a : NortonRegular t := by
    have e : (t - 4) * (t + 4) = 0 := by linarith
    rcases mul_eq_zero.mp e with f|f
    · rw [show t = 4 by linarith]
      norm_num [NortonRegular]
    rw [show t = -4 by linarith]
    norm_num [NortonRegular]
  apply le_antisymm
  · intro X p
    exact ((norton_schur_iff h a p.1).mp p.2).1
  intro X p
  exact ⟨p.2,LinearMap.mem_ker.mpr (by rw [norton_schur_action h p t,q,sub_self,zero_smul])⟩

theorem norton_schur_injective (h : G.IsSRGWith 99 14 1 2) (a : NortonRegular t)
    (q : t ^ 2 ≠ 16) :
    Function.Injective ((L t).domRestrict (mixed G)) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨X,m⟩ e
  have z := ((norton_schur_iff h a m).mp e).2
  exact Subtype.ext ((smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr q))

theorem norton_schur_rank (h : G.IsSRGWith 99 14 1 2) (q : t ^ 2 = 16) :
    finrank ℚ ((mixed G).map (L t)) = nortonRank G := by
  have e := restrict_rank (mixed G) (L t)
  rw [norton_schur_exact h q,mixed_dimension h] at e
  have u := norton_rank h
  omega

end Conway99.Correspondence
