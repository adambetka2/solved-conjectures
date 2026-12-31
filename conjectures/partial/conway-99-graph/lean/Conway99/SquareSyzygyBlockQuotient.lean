module

public import Conway99.SquareSyzygyRawKernel

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

local notation "R" => Cells.Root G x false
variable {W : Matrix V V ℚ}

local notation "K" => squareSyzygyStar G x

local notation "Q₀" => signs G ⊓ LinearMap.ker (squareSyzygyBlock G x)

theorem squareSyzygy_raw_local_rank (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ ↥(signs G ⊓ LinearMap.ker (squareSyzygyBlock G x)) = 168 := by
  obtain ⟨r⟩ := Cells.chart_exists h x (full := false) (by simp)
  have f := restrict_rank (signs G ⊓ LinearMap.ker (squareSyzygyBlock G x))
    (squareSyzygyRead r)
  rw [squareSyzygy_raw_kernel r,finrank_bot,add_zero,squareSyzygy_raw_onto,
    finrank_top,finrank_pi,squareSyzygy_site_count] at f
  exact f.symm

def squareSyzygyRaw (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (signs G).map (squareSyzygyBlock G x)

def squareSyzygyFilled (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (squareSpace G).map (squareSyzygyBlock G x)

abbrev SquareSyzygyCokernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  ↥(squareSyzygyRaw G x) ⧸ (squareSyzygyFilled G x).comap (squareSyzygyRaw G x).subtype

theorem squareSyzygy_raw_rank (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ (squareSyzygyRaw G x) = 1911 := by
  have t := restrict_rank (signs G) (squareSyzygyBlock G x)
  rw [squareSyzygy_raw_local_rank h,signs_dimension h] at t
  unfold squareSyzygyRaw
  omega

lemma squareSyzygy_filled_le (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    squareSyzygyFilled G x ≤ squareSyzygyRaw G x := Submodule.map_mono inf_le_left

theorem squareSyzygy_cokernel_rank (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ (SquareSyzygyCokernel G x) + finrank ℚ (M) = 1918 := by
  have a := Submodule.finrank_quotient_add_finrank
    ((squareSyzygyFilled G x).comap (squareSyzygyRaw G x).subtype)
  have b : finrank ℚ ((squareSyzygyFilled G x).comap (squareSyzygyRaw G x).subtype) =
      finrank ℚ (squareSyzygyFilled G x) := by
    rw [← Submodule.finrank_map_subtype_eq (squareSyzygyRaw G x),Submodule.map_comap_subtype,
      inf_eq_right.mpr (squareSyzygy_filled_le G x)]
  rw [b,squareSyzygy_raw_rank h] at a
  change finrank ℚ (SquareSyzygyCokernel G x) + finrank ℚ ((M).map (squareSyzygyBlock G x)) =
    1911 at a
  have t := squareSyzygy_block_rank h x
  omega

theorem squareSyzygy_cokernel_total (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    finrank ℚ ((i : ↥H) → SquareSyzygyCokernel G i.val) + H.card * finrank ℚ (M) =
      H.card * 1918 := by
  have z := sum_congr (s₁ := (univ : Finset ↥H)) rfl
    (fun i _ => squareSyzygy_cokernel_rank h i.val)
  let _ : ∀ i : ↥H, Module.Free ℚ (SquareSyzygyCokernel G i.val) := fun _ => inferInstance
  let _ : ∀ i : ↥H, Module.Finite ℚ (SquareSyzygyCokernel G i.val) := fun _ => inferInstance
  rw [finrank_pi_fintype]
  rw [sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_coe,
    smul_eq_mul,smul_eq_mul] at z
  exact z

end Conway99.Correspondence
