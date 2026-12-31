module

public import Conway99.LineStarResponse

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l x : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "C" => closedPeriods G
local notation "P" => periodSpace G
local notation "R" => Cells.Root G x false

local notation "F" => lineStarForm G
variable {a b d : Fin 7} {r : Cells.Root G x false} {t : ℚ}

variable {u v : V}

local notation "W" => edgeHalf G

lemma LineStarMode.weight_zero (p : LineStarMode G t Y) (h : G.IsSRGWith 99 14 1 2)
    (c : A * W Y = W Y * A) : W Y = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  by_cases a : G.Adj i j
  · have g := p.weight_rows i
    have d (k : V) : W Y k k = 0 := half_off _ (by simp)
    have q (k : V) (w : k ∈ G.neighborFinset i) : W Y i k = W Y i j :=
      lineStar_transport h (lineStar_weight_close Y) d c ((G.mem_neighborFinset _ _).mp w) a
    rw [sum_congr rfl q,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,
      h.regular i,nsmul_eq_mul] at g
    norm_num at g
    exact g
  · exact half_off _ a

omit [DecidableEq V] in
lemma LineStarMode.response_skew (p : LineStarMode G t Y) :
    lineStarResponse G t Y - (lineStarResponse G t Y)ᵀ = A * W Y - W Y * A := by
  ext i j
  simp only [Matrix.sub_apply,Matrix.transpose_apply,lineStarResponse_apply,Matrix.smul_apply,
    p.symm.apply i j,(half_symm Y).apply i j]
  rw [symm_adj (half_symm (G := G) Y) j i]
  ring

theorem LineStarMode.response_zero (p : LineStarMode G t Y) (h : G.IsSRGWith 99 14 1 2)
    (e : t + 2 ≠ 0) (z : lineStarResponse G t Y = 0) : Y = 0 := by
  have E := p.response_skew
  rw [z,Matrix.transpose_zero,sub_zero] at E
  have q := p.weight_zero h (sub_eq_zero.mp E.symm)
  rw [lineStarResponse_apply,q,Matrix.zero_mul,smul_zero,sub_zero,sub_zero] at z
  exact (smul_eq_zero.mp z).resolve_left e

theorem lineStarResponse_rank (h : G.IsSRGWith 99 14 1 2) (e : t + 2 ≠ 0) :
    finrank ℚ ((lineStarModes G t).map (lineStarResponse G t)) =
      finrank ℚ (lineStarModes G t) := by
  have q := restrict_rank (lineStarModes G t) (lineStarResponse G t)
  have f : lineStarModes G t ⊓ LinearMap.ker (lineStarResponse G t) = ⊥ := by
    refine eq_bot_iff.mpr fun Y p => ?_
    exact LineStarMode.response_zero p.1 h e p.2
  rw [f,finrank_bot,add_zero] at q
  exact q

end Conway99.Correspondence
