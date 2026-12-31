module

public import Conway99.NortonCoefficient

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

local notation "P" => edgeHalf G
local notation "S" => shift G

omit [DecidableEq V] [Fintype V] in
lemma norton_edge_projection (s : X.IsSymm) (e : G.Adj i j) :
    P X i j = X i j := by
  rw [half_edge X e,s.apply i j]
  ring

lemma norton_triangle (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm)
    (e : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k) :
    P (S (P X)) i j = X i j + X i k + X j k := by
  rw [norton_edge_projection (shift_symm (half_symm _)) e,shift_apply,
    Matrix.add_apply,Matrix.add_apply,symm_adj (G := G) (half_symm _),
    close_common (half_close _) (fun _ => half_diag _ _),
    close_common (half_close _) (fun _ => half_diag _ _),
    triangle_common h e a b, triangle_common h e.symm b a, sum_singleton, sum_singleton]
  simp only [norton_edge_projection s e,norton_edge_projection s a,
    norton_edge_projection s b]
  ring

lemma norton_triangle_twice (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) :
    P (S (P (S (P X)))) = (3 : ℚ) • P (S (P X)) := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases e : G.Adj i j
  · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
    have d : (S (P X)).IsSymm := shift_symm (half_symm _)
    rw [norton_triangle h d e a b,← norton_edge_projection d e,
      ← norton_edge_projection d a,← norton_edge_projection d b,
      norton_triangle h s e a b,norton_triangle h s a e b.symm,
      norton_triangle h s b e.symm a.symm,s.apply i j,s.apply i k,s.apply j k]
    ring
  rw [half_off _ e,half_off _ e,mul_zero]

omit [DecidableEq V] in
lemma norton_edge_pair (s : X.IsSymm) (f : Y.IsSymm) :
    H (P X) Y = H X (P Y) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : G.Adj i j
  · rw [norton_edge_projection s e,norton_edge_projection f e]
  rw [half_off _ e,half_off _ e,zero_mul,mul_zero]

omit [DecidableEq V] in
lemma norton_shift_pair (X Y : Matrix V V ℚ) :
    H (S X) Y = H X (S Y) := by
  rw [shift_apply,shift_apply,(pairCut_pair_add _ _ _).1,(pairCut_pair_add _ _ _).2,
    (pairCut_pair_add _ _ _).1,(pairCut_pair_add _ _ _).2,pairCut_pair_left,
    pairCut_pair_right,TriangleForest.adjMatrix_transpose]

omit [DecidableEq V] [Fintype V] in
lemma norton_edge_fixed (X : Matrix V V ℚ) : P (P X) = P X :=
  half_fixed (half_symm X) (fun _ _ => half_off X)

lemma norton_edge_positive (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) :
    0 ≤ H (P X) (S (P X)) := by
  have v := norton_pair_nonneg (P (S (P X)))
  have f : (S (P X)).IsSymm := shift_symm (half_symm _)
  have e (Y : Matrix V V ℚ) (g : Y.IsSymm) : H (P X) Y = H (P X) (P Y) := by
    rw [← norton_edge_pair (half_symm _) g,norton_edge_fixed]
  rw [norton_edge_pair f (half_symm _),norton_edge_fixed,norton_shift_pair (G := G),
    e _ (shift_symm (half_symm _)),norton_triangle_twice h s,
    (pairCut_pair_smul _ _ _).2,← e _ f] at v
  linarith

end Conway99.Correspondence
