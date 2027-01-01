module

public import Conway99.NortonSides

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

lemma norton_sides_positive (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (p : L t X = 0) (a : 0 < t) : P (S (P X)) = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  by_cases e : G.Adj i j
  · obtain ⟨k,b,f⟩ := Diagonal.triangle h e
    have d := norton_zero_diagonal h m p
    have g {i j k : V} (u : G.Adj i j) (v : G.Adj i k) (z : G.Adj j k) :
        (t + 2) * X i j + 4 * (X i k + X j k) = 0 := by
      have l := norton_schur_edge h m d u v z t
      rw [p,Matrix.zero_apply] at l
      exact (mul_eq_zero.mp l.symm).resolve_left (by positivity)
    have s : X.IsSymm := m.1
    have y := g b e f.symm
    have z := g f e.symm b.symm
    rw [s.apply j k] at y
    rw [s.apply i j,s.apply i k] at z
    rw [norton_triangle h s e b f]
    exact (mul_eq_zero.mp (show (t + 10) * (X i j + X i k + X j k) = 0 by
      linarith [g e b f])).resolve_left (by positivity)
  exact half_off _ e

theorem norton_schur_close (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (p : L t X = 0) (n : t ^ 2 ≠ 16) : X ∈ edgeKernel G := by
  have s : X.IsSymm := m.1
  have a : 4 * t * H (P X) (S (P X)) ≤ 0 := by
    rcases le_or_gt t 0 with u|u
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (norton_edge_positive h s)
    have e : H (P X) (S (P X)) = H (P X) (P (S (P X))) := by
      rw [← norton_edge_pair (half_symm _) (shift_symm (half_symm _)),norton_edge_fixed]
    rw [e,norton_sides_positive h m p u]
    simp [pairCutPair]
  rw [← norton_sides_pair h m p n] at a
  have z : H (X - P X) (X - P X) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right a (by positivity)) (norton_pair_nonneg _)
  have f := sub_eq_zero.mp (pairCut_faithful z)
  exact ⟨f.symm ▸ (half_close X : P X ∈ closeSpace G),m.2⟩

theorem norton_edge_action (h : G.IsSRGWith 99 14 1 2) (v : X ∈ edgeKernel G)
    (t : ℚ) : L t X = (t ^ 2 - 4) • X := by
  have m : X ∈ mixed G := ⟨v.1.1,v.2⟩
  have d (i : V) := (edge_diagonal h v i).1
  have s : X.IsSymm := v.1.1
  have p : P X = X := by
    apply half_fixed s
    intro i j e
    by_cases n : i = j
    · exact n ▸ d i
    exact v.1.2 n e
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases n : i = j
  · subst j
    have u := norton_schur_diagonal h m t i
    rw [d] at u ⊢
    linarith
  by_cases e : G.Adj i j
  · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
    rw [norton_schur_edge h m d e a b]
    have z := edge_triangle h v e a b
    rw [s.apply i k] at z
    rw [show X i k + X j k = - X i j by linarith]
    ring
  obtain ⟨u,w',q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,e⟩)
  rw [norton_sides h m d q t,p,show S X = 0 from v.2,Matrix.zero_apply,
    v.1.2 n e,v.1.2 q.2.1 (q.rot.missing h)]
  ring

end Conway99.Correspondence
