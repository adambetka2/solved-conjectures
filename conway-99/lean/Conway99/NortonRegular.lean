module

public import Conway99.NortonEntries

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

def NortonRegular (t : ℚ) : Prop :=
  (13 + 2 * t) * (2 * t - 15) ≠ 0 ∧ t + 2 ≠ 0 ∧ t - 2 ≠ 0 ∧ t + 10 ≠ 0

lemma norton_schur_triangle {x y z : ℚ} (a : NortonRegular t)
    (e : (t + 2) * ((t + 2) * x + 4 * (y + z)) = 0)
    (f : (t + 2) * ((t + 2) * y + 4 * (x + z)) = 0)
    (g : (t + 2) * ((t + 2) * z + 4 * (x + y)) = 0) : x = 0 := by
  have b := (mul_eq_zero.mp e).resolve_left a.2.1
  have c := (mul_eq_zero.mp f).resolve_left a.2.1
  have d := (mul_eq_zero.mp g).resolve_left a.2.1
  have s : x + y + z = 0 := by
    refine (mul_eq_zero.mp (show (t + 10) * (x + y + z) = 0 by linarith)).resolve_left a.2.2.2
  exact (mul_eq_zero.mp (show (t - 2) * x = 0 by linarith)).resolve_left a.2.2.1

lemma norton_schur_near (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (a : NortonRegular t) (p : L t X = 0) :
    (∀ i, X i i = 0) ∧ (∀ ⦃i j⦄, G.Adj i j → X i j = 0) := by
  have c (i j : V) : L t X i j = 0 := congrArg (fun Z => Z i j) p
  have d (i : V) : X i i = 0 := by
    have e := norton_schur_diagonal h m t i
    rw [c,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left a.1
  refine ⟨d,fun i j e => ?_⟩
  obtain ⟨k,b,f⟩ := Diagonal.triangle h e
  have s : X.IsSymm := m.1
  have u := (norton_schur_edge h m d b e f.symm t).symm.trans (c i k)
  have v := (norton_schur_edge h m d f e.symm b.symm t).symm.trans (c j k)
  rw [s.apply j k] at u
  rw [s.apply i j,s.apply i k] at v
  exact norton_schur_triangle a ((norton_schur_edge h m d e b f t).symm.trans (c i j)) u v

lemma norton_schur_diagonals (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (a : NortonRegular t) (p : L t X = 0) (q : circuit G i u j v) :
    X i j = -X u v ∧ (t ^ 2 - 16) * X i j = 0 := by
  obtain ⟨d,e⟩ := norton_schur_near h m a p
  have g := norton_schur_far h m d e q t
  have b := norton_schur_far h m d e q.rot t
  rw [p,Matrix.zero_apply] at g
  rw [p,Matrix.zero_apply,(show X.IsSymm from m.1).apply i j] at b
  have z : X i j + X u v = 0 := by
    refine (mul_eq_zero.mp (show (t ^ 2 + 16) * (X i j + X u v) = 0 by linarith)).resolve_left ?_
    positivity
  exact ⟨eq_neg_of_add_eq_zero_left z,by linarith⟩

end Conway99.Correspondence
