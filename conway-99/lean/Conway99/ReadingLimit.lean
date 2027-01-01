module

public import Conway99.ReadingRanks

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Matrix V V ℚ} {x y z u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G

local notation "K" => readingForce G
local notation "O" => reading G
local notation "D" => readingSpace G
local notation "M" => squareSpace G
local notation "H" => readingSilent G

local notation "R" => readingLayer G
local notation "Hn" => hiddenLayer G

def readingLimit (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  ⨅ n, readingLayer G n

local notation "S" => readingLimit G

lemma reading_limit_square (h : G.IsSRGWith 99 14 1 2) : M ≤ S :=
  le_iInf (reading_exact h)

lemma reading_limit_base : S ≤ D := iInf_le (readingLayer G) 0

lemma reading_limit_closed (h : G.IsSRGWith 99 14 1 2) :
    (readingLimit G).map T ≤ S ⊓ H ∧ (readingLimit G).map K ≤ S ⊓ H := by
  have a (n : ℕ) := Submodule.map_mono (f := contact G) (iInf_le (readingLayer G) (n+1))
  have b (n : ℕ) := Submodule.map_mono (f := readingForce G) (iInf_le (readingLayer G) (n+1))
  exact ⟨le_inf (le_iInf fun n => (a n).trans ((reading_hidden_step h n).1.trans inf_le_left))
    ((a 0).trans ((reading_hidden_step h 0).1.trans inf_le_right)),
    le_inf (le_iInf fun n => (b n).trans ((reading_hidden_step h n).2.trans inf_le_left))
    ((b 0).trans ((reading_hidden_step h 0).2.trans inf_le_right))⟩

lemma reading_decompose (h : G.IsSRGWith 99 14 1 2)
    (U : Submodule ℚ (Matrix V V ℚ)) (m : M ≤ U) (d : U ≤ D) (q : U.map K ≤ U) :
    M ⊔ U.map K = U := by
  have e : U ⊓ LinearMap.ker K = M := by
    refine le_antisymm ?_ ?_
    · exact fun _ p => (reading_force_zero h (d p.1).1).mp p.2
    exact fun _ p => ⟨m p,(reading_force_zero h p.1).mpr p⟩
  have k := restrict_rank U K
  rw [e] at k
  have a := Submodule.finrank_sup_add_finrank_inf_eq M (U.map K)
  rw [(reading_disjoint h U).symm.eq_bot,finrank_bot,add_zero] at a
  exact Submodule.eq_of_le_of_finrank_le (sup_le m q) (by omega)

theorem reading_limit_split (h : G.IsSRGWith 99 14 1 2) :
    M ⊔ (readingLimit G).map K = S ∧ Disjoint M ((readingLimit G).map K) ∧
      (readingLimit G).map K ≤ H :=
  ⟨reading_decompose h _ (reading_limit_square h) reading_limit_base
    ((reading_limit_closed h).2.trans inf_le_left),
    (reading_disjoint h _).symm, (reading_limit_closed h).2.trans inf_le_right⟩

theorem reading_limit_edges (h : G.IsSRGWith 99 14 1 2) (p : X ∈ S) :
    ∃ Y ∈ M, ∀ ⦃i j⦄, G.Adj i j → (X * A) i j = (Y * A) i j := by
  rw [← (reading_limit_split h).1] at p
  obtain ⟨Y,b,Z,c,rfl⟩ := Submodule.mem_sup.mp p
  refine ⟨Y,b,fun i j e => ?_⟩
  have q : ∀ ⦃i j⦄, G.Adj i j → (Z * A) i j = 0 := ((reading_limit_split h).2.2 c).2
  rw [Matrix.add_mul,Matrix.add_apply,q e,add_zero]

theorem reading_stable (h : G.IsSRGWith 99 14 1 2) (n : ℕ)
    (a : Hn n ≤ Hn (n+1)) : R (n+1) = S := by
  have t := (reading_hidden_step h n).1.trans (a.trans inf_le_left)
  have k := (reading_hidden_step h n).2.trans (a.trans inf_le_left)
  refine le_antisymm (le_iInf ?_) (iInf_le (readingLayer G) _)
  intro j
  induction j with
  | zero => exact reading_base _
  | succ j ih =>
    intro X p
    rw [reading_step]
    exact ⟨⟨ih p,(reading_step.mp p).1.2⟩,ih (t ⟨X,p,rfl⟩),ih (k ⟨X,p,rfl⟩)⟩

theorem reading_finish (h : G.IsSRGWith 99 14 1 2) (n : ℕ)
    (a : Hn n ≤ M) : R (n+1) = M := by
  apply le_antisymm _ (reading_exact h _)
  intro X p
  have m : K X ∈ M := a ((reading_hidden_step h n).2 ⟨X,p,rfl⟩)
  have zero := reading_force_orthogonal (X := X) h m
  apply (reading_force_zero h (reading_base _ p).1).mp
  apply eq_zero_of_trace_squares
  rw [(show Opposed G (K X) from m.1).symm.eq]
  exact zero

end Conway99.Correspondence
