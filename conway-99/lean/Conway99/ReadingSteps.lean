module

public import Conway99.ReadingSpace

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

def readingLayer (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → Submodule ℚ (Matrix V V ℚ)
  | 0 => readingSpace G
  | n+1 => readingLayer G n ⊓ LinearMap.ker (reading G) ⊓
      ((readingLayer G n).comap (contact G) ⊓ (readingLayer G n).comap (readingForce G))

def hiddenLayer (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :=
  readingLayer G n ⊓ readingSilent G

local notation "R" => readingLayer G
local notation "Hn" => hiddenLayer G

lemma reading_step {n : ℕ} :
    X ∈ R (n+1) ↔ (X ∈ R n ∧ O X = 0) ∧ (T X ∈ R n ∧ K X ∈ R n) := Iff.rfl

lemma reading_down (n : ℕ) : R (n+1) ≤ R n := fun _ p => (reading_step.mp p).1.1

lemma reading_base (n : ℕ) : R n ≤ D := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (reading_down n).trans ih

lemma reading_exact (h : G.IsSRGWith 99 14 1 2) (n : ℕ) : M ≤ R n := by
  induction n with
  | zero => exact reading_square h
  | succ n ih =>
    intro X p
    have d : L X = 0 := p.2.2
    have r : O X = 0 := by simp [reading,d]
    have c : T X = 0 := by rw [contact_apply,(sign_proj h).map_id _ p.1,d,map_zero]
    have k := (reading_force_zero h p.1).mpr p
    rw [reading_step,c,k]
    exact ⟨⟨ih p,r⟩,(R n).zero_mem,(R n).zero_mem⟩

theorem reading_hidden_step (h : G.IsSRGWith 99 14 1 2) (n : ℕ) :
    (R (n+1)).map T ≤ Hn n ∧ (R (n+1)).map K ≤ Hn n := by
  constructor
  · rintro _ ⟨X,p,rfl⟩
    exact ⟨(reading_step.mp p).2.1,reading_contact h (reading_base _ p)⟩
  rintro _ ⟨X,p,rfl⟩
  exact ⟨(reading_step.mp p).2.2,reading_force_silent h (reading_base _ p)
    (reading_step.mp p).1.2⟩

lemma reading_meet (h : G.IsSRGWith 99 14 1 2) (n : ℕ) :
    R n ⊓ LinearMap.ker K = M := by
  refine le_antisymm ?_ ?_
  · exact fun _ p => (reading_force_zero h (reading_base _ p.1).1).mp p.2
  exact fun _ p => ⟨reading_exact h _ p,(reading_force_zero h p.1).mpr p⟩

theorem reading_remainder (h : G.IsSRGWith 99 14 1 2) (n : ℕ) :
    finrank ℚ M + finrank ℚ ((R n).map K) = finrank ℚ (R n) := by
  rw [add_comm, ← reading_meet h n]
  exact restrict_rank (R n) K

lemma reading_force_orthogonal (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ M) :
    (K X * Y).trace = 0 := by
  rw [reading_force_pair h p.1,show L Y = 0 from p.2.2,Matrix.mul_zero,trace_zero]

lemma reading_disjoint (h : G.IsSRGWith 99 14 1 2) (S : Submodule ℚ (Matrix V V ℚ)) :
    Disjoint (S.map K) M := by
  rw [Submodule.disjoint_def]
  rintro Y ⟨X,p,rfl⟩ q
  apply eq_zero_of_trace_squares
  rw [(show Opposed G (K X) from q.1).symm.eq]
  exact reading_force_orthogonal h q

theorem reading_error (h : G.IsSRGWith 99 14 1 2) (n : ℕ) :
    finrank ℚ ((R (n+1)).map K) + finrank ℚ ↥(M ⊓ H) ≤ finrank ℚ (Hn n) := by
  have e := (reading_disjoint h (R (n+1))).mono_right
    (show M ⊓ H ≤ M from inf_le_left)
  have f : (R (n+1)).map K ⊔ M ⊓ H ≤ Hn n :=
    sup_le (reading_hidden_step h n).2 (inf_le_inf (reading_exact h n) le_rfl)
  have a := Submodule.finrank_sup_add_finrank_inf_eq ((R (n+1)).map K) (M ⊓ H)
  rw [e.eq_bot,finrank_bot,add_zero] at a
  exact a.symm.le.trans (Submodule.finrank_mono f)

theorem reading_interval (h : G.IsSRGWith 99 14 1 2) (n : ℕ) :
    finrank ℚ (R (n+1)) + finrank ℚ ↥(M ⊓ H) ≤ finrank ℚ M + finrank ℚ (Hn n) ∧
    finrank ℚ M ≤ finrank ℚ (R (n+1)) := by
  have a := reading_remainder h (n+1)
  have b := reading_error h n
  omega

end Conway99.Correspondence
