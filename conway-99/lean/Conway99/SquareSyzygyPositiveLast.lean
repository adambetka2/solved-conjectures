module

public import Conway99.SquareSyzygyPositiveRows

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X Y Z : Matrix V V ℚ} {h : G.IsSRGWith 99 14 1 2}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "𝓐" => Matrix V V ℚ
local notation "𝓡" => squareSyzygyFormRow (V:=V)
variable {S T : Submodule ℚ (Matrix V V ℚ)}
local notation "𝓓" => squareSyzygyDelete (V:=V)
local notation "𝓑" => squareSyzygyRowRank (V:=V)
local notation "𝓛" => G.neighborFinset
local notation "𝓙" => squareSyzygyActive (V:=V)
variable {P : Finset V} {f : V → ℚ}
local notation "𝓟" => squareSyzygyPositive (V:=V)
local notation "𝓔" => squareSyzygyPositiveSigns G
local notation "Ω" => eigenspaceE G
variable {r : Cells.Root G x false} {a₀ : Fin 7}

def squareSyzygyPositiveShell (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  squareSyzygyDelete (squareSyzygyPositiveSigns G) x ⊓ LinearMap.ker
    (LinearMap.pi fun i : ↥(G.neighborFinset x) => squareSyzygyFormRow i.val)

local notation "𝓢" => squareSyzygyPositiveShell G

lemma squareSyzygy_positive_shell : Z ∈ (𝓢) x ↔
    Z ∈ (𝓓) (𝓔) x ∧ ∀ y, G.Adj x y → ∀ i, Z y i = 0 := by
  rw [squareSyzygyPositiveShell,Submodule.mem_inf,LinearMap.mem_ker]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro m y e i
    exact congrFun (congrFun m ⟨y,(G.mem_neighborFinset _ _).mpr e⟩) i
  intro t
  funext y i
  exact t _ ((G.mem_neighborFinset _ _).mp y.property) i

lemma squareSyzygy_positive_balance (r : Cells.Root G x false) (p : Z ∈ (𝓓) (𝓔) x)
    (i : V) : ∑ a, (Z (r.pt a false) i + Z (r.pt a true) i) = 0 := by
  have b := (squareSyzygy_positive_iff.mp p.1).1
  have w := (mem_eigenspaceE_iff _).mp (squareSyzygy_positive_row p.1 i)
  have e := congrFun w x
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul,b.symm.apply x i,
    (squareSyzygy_member_delete.mp p).2,mul_zero] at e
  rw [← lineStar_neighbors r] at e
  refine Eq.trans (sum_congr rfl fun a _ => ?_) e
  rw [b.symm.apply i (r.pt a false),b.symm.apply i (r.pt a true)]

lemma squareSyzygy_positive_last (r : Cells.Root G x false) (p : Z ∈ (𝓓) (𝓔) x)
    (a₀ : Fin 7) (w : ∀ a, a ≠ a₀ → ∀ s i, Z (r.pt a s) i = 0) (i : V) :
    Z (r.pt a₀ false) i + Z (r.pt a₀ true) i = 0 := by
  have b := squareSyzygy_positive_balance r p i
  rw [sum_eq_single a₀] at b
  · exact b
  · intro a _ e
    rw [w a e,w a e,add_zero]
  · simp

theorem squareSyzygy_positive_last_rank (r : Cells.Root G x false) (p : S ≤ (𝓓) (𝓔) x)
    (a₀ : Fin 7) (w : ∀ Z ∈ S, ∀ a, a ≠ a₀ → ∀ s i, Z (r.pt a s) i = 0) :
    finrank ℚ S ≤ 18 + finrank ℚ ((𝓢) x) := by
  let y := r.pt a₀ false
  have a : (𝓑) S y ≤ 18 := by
    refine squareSyzygy_positive_third r.h p (r.touch a₀ false) (r.touch a₀ true)
      (r.flip a₀ false) ?_
    intro Z b i e
    have d := squareSyzygy_positive_last r (p b) a₀ (w Z b) i
    rwa [((squareSyzygy_positive_iff.mp (p b).1).1.edge e),add_zero] at d
  have c : (𝓓) S y ≤ (𝓢) x := by
    intro Z b
    obtain ⟨m,n⟩ := squareSyzygy_member_delete.mp b
    refine squareSyzygy_positive_shell.mpr ⟨p m,?_⟩
    intro v e i
    obtain ⟨l,s,rfl⟩ := r.onto _ e
    by_cases q : l = a₀
    · subst l
      cases s
      · exact n i
      have d := squareSyzygy_positive_last r (p m) a₀ (w Z m) i
      rw [show Z (r.pt a₀ false) i = 0 from n i,zero_add] at d
      exact d
    exact w _ m _ q s i
  rw [← squareSyzygy_delete_rank S y]
  exact Nat.add_le_add a (Submodule.finrank_mono c)

end Conway99.Correspondence
