module

public import Conway99.SquareSyzygyPositiveAxes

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
local notation "𝓢" => squareSyzygyPositiveShell G

def squareSyzygySquareModes (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x u y v : V) := siteModes (eigenspaceE G) (outerPoints G {x,u,y,v})

theorem squareSyzygy_positive_exterior (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G x u y v) :
    ((𝓢) x).map ((𝓡) y) ≤ squareSyzygySquareModes G x u y v := by
  rintro _ ⟨Z,b,rfl⟩
  have p := squareSyzygy_positive_shell.mp b
  have q := (squareSyzygy_positive_iff.mp p.1.1).1
  obtain ⟨_,_,a,c,e,l⟩ := w
  have r : Z ∈ (𝓓) (𝓔) u := squareSyzygy_member_delete.mpr ⟨p.1.1,p.2 u a⟩
  have s : Z ∈ (𝓓) (𝓔) v := squareSyzygy_member_delete.mpr ⟨p.1.1,p.2 v l.symm⟩
  refine ⟨squareSyzygy_positive_row p.1.1 y,?_⟩
  intro i t
  change Z y i = 0
  by_contra z
  apply t
  rw [outer_mem]
  constructor
  · intro j
    simp only [mem_insert,mem_singleton] at j
    rcases j with rfl|rfl|rfl|rfl
    · exact z ((q.symm.apply _ y).trans ((squareSyzygy_member_delete.mp p.1).2 y))
    · exact z (q.edge c.symm)
    · exact z (q.diag _)
    exact z (q.edge e)
  intro j m h₁
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact z ((q.symm.apply i y).trans (p.2 _ h₁.symm y))
  · exact z (squareSyzygy_positive_near h r c h₁.symm)
  · exact z (q.edge h₁.symm)
  exact z (squareSyzygy_positive_near h s e.symm h₁.symm)

lemma squareSyzygy_shell_support (m : i ∉ across G x) :
    (𝓑) ((𝓢) x) i = 0 := by
  apply squareSyzygy_row_zero.mpr
  intro Z b
  have p := squareSyzygy_positive_shell.mp b
  by_cases a : x = i
  · rw [← a]
    exact (squareSyzygy_member_delete.mp p.1).2
  exact p.2 _ (by_contra fun v => m (mem_across.mpr ⟨a,v⟩))

theorem squareSyzygy_shell_cost (h : G.IsSRGWith 99 14 1 2) (x : V) :
    (finrank ℚ ((𝓢) x):ℚ) ≤ ∑ j ∈ across G x, squareSyzygyRowCost 12 ((𝓑) ((𝓢) x) j) := by
  have p : (𝓢) x ≤ (𝓔) := fun _ b => b.1.1
  have s := squareSyzygy_positive_cost h p
  rwa [← sum_subset (subset_univ (across G x)) (fun j _ t =>
    show squareSyzygyRowCost 12 ((𝓑) ((𝓢) x) j) = 0 by
      rw [squareSyzygy_shell_support t,squareSyzygyRowCost])] at s

theorem squareSyzygy_shell_uniform (h : G.IsSRGWith 99 14 1 2) {k : ℕ}
    (b : ∀ i ∈ across G x, (𝓑) ((𝓢) x) i ≤ k) :
    (finrank ℚ ((𝓢) x):ℚ) ≤ 84 * squareSyzygyRowCost 12 k := by
  refine (squareSyzygy_shell_cost h x).trans ?_
  have t := sum_le_sum (s:=across G x) fun i e => squareSyzygy_cost_mono 12 (b i e)
  rwa [sum_const,nsmul_eq_mul,count_across h,Nat.cast_ofNat] at t

end Conway99.Correspondence
