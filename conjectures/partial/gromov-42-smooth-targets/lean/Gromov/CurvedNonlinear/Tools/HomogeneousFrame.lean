module

public import Gromov.CurvedNonlinear.Tools.GradedShifts
public import Gromov.CurvedNonlinear.Tools.RankObstruction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Frame

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential
open Relations

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] (p : Pol n q →+* K)
variable {ι : Type} [Fintype ι] (E : ι → equation n q)

lemma idx_degree (a : MI n) : (idx a).degree = deg a := by
  simp [Finsupp.degree_eq_sum,deg]

def piece (d : ℕ) (u : Vec n q) : Vec n q := fun s => homogeneousComponent d (u s)

def below (d : ℕ) (v : Vec n q) : Vec n q :=
  if d = 0 then 0 else piece (d-1) v

lemma below_coeff (d : ℕ) (v : Vec n q) (s : SymSlot n) (a : MI n) :
    (below d v s).coeff (idx a) = if deg a + 1 = d then (v s).coeff (idx a) else 0 := by
  by_cases hd : d = 0
  · subst d
    simp [below]
  simp only [below,ite_eq_right hd,piece,coeff_homogeneousComponent,idx_degree]
  split_ifs <;> first | rfl | omega

lemma piece_pair {u v : Vec n q} (h : Graded.Pair u v) (d : ℕ) :
    Graded.Pair (piece d u) (below d v) := by
  intro k
  by_cases hk : k = d
  · subst k
    obtain ⟨x,hx,he⟩ := h d
    refine ⟨x,hx,fun s a ha => ?_⟩
    rw [he _ _ ha]
    simp only [below_coeff,piece,coeff_homogeneousComponent,idx_degree]
    split_ifs <;> rfl
  refine ⟨0,Submodule.zero_mem _,fun s a _ => ?_⟩
  simp only [zero_apply,below_coeff,piece,coeff_homogeneousComponent,idx_degree]
  split_ifs <;> first | rfl | omega

def gradedPiece (e : equation n q) (d : ℕ) : equation n q :=
  ⟨(piece d e.val.1,below d e.val.2),piece_pair e.property d⟩

lemma pieces_sum (u : Vec n q) (D : ℕ) (hD : ∀ s, (u s).totalDegree ≤ D) :
    ∑ d ∈ Finset.range (D+1), piece d u = u := by
  funext s
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (sum_homogeneousComponent (u s))
  symm
  exact Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (hD s) 1))
    (fun i _ hi => homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at hi; omega))

theorem graded_generators :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q) (w : ι → ℕ),
      gradedRows w (principal E) ∧ generates p (rows p E) := by
  classical
  obtain ⟨α,hα,e,he⟩ := finite_rows p
  let D := Finset.univ.sup (fun i : α × SymSlot n => (principal e i.1 i.2).totalDegree)
  have hd (i : α) (s : SymSlot n) : (principal e i s).totalDegree ≤ D :=
    Finset.le_sup (f := fun a : α × SymSlot n => (principal e a.1 a.2).totalDegree)
      (Finset.mem_univ (i,s))
  let J := α × ↥(Finset.range (D+1))
  let U := fun i : J => gradedPiece (e i.1) i.2.val
  refine ⟨J,inferInstance,U,fun i => i.2.val,fun i s => ?_,le_antisymm (contained p U) ?_⟩
  · exact homogeneousComponent_isHomogeneous _ _
  rw [← show LinearMap.range (synth (rows p e)) = mapped p from he]
  unfold synth
  rw [Fintype.range_linearCombination,Fintype.range_linearCombination]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hh : rows p e i = ∑ d : ↥(Finset.range (D+1)), rows p U (i,d) := by
    funext s
    have hu := congrArg (transfer p) (congrFun (pieces_sum (principal e i) D (hd i)) s)
    rw [Finset.sum_apply,map_sum] at hu
    rw [Finset.sum_apply]
    rw [Finset.sum_subtype (Finset.range (D+1)) (fun _ => Iff.rfl)
      (fun d => transfer p (piece d (principal e i) s))] at hu
    exact hu.symm
  rw [hh]
  exact Submodule.sum_mem _ (fun d _ => Submodule.subset_span (Set.mem_range_self (i,d)))

end Gromov.CurvedNonlinear.Characteristic.Frame
end
