module

public import Conway99.ColumnClasses
public import Conway99.QuietPeriods

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal Module

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X : Matrix V V ℚ} {x : V}

def unseenPeriods (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  periodSpace G ⊓ ⨅ x ∈ S, LinearMap.ker (readColumn G x)

lemma period_column_total (h : G.IsSRGWith 99 14 1 2) (p : X ∈ periodSpace G) (x : V) :
    ∑ i, readColumn G x X i = 0 := by
  obtain ⟨s,d,e,_,_⟩ := (dual_iff h).mp p.1.1
  have t := congrFun (congrFun (centered_rows h p.1) x) x
  change ∑ i : ↥(across G x), X i x = 0
  rw [sum_coe_sort (across G x) (fun i => X i x)]
  simp only [Matrix.mul_apply,onesMatrix,Matrix.of_apply,mul_one,Matrix.zero_apply] at t
  rw [← t]
  refine (sum_congr rfl fun i _ => s.apply x i).trans (sum_subset (subset_univ _) ?_)
  intro i _ n
  by_cases k : x = i
  · rw [k,d]
  exact e (show G.Adj x i from by_contra fun a => n (mem_across.mpr ⟨k,a⟩))

lemma period_column_rank (h : G.IsSRGWith 99 14 1 2) (x : V)
    {P : Submodule ℚ (Matrix V V ℚ)} (p : P ≤ periodSpace G) :
    finrank ℚ (P.map (readColumn G x)) ≤ 83 := by
  have w : P.map (readColumn G x) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun k => ?_
    have a : (fun _ => (1 : ℚ)) ∈ P.map (readColumn G x) := by
      rw [k]
      trivial
    obtain ⟨Y,q,t⟩ := a
    have d := period_column_total h (p q) x
    rw [t,sum_const,card_univ,Fintype.card_coe,count_across h] at d
    norm_num at d
  have t := Submodule.finrank_lt_finrank_of_lt w
  rw [finrank_top,finrank_pi,Fintype.card_coe,count_across h] at t
  omega

theorem unseen_bound (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    finrank ℚ (periodSpace G) ≤ 83 * S.card + finrank ℚ (unseenPeriods G S) := by
  induction S using Finset.induction with
  | empty =>
    have e : unseenPeriods G ∅ = periodSpace G := by
      unfold unseenPeriods
      rw [show (⨅ x ∈ (∅ : Finset V), LinearMap.ker (readColumn G x)) = ⊤ from by simp,inf_top_eq]
    rw [e]
    omega
  | insert x S n i =>
    have r := restrict_rank (unseenPeriods G S) (readColumn G x)
    have b := period_column_rank h x (show unseenPeriods G S ≤ periodSpace G from inf_le_left)
    have e : unseenPeriods G S ⊓ LinearMap.ker (readColumn G x) = unseenPeriods G (insert x S) := by
      unfold unseenPeriods
      rw [Finset.iInf_insert,inf_assoc,inf_comm (⨅ y ∈ S, _)]
    rw [e] at r
    rw [card_insert_of_notMem n]
    omega

theorem column_ceiling (h : G.IsSRGWith 99 14 1 2) (S : Finset V)
    (w : unseenPeriods G S = ⊥) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) ≤ 298 + 83 * S.card := by
  have a := unseen_bound h S
  have b := period_rank h
  rw [w,finrank_bot] at a
  omega

theorem one_column_ceiling (h : G.IsSRGWith 99 14 1 2) (x : V)
    (w : ∀ X ∈ periodSpace G, (∀ i, X i x = 0) → X = 0) :
    finrank ℚ (squareSpace G) ≤ 381 := by
  have t : unseenPeriods G {x} = ⊥ := by
    refine bot_unique fun X p => (Submodule.mem_bot ℚ).mpr (w X p.1 fun i => ?_)
    have q : X ∈ LinearMap.ker (readColumn G x) := by simpa using p.2
    obtain ⟨s,d,e,_,_⟩ := (dual_iff h).mp p.1.1.1
    by_cases m : i ∈ across G x
    · exact congrFun (show readColumn G x X = 0 from q) ⟨i,m⟩
    by_cases k : x = i
    · rw [k,d]
    exact e (show G.Adj x i from by_contra fun a => m (mem_across.mpr ⟨k,a⟩)).symm
  have a := column_ceiling h {x} t
  rw [card_singleton] at a
  omega

end Conway99.Correspondence
