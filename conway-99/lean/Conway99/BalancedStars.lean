module

public import Conway99.BalancedRadical

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

omit [DecidableEq V] in
lemma dart_totals (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℚ) :
    (∑ b : G.Dart, f b.fst b.snd) = ∑ i, ∑ j ∈ G.neighborFinset i, f i j := by
  let e : (Σ i, G.neighborSet i) ≃ G.Dart :=
    { toFun := fun s => ⟨(s.fst,s.snd),s.snd.property⟩
      invFun := fun t => ⟨t.fst,t.snd,t.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e (fun b => f b.fst b.snd),Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  exact (Finset.sum_subtype (p := fun j => j ∈ G.neighborSet i)
    (G.neighborFinset i) (fun j => by simp) (f i)).symm

def starWeight (a : G.Dart) (i : V) : ℚ :=
  (G.adjMatrix ℚ - 1) a.fst i + (G.adjMatrix ℚ - 1) a.snd i

omit [Fintype V] in
lemma star_apply (a : G.Dart) (i : V) : starWeight a i =
    G.adjMatrix ℚ a.fst i - (if a.fst = i then 1 else 0) +
    (G.adjMatrix ℚ a.snd i - (if a.snd = i then 1 else 0)) := by
  rw [starWeight,Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply,Matrix.one_apply]

omit [Fintype V] in
lemma star_ends (a : G.Dart) : starWeight a a.fst = 0 ∧ starWeight a a.snd = 0 := by
  simp [star_apply,a.adj,a.adj.symm,a.fst_ne_snd,a.snd_ne_fst]

omit [Fintype V] in
lemma star_nonneg (a : G.Dart) (i : V) : 0 ≤ starWeight a i := by
  by_cases u : a.fst = i
  · rw [← u,(star_ends a).1]
  by_cases v : a.snd = i
  · rw [← v,(star_ends a).2]
  rw [star_apply,ite_eq_right u,ite_eq_right v,sub_zero,sub_zero]
  simp only [_root_.SimpleGraph.adjMatrix_apply]
  split <;> split <;> norm_num

omit [Fintype V] in
lemma star_flip (a : G.Dart) (i : V) : starWeight a.symm i = starWeight a i :=
  add_comm _ _

lemma star_total (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : ∑ i, starWeight a i = 26 := by
  simp only [star_apply,sum_add_distrib,sum_sub_distrib,_root_.SimpleGraph.adjMatrix_apply,
    sum_ite_eq,mem_univ,ite_true,sum_boole,← _root_.SimpleGraph.neighborFinset_eq_filter,_root_.SimpleGraph.card_neighborFinset_eq_degree,
    h.regular a.fst,h.regular a.snd]
  norm_num

lemma star_norm (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    ∑ i, (starWeight a i)^2 = 28 := by
  let M := G.adjMatrix ℚ - 1
  have t : M * Mᵀ = (13 : ℚ) • (1 : Matrix V V ℚ) - (3 : ℚ) • G.adjMatrix ℚ +
      (2 : ℚ) • onesMatrix V := by
    unfold M
    rw [transpose_sub,TriangleForest.adjMatrix_transpose,transpose_one,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,adjMatrix_sq_rat h]
    module
  have e (x y : V) : ∑ i, M x i * M y i = (M * Mᵀ) x y := by
    simp only [Matrix.mul_apply,transpose_apply]
  change ∑ i, (M a.fst i + M a.snd i)^2 = _
  simp only [pow_two,add_mul,mul_add,sum_add_distrib,e,t,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  norm_num [onesMatrix,a.fst_ne_snd,a.snd_ne_fst,a.adj,a.adj.symm]

lemma star_neighbors (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) (i : V) :
    ∑ j ∈ G.neighborFinset i, starWeight a j =
      4 - 2 * starWeight a i +
        10 * ((if a.fst = i then 1 else 0) + (if a.snd = i then 1 else 0)) := by
  have e (v : V) : ∑ j ∈ G.neighborFinset i, (G.adjMatrix ℚ - 1) v j =
      12 * (if v = i then 1 else 0) - 2 * G.adjMatrix ℚ v i + 2 := by
    rw [← _root_.SimpleGraph.mul_adjMatrix_apply, Matrix.sub_mul,Matrix.one_mul,adjMatrix_sq_rat h,
      Matrix.sub_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
      Matrix.one_apply,onesMatrix,Matrix.of_apply]
    ring
  rw [star_apply]
  simp only [starWeight,sum_add_distrib,e]
  ring

lemma star_cross (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b : G.Dart, starWeight a b.fst * starWeight a b.snd) = 48 := by
  rw [dart_totals G (fun i j => starWeight a i * starWeight a j)]
  have t (i : V) : starWeight a i * ∑ j ∈ G.neighborFinset i,starWeight a j =
      4 * starWeight a i - 2 * (starWeight a i)^2 := by
    rw [star_neighbors h]
    by_cases p : a.fst = i
    · rw [← p,(star_ends a).1]; ring
    by_cases q : a.snd = i
    · rw [← q,(star_ends a).2]; ring
    rw [ite_eq_right p,ite_eq_right q]
    ring
  simp only [← mul_sum,t,sum_sub_distrib,star_norm h,star_total h]
  norm_num

noncomputable def starTurn (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :=
  starWeight a b.fst + starWeight a b.snd - 2 * starWeight a (mate h b.fst b.snd)

lemma star_turn_mean (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    starTurn h a b = -removeMean (rotation h) (fun d => starWeight a (mate h d.fst d.snd)) b := by
  let f := fun d : G.Dart => starWeight a d.fst
  have t (d : G.Dart) : starWeight a (mate h d.fst d.snd) = f (turn h (turn h d)) := rfl
  change _ = -(2 * starWeight a (mate h b.fst b.snd) -
    starWeight a (mate h (turn h b).fst (turn h b).snd) -
    starWeight a (mate h (turn h (turn h b)).fst (turn h (turn h b)).snd))
  rw [t (turn h b),t (turn h (turn h b)),turn_thrice]
  change _ = -(2 * starWeight a (mate h b.fst b.snd) - starWeight a b.fst - starWeight a b.snd)
  unfold starTurn
  ring

lemma star_turn_cycle (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    starTurn h a b + starTurn h a (turn h b) + starTurn h a (turn h (turn h b)) = 0 := by
  simp only [star_turn_mean,removeMean,show ∀ x, rotation h x = turn h x from fun _ => rfl,turn_thrice]
  ring

lemma star_turn_norm (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b, (starTurn h a b)^2) = 2064 := by
  let f := fun b : G.Dart => starWeight a b.fst
  let w := fun b : G.Dart => starWeight a (mate h b.fst b.snd)
  have deg (i : V) : G.degree i = 14 := h.regular i
  have m : ∑ b, (w b)^2 = 392 := by
    rw [show (fun b => (w b)^2) = (fun b => (f (rotation h (rotation h b)))^2) from rfl,
      Equiv.sum_comp (rotation h) (fun b => (f (rotation h b))^2),
      Equiv.sum_comp (rotation h) (fun b => (f b)^2)]
    unfold f
    rw [dart_totals G (fun i _ => (starWeight a i)^2)]
    simp only [sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,deg,
      nsmul_eq_mul,← mul_sum,star_norm h]
    norm_num
  have k : ∑ b, w b * w (rotation h b) = 48 := by
    change (∑ b, f (rotation h (rotation h b)) * f (rotation h (rotation h (rotation h b)))) = _
    rw [Equiv.sum_comp (rotation h) (fun b => f (rotation h b) * f (rotation h (rotation h b))),
      Equiv.sum_comp (rotation h) (fun b => f b * f (rotation h b))]
    exact star_cross h a
  simp only [star_turn_mean,neg_sq]
  change (∑ b, (removeMean (rotation h) w b)^2) = _
  rw [removeMean_sq (rotation h) (turn_thrice h),m,k]
  norm_num

lemma edge_turn (h : G.IsSRGWith 99 14 1 2) {X : Matrix V V ℚ} (p : X ∈ edgeKernel G)
    (b : G.Dart) : onDarts G X b + onDarts G X (turn h b) +
      onDarts G X (turn h (turn h b)) = 0 := by
  change X b.fst b.snd + X b.snd (mate h b.fst b.snd) +
    X (turn h (turn h b)).fst (turn h (turn h b)).snd = 0
  rw [turn_twice]
  exact edge_triangle h p b.adj (mate_adj h b.adj).1 (mate_adj h b.adj).2

lemma star_turn_dot (h : G.IsSRGWith 99 14 1 2) {X : Matrix V V ℚ} (p : X ∈ edgeKernel G)
    (a : G.Dart) : starTurn h a ⬝ᵥ onDarts G X = 0 := by
  let f (b : G.Dart) := starWeight a b.fst + starWeight a b.snd
  have t : starTurn h a = removeMean (rotation h) f := by
    funext b
    change starTurn h a b = 2 * f b - f (turn h b) - f (turn h (turn h b))
    unfold f
    rw [turn_twice]
    change starTurn h a b = 2 * (starWeight a b.fst + starWeight a b.snd) -
      (starWeight a b.snd + starWeight a (mate h b.fst b.snd)) -
      (starWeight a (mate h b.fst b.snd) + starWeight a b.fst)
    unfold starTurn
    ring
  have u : (∑ b : G.Dart, starWeight a b.fst * X b.fst b.snd) = 0 := by
    rw [dart_totals G (fun i j => starWeight a i * X i j)]
    exact sum_eq_zero fun i _ => by rw [← mul_sum,(edge_diagonal h p i).2,mul_zero]
  have v := reverse_sum (fun b : G.Dart => starWeight a b.fst * X b.fst b.snd)
  rw [u] at v
  change (∑ b : G.Dart, starWeight a b.snd * X b.snd b.fst) = 0 at v
  simp_rw [Matrix.IsSymm.apply p.1.1] at v
  rw [t,removeMean_dot _ (turn_thrice h) _ _ (edge_turn h p)]
  change 3 * (∑ b : G.Dart, (starWeight a b.fst + starWeight a b.snd) * X b.fst b.snd) = 0
  simp only [add_mul,sum_add_distrib,u,v,add_zero,mul_zero]

end Conway99.Correspondence
