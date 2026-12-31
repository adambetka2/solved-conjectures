module

public import Conway99.LocalColumns
public import Conway99.TransportBound

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v : V} {X W : Matrix V V ℚ} {c : Corners G}

lemma commuting_mean (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) (s : commutator G W = 0)
    (a : G.Dart) :
    ∑ b ∈ (parallel G).neighborFinset a, W b.fst b.snd = 12 * W a.fst a.snd := by
  have t : Opposed G (commutator G W) := s.symm ▸ (show Opposed G (0 : Matrix V V ℚ) from
    (signs G).zero_mem)
  have o : W * onesMatrix V = 0 :=
    centered_lift h p ((squareSpace G).zero_mem) (by rw [s,sub_zero]; exact (closeSpace G).zero_mem)
  have ext_sum {i j k : V} (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k) :
      ∑ u ∈ exterior G i j k, W i u = 0 := by
    have q := congrArg (fun M => M i i) o
    rw [← skew_row p, _root_.SimpleGraph.mul_adjMatrix_apply, Matrix.zero_apply] at q
    have m : j ∈ G.neighborFinset i := by simpa using ij
    have n : k ∈ (G.neighborFinset i).erase j := mem_erase.mpr ⟨jk.ne.symm, by simpa using ik⟩
    unfold exterior
    linarith [sum_erase_add _ (W i) m, sum_erase_add _ (W i) n,
      same_turn h p t ij.symm jk ik, skew_apply p i j]
  have f (b : G.Dart) (m : b ∈ (parallel G).neighborFinset a) :
      W b.fst b.snd = W a.fst a.snd + W a.fst b.fst - W a.snd b.snd := by
    have e := square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
    have r := congrArg (fun M => M a.fst b.snd) s
    rw [commutator_apply, Matrix.sub_apply, skew_adj p, skew_common p, skew_common p,
      e.parents h, e.rot.rot.parents h, sum_pair e.2.1, sum_pair e.2.1.symm,
      skew_apply p b.fst b.snd, skew_apply p a.snd b.snd, Matrix.zero_apply] at r
    linarith
  obtain ⟨z,i,j⟩ := Diagonal.triangle h a.adj
  rw [sum_congr rfl f, sum_sub_distrib, sum_add_distrib, sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree, parallel_degree h, nsmul_eq_mul,
    parallel_sum (a := a) h i j, parallel_sum_snd (a := a) h i j,
    ext_sum a.adj i j, ext_sum a.adj.symm j i, add_zero, sub_zero]
  norm_num

lemma commuting_peak (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) (s : commutator G W = 0)
    {r : ℚ} (b : ∀ i j, W i j ≤ r) (q : circuit G x u y v) (e : W x u = r) :
    W v y = r := by
  let a : G.Dart := ⟨(x,u),q.2.2.1⟩
  let d : G.Dart := ⟨(v,y),q.2.2.2.2.1.symm⟩
  have m : d ∈ (parallel G).neighborFinset a :=
    (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr (square_iff.mpr q)
  have t : ∑ w ∈ (parallel G).neighborFinset a, (r - W w.fst w.snd) = 0 := by
    rw [sum_sub_distrib, commuting_mean h p s, sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree, parallel_degree h, nsmul_eq_mul]
    change _ - 12 * W x u = 0
    rw [e]
    norm_num
  have l := (sum_eq_zero_iff_of_nonneg (fun w _ => sub_nonneg.mpr (b w.fst w.snd))).mp t d m
  exact (sub_eq_zero.mp l).symm

lemma energy_zero {P : V → V → ℤ}
    (p : ∀ ⦃i u j v⦄, circuit G i u j v → P i u = P v j) : linkEnergy G P = 0 := by
  unfold linkEnergy squareSum flagSum
  refine sum_eq_zero fun i _ => sum_eq_zero fun u _ => sum_eq_zero fun j _ =>
    sum_eq_zero fun v _ => ?_
  split
  next q => simp [difference, p q]
  rfl

theorem skew_commuting_zero (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G)
    (s : commutator G W = 0) : W = 0 := by
  by_contra n
  obtain ⟨i,j,m⟩ : ∃ i j, W i j ≠ 0 := by
    by_contra! e
    exact n (Matrix.ext e)
  obtain ⟨a,_,l⟩ := exists_max_image (univ : Finset (V × V))
    (fun z => W z.1 z.2) ⟨(i,j),mem_univ _⟩
  let r := W a.1 a.2
  have t (u v : V) : W u v ≤ r := l (u,v) (mem_univ _)
  have g : 0 < r := by
    rcases lt_or_gt_of_ne m with m|m
    · linarith [skew_apply p i j,t j i]
    exact lt_of_lt_of_le m (t i j)
  let P (i j : V) : ℤ := if W i j = r then 1 else 0
  let U (i j : V) := P i j + P j i
  have f : Opposed G (commutator G W) := s.symm ▸ (show Opposed G (0 : Matrix V V ℚ) from
    (signs G).zero_mem)
  have b (x y : V) : P x y = 0 ∨ P x y = 1 := by unfold P; split <;> simp
  have d {x y z : V} (e : G.Adj x y) (i : G.Adj y z) (j : G.Adj z x) :
      P x y = P y z := by simp only [P,same_turn h p f e j.symm i]
  have u : Selection G U := by
    constructor
    · intro x y
      unfold U P
      rw [skew_apply p x y]
      split <;> split <;> norm_num
      linarith
    · exact fun x y => add_comm _ _
    · intro x y e
      simp only [U,P,p.2 e,p.2 (fun t : G.Adj y x => e t.symm),ite_eq_right g.ne,zero_add]
    · intro x y z e i j
      unfold U
      rw [d e i j,d i.symm e.symm j.symm]
  have k {x u y v : V} (q : circuit G x u y v) : P x u = P v y :=
    if_congr ⟨commuting_peak h p s t q,commuting_peak h p s t q.rot.rot.rot.rev⟩ rfl rfl
  have e : linkEnergy G U = 0 := by
    apply energy_zero
    intro x u y v q
    unfold U
    rw [k q,k q.rot.rev]
  have j : U ≠ 0 := by
    intro z
    have a1 : P a.1 a.2 = 1 := ite_eq_left (show W a.1 a.2 = r from rfl)
    have a2 : P a.1 a.2 + P a.2 a.1 = 0 := congrFun (congrFun z a.1) a.2
    rcases b a.2 a.1 with h|h <;> omega
  have r : U = Rigidity.edge G := by
    by_contra f
    have v := cut_bound h u j f
    omega
  have y : CycleOrientation G P := ⟨b,fun x y => congrFun (congrFun r x) y,d⟩
  have q := reversal_bound h y
  rw [energy_zero (G := G) (P := P) (fun _ _ _ _ => k)] at q
  norm_num at q

end Conway99.Correspondence
