module

public import Conway99.ForkCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y u v i j k c : V}

local notation "A" => G.adjMatrix ℚ

lemma two_sum (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (f : V → ℚ) :
    (∑ j, A x j * A j y * f j) = f u + f v := by
  have e : (∑ j, A x j * A j y * f j) = ∑ j ∈ Diagonal.common G x y, f j := by
    rw [← sum_subset (subset_univ (Diagonal.common G x y)) fun j _ n => ?_]
    · refine sum_congr rfl fun j m => ?_
      obtain ⟨a,b⟩ := Diagonal.mem_common.mp m
      simp [a,b.symm]
    · by_cases a : G.Adj x j
      · have b : ¬ G.Adj j y := fun b => n (Diagonal.mem_common.mpr ⟨a,b.symm⟩)
        simp [b]
      · simp [a]
  rw [e,w.parents h,sum_pair w.2.1]

lemma near_count (h : G.IsSRGWith 99 14 1 2) (ne : i ≠ x) (n : ¬ G.Adj i x) :
    (∑ k, A i k * A k x) = 2 := by
  have t := congrFun (congrFun (adjMatrix_sq_rat h) i) x
  rw [Matrix.mul_apply] at t
  rw [t]
  simp [ne,n,onesMatrix]

lemma degree_sum (h : G.IsSRGWith 99 14 1 2) (i : V) : (∑ k, A i k) = 14 := by
  simp only [_root_.SimpleGraph.adjMatrix_apply,sum_boole]
  have q := h.regular i
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree] at q
  have f : #{w | G.Adj i w} = 14 := by
    rw [← q]
    congr 1
    ext w
    simp
  rw [f]
  norm_num

lemma triple_near (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (ix : G.Adj i x) :
    tripleWalk G x y i = 0 := by
  refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  rcases adj_cases (G := G) i j with ⟨_,c⟩|⟨ij,_⟩
  · rw [c]; ring
  rcases adj_cases (G := G) i k with ⟨_,c⟩|⟨ik,_⟩
  · rw [c]; ring
  rcases adj_cases (G := G) j k with ⟨_,c⟩|⟨jk,_⟩
  · rw [c]; ring
  rcases adj_cases (G := G) j x with ⟨_,c⟩|⟨jx,_⟩
  · rw [c]; ring
  rcases adj_cases (G := G) k y with ⟨_,c⟩|⟨ky,_⟩
  · rw [c]; ring
  have kx : k = x := Diagonal.unique h ij ik jk ix jx
  exact (w.missing h (kx ▸ ky)).elim

lemma triple_single (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (iv : i ≠ v)
    (q : circuit G i x u k) (ic : G.Adj i c) (kc : G.Adj k c) : tripleWalk G u v i = A c v := by
  have ix := q.2.2.1
  obtain ⟨e,ie,xe⟩ := Diagonal.triangle h ix
  have s : tripleWalk G u v i = ∑ j, A i j * A j u * ∑ r, A r i * A r j * A r v := by
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [adj_flip_rat i r,adj_flip_rat j r]
    ring
  rw [s,two_sum h q fun j => ∑ r, A r i * A r j * A r v,
    apex_sum h ix ie xe fun r => A r v,apex_sum h q.2.2.2.2.2.symm ic kc fun r => A r v]
  have n : ¬ G.Adj e v := fun ev =>
    iv (Diagonal.unique h xe ix.symm ie.symm w.2.2.2.2.2.symm ev)
  simp [n]

lemma side_form (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (i1 : i ≠ u) (i2 : i ≠ v)
    (k1 : k ≠ x) (k2 : k ≠ y) (ik : G.Adj i k) (ix : G.Adj i x) (ku : G.Adj k u)
    (a : tripleWalk G u v i ≠ 0) (b : tripleWalk G x y k ≠ 0) :
    ∃ c, Coincidence G c v y i k x u ∧ tripleWalk G u v i = 1 ∧ tripleWalk G x y k = 1 := by
  obtain ⟨c,ic,kc⟩ := Diagonal.triangle h ik
  have p := triple_single h w i2 ⟨i1,k1.symm,ix,w.2.2.1,ku.symm,ik.symm⟩ ic kc
  have q := triple_single h w.rot.rev k2 ⟨k1,i1.symm,ku,w.2.2.1.symm,ix.symm,ik⟩ kc ic
  have cv : G.Adj c v := by
    by_contra n
    exact a (by rw [p]; simp [n])
  have cy : G.Adj c y := by
    by_contra n
    exact b (by rw [q]; simp [n])
  exact ⟨c,⟨cv,cy,ic.symm,kc.symm,w.2.2.2.2.1.symm,ik,w.2.2.2.2.2.symm,ix.symm,w.2.2.2.1,ku.symm,
    w.2.2.1,i2.symm⟩,by rw [p]; simp [cv],by rw [q]; simp [cy]⟩

lemma side_pairs (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (T : V → Prop)
    [DecidablePred T] (t : ∀ i, T i → i ≠ x ∧ i ≠ y ∧ i ≠ u ∧ i ≠ v) :
    (∑ i, ∑ k, if T i ∧ T k then A i k * (A i x * A k u) *
      (tripleWalk G u v i * tripleWalk G x y k) else 0) ≤ met (Walk.of w.rev) := by
  classical
  let f (i k : V) : ℚ := if T i ∧ T k then A i k * (A i x * A k u) *
    (tripleWalk G u v i * tripleWalk G x y k) else 0
  have form {i k : V} (n : f i k ≠ 0) : f i k = 1 ∧ ∃ c, Coincidence G c v y i k x u := by
    by_cases d : T i ∧ T k
    · have e : f i k = A i k * (A i x * A k u) * (tripleWalk G u v i * tripleWalk G x y k) :=
        ite_eq_left d
      rw [e] at n ⊢
      obtain ⟨n1,n2⟩ := mul_ne_zero_iff.mp n
      obtain ⟨n3,n4⟩ := mul_ne_zero_iff.mp n1
      obtain ⟨n5,n6⟩ := mul_ne_zero_iff.mp n4
      obtain ⟨n7,n8⟩ := mul_ne_zero_iff.mp n2
      have g {a b : V} (m : A a b ≠ 0) : G.Adj a b := by
        by_contra o
        exact m (by simp [o])
      obtain ⟨c,q,p1,p2⟩ := side_form h w (t i d.1).2.2.1 (t i d.1).2.2.2 (t k d.2).1 (t k d.2).2.1
        (g n3) (g n5) (g n6) n7 n8
      exact ⟨by rw [p1,p2]; simp [g n3,g n5,g n6],c,q⟩
    · exact (n (ite_eq_right d)).elim
  have low : 0 ≤ met (Walk.of w.rev) := by unfold met; split <;> norm_num
  change (∑ i, ∑ k, f i k) ≤ _
  by_cases e : ∃ i k, f i k ≠ 0
  · obtain ⟨i,k,n⟩ := e
    obtain ⟨o,c,q⟩ := form n
    have uniq {a b : V} (m : f a b ≠ 0) : a = i ∧ b = k := by
      obtain ⟨_,c',q'⟩ := form m
      obtain ⟨_,e1,e2⟩ := same_walk h q q'
      exact ⟨e1,e2⟩
    have one : met (Walk.of w.rev) = 1 := by
      unfold met
      exact ite_eq_left ⟨c,i,k,q⟩
    rw [one,sum_eq_single i,sum_eq_single k,o]
    · exact fun b _ m => by_contra fun z => m (uniq z).2
    · simp
    · exact fun a _ m => sum_eq_zero fun b _ => by_contra fun z => m (uniq z).1
    · simp
  · simp only [not_exists,not_not] at e
    simpa only [e,sum_const_zero] using low

end Conway99.Correspondence
