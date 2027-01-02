module

public import Conway99.TransportBound
public import Conway99.TriangleMatching

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {P : V → V → ℤ} {T : Finset V}

lemma square_mono {f g : V → V → V → V → ℤ}
    (a : ∀ i j k l, circuit G i j k l → f i j k l ≤ g i j k l) :
    squareSum G f ≤ squareSum G g := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  split
  · exact a i j k l (by assumption)
  · exact le_rfl

lemma flag_count (h : G.IsSRGWith 99 14 1 2) {i j : V} (e : G.Adj i j) :
    flagSum G i j (fun _ _ => 1) = 12 := by
  obtain ⟨k,ik,jk⟩ := Diagonal.triangle h e
  have q := flag_star h e ik jk (edge G i) (fun _ p => by simp [edge,p])
  rw [degree h,show edge G i j = 1 by simp [edge,e],show edge G i k = 1 by simp [edge,ik]] at q
  refine Eq.trans ?_ q
  refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
  split
  · rename_i c
    have d := c.2.2.2.2.2.symm
    simp [edge,d]
  rfl

lemma square_side (h : G.IsSRGWith 99 14 1 2) (t : TriangleWeights G P) :
    squareSum G (fun i j _ _ => P i j) = 12 * ∑ i, loadAt P i := by
  unfold squareSum loadAt
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : G.Adj i j
  · have a := flag_factor G i j (P i j) (fun _ _ => 1)
    simpa [flag_count h e,mul_comm] using a
  simp [flag_zero e,t.support e]

theorem Selection.upper (t : Selection G P) (h : G.IsSRGWith 99 14 1 2) :
    linkEnergy G P ≤ 24 * ∑ i, loadAt P i := by
  have v : linkEnergy G P ≤ squareSum G (fun i j k l => P i j + P l k) := by
    refine square_mono fun i j k l _ => ?_
    unfold difference
    have m (x y : V) : P x y ^ 2 = P x y := by
      rcases t.binary x y with q|q <;> simp [q]
    nlinarith [m i j,m l k,mul_nonneg (t.bounds i j).1 (t.bounds l k).1]
  rw [square_add,square_reflect G (fun _ j k _ => P j k),
    square_rotate G (fun i j _ _ => P i j),square_side h t.weights] at v
  linarith

def singleTriangle (T : Finset V) (x y : V) : ℤ := if x ∈ T ∧ y ∈ T ∧ x ≠ y then 1 else 0

lemma single_selection (h : G.IsSRGWith 99 14 1 2) (q : G.IsNClique 3 T) :
    Selection G (singleTriangle T) where
  binary i j := by unfold singleTriangle; split <;> simp
  symmetric i j := by
    simp only [singleTriangle]
    exact if_congr (by rw [ne_comm]; tauto) rfl rfl
  support {i j} e := ite_eq_right (fun p => e (q.isClique p.1 p.2.1 p.2.2))
  triangle {i j k} a b c := by
    have z {x y w : V} (u : G.Adj x y) (v : G.Adj y w) (r : G.Adj w x)
        (m : x ∈ T) (n : y ∈ T) : w ∈ T := by
      obtain ⟨d,e,f,s⟩ := Diagonal.line_triple q m n u.ne
      rw [s,Diagonal.unique h u r.symm v e f]
      simp
    unfold singleTriangle
    exact if_congr ⟨fun p => ⟨p.2.1,z a b c p.1 p.2.1,b.ne⟩,
      fun p => ⟨z b c a p.1 p.2.1,p.1,a.ne⟩⟩ rfl rfl

omit [DecidableRel G.Adj] in
lemma single_load (n : T.card = 3) : ∑ i, loadAt (singleTriangle T) i = 6 := by
  have z (i : V) : loadAt (singleTriangle T) i = 2 * mark T i := by
    by_cases m : i ∈ T
    · have e : univ.filter (fun j => i ∈ T ∧ j ∈ T ∧ i ≠ j) = T.erase i := by
        ext j
        simp [m,ne_comm,and_comm]
      unfold loadAt singleTriangle
      rw [← sum_filter,e,sum_const,card_erase_of_mem m,n]
      simp [mark,m]
    simp [loadAt,singleTriangle,mark,m]
  simp only [z,← mul_sum,mark_sum,n]
  norm_num

theorem single_cut (h : G.IsSRGWith 99 14 1 2) (q : G.IsNClique 3 T) :
    Selection G (singleTriangle T) ∧ singleTriangle T ≠ 0 ∧ singleTriangle T ≠ edge G ∧
    linkEnergy G (singleTriangle T) = 4 * 36 := by
  have a := single_selection h q
  have b := single_load q.card_eq
  have z : singleTriangle T ≠ 0 := by intro e; simp [e,loadAt] at b
  have f : singleTriangle T ≠ edge G := by
    intro e
    simp [e,loadAt,degree h,h.card] at b
  have u := a.upper h
  rw [b] at u
  exact ⟨a,z,f,le_antisymm (by omega) (cut_bound h a z f)⟩

end Conway99.Transport
