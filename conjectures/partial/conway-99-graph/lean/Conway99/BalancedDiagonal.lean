module

public import Conway99.BalancedBends

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

lemma two_same_start (h : G.IsSRGWith 99 14 1 2) (p : a.fst = b.fst) :
    twoSteps G a b = 0 := by
  by_contra n
  obtain ⟨d,u,v⟩ := two_path h n
  exact n ((parallel_inj h u.symm v p).symm ▸ two_diagonal h a)

lemma folded_start (h : G.IsSRGWith 99 14 1 2) (p : a.fst = b.fst ∨ a.snd = b.fst) :
    folded G a b = 0 := by
  have t : once a b = 0 := by
    by_contra e
    have r := (star_once h e).2.1
    rcases p with p|p
    · rw [← p,(star_ends a).1] at r
      exact zero_ne_one r
    rw [← p,(star_ends a).2] at r
    exact zero_ne_one r
  have k : twoSteps G a b = 0 := by
    rcases p with p|p
    · exact two_same_start h p
    by_contra e
    exact path_cross h e p
  have l : twoSteps G a b.symm = 0 := by
    have e : twoSteps G a b.symm = twoSteps G a.symm b := by
      rw [← two_reverse a b.symm,_root_.SimpleGraph.Dart.symm_symm]
    rw [e]
    rcases p with p|p
    · by_contra n
      exact path_cross h n p
    exact two_same_start h p
  rw [folded_sub,t,twice,k,l]
  ring

lemma folded_diagonal (h : G.IsSRGWith 99 14 1 2) (p : a = b ∨ a.symm = b) :
    removeMean (rotation h) (folded G a) b = 0 := by
  have u : a.fst = b.fst ∨ a.snd = b.fst := by
    rcases p with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  have v : a.fst = b.snd ∨ a.snd = b.snd := by
    rcases p with rfl|rfl
    · exact .inr rfl
    exact .inl rfl
  have w : folded G a (turn h (turn h b)) = 0 := by
    rw [← folded_flip,← bend_twice,_root_.SimpleGraph.Dart.symm_symm]
    exact folded_start h u
  change 2 * folded G a b - folded G a (turn h b) - folded G a (turn h (turn h b)) = 0
  rw [folded_start h u,folded_start h (b := turn h b) v,w]
  norm_num

def edgeUnit (a b : G.Dart) : ℚ := (if b = a then 1 else 0) + (if b = a.symm then 1 else 0)

noncomputable def edgePulse (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :=
  removeMean (rotation h) (edgeUnit a)

lemma pulse_cycle (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    edgePulse h a b + edgePulse h a (turn h b) + edgePulse h a (turn h (turn h b)) = 0 := by
  simp only [edgePulse,removeMean,show ∀ x, rotation h x = turn h x from fun _ => rfl,turn_thrice]
  ring

lemma pulse_dot (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) (w : G.Dart → ℚ)
    (t : ∀ b, w b + w (turn h b) + w (turn h (turn h b)) = 0) :
    edgePulse h a ⬝ᵥ w = 3 * (w a + w a.symm) := by
  rw [edgePulse,removeMean_dot _ (turn_thrice h) _ _ t]
  simp [dotProduct,edgeUnit,add_mul,sum_add_distrib]

lemma pulse_start (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    edgePulse h a a = 2 := by
  have f (b : G.Dart) (i : b.snd ≠ a.fst) (j : b.snd ≠ a.snd) : edgeUnit a b = 0 := by
    have u : b ≠ a := fun e => j (congrArg (fun x : G.Dart => x.snd) e)
    have v : b ≠ a.symm := fun e => i (congrArg (fun x : G.Dart => x.snd) e)
    simp [edgeUnit,u,v]
  have r : edgeUnit a (turn h a) = 0 :=
    f _ (mate_adj h a.adj).1.ne.symm (mate_adj h a.adj).2.ne.symm
  have s : edgeUnit a (turn h (turn h a)) = 0 := by
    rw [← bend_twice]
    have i : (bend h a).symm ≠ a :=
      fun e => (mate_adj h a.adj).1.ne.symm (congrArg (fun x : G.Dart => x.fst) e)
    have j : (bend h a).symm ≠ a.symm :=
      fun e => (mate_adj h a.adj).2.ne.symm (congrArg (fun x : G.Dart => x.fst) e)
    simp [edgeUnit,i,j]
  change 2 * edgeUnit a a - edgeUnit a (turn h a) - edgeUnit a (turn h (turn h a)) = 2
  rw [r,s]
  norm_num [edgeUnit,a.symm_ne.symm]

lemma pulse_reverse (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    edgePulse h a a.symm = 2 := by
  have f : edgeUnit a = edgeUnit a.symm := by
    funext b
    rw [edgeUnit,edgeUnit,_root_.SimpleGraph.Dart.symm_symm,add_comm]
  unfold edgePulse
  rw [f]
  exact pulse_start h a.symm

lemma star_diagonal (h : G.IsSRGWith 99 14 1 2) (p : a = b ∨ a.symm = b) :
    starTurn h a b = -4 := by
  have u (i : V) : starWeight a i = starWeight b i := by
    rcases p with rfl|rfl
    · rfl
    exact (star_flip _ _).symm
  rw [starTurn,u,u,u,(star_ends b).1,(star_ends b).2,star_apply]
  have v := mate_adj h b.adj
  norm_num [v.1,v.2,v.1.ne,v.2.ne]

end Conway99.Correspondence
