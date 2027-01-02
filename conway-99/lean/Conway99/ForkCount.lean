module

public import Conway99.FourCorners

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v p q : V}

noncomputable def facing (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : Walk G :=
  Walk.reverse (Walk.step h (Walk.step h w))

lemma facing_link (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    linkValue h (facing h w) = linkValue h w := by
  classical
  unfold linkValue facing
  rw [Walk.reverse_two]
  have e (z : Walk G) : met (Walk.reverse z) = met z := by
    unfold met
    exact if_congr (Walk.reverse_meets h z) rfl rfl
  rw [e,e,mul_comm]

lemma fork_exclude (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (a : w.meets)
    (b : (Walk.step h (Walk.step h w)).meets)
    (c : (Walk.step h (Walk.step h (swapWalk h w))).meets)
    (d : (Walk.step h (Walk.step h (swapWalk h (facing h w)))).meets) : False := by
  obtain ⟨r,u,y,g,k,x,v,c0,rfl⟩ := meets_cases h a
  obtain ⟨p,q,c1,e1⟩ := linked_form h c0 b
  rw [swap_of h c0] at c
  obtain ⟨p',q',c2,-⟩ := linked_form h c0.swap c
  have f : facing h (Walk.of (c0.walk h)) = Walk.of ((c1.rev h).walk h) := by
    unfold facing
    rw [e1]
    rfl
  rw [f,swap_of h (c1.rev h)] at d
  obtain ⟨p'',q'',c3,-⟩ := linked_form h (c1.rev h).swap d
  have e : q' = q'' := Diagonal.unique h c0.vk c2.gk c2.rk c3.rk c3.gk
  subst e
  exact four_corners h (c0.side h).rot.rot.rev c0.ru c0.uy.symm c1.rk c1.gk c3.rk c3.gk c0.gk.symm
    c0.rg c3.xv c3.vy c3.vk c2.xv c2.vk c2.vy c0.xv.symm c0.xg c0.xu c1.xv c1.vy c1.vk

lemma fork_capped (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (a : w.meets)
    (b : (Walk.step h (Walk.step h w)).meets) (c : capped (Walk.reverse w)) :
    (Walk.step h (Walk.step h (swapWalk h (facing h w)))).meets := by
  obtain ⟨r,u,y,g,k,x,v,c0,rfl⟩ := meets_cases h a
  obtain ⟨p,q,c1,e1⟩ := linked_form h c0 b
  have c' : capped (Walk.of ((c0.rev h).walk h)) := c
  obtain ⟨q',e,i,vq,yq,ve,ke,ri,iq,ie⟩ := capped_form h (c0.rev h) c'
  have s : q' = q := Diagonal.unique h c0.vy vq yq c1.gk c1.rk
  subst s
  have n : Coincidence G v y q' k e r i :=
    ⟨c0.vy,vq,c0.vk,ve,yq,ke,c0.ry,c0.rk,iq,ie,ri,(c0.ne h).2.2⟩
  have f : facing h (Walk.of (c0.walk h)) = Walk.of ((c1.rev h).walk h) := by
    unfold facing
    rw [e1]
    rfl
  have t := (c1.rev h).swap.walk h
  have m : circuit G k v y r := (c0.side h).rot.rot.rot
  rw [f,swap_of h (c1.rev h),Walk.step_of h t m yq.symm,Walk.step_of h m (n.walk h) vq]
  exact meets_of h n

noncomputable def forkValue (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : ℚ :=
  linkValue h w * linkValue h (swapWalk h w)

noncomputable def middleValue (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : ℚ :=
  linkValue h w * met (Walk.step h (Walk.step h (Walk.reverse w)))

lemma link_cases (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : (linkValue h w = 0) ∨
    (linkValue h w = 1 ∧ w.meets ∧ (Walk.step h (Walk.step h w)).meets) := by
  classical
  unfold linkValue met
  by_cases a : w.meets
  · by_cases b : (Walk.step h (Walk.step h w)).meets
    · exact Or.inr ⟨by rw [ite_eq_left a,ite_eq_left b]; norm_num,a,b⟩
    · exact Or.inl (by rw [ite_eq_right b,mul_zero])
  · exact Or.inl (by rw [ite_eq_right a,zero_mul])

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma met_range (w : Walk G) : 0 ≤ met w ∧ met w ≤ 1 := by
  unfold met
  split <;> norm_num

theorem fork_total (h : G.IsSRGWith 99 14 1 2) :
    2 * (∑ w, forkValue h w) ≤ ∑ w, linkValue h w ∧
      (∑ w, middleValue h w) + (∑ w, forkValue h w) ≤ ∑ w, linkValue h w ∧
        (∑ w : Walk G, capValue w) ≤ (∑ w : Walk G, met w) - (∑ w, linkValue h w) +
          ∑ w, forkValue h w := by
  classical
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  let T : Equiv.Perm (Walk G) := ((Walk.step h).trans (Walk.step h)).trans R
  have r1 (F : Walk G → ℚ) : (∑ w, F (Walk.reverse w)) = ∑ w, F w := Equiv.sum_comp R F
  have t1 (F : Walk G → ℚ) : (∑ w, F (facing h w)) = ∑ w, F w := Equiv.sum_comp T F
  have half (w : Walk G) : forkValue h w + forkValue h (facing h w) ≤ linkValue h w := by
    unfold forkValue
    rw [facing_link]
    rcases link_cases h w with e|⟨e,a,b⟩
    · rw [e]; norm_num
    · rw [e]
      rcases link_cases h (swapWalk h w) with f|⟨f,-,c⟩
      · rw [f]
        rcases link_cases h (swapWalk h (facing h w)) with g|⟨g,-,-⟩ <;> rw [g] <;> norm_num
      · rcases link_cases h (swapWalk h (facing h w)) with g|⟨g,-,d⟩
        · rw [f,g]; norm_num
        · exact (fork_exclude h a b c d).elim
  have middle (w : Walk G) : middleValue h w + forkValue h w ≤ linkValue h w := by
    unfold forkValue middleValue
    rcases link_cases h w with e|⟨e,a,b⟩
    · rw [e]; norm_num
    · rw [e]
      rcases link_cases h (swapWalk h w) with f|⟨f,-,c⟩
      · rw [f]
        linarith only [(met_range (Walk.step h (Walk.step h (Walk.reverse w)))).2]
      · have z : met (Walk.step h (Walk.step h (Walk.reverse w))) = 0 := by
          unfold met
          exact ite_eq_right fun d => middle_walk h a b d c
        rw [f,z]; norm_num
  have cap (w : Walk G) : capValue (Walk.reverse w) ≤
      met w - linkValue h w + forkValue h (facing h w) := by
    have low : capValue (Walk.reverse w) ≤ met w := by
      unfold capValue met
      by_cases m : capped (Walk.reverse w)
      · rw [ite_eq_left m,ite_eq_left ((Walk.reverse_meets h w).mp (capped_meets m))]
      · rw [ite_eq_right m]
        split <;> norm_num
    unfold forkValue
    rw [facing_link]
    rcases link_cases h w with e|⟨e,a,b⟩
    · rw [e]
      linarith only [low]
    · have one : met w = 1 := by unfold met; exact ite_eq_left a
      rw [e,one]
      by_cases m : capped (Walk.reverse w)
      · have d := fork_capped h a b m
        have f : (swapWalk h (facing h w)).meets :=
          (swap_meets h _).mpr ((Walk.reverse_meets h _).mpr b)
        have g : linkValue h (swapWalk h (facing h w)) = 1 := by
          unfold linkValue met
          rw [ite_eq_left f,ite_eq_left d]; norm_num
        have c : capValue (Walk.reverse w) = 1 := by unfold capValue; exact ite_eq_left m
        rw [g,c]; norm_num
      · have c : capValue (Walk.reverse w) = 0 := by unfold capValue; exact ite_eq_right m
        rw [c]
        rcases link_cases h (swapWalk h (facing h w)) with g|⟨g,-,-⟩ <;> rw [g] <;> norm_num
  have a := sum_le_sum (s := univ) fun w _ => half w
  have b := sum_le_sum (s := univ) fun w _ => middle w
  have c := sum_le_sum (s := univ) fun w _ => cap w
  have a' := t1 (forkValue h)
  have c' := r1 capValue
  simp only [sum_add_distrib,sum_sub_distrib] at a b c
  exact ⟨by linarith only [a,a'],b,by linarith only [c,c',a']⟩

end Conway99.Correspondence
