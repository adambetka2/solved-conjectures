module

public import Conway99.RunCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v p q s t a b w : V}

namespace Coincidence

lemma middle_end (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (e : Coincidence G q y v p s u a) : a = x := by
  refine pair h (c.walk h).rot e.xv e.vy.symm fun i => ?_
  have sv : s = v := Diagonal.unique h e.ru e.rk (i ▸ e.vk) e.ry e.uy
  exact e.ug (Diagonal.unique h e.ry e.ru c.vy e.rg (sv ▸ e.gk.symm))

theorem middle_apart (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (d : Coincidence G y r u v q k p) (l : Coincidence G u y r p w q t)
    (e : Coincidence G q y v p s u x) : False := by
  have apart {a b c z w : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) (za : G.Adj z a)
      (zc : z ≠ c) (wb : G.Adj w b) : z ≠ w := fun i =>
    zc (Diagonal.unique h ab za.symm (i ▸ wb.symm) ac bc)
  obtain ⟨⟨gu,gy⟩,⟨ku,ky⟩,⟨xr,xy⟩,⟨vr,vu⟩⟩ := c.corners h
  obtain ⟨-,⟨qr,qu⟩,-,⟨py,pr⟩⟩ := d.corners h
  obtain ⟨-,⟨wy,wr⟩,-,⟨tu,ty⟩⟩ := l.corners h
  have xk := (c.end_apart h).2.2.2
  have xp : x ≠ p := fun i => xk (i ▸ d.xv.symm)
  have nxp : ¬ G.Adj x p := fun i => c.consecutive h
    ⟨c.uy,c.ru.symm,c.xu.symm,d.vy.symm,c.ry.symm,i,c.vy,c.xv.symm,c.rk.symm,d.xv,c.vk,xy.symm⟩
  have xw : x ≠ w := fun i => nxp (i ▸ l.gk.symm)
  have nkq := (d.end_apart h).2.2.2
  have kt : k ≠ t := fun i => nkq (i ▸ l.xv.symm)
  have gt : g ≠ t := fun i => d.consecutive h
    ⟨c.ru,c.ry,c.rk,c.rg,c.uy,c.gk.symm,d.vy,d.xv.symm,d.rk.symm,i ▸ l.xv,d.vk,ku.symm⟩
  have ru := c.ru
  have ry := c.ry
  have uy := c.uy
  have npy := ((d.rev h).end_apart h).2.1
  have box := (d.walk h).rot
  have sr : s ≠ r := fun i => box.missing h (i ▸ e.gk.symm)
  have su : s ≠ u := fun i =>
    qr (Diagonal.unique h uy (i ▸ e.rk.symm) d.rk ru.symm ry.symm)
  have sy : s ≠ y := fun i => npy (i ▸ e.gk)
  have sg : s ≠ g := fun i => c.gk.ne (pair h box c.rg (i ▸ e.gk) gu)
  have sk : s ≠ k := fun i => nkq (i ▸ e.rk.symm)
  have st : s ≠ t := fun i => kt (pair h box l.vy.symm (i ▸ e.gk) tu).symm
  have sw : s ≠ w := fun i =>
    xp (Diagonal.unique h l.rk c.xu.symm (i ▸ e.vk.symm) d.vy.symm l.gk.symm)
  have sv : s ≠ v := fun i =>
    py (Diagonal.unique h d.gk (i ▸ e.gk.symm) d.vk.symm c.vy d.rk.symm)
  let j : List V := [r,u,y,g,k,t,x,p,w,v,q,s]
  have n : j.Nodup := by
    simp only [j,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      not_false_eq_true,and_true]
    exact ⟨⟨c.ru.ne,c.ry.ne,
        c.rg.ne,c.rk.ne,
        l.vy.ne.symm,xr.symm,
        pr.symm,wr.symm,
        vr.symm,qr.symm,
        sr.symm⟩,
      ⟨c.uy.ne,gu.symm,
        ku.symm,tu.symm,
        c.xu.ne.symm,d.vy.ne.symm,
        l.rk.ne,vu.symm,
        qu.symm,su.symm⟩,
      ⟨gy.symm,ky.symm,
        ty.symm,xy.symm,
        py.symm,wy.symm,
        c.vy.ne.symm,d.rk.ne,
        sy.symm⟩,
      ⟨c.gk.ne,gt,
        c.xg.ne.symm,(apart ru ry uy (c.rg.symm) gy (d.vy)),
        (apart ru ry uy (c.rg.symm) gy (l.rk.symm)),(apart ry ru uy.symm (c.rg.symm) gu (c.vy)),
        (apart ry ru uy.symm (c.rg.symm) gu (d.rk.symm)),sg.symm⟩,
      ⟨kt,(apart ru ry uy (c.rk.symm) ky (c.xu)),
        d.xv.ne,(apart ru ry uy (c.rk.symm) ky (l.rk.symm)),
        c.vk.ne.symm,(apart ry ru uy.symm (c.rk.symm) ku (d.rk.symm)),
        sk.symm⟩,
      ⟨(apart ru ry uy (l.vy) ty (c.xu)),(apart ru ry uy (l.vy) ty (d.vy)),
        l.vk.ne,(apart ry ru uy.symm (l.vy) tu (c.vy)),
        l.xv.ne.symm,st.symm⟩,
      ⟨xp,xw,
        c.xv.ne,(apart uy ru.symm ry.symm (c.xu) xr (d.rk.symm)),
        e.vk.ne⟩,
      ⟨l.gk.ne,(apart uy ru.symm ry.symm (d.vy) pr (c.vy)),
        d.vk.ne,e.gk.ne⟩,
      ⟨(apart uy ru.symm ry.symm (l.rk.symm) wr (c.vy)),(apart uy ru.symm ry.symm (l.rk.symm) wr (d.rk.symm)),
        sw.symm⟩,
      ⟨d.gk.ne,sv.symm⟩,
      e.rk.ne⟩
  let z : Fin 12 → V := j.get
  have o : Function.Injective z := List.nodup_iff_injective_get.mp n
  let m : Fin 12 → ℚ := ![5,5,4,3,4,3,4,5,3,4,5,3]
  have b := degree_budget h o m (by intro i; fin_cases i <;> norm_num [m]) fun i => by
    fin_cases i
    · exact many_near (s := z) (i := 0) {1,2,3,4,5} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ru,c.ry,c.rg,c.rk,l.vy.symm⟩)
    · exact many_near (s := z) (i := 1) {0,2,6,7,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ru.symm,c.uy,c.xu.symm,d.vy.symm,l.rk⟩)
    · exact many_near (s := z) (i := 2) {0,1,9,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ry.symm,c.uy.symm,c.vy.symm,d.rk⟩)
    · exact many_near (s := z) (i := 3) {0,4,6} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.rg.symm,c.gk,c.xg.symm⟩)
    · exact many_near (s := z) (i := 4) {0,3,9,7} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.rk.symm,c.gk.symm,c.vk.symm,d.xv⟩)
    · exact many_near (s := z) (i := 5) {0,8,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨l.vy,l.vk,l.xv.symm⟩)
    · exact many_near (s := z) (i := 6) {1,3,9,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.xu,c.xg,c.xv,e.vk⟩)
    · exact many_near (s := z) (i := 7) {1,4,10,8,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨d.vy,d.xv.symm,d.vk,l.gk,e.gk⟩)
    · exact many_near (s := z) (i := 8) {1,7,5} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨l.rk.symm,l.gk.symm,l.vk.symm⟩)
    · exact many_near (s := z) (i := 9) {2,4,6,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.vy,c.vk,c.xv.symm,d.gk⟩)
    · exact many_near (s := z) (i := 10) {2,7,9,5,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨d.rk.symm,d.vk.symm,d.gk.symm,l.xv,e.rk⟩)
    · exact many_near (s := z) (i := 11) {10,7,6} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨e.rk.symm,e.gk.symm,e.vk.symm⟩)
  norm_num [m,Fin.sum_univ_succ] at b

end Coincidence

namespace Walk

def reverse (w : Walk G) : Walk G :=
  of (show circuit G w.1.2.2.2 w.1.2.2.1 w.1.2.1 w.1.1 from w.2.rot.rot.rot.rev)

lemma reverse_twice (w : Walk G) : reverse (reverse w) = w := rfl

lemma reverse_meets (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : (reverse w).meets ↔ w.meets := by
  have one {w : Walk G} (m : w.meets) : (reverse w).meets := by
    obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
    exact ⟨r,k,g,c.rev h⟩
  exact ⟨fun m => reverse_twice w ▸ one m,one⟩

lemma reverse_step (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    step h (reverse (step h w)) = reverse w := by
  obtain ⟨x,u,y,v,q,rfl⟩ := walk_cases w
  obtain ⟨r,k,l,a,b⟩ := turn_form h (of q)
  change circuit G v y r k at l
  change G.Adj u r at a
  have e : step h (of q) = of l := b
  rw [e]
  exact step_of h (show circuit G k r y v from l.rot.rot.rot.rev)
    (show circuit G v y u x from q.rot.rot.rot.rev) a.symm

lemma reverse_two (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    step h (step h (reverse (step h (step h w)))) = reverse w := by
  rw [reverse_step,reverse_step]

lemma reverse_swap (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    swapWalk h (reverse w) = reverse (swapWalk h w) := by
  by_cases m : w.meets
  · obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
    rw [swap_of h c]
    exact swap_of h (c.rev h)
  · rw [swap_off h m,swap_off h fun n => m ((reverse_meets h w).mp n)]

end Walk

lemma middle_walk (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (a : w.meets)
    (b : (Walk.step h (Walk.step h w)).meets)
    (c : (Walk.step h (Walk.step h (Walk.reverse w))).meets)
    (d : (Walk.step h (Walk.step h (swapWalk h w))).meets) : False := by
  let z := Walk.reverse (Walk.step h (Walk.step h (Walk.reverse w)))
  have zm : z.meets := (Walk.reverse_meets h _).mpr c
  have zw : Walk.step h (Walk.step h z) = w := Walk.reverse_two h (Walk.reverse w)
  obtain ⟨r,u,y,g,k,x,v,c0,ez⟩ := meets_cases h zm
  rw [ez] at zw
  have a' : (Walk.step h (Walk.step h (Walk.of (c0.walk h)))).meets := zw ▸ a
  obtain ⟨p,q,c1,e1⟩ := linked_form h c0 a'
  have wd : w = Walk.of (c1.walk h) := zw.symm.trans e1
  rw [wd] at b d
  obtain ⟨t,s,c2,-⟩ := linked_form h c1 b
  rw [swap_of h c1] at d
  obtain ⟨p',q',c3,-⟩ := linked_form h c1.swap d
  have e := c0.middle_end h c3
  rw [e] at c3
  exact c0.middle_apart h c1 c2 c3

end Conway99.Correspondence
