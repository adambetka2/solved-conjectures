module

public import Conway99.LinkCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v p q s t a b w e f i z : V}

local notation "A" => G.adjMatrix ℚ

def ahead (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : Prop :=
  ∃ q, G.Adj w.1.1 q ∧ G.Adj w.1.2.2.2 q ∧
    G.Adj q (Walk.step h (Walk.step h w)).1.2.2.2

lemma two_steps (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) : ∃ r k p,
    G.Adj u r ∧ G.Adj y r ∧ ∃ m : circuit G v y r k, ∃ l : circuit G k r u p,
      Walk.step h (Walk.of w) = Walk.of m ∧
        Walk.step h (Walk.step h (Walk.of w)) = Walk.of l := by
  obtain ⟨r,k,m,a,b⟩ := Walk.turn_form h (Walk.of w)
  change circuit G v y r k at m
  change G.Adj u r at a
  have e : Walk.step h (Walk.of w) = Walk.of m := b
  obtain ⟨u',p,l,c,d⟩ := Walk.turn_form h (Walk.of m)
  change circuit G k r u' p at l
  change G.Adj y u' at c
  have f : Walk.step h (Walk.of m) = Walk.of l := d
  have i : u' = u := Diagonal.unique h m.2.2.2.1 c l.2.2.2.1 w.2.2.2.1.symm a.symm
  subst i
  exact ⟨r,k,p,a,m.2.2.2.1,m,l,e,by rw [e,f]⟩

lemma ring_apart (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (ur : G.Adj u r)
    (yr : G.Adj y r) (m : circuit G v y r k) (l : circuit G k r u p) (n : walkPrism (Walk.of w) = 0) :
    x ≠ p := by
  intro e
  obtain ⟨q,vq,xq⟩ := Diagonal.triangle h w.2.2.2.2.2
  have o : prismWalk G x u y v = 0 := n
  rw [prism_walk h w ur yr xq vq] at o
  have kv := m.2.2.2.2.2
  have kx : G.Adj k x := (e ▸ l.2.2.2.2.2).symm
  have qk : q = k := Diagonal.unique h w.2.2.2.2.2 vq xq kv.symm kx.symm
  rw [qk] at o
  simp [m.2.2.2.2.1.symm] at o

theorem skew_half (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (n : walkPrism w = 0)
    (a : ahead h w) (b : ahead h (Walk.reverse (Walk.step h (Walk.step h w)))) : False := by
  obtain ⟨x,u,y,v,c,rfl⟩ := walk_cases w
  obtain ⟨r,k,p,ur,yr,m,l,-,e⟩ := two_steps h c
  have xp := ring_apart h c ur yr m l n
  obtain ⟨q,xq,vq,qp⟩ := a
  obtain ⟨q',pq',kq',q'x⟩ := b
  rw [Walk.reverse_two] at q'x
  rw [e] at qp pq' kq'
  change G.Adj x q at xq
  change G.Adj v q at vq
  change G.Adj q p at qp
  change G.Adj p q' at pq'
  change G.Adj k q' at kq'
  change G.Adj q' x at q'x
  have xu := c.2.2.1
  have pu := l.2.2.2.2.1.symm
  have qu : q ≠ u := fun i => c.rot.missing h (i ▸ vq.symm)
  have qu' : q' ≠ u := fun i => l.missing h (i ▸ kq')
  have xk : x ≠ k := fun i => by
    have o : x = y := Diagonal.unique h ur xu.symm (i ▸ m.2.2.2.2.1) c.2.2.2.1 yr.symm
    exact c.1 o
  have qq : q ≠ q' := fun i => xk
    (Diagonal.unique h vq c.2.2.2.2.2 xq.symm m.2.2.2.2.2.symm (i ▸ kq'.symm))
  exact common_three h xp xu pu xq qp.symm q'x.symm pq' qu.symm qu'.symm qq

namespace Coincidence

lemma no_partner (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (pu : G.Adj p u) (kp : G.Adj k p) : ¬ G.Adj x p := fun i => c.consecutive h
  ⟨c.uy,c.ru.symm,c.xu.symm,pu.symm,c.ry.symm,i,c.vy,c.xv.symm,c.rk.symm,kp,c.vk,(c.walk h).1.symm⟩

theorem own_skew (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (l : circuit G k r u p) (m : circuit G g r y s) (xq : G.Adj x q) (vq : G.Adj v q)
    (qp : G.Adj q p) (qs : G.Adj q s) (xa : G.Adj x a) (ua : G.Adj u a) (vb : G.Adj v b)
    (yb : G.Adj y b) (ab : G.Adj a b) : False := by
  have apart {a b c z w : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) (za : G.Adj z a)
      (zc : z ≠ c) (wb : G.Adj w b) : z ≠ w := fun i =>
    zc (Diagonal.unique h ab za.symm (i ▸ wb.symm) ac bc)
  obtain ⟨⟨gu,gy⟩,⟨ku,ky⟩,⟨xr,xy⟩,⟨vr,vu⟩⟩ := c.corners h
  have ru := c.ru
  have ry := c.ry
  have uy := c.uy
  have w := c.walk h
  have pu := l.2.2.2.2.1.symm
  have pk := l.2.2.2.2.2
  have sy := m.2.2.2.2.1.symm
  have sg := m.2.2.2.2.2
  have pr := l.2.1.symm
  have sr := m.2.1.symm
  have xk := (c.end_apart h).2.2.2
  have vg := ((c.rev h).end_apart h).2.2.2
  have nxp := c.no_partner h pu pk.symm
  have nvs := (c.rev h).no_partner h sy sg.symm
  have py : p ≠ y := fun i => (c.far h).2.2.2 (i ▸ pk)
  have su : s ≠ u := fun i => (c.far h).1 (i ▸ sg)
  obtain ⟨ar,ay⟩ := c.third_corner h xa ua
  obtain ⟨br,bu⟩ := (c.rev h).third_corner h vb yb
  have xp : x ≠ p := fun i => xk (i ▸ pk)
  have vs : v ≠ s := fun i => vg (i ▸ sg)
  have pa : p ≠ a := fun i => nxp (i ▸ xa)
  have sb : s ≠ b := fun i => nvs (i ▸ vb)
  have qr : q ≠ r := fun i => (c.end_apart h).2.1 (i ▸ xq)
  have qu : q ≠ u := fun i => w.rot.missing h (i ▸ vq.symm)
  have qy : q ≠ y := fun i => w.missing h (i ▸ xq)
  have qg : q ≠ g := fun i => vg (i ▸ vq)
  have qk : q ≠ k := fun i => xk (i ▸ xq)
  have qa : q ≠ a := fun i =>
    w.2.1 (Diagonal.unique h xq c.xu (i ▸ ua.symm) c.xv vq.symm)
  have qb : q ≠ b := fun i =>
    w.1.symm (Diagonal.unique h vq c.vy (i ▸ yb.symm) c.xv.symm xq.symm)
  let j : List V := [r,u,y,g,k,x,v,p,s,q,a,b]
  have n : j.Nodup := by
    simp only [j,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      not_false_eq_true,and_true]
    exact ⟨⟨c.ru.ne,c.ry.ne,c.rg.ne,c.rk.ne,xr.symm,vr.symm,pr.symm,sr.symm,qr.symm,ar.symm,
        br.symm⟩,
      ⟨c.uy.ne,gu.symm,ku.symm,c.xu.ne.symm,vu.symm,pu.ne.symm,su.symm,qu.symm,ua.ne,bu.symm⟩,
      ⟨gy.symm,ky.symm,xy.symm,c.vy.ne.symm,py.symm,sy.ne.symm,qy.symm,ay.symm,yb.ne⟩,
      ⟨c.gk.ne,apart ru ry uy c.rg.symm gy c.xu,apart ry ru uy.symm c.rg.symm gu c.vy,
        apart ru ry uy c.rg.symm gy pu,sg.ne.symm,qg.symm,apart ru ry uy c.rg.symm gy ua.symm,
        apart ry ru uy.symm c.rg.symm gu yb.symm⟩,
      ⟨apart ru ry uy c.rk.symm ky c.xu,apart ry ru uy.symm c.rk.symm ku c.vy,pk.ne.symm,
        apart ry ru uy.symm c.rk.symm ku sy,qk.symm,apart ru ry uy c.rk.symm ky ua.symm,
        apart ry ru uy.symm c.rk.symm ku yb.symm⟩,
      ⟨c.xv.ne,xp,apart uy ru.symm ry.symm c.xu xr sy,xq.ne,xa.ne,
        apart uy ru.symm ry.symm c.xu xr yb.symm⟩,
      ⟨(apart uy ru.symm ry.symm pu pr c.vy).symm,vs,vq.ne,
        (apart uy ru.symm ry.symm ua.symm ar c.vy).symm,vb.ne⟩,
      ⟨apart uy ru.symm ry.symm pu pr sy,qp.ne.symm,pa,apart uy ru.symm ry.symm pu pr yb.symm⟩,
      ⟨qs.ne.symm,(apart uy ru.symm ry.symm ua.symm ar sy).symm,sb⟩,⟨qa,qb⟩,ab.ne⟩
  let z : Fin 12 → V := j.get
  have o : Function.Injective z := List.nodup_iff_injective_get.mp n
  let d : Fin 12 → ℚ := ![4,5,5,4,4,5,5,3,3,4,3,3]
  have t := degree_budget h o d (by intro i; fin_cases i <;> norm_num [d]) fun i => by
    fin_cases i
    · exact many_near (s := z) (i := 0) {1,2,3,4} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ru,c.ry,c.rg,c.rk⟩)
    · exact many_near (s := z) (i := 1) {0,2,5,7,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ru.symm,c.uy,c.xu.symm,pu.symm,ua⟩)
    · exact many_near (s := z) (i := 2) {0,1,6,8,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ry.symm,c.uy.symm,c.vy.symm,sy.symm,yb⟩)
    · exact many_near (s := z) (i := 3) {0,4,5,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.rg.symm,c.gk,c.xg.symm,sg.symm⟩)
    · exact many_near (s := z) (i := 4) {0,3,6,7} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.rk.symm,c.gk.symm,c.vk.symm,pk.symm⟩)
    · exact many_near (s := z) (i := 5) {1,3,6,9,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.xu,c.xg,c.xv,xq,xa⟩)
    · exact many_near (s := z) (i := 6) {2,4,5,9,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.vy,c.vk,c.xv.symm,vq,vb⟩)
    · exact many_near (s := z) (i := 7) {1,4,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨pu,pk,qp.symm⟩)
    · exact many_near (s := z) (i := 8) {2,3,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨sy,sg,qs.symm⟩)
    · exact many_near (s := z) (i := 9) {5,6,7,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨xq.symm,vq.symm,qp,qs⟩)
    · exact many_near (s := z) (i := 10) {1,5,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ua.symm,xa.symm,ab⟩)
    · exact many_near (s := z) (i := 11) {2,6,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨yb.symm,vb.symm,ab.symm⟩)
  norm_num [d,Fin.sum_univ_succ] at t

end Coincidence

theorem skew_own (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.meets)
    (n : Diagonal.directions G w.1.1 w.1.2.2.1 ≠ 0) (a : ahead h w)
    (b : ahead h (Walk.reverse w)) : False := by
  obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
  obtain ⟨p,l,e⟩ := step_two h c
  obtain ⟨s,m',e'⟩ := step_two h (c.rev h)
  obtain ⟨q,xq,vq,qp⟩ := a
  obtain ⟨q',vq',xq',qs⟩ := b
  have r' : Walk.reverse (Walk.of (c.walk h)) = Walk.of ((c.rev h).walk h) := rfl
  rw [e] at qp
  rw [r',e'] at qs
  change G.Adj x q at xq
  change G.Adj v q at vq
  change G.Adj q p at qp
  change G.Adj v q' at vq'
  change G.Adj x q' at xq'
  change G.Adj q' s at qs
  have i : q' = q := Diagonal.unique h c.xv xq' vq' xq vq
  subst i
  obtain ⟨a,xa,ua⟩ := Diagonal.triangle h c.xu
  obtain ⟨b,vb,yb⟩ := Diagonal.triangle h c.vy
  by_cases o : G.Adj a b
  · exact c.own_skew h l m' xq vq qp qs xa ua vb yb o
  · exact n (flat_form h c xa ua vb yb o)

end Conway99.Correspondence
