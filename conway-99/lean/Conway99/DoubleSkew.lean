module

public import Conway99.CapCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v p q a b w : V}

namespace Coincidence

theorem double_skew (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (e : Coincidence G r u y k g p q) (xa : G.Adj x a) (ua : G.Adj u a) (vb : G.Adj v b)
    (yb : G.Adj y b) (ab : G.Adj a b) (xw : G.Adj x w) (vw : G.Adj v w) (wp : G.Adj w p) :
    False := by
  have apart {a b c z w : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) (za : G.Adj z a)
      (zc : z ≠ c) (wb : G.Adj w b) : z ≠ w := fun i =>
    zc (Diagonal.unique h ab za.symm (i ▸ wb.symm) ac bc)
  obtain ⟨⟨gu,gy⟩,⟨ku,ky⟩,⟨xr,xy⟩,⟨vr,vu⟩⟩ := c.corners h
  obtain ⟨-,-,⟨pr,py⟩,⟨qr,qu⟩⟩ := e.corners h
  obtain ⟨ar,ay⟩ := c.third_corner h xa ua
  obtain ⟨br,bu⟩ := (c.rev h).third_corner h vb yb
  have box := c.walk h
  have ru := c.ru
  have ry := c.ry
  have uy := c.uy
  have xk := (c.end_apart h).2.2.2
  have vg := ((c.rev h).end_apart h).2.2.2
  have nxp := c.no_partner h e.xu e.xg.symm
  have nvq := (c.rev h).no_partner h e.vy e.vk.symm
  have nr_x : r ≠ x := xr.symm
  have nr_v : r ≠ v := vr.symm
  have nr_p : r ≠ p := pr.symm
  have nr_q : r ≠ q := qr.symm
  have nr_a : r ≠ a := ar.symm
  have nr_b : r ≠ b := br.symm
  have nr_w : r ≠ w := fun i => (c.end_apart h).2.1 (i ▸ xw)
  have nu_g : u ≠ g := gu.symm
  have nu_k : u ≠ k := ku.symm
  have nu_v : u ≠ v := vu.symm
  have nu_q : u ≠ q := qu.symm
  have nu_b : u ≠ b := bu.symm
  have nu_w : u ≠ w := fun i => box.rot.missing h (i ▸ vw.symm)
  have ny_g : y ≠ g := gy.symm
  have ny_k : y ≠ k := ky.symm
  have ny_x : y ≠ x := xy.symm
  have ny_p : y ≠ p := py.symm
  have ny_a : y ≠ a := ay.symm
  have ny_w : y ≠ w := fun i => box.missing h (i ▸ xw)
  have ng_v : g ≠ v := apart ry ru uy.symm c.rg.symm gu c.vy
  have ng_p : g ≠ p := apart ru ry uy c.rg.symm gy e.xu
  have ng_a : g ≠ a := apart ru ry uy c.rg.symm gy ua.symm
  have ng_b : g ≠ b := apart ry ru uy.symm c.rg.symm gu yb.symm
  have ng_w : g ≠ w := fun i => vg (i ▸ vw)
  have nk_x : k ≠ x := apart ru ry uy c.rk.symm ky c.xu
  have nk_q : k ≠ q := apart ry ru uy.symm c.rk.symm ku e.vy
  have nk_a : k ≠ a := apart ru ry uy c.rk.symm ky ua.symm
  have nk_b : k ≠ b := apart ry ru uy.symm c.rk.symm ku yb.symm
  have nk_w : k ≠ w := fun i => xk (i ▸ xw)
  have nx_p : x ≠ p := fun i => xk (i ▸ e.xg)
  have nx_q : x ≠ q := apart uy ru.symm ry.symm c.xu xr e.vy
  have nx_b : x ≠ b := apart uy ru.symm ry.symm c.xu xr yb.symm
  have nv_p : v ≠ p := (apart uy ru.symm ry.symm e.xu pr c.vy).symm
  have nv_q : v ≠ q := fun i => vg (i ▸ e.vk)
  have nv_a : v ≠ a := (apart uy ru.symm ry.symm ua.symm ar c.vy).symm
  have np_a : p ≠ a := fun i => nxp (i ▸ xa)
  have np_b : p ≠ b := apart uy ru.symm ry.symm e.xu pr yb.symm
  have nq_a : q ≠ a := (apart uy ru.symm ry.symm ua.symm ar e.vy).symm
  have nq_b : q ≠ b := fun i => nvq (i ▸ vb)
  have nq_w : q ≠ w := fun i => nvq (i ▸ vw)
  have na_w : a ≠ w := fun i => box.2.1 (Diagonal.unique h xa c.xu ua.symm c.xv (i ▸ vw.symm))
  have nb_w : b ≠ w := fun i => box.1 (Diagonal.unique h vb c.vy yb.symm c.xv.symm (i ▸ xw.symm)).symm
  let l : List V := [r,u,y,g,k,x,v,p,q,a,b,w]
  have o : l.Nodup := by
    simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      not_false_eq_true,and_true]
    exact ⟨⟨c.ru.ne,c.ry.ne,c.rg.ne,c.rk.ne,nr_x,
        nr_v,nr_p,nr_q,nr_a,nr_b,
        nr_w⟩,
      ⟨c.uy.ne,nu_g,nu_k,c.xu.ne.symm,nu_v,
        e.xu.ne.symm,nu_q,ua.ne,nu_b,nu_w⟩,
      ⟨ny_g,ny_k,ny_x,c.vy.ne.symm,ny_p,
        e.vy.ne.symm,ny_a,yb.ne,ny_w⟩,
      ⟨c.gk.ne,c.xg.ne.symm,ng_v,ng_p,e.vk.ne.symm,
        ng_a,ng_b,ng_w⟩,
      ⟨nk_x,c.vk.ne.symm,e.xg.ne.symm,nk_q,nk_a,
        nk_b,nk_w⟩,
      ⟨c.xv.ne,nx_p,nx_q,xa.ne,nx_b,
        xw.ne⟩,
      ⟨nv_p,nv_q,nv_a,vb.ne,vw.ne⟩,
      ⟨e.xv.ne,np_a,np_b,wp.ne.symm⟩,
      ⟨nq_a,nq_b,nq_w⟩,
      ⟨ab.ne,na_w⟩,
      nb_w⟩
  let z : Fin 12 → V := l.get
  have m : Function.Injective z := List.nodup_iff_injective_get.mp o
  let d : Fin 12 → ℚ := ![4,5,5,4,4,5,5,4,3,3,3,3]
  have t := degree_budget h m d (by intro i; fin_cases i <;> norm_num [d]) fun i => by
    fin_cases i
    · exact many_near (s := z) (i := 0) {1,2,3,4} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ru,c.ry,c.rg,c.rk⟩)
    · exact many_near (s := z) (i := 1) {0,2,5,7,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ru.symm,c.uy,c.xu.symm,e.xu.symm,ua⟩)
    · exact many_near (s := z) (i := 2) {0,1,6,8,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ry.symm,c.uy.symm,c.vy.symm,e.vy.symm,yb⟩)
    · exact many_near (s := z) (i := 3) {0,4,5,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.rg.symm,c.gk,c.xg.symm,e.vk.symm⟩)
    · exact many_near (s := z) (i := 4) {0,3,6,7} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.rk.symm,c.gk.symm,c.vk.symm,e.xg.symm⟩)
    · exact many_near (s := z) (i := 5) {1,3,6,9,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.xu,c.xg,c.xv,xa,xw⟩)
    · exact many_near (s := z) (i := 6) {2,4,5,10,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.vy,c.vk,c.xv.symm,vb,vw⟩)
    · exact many_near (s := z) (i := 7) {1,4,8,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨e.xu,e.xg,e.xv,wp.symm⟩)
    · exact many_near (s := z) (i := 8) {2,3,7} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨e.vy,e.vk,e.xv.symm⟩)
    · exact many_near (s := z) (i := 9) {5,1,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨xa.symm,ua.symm,ab⟩)
    · exact many_near (s := z) (i := 10) {6,2,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨vb.symm,yb.symm,ab.symm⟩)
    · exact many_near (s := z) (i := 11) {5,6,7} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨xw.symm,vw.symm,wp⟩)
  norm_num [d,Fin.sum_univ_succ] at t

end Coincidence

end Conway99.Correspondence
