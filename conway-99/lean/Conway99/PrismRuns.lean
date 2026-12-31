module

public import Conway99.DegreeBudget

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v p q e f s t a b w : V}

local notation "A" => G.adjMatrix ℚ

namespace Coincidence

lemma corners (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) :
    (g ≠ u ∧ g ≠ y) ∧ (k ≠ u ∧ k ≠ y) ∧ (x ≠ r ∧ x ≠ y) ∧ (v ≠ r ∧ v ≠ u) := by
  obtain ⟨uk,yg,yk⟩ := c.ne h
  exact ⟨⟨c.ug.symm,yg.symm⟩,⟨uk.symm,yk.symm⟩,⟨(c.end_apart h).1,(c.walk h).1⟩,
    ⟨((c.rev h).end_apart h).1,(c.walk h).2.1.symm⟩⟩

lemma third_corner (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (xe : G.Adj x e) (_ue : G.Adj u e) : e ≠ r ∧ e ≠ y :=
  ⟨fun i => (c.end_apart h).2.1 (i ▸ xe),fun i => (c.walk h).missing h (i ▸ xe)⟩

theorem prism_pair (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (d : Coincidence G y r u v q k p) (xe : G.Adj x e) (ue : G.Adj u e) (eq : G.Adj e q)
    (pf : G.Adj p f) (uf : G.Adj u f) (fg : G.Adj f g) : False := by
  have apart {a b c z w : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) (za : G.Adj z a)
      (zc : z ≠ c) (wb : G.Adj w b) : z ≠ w := fun i =>
    zc (Diagonal.unique h ab za.symm (i ▸ wb.symm) ac bc)
  obtain ⟨⟨gu,gy⟩,⟨ku,ky⟩,⟨xr,xy⟩,⟨vr,vu⟩⟩ := c.corners h
  obtain ⟨-,⟨qr,qu⟩,-,⟨py,pr⟩⟩ := d.corners h
  obtain ⟨er,ey⟩ := c.third_corner h xe ue
  have fr : f ≠ r := fun i => (d.walk h).rot.missing h (i ▸ pf.symm)
  have fy : f ≠ y := fun i => ((d.rev h).end_apart h).2.1 (i ▸ pf)
  have xk := (c.end_apart h).2.2.2
  have xp : x ≠ p := fun i => xk (i ▸ d.xv.symm)
  have nxp : ¬ G.Adj x p := fun i => c.consecutive h
    ⟨c.uy,c.ru.symm,c.xu.symm,d.vy.symm,c.ry.symm,i,c.vy,c.xv.symm,c.rk.symm,d.xv,c.vk,xy.symm⟩
  have xf : x ≠ f := fun i => nxp (i ▸ pf.symm)
  have pe : p ≠ e := fun i => nxp (i ▸ xe)
  have ef : e ≠ f := fun i => xp (Diagonal.unique h ue c.xu.symm xe.symm d.vy.symm (i ▸ pf.symm))
  have ru := c.ru
  have ry := c.ry
  have uy := c.uy
  have gx := apart ru ry uy c.rg.symm gy c.xu
  have gv := apart ry ru uy.symm c.rg.symm gu c.vy
  have gp := apart ru ry uy c.rg.symm gy d.vy
  have gq := apart ry ru uy.symm c.rg.symm gu d.rk.symm
  have ge := apart ru ry uy c.rg.symm gy ue.symm
  have gf := apart ru ry uy c.rg.symm gy uf.symm
  have kx := apart ru ry uy c.rk.symm ky c.xu
  have kv := apart ry ru uy.symm c.rk.symm ku c.vy
  have kp := apart ru ry uy c.rk.symm ky d.vy
  have kq := apart ry ru uy.symm c.rk.symm ku d.rk.symm
  have ke := apart ru ry uy c.rk.symm ky ue.symm
  have kf := apart ru ry uy c.rk.symm ky uf.symm
  have xv := apart uy ru.symm ry.symm c.xu xr c.vy
  have xq := apart uy ru.symm ry.symm c.xu xr d.rk.symm
  have pv := apart uy ru.symm ry.symm d.vy pr c.vy
  have pq := apart uy ru.symm ry.symm d.vy pr d.rk.symm
  have ev := apart uy ru.symm ry.symm ue.symm er c.vy
  have eq' := apart uy ru.symm ry.symm ue.symm er d.rk.symm
  have fv := apart uy ru.symm ry.symm uf.symm fr c.vy
  have fq := apart uy ru.symm ry.symm uf.symm fr d.rk.symm
  let l : List V := [r,u,y,g,k,x,v,p,q,e,f]
  have n : l.Nodup := by
    simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      not_false_eq_true,and_true]
    exact ⟨⟨c.ru.ne,c.ry.ne,c.rg.ne,c.rk.ne,xr.symm,vr.symm,pr.symm,qr.symm,er.symm,fr.symm⟩,
      ⟨c.uy.ne,gu.symm,ku.symm,c.xu.ne.symm,vu.symm,d.vy.ne.symm,qu.symm,ue.ne,uf.ne⟩,
      ⟨gy.symm,ky.symm,xy.symm,c.vy.ne.symm,py.symm,d.rk.ne,ey.symm,fy.symm⟩,
      ⟨c.gk.ne,gx,gv,gp,gq,ge,gf⟩,⟨kx,kv,kp,kq,ke,kf⟩,⟨xv,xp,xq,xe.ne,xf⟩,
      ⟨pv.symm,d.gk.ne,ev.symm,fv.symm⟩,⟨pq,pe,pf.ne⟩,⟨eq'.symm,fq.symm⟩,ef⟩
  let z : Fin 11 → V := l.get
  have o : Function.Injective z := List.nodup_iff_injective_get.mp n
  let m : Fin 11 → ℚ := ![4,6,4,4,4,4,4,4,4,3,3]
  have b := degree_budget h o m (by intro i; fin_cases i <;> norm_num [m]) fun i => by
    fin_cases i
    · exact many_near (s := z) (i := 0) {1,2,3,4} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ru,c.ry,c.rg,c.rk⟩)
    · exact many_near (s := z) (i := 1) {0,2,5,7,9,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ru.symm,c.uy,c.xu.symm,d.vy.symm,ue,uf⟩)
    · exact many_near (s := z) (i := 2) {0,1,6,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ry.symm,c.uy.symm,c.vy.symm,d.rk⟩)
    · exact many_near (s := z) (i := 3) {0,4,5,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.rg.symm,c.gk,c.xg.symm,fg.symm⟩)
    · exact many_near (s := z) (i := 4) {0,3,6,7} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.rk.symm,c.gk.symm,c.vk.symm,d.xv⟩)
    · exact many_near (s := z) (i := 5) {1,3,6,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.xu,c.xg,c.xv,xe⟩)
    · exact many_near (s := z) (i := 6) {2,4,5,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.vy,c.vk,c.xv.symm,d.gk⟩)
    · exact many_near (s := z) (i := 7) {1,4,8,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨d.vy,d.xv.symm,d.vk,pf⟩)
    · exact many_near (s := z) (i := 8) {2,6,7,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨d.rk.symm,d.gk.symm,d.vk.symm,eq.symm⟩)
    · exact many_near (s := z) (i := 9) {1,5,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ue.symm,xe.symm,eq⟩)
    · exact many_near (s := z) (i := 10) {1,3,7} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨uf.symm,fg,pf.symm⟩)
  norm_num [m,Fin.sum_univ_succ] at b

theorem prism_triple (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (d : Coincidence G y r u v q k p) (l : Coincidence G u y r p s q t) (xw : G.Adj x w)
    (uw : G.Adj u w) (wq : G.Adj w q) : False := by
  have apart {a b c z w : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) (za : G.Adj z a)
      (zc : z ≠ c) (wb : G.Adj w b) : z ≠ w := fun i =>
    zc (Diagonal.unique h ab za.symm (i ▸ wb.symm) ac bc)
  obtain ⟨⟨gu,gy⟩,⟨ku,ky⟩,⟨xr,xy⟩,⟨vr,vu⟩⟩ := c.corners h
  obtain ⟨-,⟨qr,qu⟩,-,⟨py,pr⟩⟩ := d.corners h
  obtain ⟨-,⟨sy,sr⟩,-,⟨tu,ty⟩⟩ := l.corners h
  obtain ⟨wr,wy⟩ := c.third_corner h xw uw
  have xk := (c.end_apart h).2.2.2
  have xp : x ≠ p := fun i => xk (i ▸ d.xv.symm)
  have nxp : ¬ G.Adj x p := fun i => c.consecutive h
    ⟨c.uy,c.ru.symm,c.xu.symm,d.vy.symm,c.ry.symm,i,c.vy,c.xv.symm,c.rk.symm,d.xv,c.vk,xy.symm⟩
  have xs : x ≠ s := fun i => nxp (i ▸ l.gk.symm)
  have pw : p ≠ w := fun i => nxp (i ▸ xw)
  have ws : w ≠ s := fun i => xp (Diagonal.unique h uw c.xu.symm xw.symm d.vy.symm (i ▸ l.gk.symm))
  have kt : k ≠ t := fun i => (d.end_apart h).2.2.2 (i ▸ l.xv.symm)
  have gt : g ≠ t := fun i => d.consecutive h
    ⟨c.ru,c.ry,c.rk,c.rg,c.uy,c.gk.symm,d.vy,d.xv.symm,d.rk.symm,i ▸ l.xv,d.vk,ku.symm⟩
  have ru := c.ru
  have ry := c.ry
  have uy := c.uy
  let j : List V := [r,u,y,g,k,x,v,p,q,w,t,s]
  have n : j.Nodup := by
    simp only [j,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      not_false_eq_true,and_true]
    exact ⟨⟨(c.ru.symm).ne.symm,(c.ry.symm).ne.symm,(c.rg.symm).ne.symm,(c.rk.symm).ne.symm,xr.symm,vr.symm,pr.symm,qr.symm,wr.symm,(l.vy).ne.symm,sr.symm⟩,
      ⟨(c.uy.symm).ne.symm,gu.symm,ku.symm,(c.xu).ne.symm,vu.symm,(d.vy).ne.symm,qu.symm,(uw.symm).ne.symm,tu.symm,(l.rk.symm).ne.symm⟩,
      ⟨gy.symm,ky.symm,xy.symm,(c.vy).ne.symm,py.symm,(d.rk.symm).ne.symm,wy.symm,ty.symm,sy.symm⟩,
      ⟨(c.gk.symm).ne.symm,(c.xg).ne.symm,(apart ry ru uy.symm (c.rg.symm) gu (c.vy)),(apart ru ry uy (c.rg.symm) gy (d.vy)),(apart ry ru uy.symm (c.rg.symm) gu (d.rk.symm)),(apart ru ry uy (c.rg.symm) gy (uw.symm)),gt,(apart ru ry uy (c.rg.symm) gy (l.rk.symm))⟩,
      ⟨(apart ru ry uy (c.rk.symm) ky (c.xu)),(c.vk).ne.symm,(d.xv.symm).ne.symm,(apart ry ru uy.symm (c.rk.symm) ku (d.rk.symm)),(apart ru ry uy (c.rk.symm) ky (uw.symm)),kt,(apart ru ry uy (c.rk.symm) ky (l.rk.symm))⟩,
      ⟨(c.xv.symm).ne.symm,xp,(apart uy ru.symm ry.symm (c.xu) xr (d.rk.symm)),(xw.symm).ne.symm,(apart ru.symm uy ry (c.xu) xy (l.vy)),xs⟩,
      ⟨(apart uy.symm ry.symm ru.symm (c.vy) vr (d.vy)),(d.gk.symm).ne.symm,(apart uy.symm ry.symm ru.symm (c.vy) vr (uw.symm)),(apart ry.symm uy.symm ru (c.vy) vu (l.vy)),(apart uy.symm ry.symm ru.symm (c.vy) vr (l.rk.symm))⟩,
      ⟨(d.vk.symm).ne.symm,pw,(apart ru.symm uy ry (d.vy) py (l.vy)),(l.gk.symm).ne.symm⟩,
      ⟨(wq).ne.symm,(l.xv.symm).ne.symm,(apart uy.symm ry.symm ru.symm (d.rk.symm) qr (l.rk.symm))⟩,
      ⟨(apart ru.symm uy ry (uw.symm) wy (l.vy)),ws⟩,
      (l.vk.symm).ne.symm⟩
  let z : Fin 12 → V := j.get
  have o : Function.Injective z := List.nodup_iff_injective_get.mp n
  let m : Fin 12 → ℚ := ![5,6,4,3,4,4,4,4,5,3,3,3]
  have b := degree_budget h o m (by intro i; fin_cases i <;> norm_num [m]) fun i => by
    fin_cases i
    · exact many_near (s := z) (i := 0) {1,2,3,4,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ru,c.ry,c.rg,c.rk,l.vy.symm⟩)
    · exact many_near (s := z) (i := 1) {0,2,5,7,11,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ru.symm,c.uy,c.xu.symm,d.vy.symm,l.rk,uw⟩)
    · exact many_near (s := z) (i := 2) {0,1,6,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.ry.symm,c.uy.symm,c.vy.symm,d.rk⟩)
    · exact many_near (s := z) (i := 3) {0,4,5} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.rg.symm,c.gk,c.xg.symm⟩)
    · exact many_near (s := z) (i := 4) {0,3,6,7} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.rk.symm,c.gk.symm,c.vk.symm,d.xv⟩)
    · exact many_near (s := z) (i := 5) {1,3,6,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.xu,c.xg,c.xv,xw⟩)
    · exact many_near (s := z) (i := 6) {2,4,5,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.vy,c.vk,c.xv.symm,d.gk⟩)
    · exact many_near (s := z) (i := 7) {1,4,8,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨d.vy,d.xv.symm,d.vk,l.gk⟩)
    · exact many_near (s := z) (i := 8) {2,6,7,9,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨d.rk.symm,d.gk.symm,d.vk.symm,wq.symm,l.xv⟩)
    · exact many_near (s := z) (i := 9) {1,5,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨uw.symm,xw.symm,wq⟩)
    · exact many_near (s := z) (i := 10) {0,8,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨l.vy,l.xv.symm,l.vk⟩)
    · exact many_near (s := z) (i := 11) {1,7,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨l.rk.symm,l.gk.symm,l.vk.symm⟩)
  norm_num [m,Fin.sum_univ_succ] at b

end Coincidence

end Conway99.Correspondence
