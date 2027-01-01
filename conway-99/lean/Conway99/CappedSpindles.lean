module

public import Conway99.SkewWaste

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v a b e f i j : V}

namespace Coincidence

lemma cap_apart (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) (xa : G.Adj x a)
    (ua : G.Adj u a) (xe : G.Adj x e) (ge : G.Adj g e) (ia : G.Adj i a) (ie : G.Adj i e) :
    a ≠ e ∧ i ≠ u ∧ i ≠ y ∧ i ≠ g ∧ i ≠ k := by
  obtain ⟨ar,ay⟩ := c.third_corner h xa ua
  obtain ⟨er,ek⟩ := c.swap.third_corner h xe ge
  have nug (z : V) (uz : G.Adj u z) (gz : G.Adj g z) (zx : z ≠ x) : z = r :=
    pair h (c.hub h).rot uz gz zx
  have ae : a ≠ e := fun s => ar (nug a ua (s ▸ ge) xa.ne.symm)
  refine ⟨ae,fun s => ?_,fun s => ?_,fun s => ?_,fun s => ?_⟩
  · exact er (nug e (s ▸ ie) ge xe.ne.symm)
  · exact ar (Diagonal.unique h c.uy ua (s ▸ ia) c.ru.symm c.ry.symm)
  · exact ar (nug a ua (s ▸ ia) xa.ne.symm)
  · exact er (Diagonal.unique h c.gk ge (s ▸ ie) c.rg.symm c.rk.symm)

theorem capped_own (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) (xa : G.Adj x a)
    (ua : G.Adj u a) (vb : G.Adj v b) (yb : G.Adj y b) (ab : G.Adj a b) (xe : G.Adj x e)
    (ge : G.Adj g e) (vf : G.Adj v f) (kf : G.Adj k f) (ef : G.Adj e f) (ri : G.Adj r i)
    (ia : G.Adj i a) (ie : G.Adj i e) (rj : G.Adj r j) (jb : G.Adj j b) (jf : G.Adj j f) :
    False := by
  have apart {a b c z w : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) (za : G.Adj z a)
      (zc : z ≠ c) (wb : G.Adj w b) : z ≠ w := fun i =>
    zc (Diagonal.unique h ab za.symm (i ▸ wb.symm) ac bc)
  obtain ⟨⟨gu,gy⟩,⟨ku,ky⟩,⟨xr,xy⟩,⟨vr,vu⟩⟩ := c.corners h
  obtain ⟨nae,iu,iy,ig,ik⟩ := c.cap_apart h xa ua xe ge ia ie
  obtain ⟨nbf,jy,ju,jk,jg⟩ := (c.rev h).cap_apart h vb yb vf kf jb jf
  obtain ⟨ar,ay⟩ := c.third_corner h xa ua
  obtain ⟨br,bu⟩ := (c.rev h).third_corner h vb yb
  obtain ⟨er,ek⟩ := c.swap.third_corner h xe ge
  obtain ⟨fr,fg⟩ := (c.rev h).swap.third_corner h vf kf
  obtain ⟨nug',nuk',nyg',nyk'⟩ := c.far h
  have nxr := (c.end_apart h).2.1
  have nvr := ((c.rev h).end_apart h).2.1
  have xk := (c.end_apart h).2.2.1
  have ru := c.ru
  have ry := c.ry
  have uy := c.uy
  have rg := c.rg
  have rk := c.rk
  have gk := c.gk
  have nrx := xr.symm
  have nrv := vr.symm
  have nra := ar.symm
  have nrb := br.symm
  have nre := er.symm
  have nrf := fr.symm
  have nug := gu.symm
  have nuk := ku.symm
  have nuv := vu.symm
  have nub := bu.symm
  have nue : u ≠ e := fun s => nug' (s ▸ ge.symm)
  have nuf : u ≠ f := fun s => nuk' (s ▸ kf.symm)
  have nui := iu.symm
  have nuj := ju.symm
  have nyg := gy.symm
  have nyk := ky.symm
  have nyx := xy.symm
  have nya := ay.symm
  have nye : y ≠ e := fun s => nyg' (s ▸ ge.symm)
  have nyf : y ≠ f := fun s => nyk' (s ▸ kf.symm)
  have nyi := iy.symm
  have nyj := jy.symm
  have ngv := apart ry ru uy.symm rg.symm gu c.vy
  have nga := apart ru ry uy rg.symm gy ua.symm
  have ngb := apart ry ru uy.symm rg.symm gu yb.symm
  have ngf := fg.symm
  have ngi := ig.symm
  have ngj := jg.symm
  have nkx := apart ru ry uy rk.symm ky c.xu
  have nka := apart ru ry uy rk.symm ky ua.symm
  have nkb := apart ry ru uy.symm rk.symm ku yb.symm
  have nke := ek.symm
  have nki := ik.symm
  have nkj := jk.symm
  have nxb := apart uy ru.symm ry.symm c.xu xr yb.symm
  have nxf := apart gk rg.symm rk.symm c.xg xr kf.symm
  have nxi : x ≠ i := fun s => nxr (s ▸ ri.symm)
  have nxj : x ≠ j := fun s => nxr (s ▸ rj.symm)
  have nva := apart uy.symm ry.symm ru.symm c.vy vr ua.symm
  have nve := apart gk.symm rk.symm rg.symm c.vk vr ge.symm
  have nvi : v ≠ i := fun s => nvr (s ▸ ri.symm)
  have nvj : v ≠ j := fun s => nvr (s ▸ rj.symm)
  have naf : a ≠ f := fun s =>
    xk (Diagonal.unique h vf c.xv.symm (s ▸ xa.symm) c.vk kf.symm)
  have naj : a ≠ j := fun s => ay (Diagonal.unique h ru (s ▸ rj) ua ry uy)
  have nbe : b ≠ e := fun s =>
    ngv (Diagonal.unique h xe c.xg ge.symm c.xv (s ▸ vb.symm))
  have nbi : b ≠ i := fun s => bu (Diagonal.unique h ry (s ▸ ri) yb ru uy.symm)
  have nej : e ≠ j := fun s => ek (Diagonal.unique h rg (s ▸ rj) ge rk gk)
  have nfi : f ≠ i := fun s => fg (Diagonal.unique h rk (s ▸ ri) kf rg gk.symm)
  by_cases nij : i = j
  · subst nij
    have ib := jb
    let l : List V := [r,u,y,g,k,x,v,a,b,e,f,i]
    have o : l.Nodup := by
      simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
        not_false_eq_true,and_true]
      exact ⟨⟨c.ru.ne,c.ry.ne,c.rg.ne,c.rk.ne,nrx,
        nrv,nra,nrb,nre,nrf,
        ri.ne⟩,
      ⟨c.uy.ne,nug,nuk,c.xu.ne.symm,nuv,
        ua.ne,nub,nue,nuf,nui⟩,
      ⟨nyg,nyk,nyx,c.vy.ne.symm,nya,
        yb.ne,nye,nyf,nyi⟩,
      ⟨c.gk.ne,c.xg.ne.symm,ngv,nga,ngb,
        ge.ne,ngf,ngi⟩,
      ⟨nkx,c.vk.ne.symm,nka,nkb,nke,
        kf.ne,nki⟩,
      ⟨c.xv.ne,xa.ne,nxb,xe.ne,nxf,
        nxi⟩,
      ⟨nva,vb.ne,nve,vf.ne,nvi⟩,
      ⟨ab.ne,nae,naf,ia.ne.symm⟩,
      ⟨nbe,nbf,ib.ne.symm⟩,
      ⟨ef.ne,ie.ne.symm⟩,
      jf.ne.symm⟩
    let z : Fin 12 → V := l.get
    have p : Function.Injective z := List.nodup_iff_injective_get.mp o
    let d : Fin 12 → ℚ := ![5,4,4,4,4,5,5,4,4,4,4,5]
    have t := degree_budget h p d (by intro i; fin_cases i <;> norm_num [d]) fun i => by
      fin_cases i
      · exact many_near (s := z) (i := 0) {1,2,3,4,11} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.ru,c.ry,c.rg,c.rk,ri⟩)
      · exact many_near (s := z) (i := 1) {0,2,5,7} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.ru.symm,c.uy,c.xu.symm,ua⟩)
      · exact many_near (s := z) (i := 2) {0,1,6,8} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.ry.symm,c.uy.symm,c.vy.symm,yb⟩)
      · exact many_near (s := z) (i := 3) {0,4,5,9} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.rg.symm,c.gk,c.xg.symm,ge⟩)
      · exact many_near (s := z) (i := 4) {0,3,6,10} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.rk.symm,c.gk.symm,c.vk.symm,kf⟩)
      · exact many_near (s := z) (i := 5) {1,3,6,7,9} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.xu,c.xg,c.xv,xa,xe⟩)
      · exact many_near (s := z) (i := 6) {2,4,5,8,10} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.vy,c.vk,c.xv.symm,vb,vf⟩)
      · exact many_near (s := z) (i := 7) {5,1,8,11} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨xa.symm,ua.symm,ab,ia.symm⟩)
      · exact many_near (s := z) (i := 8) {6,2,7,11} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨vb.symm,yb.symm,ab.symm,ib.symm⟩)
      · exact many_near (s := z) (i := 9) {5,3,10,11} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨xe.symm,ge.symm,ef,ie.symm⟩)
      · exact many_near (s := z) (i := 10) {6,4,9,11} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨vf.symm,kf.symm,ef.symm,jf.symm⟩)
      · exact many_near (s := z) (i := 11) {0,7,9,8,10} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨ri.symm,ia,ie,ib,jf⟩)
    norm_num [d,Fin.sum_univ_succ] at t
  · have nij : i ≠ j := nij
    let l : List V := [r,u,y,g,k,x,v,a,b,e,f,i,j]
    have o : l.Nodup := by
      simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
        not_false_eq_true,and_true]
      exact ⟨⟨c.ru.ne,c.ry.ne,c.rg.ne,c.rk.ne,nrx,
        nrv,nra,nrb,nre,nrf,
        ri.ne,rj.ne⟩,
      ⟨c.uy.ne,nug,nuk,c.xu.ne.symm,nuv,
        ua.ne,nub,nue,nuf,nui,
        nuj⟩,
      ⟨nyg,nyk,nyx,c.vy.ne.symm,nya,
        yb.ne,nye,nyf,nyi,nyj⟩,
      ⟨c.gk.ne,c.xg.ne.symm,ngv,nga,ngb,
        ge.ne,ngf,ngi,ngj⟩,
      ⟨nkx,c.vk.ne.symm,nka,nkb,nke,
        kf.ne,nki,nkj⟩,
      ⟨c.xv.ne,xa.ne,nxb,xe.ne,nxf,
        nxi,nxj⟩,
      ⟨nva,vb.ne,nve,vf.ne,nvi,
        nvj⟩,
      ⟨ab.ne,nae,naf,ia.ne.symm,naj⟩,
      ⟨nbe,nbf,nbi,jb.ne.symm⟩,
      ⟨ef.ne,ie.ne.symm,nej⟩,
      ⟨nfi,jf.ne.symm⟩,
      nij⟩
    let z : Fin 13 → V := l.get
    have p : Function.Injective z := List.nodup_iff_injective_get.mp o
    let d : Fin 13 → ℚ := ![6,4,4,4,4,5,5,4,4,4,4,3,3]
    have t := degree_budget h p d (by intro i; fin_cases i <;> norm_num [d]) fun i => by
      fin_cases i
      · exact many_near (s := z) (i := 0) {1,2,3,4,11,12} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.ru,c.ry,c.rg,c.rk,ri,rj⟩)
      · exact many_near (s := z) (i := 1) {0,2,5,7} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.ru.symm,c.uy,c.xu.symm,ua⟩)
      · exact many_near (s := z) (i := 2) {0,1,6,8} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.ry.symm,c.uy.symm,c.vy.symm,yb⟩)
      · exact many_near (s := z) (i := 3) {0,4,5,9} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.rg.symm,c.gk,c.xg.symm,ge⟩)
      · exact many_near (s := z) (i := 4) {0,3,6,10} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.rk.symm,c.gk.symm,c.vk.symm,kf⟩)
      · exact many_near (s := z) (i := 5) {1,3,6,7,9} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.xu,c.xg,c.xv,xa,xe⟩)
      · exact many_near (s := z) (i := 6) {2,4,5,8,10} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨c.vy,c.vk,c.xv.symm,vb,vf⟩)
      · exact many_near (s := z) (i := 7) {5,1,8,11} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨xa.symm,ua.symm,ab,ia.symm⟩)
      · exact many_near (s := z) (i := 8) {6,2,7,12} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨vb.symm,yb.symm,ab.symm,jb.symm⟩)
      · exact many_near (s := z) (i := 9) {5,3,10,11} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨xe.symm,ge.symm,ef,ie.symm⟩)
      · exact many_near (s := z) (i := 10) {6,4,9,12} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨vf.symm,kf.symm,ef.symm,jf.symm⟩)
      · exact many_near (s := z) (i := 11) {0,7,9} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨ri.symm,ia,ie⟩)
      · exact many_near (s := z) (i := 12) {0,8,10} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨rj.symm,jb,jf⟩)
    norm_num [d,Fin.sum_univ_succ] at t

end Coincidence

end Conway99.Correspondence
