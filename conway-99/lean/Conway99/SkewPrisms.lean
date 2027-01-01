module

public import Conway99.StarTotal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x u y v r k p q g s a b e f i j : V}

lemma class_apart (h : G.IsSRGWith 99 14 1 2) {a b c z w : V} (ab : G.Adj a b) (ac : G.Adj a c)
    (bc : G.Adj b c) (za : G.Adj z a) (zc : z ≠ c) (wb : G.Adj w b) : z ≠ w := fun i =>
  zc (Diagonal.unique h ab za.symm (i ▸ wb.symm) ac bc)

lemma crest_apart (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (ur : G.Adj u r)
    (yr : G.Adj y r) (m : circuit G v y r k) (l : circuit G k r u p) (xp : x ≠ p)
    (xa : G.Adj x a) (va : G.Adj v a) :
    ¬ G.Adj a u ∧ ¬ G.Adj a y ∧ a ≠ r ∧ ¬ G.Adj x k ∧ x ≠ k := by
  have xk : x ≠ k := fun i =>
    w.1 (Diagonal.unique h ur w.2.2.1.symm (i ▸ m.2.2.2.2.1) w.2.2.2.1 yr.symm)
  have nxr : ¬ G.Adj x r := fun e => w.1 (Diagonal.unique h ur w.2.2.1.symm e.symm w.2.2.2.1 yr.symm)
  refine ⟨fun e => ?_,fun e => ?_,fun e => nxr (e ▸ xa),fun e => ?_,xk⟩
  · exact w.2.1 (Diagonal.unique h xa w.2.2.1 e w.2.2.2.2.2.symm va.symm)
  · have t : y = x := Diagonal.unique h va w.2.2.2.2.1.symm e w.2.2.2.2.2 xa.symm
    exact w.1 t.symm
  · have ru : r ≠ x := fun e => w.missing h (e ▸ yr.symm)
    exact common_three h l.1 l.2.2.1 ur l.2.2.2.2.2.symm l.2.2.2.2.1 e.symm w.2.2.1.symm l.2.1 ru xp.symm

theorem skew_prisms (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (ur : G.Adj u r)
    (yr : G.Adj y r) (m : circuit G v y r k) (l : circuit G k r u p) (xp : x ≠ p)
    (xa : G.Adj x a) (va : G.Adj v a) (ap : G.Adj a p) (xe : G.Adj x e) (ue : G.Adj u e)
    (vf : G.Adj v f) (yf : G.Adj y f) (ki : G.Adj k i) (ri : G.Adj r i) (pj : G.Adj p j)
    (uj : G.Adj u j) (ef : G.Adj e f) (fi : G.Adj f i) (ij : G.Adj i j) : False := by
  obtain ⟨nau,nay,ar,nxk,xk⟩ := crest_apart h w ur yr m l xp xa va
  have uy := w.2.2.2.1
  have nxr : ¬ G.Adj x r := fun e => w.1 (Diagonal.unique h ur w.2.2.1.symm e.symm uy yr.symm)
  have npy : ¬ G.Adj p y := fun e =>
    l.2.1.symm (Diagonal.unique h uy l.2.2.2.2.1 e.symm ur yr)
  have nxp : ¬ G.Adj x p := fun e => w.rot.missing h
    (Diagonal.unique h xa e ap w.2.2.2.2.2.symm va.symm ▸ l.2.2.2.2.1)
  have Ter : e ≠ r := fun i => nxr (i ▸ xe)
  have Tey : e ≠ y := fun i => w.missing h (i ▸ xe)
  have Tfr : f ≠ r := fun i => m.missing h (i ▸ vf)
  have Tfu : f ≠ u := fun i => w.rot.missing h (i ▸ vf.symm)
  have Tiu : i ≠ u := fun i => l.missing h (i ▸ ki)
  have Tiy : i ≠ y := fun i => m.rot.missing h (i ▸ ki.symm)
  have Tjr : j ≠ r := fun i => l.rot.missing h (i ▸ pj.symm)
  have Tjy : j ≠ y := fun i => npy (i ▸ pj)
  have Tku : k ≠ u := l.1
  have Tky : k ≠ y := m.2.1.symm
  have Tpr : p ≠ r := l.2.1.symm
  have Tpy : p ≠ y := fun i => l.rot.missing h (i ▸ yr.symm)
  have Tvr : v ≠ r := m.1
  have Tvu : v ≠ u := w.2.1.symm
  have Txr : x ≠ r := fun i => w.missing h (i ▸ yr.symm)
  have Txy : x ≠ y := w.1
  have nu_v : u ≠ v := Tvu.symm
  have nu_k : u ≠ k := Tku.symm
  have nu_f : u ≠ f := Tfu.symm
  have nu_i : u ≠ i := Tiu.symm
  have nu_a : u ≠ a := fun i => w.rot.missing h (i ▸ va.symm)
  have ny_x : y ≠ x := Txy.symm
  have ny_k : y ≠ k := Tky.symm
  have ny_p : y ≠ p := Tpy.symm
  have ny_e : y ≠ e := Tey.symm
  have ny_i : y ≠ i := Tiy.symm
  have ny_j : y ≠ j := Tjy.symm
  have ny_a : y ≠ a := fun i => w.missing h (i ▸ xa)
  have nr_x : r ≠ x := Txr.symm
  have nr_v : r ≠ v := Tvr.symm
  have nr_p : r ≠ p := Tpr.symm
  have nr_e : r ≠ e := Ter.symm
  have nr_f : r ≠ f := Tfr.symm
  have nr_j : r ≠ j := Tjr.symm
  have nr_a : r ≠ a := ar.symm
  have nx_k : x ≠ k := class_apart h ur uy yr.symm w.2.2.1 Txy m.2.2.2.2.1.symm
  have nx_p : x ≠ p := xp
  have nx_f : x ≠ f := class_apart h uy ur yr w.2.2.1 Txr yf.symm
  have nx_i : x ≠ i := class_apart h ur uy yr.symm w.2.2.1 Txy ri.symm
  have nx_j : x ≠ j := fun i => nxp (i ▸ pj.symm)
  have nv_p : v ≠ p := class_apart h uy.symm yr ur w.2.2.2.2.1.symm Tvr l.2.2.2.2.1.symm
  have nv_e : v ≠ e := class_apart h uy.symm yr ur w.2.2.2.2.1.symm Tvr ue.symm
  have nv_i : v ≠ i := class_apart h yr uy.symm ur.symm w.2.2.2.2.1.symm Tvu ri.symm
  have nv_j : v ≠ j := class_apart h uy.symm yr ur w.2.2.2.2.1.symm Tvr uj.symm
  have nk_e : k ≠ e := class_apart h ur.symm yr.symm uy m.2.2.2.2.1.symm Tky ue.symm
  have nk_f : k ≠ f := class_apart h yr.symm ur.symm uy.symm m.2.2.2.2.1.symm Tku yf.symm
  have nk_j : k ≠ j := class_apart h ur.symm yr.symm uy m.2.2.2.2.1.symm Tky uj.symm
  have nk_a : k ≠ a := fun i => nxk (i ▸ xa)
  have np_e : p ≠ e := fun i => nxp (i ▸ xe)
  have np_f : p ≠ f := class_apart h uy ur yr l.2.2.2.2.1.symm Tpr yf.symm
  have np_i : p ≠ i := class_apart h ur uy yr.symm l.2.2.2.2.1.symm Tpy ri.symm
  have ne_i : e ≠ i := class_apart h ur uy yr.symm ue.symm Tey ri.symm
  have ne_j : e ≠ j := fun i => xp (Diagonal.unique h ue w.2.2.1.symm xe.symm l.2.2.2.2.1 (i ▸ pj.symm))
  have ne_a : e ≠ a := fun i => nau (i ▸ ue.symm)
  have nf_j : f ≠ j := class_apart h uy.symm yr ur yf.symm Tfr uj.symm
  have nf_a : f ≠ a := fun i => nay (i ▸ yf.symm)
  have ni_a : i ≠ a := fun i => xk (Diagonal.unique h va w.2.2.2.2.2 xa.symm m.2.2.2.2.2.symm (i ▸ ki.symm))
  have nj_a : j ≠ a := fun i => nau (i ▸ uj.symm)
  let L : List V := [u,y,r,x,v,k,p,e,f,i,j,a]
  have o : L.Nodup := by
    simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      not_false_eq_true,and_true]
    exact ⟨⟨w.2.2.2.1.ne,ur.ne,w.2.2.1.ne.symm,nu_v,nu_k,
        l.2.2.2.2.1.ne,ue.ne,nu_f,nu_i,uj.ne,
        nu_a⟩,
      ⟨yr.ne,ny_x,w.2.2.2.2.1.ne,ny_k,ny_p,
        ny_e,yf.ne,ny_i,ny_j,ny_a⟩,
      ⟨nr_x,nr_v,m.2.2.2.2.1.ne,nr_p,nr_e,
        nr_f,ri.ne,nr_j,nr_a⟩,
      ⟨w.2.2.2.2.2.ne.symm,nx_k,nx_p,xe.ne,nx_f,
        nx_i,nx_j,xa.ne⟩,
      ⟨m.2.2.2.2.2.ne.symm,nv_p,nv_e,vf.ne,nv_i,
        nv_j,va.ne⟩,
      ⟨l.2.2.2.2.2.ne.symm,nk_e,nk_f,ki.ne,nk_j,
        nk_a⟩,
      ⟨np_e,np_f,np_i,pj.ne,ap.ne.symm⟩,
      ⟨ef.ne,ne_i,ne_j,ne_a⟩,
      ⟨fi.ne,nf_j,nf_a⟩,
      ⟨ij.ne,ni_a⟩,
      nj_a⟩
  let z : Fin 12 → V := L.get
  have mm : Function.Injective z := List.nodup_iff_injective_get.mp o
  let d : Fin 12 → ℚ := ![6,4,4,4,5,4,4,3,4,4,3,3]
  have t := degree_budget h mm d (by intro i; fin_cases i <;> norm_num [d]) fun i => by
    fin_cases i
    · exact many_near (s := z) (i := 0) {1,2,3,6,7,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨w.2.2.2.1,ur,w.2.2.1.symm,l.2.2.2.2.1,ue,uj⟩)
    · exact many_near (s := z) (i := 1) {0,2,4,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨w.2.2.2.1.symm,yr,w.2.2.2.2.1,yf⟩)
    · exact many_near (s := z) (i := 2) {0,1,5,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ur.symm,yr.symm,m.2.2.2.2.1,ri⟩)
    · exact many_near (s := z) (i := 3) {0,4,7,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨w.2.2.1,w.2.2.2.2.2.symm,xe,xa⟩)
    · exact many_near (s := z) (i := 4) {1,3,5,8,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨w.2.2.2.2.1.symm,w.2.2.2.2.2,m.2.2.2.2.2.symm,vf,va⟩)
    · exact many_near (s := z) (i := 5) {2,4,6,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨m.2.2.2.2.1.symm,m.2.2.2.2.2,l.2.2.2.2.2.symm,ki⟩)
    · exact many_near (s := z) (i := 6) {0,5,10,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨l.2.2.2.2.1.symm,l.2.2.2.2.2,pj,ap.symm⟩)
    · exact many_near (s := z) (i := 7) {0,3,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ue.symm,xe.symm,ef⟩)
    · exact many_near (s := z) (i := 8) {1,4,7,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨yf.symm,vf.symm,ef.symm,fi⟩)
    · exact many_near (s := z) (i := 9) {2,5,8,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ri.symm,ki.symm,fi.symm,ij⟩)
    · exact many_near (s := z) (i := 10) {0,6,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨uj.symm,pj.symm,ij.symm⟩)
    · exact many_near (s := z) (i := 11) {3,4,6} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨xa.symm,va.symm,ap⟩)
  norm_num [d,Fin.sum_univ_succ] at t

theorem full_pair (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (ur : G.Adj u r)
    (yr : G.Adj y r) (m : circuit G v y r k) (l : circuit G k r u p) (n : circuit G p u y q)
    (c : circuit G x u r g) (d : circuit G g r y s) (xp : x ≠ p) (vq : v ≠ q) (vs : v ≠ s)
    (kg : k ≠ g) (xa : G.Adj x a) (va : G.Adj v a) (ap : G.Adj a p) (as : G.Adj a s)
    (vb : G.Adj v b) (kb : G.Adj k b) (bq : G.Adj b q) (bg : G.Adj b g) (xe : G.Adj x e)
    (ue : G.Adj u e) (vf : G.Adj v f) (yf : G.Adj y f) (ki : G.Adj k i) (ri : G.Adj r i)
    (ef : G.Adj e f) (fi : G.Adj f i) : False := by
  obtain ⟨nau,nay,ar,nxk,xk⟩ := crest_apart h w ur yr m l xp xa va
  have uy := w.2.2.2.1
  have nxr : ¬ G.Adj x r := c.missing h
  have npy : ¬ G.Adj p y := n.missing h
  have nby : ¬ G.Adj b y := fun e =>
    m.2.1 (Diagonal.unique h vb w.2.2.2.2.1.symm e m.2.2.2.2.2.symm kb.symm)
  have nbr : ¬ G.Adj b r := fun e =>
    m.1.symm (Diagonal.unique h kb m.2.2.2.2.1.symm e m.2.2.2.2.2 vb.symm)
  have npv : ¬ G.Adj p v := fun e => common_three h w.2.1 uy w.2.2.2.2.1.symm w.2.2.1.symm
    w.2.2.2.2.2 l.2.2.2.2.1 e.symm w.1.symm n.1.symm xp
  have ngv : ¬ G.Adj g v := fun e => common_three h d.1.symm yr c.2.2.2.2.1.symm d.2.2.2.2.1
    d.2.2.2.2.2.symm w.2.2.2.2.1 e d.2.1 m.1.symm vs.symm
  have nab : a ≠ b := fun i =>
    xk (Diagonal.unique h va w.2.2.2.2.2 xa.symm m.2.2.2.2.2.symm (i ▸ kb.symm))
  have nxp : ¬ G.Adj x p := fun e => w.rot.missing h
    (Diagonal.unique h xa e ap w.2.2.2.2.2.symm va.symm ▸ l.2.2.2.2.1)
  have qf : q ≠ f := fun i => m.rot.missing h
    (Diagonal.unique h vb vf (i ▸ bq) m.2.2.2.2.2.symm kb.symm ▸ yf)
  have sf : s ≠ f := fun i => w.missing h
    (Diagonal.unique h va vf (i ▸ as) w.2.2.2.2.2 xa.symm ▸ yf.symm)
  have gi : g ≠ i := fun e => m.missing h
    (Diagonal.unique h kb ki (e ▸ bg) m.2.2.2.2.2 vb.symm ▸ ri.symm)
  have ya : y ≠ a := fun i => w.missing h (i ▸ xa)
  have yb : y ≠ b := fun i => m.rot.missing h (i ▸ kb.symm)
  have qs : q ≠ s := fun i => common_three h vq w.2.2.2.2.1.symm n.2.2.2.2.1.symm va (i ▸ as.symm)
    vb bq.symm ya yb nab
  have Ter : e ≠ r := fun i => nxr (i ▸ xe)
  have Tey : e ≠ y := fun i => w.missing h (i ▸ xe)
  have Tfr : f ≠ r := fun i => m.missing h (i ▸ vf)
  have Tfu : f ≠ u := fun i => w.rot.missing h (i ▸ vf.symm)
  have Tgu : g ≠ u := c.2.1.symm
  have Tgy : g ≠ y := d.1
  have Tiu : i ≠ u := fun i => l.missing h (i ▸ ki)
  have Tiy : i ≠ y := fun i => m.rot.missing h (i ▸ ki.symm)
  have Tku : k ≠ u := l.1
  have Tky : k ≠ y := m.2.1.symm
  have Tpr : p ≠ r := l.2.1.symm
  have Tpy : p ≠ y := fun i => l.rot.missing h (i ▸ yr.symm)
  have Tqr : q ≠ r := fun i => l.rot.missing h (i ▸ n.2.2.2.2.2)
  have Tqu : q ≠ u := n.2.1.symm
  have Tsr : s ≠ r := d.2.1.symm
  have Tsu : s ≠ u := fun i => c.rot.missing h (i ▸ d.2.2.2.2.2)
  have Tvr : v ≠ r := m.1
  have Tvu : v ≠ u := w.2.1.symm
  have Txr : x ≠ r := fun i => w.missing h (i ▸ yr.symm)
  have Txy : x ≠ y := w.1
  have nu_v : u ≠ v := Tvu.symm
  have nu_k : u ≠ k := Tku.symm
  have nu_q : u ≠ q := Tqu.symm
  have nu_g : u ≠ g := Tgu.symm
  have nu_s : u ≠ s := Tsu.symm
  have nu_a : u ≠ a := fun i => w.rot.missing h (i ▸ va.symm)
  have nu_b : u ≠ b := fun i => w.rot.missing h (i ▸ vb.symm)
  have nu_f : u ≠ f := Tfu.symm
  have ny_x : y ≠ x := Txy.symm
  have ny_k : y ≠ k := Tky.symm
  have ny_p : y ≠ p := Tpy.symm
  have ny_g : y ≠ g := Tgy.symm
  have ny_a : y ≠ a := fun i => w.missing h (i ▸ xa)
  have ny_b : y ≠ b := fun i => m.rot.missing h (i ▸ kb.symm)
  have nr_x : r ≠ x := Txr.symm
  have nr_v : r ≠ v := Tvr.symm
  have nr_p : r ≠ p := Tpr.symm
  have nr_q : r ≠ q := Tqr.symm
  have nr_s : r ≠ s := Tsr.symm
  have nr_a : r ≠ a := ar.symm
  have nr_b : r ≠ b := fun i => m.missing h (i ▸ vb)
  have nr_f : r ≠ f := Tfr.symm
  have nx_k : x ≠ k := class_apart h ur uy yr.symm w.2.2.1 Txy m.2.2.2.2.1.symm
  have nx_p : x ≠ p := xp
  have nx_q : x ≠ q := class_apart h uy ur yr w.2.2.1 Txr n.2.2.2.2.1.symm
  have nx_s : x ≠ s := class_apart h uy ur yr w.2.2.1 Txr d.2.2.2.2.1.symm
  have nx_b : x ≠ b := fun i => nxk (i ▸ kb.symm)
  have nx_f : x ≠ f := class_apart h uy ur yr w.2.2.1 Txr yf.symm
  have nv_p : v ≠ p := class_apart h uy.symm yr ur w.2.2.2.2.1.symm Tvr l.2.2.2.2.1.symm
  have nv_q : v ≠ q := vq
  have nv_g : v ≠ g := class_apart h yr uy.symm ur.symm w.2.2.2.2.1.symm Tvu c.2.2.2.2.1.symm
  have nv_s : v ≠ s := vs
  have nk_q : k ≠ q := class_apart h yr.symm ur.symm uy.symm m.2.2.2.2.1.symm Tku n.2.2.2.2.1.symm
  have nk_g : k ≠ g := kg
  have nk_s : k ≠ s := class_apart h yr.symm ur.symm uy.symm m.2.2.2.2.1.symm Tku d.2.2.2.2.1.symm
  have nk_a : k ≠ a := fun i => nxk (i ▸ xa)
  have nk_f : k ≠ f := class_apart h yr.symm ur.symm uy.symm m.2.2.2.2.1.symm Tku yf.symm
  have np_g : p ≠ g := class_apart h ur uy yr.symm l.2.2.2.2.1.symm Tpy c.2.2.2.2.1.symm
  have np_s : p ≠ s := class_apart h uy ur yr l.2.2.2.2.1.symm Tpr d.2.2.2.2.1.symm
  have np_b : p ≠ b := fun i => npv (i ▸ vb.symm)
  have np_f : p ≠ f := class_apart h uy ur yr l.2.2.2.2.1.symm Tpr yf.symm
  have nq_g : q ≠ g := class_apart h yr uy.symm ur.symm n.2.2.2.2.1.symm Tqu c.2.2.2.2.1.symm
  have nq_s : q ≠ s := qs
  have nq_a : q ≠ a := fun i => nay (i ▸ n.2.2.2.2.1.symm)
  have nq_f : q ≠ f := qf
  have ng_a : g ≠ a := fun i => ngv (i ▸ va.symm)
  have ng_f : g ≠ f := class_apart h yr.symm ur.symm uy.symm c.2.2.2.2.1.symm Tgu yf.symm
  have ns_b : s ≠ b := fun i => nby (i ▸ d.2.2.2.2.1.symm)
  have ns_f : s ≠ f := sf
  have na_b : a ≠ b := nab
  have na_f : a ≠ f := fun i => nay (i ▸ yf.symm)
  have nb_f : b ≠ f := fun i => nby (i ▸ yf.symm)
  have ny_e : y ≠ e := Tey.symm
  have nr_e : r ≠ e := Ter.symm
  have nv_e : v ≠ e := class_apart h uy.symm yr ur w.2.2.2.2.1.symm Tvr ue.symm
  have nk_e : k ≠ e := class_apart h ur.symm yr.symm uy m.2.2.2.2.1.symm Tky ue.symm
  have np_e : p ≠ e := fun i => nxp (i ▸ xe)
  have nq_e : q ≠ e := class_apart h uy.symm yr ur n.2.2.2.2.1.symm Tqr ue.symm
  have ng_e : g ≠ e := class_apart h ur.symm yr.symm uy c.2.2.2.2.1.symm Tgy ue.symm
  have ns_e : s ≠ e := class_apart h uy.symm yr ur d.2.2.2.2.1.symm Tsr ue.symm
  have na_e : a ≠ e := fun i => nau (i ▸ ue.symm)
  have nb_e : b ≠ e := fun i => nab (Diagonal.unique h w.2.2.2.2.2 va xa vb (i ▸ xe))
  have nu_i : u ≠ i := Tiu.symm
  have ny_i : y ≠ i := Tiy.symm
  have nx_i : x ≠ i := class_apart h ur uy yr.symm w.2.2.1 Txy ri.symm
  have nv_i : v ≠ i := class_apart h yr uy.symm ur.symm w.2.2.2.2.1.symm Tvu ri.symm
  have np_i : p ≠ i := class_apart h ur uy yr.symm l.2.2.2.2.1.symm Tpy ri.symm
  have nq_i : q ≠ i := class_apart h yr uy.symm ur.symm n.2.2.2.2.1.symm Tqu ri.symm
  have ng_i : g ≠ i := gi
  have ns_i : s ≠ i := class_apart h yr uy.symm ur.symm d.2.2.2.2.1.symm Tsu ri.symm
  have na_i : a ≠ i := fun i => xk (Diagonal.unique h va w.2.2.2.2.2 xa.symm m.2.2.2.2.2.symm (i ▸ ki.symm))
  have nb_i : b ≠ i := fun i => nbr (i ▸ ri.symm)
  have nei : e ≠ i := class_apart h ur uy yr.symm ue.symm Tey ri.symm
  let L : List V := [u,y,r,x,v,k,p,q,g,s,a,b,f]
  have o : L.Nodup := by
    simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      not_false_eq_true,and_true]
    exact ⟨⟨uy.ne,ur.ne,w.2.2.1.ne.symm,nu_v,nu_k,
        l.2.2.2.2.1.ne,nu_q,nu_g,nu_s,nu_a,
        nu_b,nu_f⟩,
      ⟨yr.ne,ny_x,w.2.2.2.2.1.ne,ny_k,ny_p,
        n.2.2.2.2.1.ne,ny_g,d.2.2.2.2.1.ne,ny_a,ny_b,
        yf.ne⟩,
      ⟨nr_x,nr_v,m.2.2.2.2.1.ne,nr_p,nr_q,
        c.2.2.2.2.1.ne,nr_s,nr_a,nr_b,nr_f⟩,
      ⟨w.2.2.2.2.2.ne.symm,nx_k,nx_p,nx_q,c.2.2.2.2.2.ne.symm,
        nx_s,xa.ne,nx_b,nx_f⟩,
      ⟨m.2.2.2.2.2.ne.symm,nv_p,nv_q,nv_g,nv_s,
        va.ne,vb.ne,vf.ne⟩,
      ⟨l.2.2.2.2.2.ne.symm,nk_q,nk_g,nk_s,nk_a,
        kb.ne,nk_f⟩,
      ⟨n.2.2.2.2.2.ne.symm,np_g,np_s,ap.ne.symm,np_b,
        np_f⟩,
      ⟨nq_g,nq_s,nq_a,bq.ne.symm,nq_f⟩,
      ⟨d.2.2.2.2.2.ne.symm,ng_a,bg.ne.symm,ng_f⟩,
      ⟨as.ne.symm,ns_b,ns_f⟩,
      ⟨na_b,na_f⟩,
      nb_f⟩
  let z' : Fin 13 → V := L.get
  have mm : Function.Injective z' := List.nodup_iff_injective_get.mp o
  let D : Fin 13 → ℚ := ![4,6,4,4,6,4,4,3,4,3,4,4,2]
  have t := outer_budget h mm D (by intro i; fin_cases i <;> norm_num [D]) (fun i => by
    fin_cases i
    · exact many_near (s := z') (i := 0) {1,2,3,6} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨uy,ur,w.2.2.1.symm,l.2.2.2.2.1⟩)
    · exact many_near (s := z') (i := 1) {0,2,4,9,7,12} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨uy.symm,yr,w.2.2.2.2.1,d.2.2.2.2.1,n.2.2.2.2.1,yf⟩)
    · exact many_near (s := z') (i := 2) {0,1,5,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ur.symm,yr.symm,m.2.2.2.2.1,c.2.2.2.2.1⟩)
    · exact many_near (s := z') (i := 3) {0,4,8,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨w.2.2.1,w.2.2.2.2.2.symm,c.2.2.2.2.2.symm,xa⟩)
    · exact many_near (s := z') (i := 4) {1,3,5,10,11,12} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨w.2.2.2.2.1.symm,w.2.2.2.2.2,m.2.2.2.2.2.symm,va,vb,vf⟩)
    · exact many_near (s := z') (i := 5) {2,4,6,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨m.2.2.2.2.1.symm,m.2.2.2.2.2,l.2.2.2.2.2.symm,kb⟩)
    · exact many_near (s := z') (i := 6) {0,5,7,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨l.2.2.2.2.1.symm,l.2.2.2.2.2,n.2.2.2.2.2.symm,ap.symm⟩)
    · exact many_near (s := z') (i := 7) {1,6,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨n.2.2.2.2.1.symm,n.2.2.2.2.2,bq.symm⟩)
    · exact many_near (s := z') (i := 8) {2,3,9,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨c.2.2.2.2.1.symm,c.2.2.2.2.2,d.2.2.2.2.2.symm,bg.symm⟩)
    · exact many_near (s := z') (i := 9) {1,8,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨d.2.2.2.2.1.symm,d.2.2.2.2.2,as.symm⟩)
    · exact many_near (s := z') (i := 10) {3,4,6,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨xa.symm,va.symm,ap,as⟩)
    · exact many_near (s := z') (i := 11) {4,5,7,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨vb.symm,kb.symm,bq,bg⟩)
    · exact many_near (s := z') (i := 12) {1,4} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨yf.symm,vf.symm⟩)) {e,i} (by
      intro z t j
      rcases mem_insert.mp t with rfl|t
      · fin_cases j
        exacts [ue.ne,ny_e,nr_e,xe.ne,nv_e,nk_e,np_e,nq_e,ng_e,ns_e,na_e,nb_e,ef.ne.symm]
      · rw [mem_singleton] at t
        subst t
        fin_cases j
        exacts [nu_i,ny_i,ri.ne,nx_i,nv_i,ki.ne,np_i,nq_i,ng_i,ns_i,na_i,nb_i,fi.ne]) (by
      intro z t
      rcases mem_insert.mp t with rfl|t
      · exact three_near (s := z') 0 3 12 (by decide) (by decide) (by decide) ue.symm xe.symm ef
      · rw [mem_singleton] at t
        subst t
        exact three_near (s := z') 2 5 12 (by decide) (by decide) (by decide) ri.symm ki.symm fi.symm)
  rw [card_pair nei] at t
  norm_num [D,Fin.sum_univ_succ] at t

end Conway99.Correspondence
