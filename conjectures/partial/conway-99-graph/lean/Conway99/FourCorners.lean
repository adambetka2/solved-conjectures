module

public import Conway99.DoubleSkew

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b c d e f g i j k l n : V}

lemma corner_apart (h : G.IsSRGWith 99 14 1 2) (w : circuit G a b c d) (be : G.Adj b e)
    (bf : G.Adj b f) (cf : G.Adj c f) (cg : G.Adj c g) (dg : G.Adj d g) (dn : G.Adj d n)
    (ae : G.Adj a e) (an : G.Adj a n) (ai : G.Adj a i) (fi : G.Adj i f) (ig : G.Adj i g) :
    i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ e ∧ i ≠ n := by
  have ac := w.missing h
  have ⟨_,bd,_,bc,cd,_⟩ := w
  refine ⟨fun s => ?_,fun s => ac (s ▸ ai),fun s => ?_,fun s => ?_,fun s => ?_⟩
  · exact bd (Diagonal.unique h cg bc.symm (s ▸ ig.symm) cd dg.symm)
  · exact bd (Diagonal.unique h cf cd (s ▸ fi.symm) bc.symm bf.symm).symm
  · exact ac ((Diagonal.unique h bf be (s ▸ fi.symm) bc cf.symm) ▸ ae)
  · exact ac ((Diagonal.unique h dg dn (s ▸ ig.symm) cd.symm cg.symm) ▸ an)

theorem four_corners (h : G.IsSRGWith 99 14 1 2) (w : circuit G a b c d) (ae : G.Adj a e)
    (be : G.Adj b e) (bf : G.Adj b f) (cf : G.Adj c f) (cg : G.Adj c g) (dg : G.Adj d g)
    (dn : G.Adj d n) (an : G.Adj a n) (ai : G.Adj a i) (fi : G.Adj i f) (ig : G.Adj i g)
    (bj : G.Adj b j) (jg : G.Adj j g) (jn : G.Adj j n) (ck : G.Adj c k) (kn : G.Adj k n)
    (ke : G.Adj k e) (dl : G.Adj d l) (le : G.Adj l e) (lf : G.Adj l f) : False := by
  have ac := w.missing h
  have bd := w.rot.missing h
  obtain ⟨i1,i2,i3,i4,i5⟩ := corner_apart h w be bf cf cg dg dn ae an ai fi ig
  obtain ⟨j1,j2,j3,j4,j5⟩ := corner_apart h w.rot cf cg dg dn an ae bf be bj jg jn
  obtain ⟨k1,k2,k3,k4,k5⟩ := corner_apart h w.rot.rot dg dn an ae be bf cg cf ck kn ke
  obtain ⟨l1,l2,l3,l4,l5⟩ := corner_apart h w.rot.rot.rot an ae be bf cf cg dn dg dl le lf
  have opposite {a b c d i : V} (w : circuit G a b c d) (ai : G.Adj a i) (ci : G.Adj c i) :
      i = b ∨ i = d := by
    have o : i ∈ Diagonal.common G a c := Diagonal.mem_common.mpr ⟨ai,ci⟩
    rwa [w.parents h,mem_insert,mem_singleton] at o
  have na_c : a ≠ c := w.1
  have na_f : a ≠ f := fun s => ac (s ▸ cf.symm)
  have na_g : a ≠ g := fun s => ac (s ▸ cg.symm)
  have na_j : a ≠ j := j3.symm
  have na_k : a ≠ k := k2.symm
  have na_l : a ≠ l := l1.symm
  have nb_d : b ≠ d := w.2.1
  have nb_g : b ≠ g := fun s => bd (s ▸ dg.symm)
  have nb_n : b ≠ n := fun s => bd (s ▸ dn.symm)
  have nb_i : b ≠ i := i1.symm
  have nb_k : b ≠ k := k3.symm
  have nb_l : b ≠ l := l2.symm
  have nc_e : c ≠ e := fun s => ac (s ▸ ae)
  have nc_n : c ≠ n := fun s => ac (s ▸ an)
  have nc_i : c ≠ i := i2.symm
  have nc_j : c ≠ j := j1.symm
  have nc_l : c ≠ l := l3.symm
  have nd_e : d ≠ e := fun s => bd (s ▸ be)
  have nd_f : d ≠ f := fun s => bd (s ▸ bf)
  have nd_i : d ≠ i := i3.symm
  have nd_j : d ≠ j := j2.symm
  have nd_k : d ≠ k := k1.symm
  have ne_f : e ≠ f := fun s => w.1 (Diagonal.unique h be w.2.2.1.symm ae.symm w.2.2.2.1 (s ▸ cf.symm))
  have ne_g : e ≠ g := fun s => w.1 (Diagonal.unique h be w.2.2.1.symm ae.symm w.2.2.2.1 (s ▸ cg.symm))
  have ne_n : e ≠ n := fun s => w.2.1 (Diagonal.unique h ae w.2.2.1 be.symm w.2.2.2.2.2.symm (s ▸ dn.symm))
  have ne_i : e ≠ i := i4.symm
  have ne_j : e ≠ j := j5.symm
  have nf_g : f ≠ g := fun s => w.2.1 (Diagonal.unique h cf w.2.2.2.1.symm bf.symm w.2.2.2.2.1 (s ▸ dg.symm))
  have nf_n : f ≠ n := fun s => w.2.1 (Diagonal.unique h cf w.2.2.2.1.symm bf.symm w.2.2.2.2.1 (s ▸ dn.symm))
  have nf_j : f ≠ j := j4.symm
  have nf_k : f ≠ k := k5.symm
  have ng_n : g ≠ n := fun s => w.1 (Diagonal.unique h dg w.2.2.2.2.1.symm cg.symm w.2.2.2.2.2 (s ▸ an.symm)).symm
  have ng_k : g ≠ k := k4.symm
  have ng_l : g ≠ l := l5.symm
  have nn_i : n ≠ i := i5.symm
  have nn_l : n ≠ l := l4.symm
  have ni_j : i ≠ j := fun s => i4 (Diagonal.unique h w.2.2.1 ai (s ▸ bj) ae be)
  have ni_k : i ≠ k := fun s => (opposite w ai (s ▸ ck)).elim i1 i3
  have ni_l : i ≠ l := fun s => i5 (Diagonal.unique h w.2.2.2.2.2 (s ▸ dl) ai dn an)
  have nj_k : j ≠ k := fun s => j4 (Diagonal.unique h w.2.2.2.1 bj (s ▸ ck) bf cf)
  have nj_l : j ≠ l := fun s => (opposite w.rot bj (s ▸ dl)).elim j1 j3
  have nk_l : k ≠ l := fun s => k4 (Diagonal.unique h w.2.2.2.2.1 ck (s ▸ dl) cg dg)
  let L : List V := [a,b,c,d,e,f,g,n,i,j,k,l]
  have o : L.Nodup := by
    simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      not_false_eq_true,and_true]
    exact ⟨⟨w.2.2.1.ne,na_c,w.2.2.2.2.2.ne.symm,ae.ne,na_f,
        na_g,an.ne,ai.ne,na_j,na_k,
        na_l⟩,
      ⟨w.2.2.2.1.ne,nb_d,be.ne,bf.ne,nb_g,
        nb_n,nb_i,bj.ne,nb_k,nb_l⟩,
      ⟨w.2.2.2.2.1.ne,nc_e,cf.ne,cg.ne,nc_n,
        nc_i,nc_j,ck.ne,nc_l⟩,
      ⟨nd_e,nd_f,dg.ne,dn.ne,nd_i,
        nd_j,nd_k,dl.ne⟩,
      ⟨ne_f,ne_g,ne_n,ne_i,ne_j,
        ke.ne.symm,le.ne.symm⟩,
      ⟨nf_g,nf_n,fi.ne.symm,nf_j,nf_k,
        lf.ne.symm⟩,
      ⟨ng_n,ig.ne.symm,jg.ne.symm,ng_k,ng_l⟩,
      ⟨nn_i,jn.ne.symm,kn.ne.symm,nn_l⟩,
      ⟨ni_j,ni_k,ni_l⟩,
      ⟨nj_k,nj_l⟩,
      nk_l⟩
  let z : Fin 12 → V := L.get
  have m : Function.Injective z := List.nodup_iff_injective_get.mp o
  let D : Fin 12 → ℚ := ![5,5,5,5,4,4,4,4,3,3,3,3]
  have t := degree_budget h m D (by intro i; fin_cases i <;> norm_num [D]) fun i => by
    fin_cases i
    · exact many_near (s := z) (i := 0) {1,3,4,7,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨w.2.2.1,w.2.2.2.2.2.symm,ae,an,ai⟩)
    · exact many_near (s := z) (i := 1) {0,2,4,5,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨w.2.2.1.symm,w.2.2.2.1,be,bf,bj⟩)
    · exact many_near (s := z) (i := 2) {1,3,5,6,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨w.2.2.2.1.symm,w.2.2.2.2.1,cf,cg,ck⟩)
    · exact many_near (s := z) (i := 3) {0,2,6,7,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨w.2.2.2.2.2,w.2.2.2.2.1.symm,dg,dn,dl⟩)
    · exact many_near (s := z) (i := 4) {0,1,10,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ae.symm,be.symm,ke.symm,le.symm⟩)
    · exact many_near (s := z) (i := 5) {1,2,8,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨bf.symm,cf.symm,fi.symm,lf.symm⟩)
    · exact many_near (s := z) (i := 6) {2,3,8,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨cg.symm,dg.symm,ig.symm,jg.symm⟩)
    · exact many_near (s := z) (i := 7) {3,0,9,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨dn.symm,an.symm,jn.symm,kn.symm⟩)
    · exact many_near (s := z) (i := 8) {0,5,6} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ai.symm,fi,ig⟩)
    · exact many_near (s := z) (i := 9) {1,6,7} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨bj.symm,jg,jn⟩)
    · exact many_near (s := z) (i := 10) {2,7,4} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ck.symm,kn,ke⟩)
    · exact many_near (s := z) (i := 11) {3,4,5} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨dl.symm,le,lf⟩)
  norm_num [D,Fin.sum_univ_succ] at t

end Conway99.Correspondence
