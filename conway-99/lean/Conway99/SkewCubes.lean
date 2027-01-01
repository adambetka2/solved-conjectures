module

public import Conway99.SkewPaths

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y u v a b c d c' d' i j p q r s t z k : V} {S T : Finset V}

local notation "A" => G.adjMatrix ℚ
local notation "N" => _root_.SimpleGraph.neighborFinset G

lemma cube_three (h : G.IsSRGWith 99 14 1 2) (w : circuit G x c b d) (cc' : G.Adj c c')
    (xc' : G.Adj x c') (dd' : G.Adj d d') (xd' : G.Adj x d') : #(cubeSets G x b) ≤ 3 := by
  have n := w.missing h
  have ⟨xb,cd,xc,cb,bd,dx⟩ := w
  have ncd := w.rot.missing h
  obtain ⟨s,cs,bs⟩ := Diagonal.triangle h cb
  obtain ⟨t,dt,bt⟩ := Diagonal.triangle h bd.symm
  have cd' : c ≠ d' := fun e => ncd (e ▸ dd').symm
  have dc' : c' ≠ d := fun e => ncd (e ▸ cc')
  have c'd' : c' ≠ d' := fun e => cd (Diagonal.unique h xc' xc cc'.symm dx.symm (e ▸ dd'.symm))
  have k := cube_count h n (S := {c,d,c',d'}) (by
    intro z m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> simpa using by
      first | exact xc | exact dx.symm | exact xc' | exact xd') fun T m z zT => by
      obtain ⟨a1,a2,-⟩ := cube_free h n m zT xc cb.symm (d := c') (s := s)
      obtain ⟨b1,b2,-⟩ := cube_free h n m zT dx.symm bd (d := d') (s := t)
      simp [a1,b1,a2 xc' cc',b2 xd' dd']
  rw [card_insert_of_notMem (by simp [cd,cc'.ne,cd']),
    card_insert_of_notMem (by simp [dc'.symm,dd'.ne]),card_insert_of_notMem (by simp [c'd']),
    card_singleton] at k
  omega

lemma cube_rest (h : G.IsSRGWith 99 14 1 2) (w : circuit G x c b d) (cc' : G.Adj c c')
    (xc' : G.Adj x c') (dd' : G.Adj d d') (xd' : G.Adj x d') (cs : G.Adj c s) (bs : G.Adj b s)
    (dt : G.Adj d t) (bt : G.Adj b t) (three : 3 ≤ #(cubeSets G x b)) :
    ∃ z, G.Adj x z ∧ ∀ i l, G.Adj i b → G.Adj i l → G.Adj x l → l ∈ ({c,d,c',d'} : Finset V) →
      ¬ G.Adj x i → (∀ m ∈ ({c,d,c',d'} : Finset V), m ≠ l → ¬ G.Adj i m) →
        G.Adj i z ∧ z ≠ l := by
  classical
  have n := w.missing h
  have ⟨xb,cd,xc,cb,bd,dx⟩ := w
  have xd := dx.symm
  have ncd := w.rot.missing h
  have cd' : c ≠ d' := fun e => ncd (e ▸ dd').symm
  have dc' : c' ≠ d := fun e => ncd (e ▸ cc')
  have c'd' : c' ≠ d' := fun e => cd (Diagonal.unique h xc' xc cc'.symm xd (e ▸ dd'.symm))
  let F : Finset V := {c,d,c',d'}
  have F4 : #F = 4 := by
    rw [card_insert_of_notMem (by simp [cd,cc'.ne,cd']),
      card_insert_of_notMem (by simp [dc'.symm,dd'.ne]),card_insert_of_notMem (by simp [c'd']),
      card_singleton]
  have Fx : F ⊆ N x := by
    intro z m
    simp only [F,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> simpa
  have free (T : Finset V) (m : T ∈ cubeSets G x b) (z : V) (zT : z ∈ T) : z ∉ F := by
    obtain ⟨a1,a2,-⟩ := cube_free h n m zT xc cb.symm (d := c') (s := s)
    obtain ⟨b1,b2,-⟩ := cube_free h n m zT xd bd (d := d') (s := t)
    simp [F,a1,b1,a2 xc' cc',b2 xd' dd']
  let U := (cubeSets G x b).biUnion id
  have Uc : #U = 3 * #(cubeSets G x b) := by
    have t := card_biUnion (s := cubeSets G x b) (t := id) fun S m T l o => by
      rw [Function.onFun,disjoint_left]
      exact fun p pS pT => o (cube_apart h n m l pS pT)
    have e : (∑ T ∈ cubeSets G x b, #(id T)) = ∑ _T ∈ cubeSets G x b, 3 :=
      sum_congr rfl fun T m => (mem_cubes.mp m).1.2
    rw [t,e,sum_const,smul_eq_mul,mul_comm]
  have Ux : U ⊆ N x := by
    intro p pU
    obtain ⟨T,m,pT⟩ := mem_biUnion.mp pU
    exact (mem_cubes.mp m).1.1 pT
  have UF : Disjoint U F := by
    rw [disjoint_left]
    intro p pU
    obtain ⟨T,m,pT⟩ := mem_biUnion.mp pU
    exact free T m p pT
  have cap := cube_count h n Fx free
  rw [F4] at cap
  have three' : #(cubeSets G x b) = 3 := by omega
  have W : #(U ∪ F) = 13 := by rw [card_union_of_disjoint UF,Uc,F4,three']
  have Nx : #(N x) = 14 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]
  have rest : #(N x \ (U ∪ F)) = 1 := by
    rw [card_sdiff_of_subset (union_subset Ux Fx),W,Nx]
  obtain ⟨z₀,ez⟩ := card_eq_one.mp rest
  have closed {i l m : V} (ib : G.Adj i b) (xl : G.Adj x l) (il : G.Adj i l) (xm : G.Adj x m)
      (im : G.Adj i m) (lF : l ∈ F) : m ∉ U := by
    intro mU
    obtain ⟨T,mT,o⟩ := mem_biUnion.mp mU
    exact free T mT l (cube_closed h n mT o ib im xl il) lF
  have only {m : V} (xm : G.Adj x m) (mU : m ∉ U) (mF : m ∉ F) : m = z₀ := by
    have o : m ∈ N x \ (U ∪ F) :=
      mem_sdiff.mpr ⟨by simpa using xm,by rw [mem_union]; exact fun e => e.elim mU mF⟩
    rwa [ez,mem_singleton] at o
  have far {i : V} (ib : G.Adj i b) : x ≠ i := fun e => n (e ▸ ib)
  have side {i l : V} (ib : G.Adj i b) (il : G.Adj i l) (xl : G.Adj x l) (lF : l ∈ F)
      (nxi : ¬ G.Adj x i) (no : ∀ m ∈ F, m ≠ l → ¬ G.Adj i m) : G.Adj i z₀ ∧ z₀ ≠ l := by
    obtain ⟨m,q⟩ := fourth h (far ib) nxi xl il.symm
    have xm := q.2.2.2.2.2.symm
    have im := q.2.2.2.2.1
    have ml : m ≠ l := q.2.1.symm
    have e := only xm (closed ib xl il xm im lF) fun mF => no m mF ml im
    exact ⟨e ▸ im,e ▸ ml⟩
  have xz : G.Adj x z₀ := by
    have o : z₀ ∈ N x \ (U ∪ F) := by rw [ez]; simp
    simpa using (mem_sdiff.mp o).1
  exact ⟨z₀,xz,fun i l ib il xl lF nxi no => side ib il xl lF nxi no⟩

lemma cube_path (h : G.IsSRGWith 99 14 1 2) (w : circuit G x c b d) (cc' : G.Adj c c')
    (xc' : G.Adj x c') (dd' : G.Adj d d') (xd' : G.Adj x d') (cs : G.Adj c s) (bs : G.Adj b s)
    (dt : G.Adj d t) (bt : G.Adj b t) (ct : G.Adj c' t) (nds : ¬ G.Adj d' s)
    (three : 3 ≤ #(cubeSets G x b)) :
    ∃ z i, G.Adj x z ∧ G.Adj z s ∧ z ≠ c ∧ G.Adj z i ∧ G.Adj i b ∧ G.Adj i d' ∧ i ≠ s := by
  have n := w.missing h
  have ⟨xb,cd,xc,cb,bd,dx⟩ := w
  have xd := dx.symm
  have ncd := w.rot.missing h
  obtain ⟨z₀,xz,side⟩ := cube_rest h w cc' xc' dd' xd' cs bs dt bt three
  have nxs : ¬ G.Adj x s := fun e => xb (Diagonal.unique h cs xc.symm e.symm cb bs.symm)
  have nsd : ¬ G.Adj s d := fun e => cd (Diagonal.unique h bs cb.symm cs.symm bd e)
  have cb' : ¬ G.Adj c' b := fun e => xb
    (Diagonal.unique h cc' xc.symm xc'.symm cb e)
  have c'b : c' ≠ b := fun e => n (e ▸ xc')
  have st : s ≠ t := fun e => cd (Diagonal.unique h bs cb.symm cs.symm bd (e ▸ dt.symm))
  have near {i : V} (ib : G.Adj i b) (ic : G.Adj i c') : i = c ∨ i = t := by
    by_contra! o
    exact common_three h c'b cc'.symm cb.symm ct bt ic.symm ib.symm (fun e => ncd (e ▸ dt.symm))
      o.1.symm o.2.symm
  have nsc : ¬ G.Adj s c' := fun e => (near bs.symm e).elim (fun o => cs.ne o.symm) st
  obtain ⟨sz,zc⟩ := side s c bs.symm cs.symm xc (by simp) nxs fun m mF mc => by
    simp only [mem_insert,mem_singleton] at mF
    rcases mF with rfl|rfl|rfl|rfl
    · exact (mc rfl).elim
    · exact nsd
    · exact nsc
    · exact fun e => nds e.symm
  have d'b : d' ≠ b := fun e => n (e ▸ xd')
  have nd'b : ¬ G.Adj d' b := fun e => xb (Diagonal.unique h dd' dx xd'.symm bd.symm e)
  obtain ⟨i,q⟩ := fourth h d'b nd'b dd'.symm bd.symm
  have id := q.2.2.2.2.2
  have bi := q.2.2.2.2.1
  have di : i ≠ d := q.2.1.symm
  have nxi : ¬ G.Adj x i := fun e => di (Diagonal.unique h xd' e id.symm xd dd'.symm)
  obtain ⟨iz,zd'⟩ := side i d' bi.symm id xd' (by simp) nxi fun m mF md => by
    simp only [mem_insert,mem_singleton] at mF
    rcases mF with rfl|rfl|rfl|rfl
    · intro e
      have o : i = s := Diagonal.unique h cb e.symm bi cs bs
      exact nds (o ▸ id.symm)
    · intro e
      exact n ((Diagonal.unique h dd' e.symm id.symm dx xd'.symm) ▸ bi.symm)
    · intro e
      rcases near bi.symm e with o|o
      · exact nxi (o ▸ xc)
      · exact d'b (Diagonal.unique h dt dd' (o ▸ id) bd.symm bt.symm)
    · exact (md rfl).elim
  exact ⟨z₀,i,xz,sz.symm,zc,iz.symm,bi.symm,id,fun e => nds (e ▸ id.symm)⟩

lemma cube_skew (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v)
    (e : Diagonal.directions G x y = 1) (n : prismWalk G x u y v = 0)
    (three : 3 ≤ #(cubeSets G x y)) : ahead h (Walk.reverse (Walk.of w)) := by
  obtain ⟨c',uc',xc'⟩ := Diagonal.triangle h w.2.2.1.symm
  obtain ⟨d',vd',xd'⟩ := Diagonal.triangle h w.2.2.2.2.2
  obtain ⟨s,us,ys⟩ := Diagonal.triangle h w.2.2.2.1
  obtain ⟨t,vt,yt⟩ := Diagonal.triangle h w.2.2.2.2.1.symm
  have m := directions_walk h w
  rw [e,n,zero_add,prism_walk h w.rev vt yt xc' uc'] at m
  rw [prism_walk h w us ys xd' vd'] at n
  have ct : G.Adj c' t := by
    by_contra o
    simp [o] at m
  have nds : ¬ G.Adj d' s := fun o => by simp [o] at n
  obtain ⟨z,i,xz,zs,zu,zi,iy,id,is⟩ :=
    cube_path h w uc' xc' vd' xd' us ys vt yt ct nds three
  have w' : circuit G v y u x := w.rot.rot.rot.rev
  obtain ⟨r,k,p,yr,ur,m',l,-,o⟩ := two_steps h w'
  have rs : r = s := Diagonal.unique h w.2.2.2.1 ur yr us ys
  subst rs
  have kz : k = z := by
    exact (Coincidence.pair h m' xz zs.symm zu).symm
  subst kz
  have pi : p = i := (Coincidence.pair h l zi iy.symm is).symm
  subst pi
  refine ⟨d',vd',xd',?_⟩
  have r' : Walk.reverse (Walk.of w) = Walk.of w' := rfl
  rw [r',o]
  exact id.symm

end Conway99.Correspondence
