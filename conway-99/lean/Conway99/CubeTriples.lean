module

public import Conway99.CoincidencePrisms

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs grids)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y u v a b c d i j p q r s t : V} {S T : Finset V}

local notation "A" => G.adjMatrix ℚ
local notation "N" => _root_.SimpleGraph.neighborFinset G

def linked (G : _root_.SimpleGraph V) (b p q : V) : Prop :=
  ∃ i, G.Adj i b ∧ G.Adj i p ∧ G.Adj i q

open Classical in
noncomputable def cubeSets (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x b : V) :
    Finset (Finset V) :=
  ((G.neighborFinset x).powersetCard 3).filter fun T => ∀ p ∈ T, ∀ q ∈ T, p ≠ q → linked G b p q

lemma mem_cubes : T ∈ cubeSets G x b ↔ (T ⊆ N x ∧ #T = 3) ∧
    ∀ p ∈ T, ∀ q ∈ T, p ≠ q → linked G b p q := by
  classical
  unfold cubeSets
  simp only [mem_filter,mem_powersetCard]

lemma cube_ends (h : G.IsSRGWith 99 14 1 2) (n : ¬ G.Adj x b) (m : T ∈ cubeSets G x b)
    (pT : p ∈ T) : ∃ q r i j, T = {p,q,r} ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ i ≠ j ∧ G.Adj x p ∧ G.Adj x q ∧
      G.Adj x r ∧ G.Adj i b ∧ G.Adj i p ∧ G.Adj i q ∧ G.Adj j b ∧ G.Adj j p ∧ G.Adj j r := by
  obtain ⟨⟨sub,card⟩,l⟩ := mem_cubes.mp m
  have c2 : #(T.erase p) = 2 := by rw [card_erase_of_mem pT,card]
  obtain ⟨q,r,qr,e⟩ := card_eq_two.mp c2
  have t : T = {p,q,r} := by rw [← insert_erase pT,e]
  have qe : q ∈ T.erase p := by rw [e]; simp
  have re : r ∈ T.erase p := by rw [e]; simp
  have pq := (mem_erase.mp qe).1.symm
  have pr := (mem_erase.mp re).1.symm
  have adj {z : V} (m : z ∈ T) : G.Adj x z := by simpa using sub m
  obtain ⟨i,ib,ip,iq⟩ := l p pT q (mem_erase.mp qe).2 pq
  obtain ⟨j,jb,jp,jr⟩ := l p pT r (mem_erase.mp re).2 pr
  have xp := adj pT
  have xq := adj (mem_erase.mp qe).2
  have xr := adj (mem_erase.mp re).2
  refine ⟨q,r,i,j,t,pq,pr,qr,fun e => ?_,xp,xq,xr,ib,ip,iq,jb,jp,jr⟩
  have xi : x ≠ i := fun e => n (e ▸ ib)
  exact common_three h xi xp ip xq iq xr (e ▸ jr) pq pr qr

lemma cube_free (h : G.IsSRGWith 99 14 1 2) (n : ¬ G.Adj x b)
    (m : T ∈ cubeSets G x b) (pT : p ∈ T) (xc : G.Adj x c) (bc : G.Adj b c) :
    p ≠ c ∧ (G.Adj x d → G.Adj c d → p ≠ d) ∧ (G.Adj b s → G.Adj c s → ¬ G.Adj p s) := by
  obtain ⟨q,r,i,j,t,pq,pr,qr,ij,xp,xq,xr,ib,ip,iq,jb,jp,jr⟩ := cube_ends h n m pT
  have pb : p ≠ b := fun e => n (e ▸ xp)
  have npb : ¬ G.Adj p b := fun e => ij (Diagonal.unique h e ip.symm ib.symm jp.symm jb.symm)
  have pc : p ≠ c := fun e => npb (e ▸ bc.symm)
  have qc : q ≠ c := fun e => by
    obtain ⟨q',r',i',j',-,-,-,-,ij',-,-,-,ib',ip',-,jb',jp',-⟩ := cube_ends h n m
      (show q ∈ T by rw [t]; simp)
    exact ij' (Diagonal.unique h (e ▸ bc.symm : G.Adj q b) ip'.symm ib'.symm jp'.symm jb'.symm)
  have rc : r ≠ c := fun e => by
    obtain ⟨q',r',i',j',-,-,-,-,ij',-,-,-,ib',ip',-,jb',jp',-⟩ := cube_ends h n m
      (show r ∈ T by rw [t]; simp)
    exact ij' (Diagonal.unique h (e ▸ bc.symm : G.Adj r b) ip'.symm ib'.symm jp'.symm jb'.symm)
  refine ⟨pc,fun xd cd e => ?_,fun bs cs ps => ?_⟩
  · subst e
    have ic : i ≠ c := fun e => pq (Diagonal.unique h xc xp (e ▸ ip) xq (e ▸ iq))
    have jc : j ≠ c := fun e => pr (Diagonal.unique h xc xp (e ▸ jp) xr (e ▸ jr))
    exact common_three h pb cd.symm bc ip.symm ib.symm jp.symm jb.symm ic.symm jc.symm ij
  · have xs : x ≠ s := fun e => n (e ▸ bs.symm)
    have si : s ≠ i := fun e => common_three h xs xc cs.symm xp ps.symm xq (e ▸ iq) pc.symm
      qc.symm pq
    have sj : s ≠ j := fun e => common_three h xs xc cs.symm xp ps.symm xr (e ▸ jr) pc.symm
      rc.symm pr
    exact common_three h pb ps bs ip.symm ib.symm jp.symm jb.symm si sj ij

lemma cube_apart (h : G.IsSRGWith 99 14 1 2) (n : ¬ G.Adj x b)
    (m : S ∈ cubeSets G x b) (l : T ∈ cubeSets G x b) (pS : p ∈ S) (pT : p ∈ T) : S = T := by
  obtain ⟨q,r,i,j,t,pq,pr,qr,ij,xp,xq,xr,ib,ip,iq,jb,jp,jr⟩ := cube_ends h n m pS
  obtain ⟨q',r',i',j',t',pq',pr',qr',ij',-,xq',xr',ib',ip',iq',jb',jp',jr'⟩ := cube_ends h n l pT
  have pb : p ≠ b := fun e => n (e ▸ xp)
  have xi {z : V} (g : G.Adj z b) : x ≠ z := fun e => n (e ▸ g)
  have two {z : V} (g : G.Adj z b) (f : G.Adj z p) : z = i ∨ z = j := by
    by_contra! o
    exact common_three h pb f.symm g.symm ip.symm ib.symm jp.symm jb.symm o.1 o.2 ij
  have same {z s w : V} (zb : G.Adj z b) (zp : G.Adj z p) (zs : G.Adj z s) (xs : G.Adj x s)
      (zw : G.Adj z w) (xw : G.Adj x w) (ps : p ≠ s) (pw : p ≠ w) : w = s := by
    by_contra o
    exact common_three h (xi zb) xp zp xs zs xw zw ps pw (Ne.symm o)
  rw [t,t']
  rcases two ib' ip' with e|e <;> rcases two jb' jp' with f|f
  · exact (ij' (e.trans f.symm)).elim
  · subst e f
    rw [same ib ip iq xq iq' xq' pq pq',same jb jp jr xr jr' xr' pr pr']
  · subst e f
    rw [same jb jp jr xr iq' xq' pr pq',same ib ip iq xq jr' xr' pq pr',pair_comm q r]
  · exact (ij' (e.trans f.symm)).elim

lemma cube_count (h : G.IsSRGWith 99 14 1 2) (n : ¬ G.Adj x b) {S : Finset V} (sub : S ⊆ N x)
    (free : ∀ T ∈ cubeSets G x b, ∀ p ∈ T, p ∉ S) : 3 * #(cubeSets G x b) + #S ≤ 14 := by
  classical
  let U := (cubeSets G x b).biUnion id
  have a : #U = 3 * #(cubeSets G x b) := by
    have t := card_biUnion (s := cubeSets G x b) (t := id) fun S m T l o => by
      rw [Function.onFun,disjoint_left]
      exact fun p pS pT => o (cube_apart h n m l pS pT)
    have e : (∑ T ∈ cubeSets G x b, #(id T)) = ∑ _T ∈ cubeSets G x b, 3 :=
      sum_congr rfl fun T m => (mem_cubes.mp m).1.2
    rw [t,e,sum_const,smul_eq_mul,mul_comm]
  have d : Disjoint U S := by
    rw [disjoint_left]
    intro p pU
    obtain ⟨T,m,pT⟩ := mem_biUnion.mp pU
    exact free T m p pT
  have w : U ∪ S ⊆ N x := by
    refine union_subset (fun p pU => ?_) sub
    obtain ⟨T,m,pT⟩ := mem_biUnion.mp pU
    exact (mem_cubes.mp m).1.1 pT
  have c := card_le_card w
  rw [card_union_of_disjoint d,a,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular] at c
  exact c

theorem cube_bound (h : G.IsSRGWith 99 14 1 2) (w : circuit G x c b d) :
    (#(cubeSets G x b) : ℚ) ≤ 2 + (if Diagonal.directions G x b = 0 then 0 else 1) +
      cornerWalk G x c b d := by
  have n := w.missing h
  have ⟨xb,cd,xc,cb,bd,dx⟩ := w
  have xd := dx.symm
  have ncd := w.rot.missing h
  obtain ⟨c',cc',xc'⟩ := Diagonal.triangle h xc.symm
  obtain ⟨d',dd',xd'⟩ := Diagonal.triangle h dx
  obtain ⟨s,cs,bs⟩ := Diagonal.triangle h cb
  obtain ⟨t,dt,bt⟩ := Diagonal.triangle h bd.symm
  have nxs : ¬ G.Adj x s := fun e => xb (Diagonal.unique h cs xc.symm e.symm cb bs.symm)
  have nxt : ¬ G.Adj x t := fun e => xb (Diagonal.unique h dt dx e.symm bd.symm bt.symm)
  have xs : x ≠ s := fun e => n (e ▸ bs.symm)
  have xt : x ≠ t := fun e => n (e ▸ bt.symm)
  obtain ⟨p,p'⟩ := fourth h xs nxs xc cs
  obtain ⟨q,q'⟩ := fourth h xt nxt xd dt
  have cd' : c ≠ d' := fun e => ncd (e ▸ dd').symm
  have dc' : c' ≠ d := fun e => ncd (e ▸ cc')
  have c'd' : c' ≠ d' := fun e => cd (Diagonal.unique h xc' xc cc'.symm xd (e ▸ dd'.symm))
  have corner : cornerWalk G x c b d = ∑ a ∈ N x, A s a * A t a := by
    rw [cornerWalk,apex_sum h cb cs bs,apex_sum h bd.symm dt bt]
  have pos : 0 ≤ cornerWalk G x c b d := by
    rw [corner]
    exact sum_nonneg fun a _ => mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _)
  have free (T : Finset V) (m : T ∈ cubeSets G x b) (z : V) (zT : z ∈ T) :
      z ≠ c ∧ z ≠ d ∧ z ≠ c' ∧ z ≠ d' ∧ z ≠ p ∧ z ≠ q := by
    obtain ⟨a1,a2,a3⟩ := cube_free h n m zT xc cb.symm (d := c') (s := s)
    obtain ⟨b1,b2,b3⟩ := cube_free h n m zT xd bd (d := d') (s := t)
    exact ⟨a1,b1,a2 xc' cc',b2 xd' dd',fun e => a3 bs cs (e ▸ p'.2.2.2.2.1.symm),
      fun e => b3 bt dt (e ▸ q'.2.2.2.2.1.symm)⟩
  have three : (#(cubeSets G x b) : ℚ) ≤ 3 := by
    have k := cube_count h n (S := {c,d,c',d'}) (by
      intro z m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl <;> simpa) fun T m z zT => by
        obtain ⟨a1,a2,a3,a4,-,-⟩ := free T m z zT
        simp [a1,a2,a3,a4]
    rw [card_insert_of_notMem (by simp [cd,cc'.ne,cd']),
      card_insert_of_notMem (by simp [dc'.symm,dd'.ne]),card_insert_of_notMem (by simp [c'd']),
      card_singleton] at k
    exact_mod_cast (show #(cubeSets G x b) ≤ 3 by omega)
  by_cases z : Diagonal.directions G x b = 0
  · rw [ite_eq_left z,add_zero]
    have dw := directions_walk h w
    rw [z,prism_walk h w cs bs xd' dd',prism_walk h w.rev dt bt xc' cc'] at dw
    have g1 := adj_nonneg_rat (G := G) d' s
    have g2 := adj_nonneg_rat (G := G) c' t
    have e1 : ¬ G.Adj d' s := fun e => by
      rw [show A d' s = 1 by simp [e]] at dw
      push_cast at dw
      linarith only [dw,g2]
    have e2 : ¬ G.Adj c' t := fun e => by
      rw [show A c' t = 1 by simp [e]] at dw
      push_cast at dw
      linarith only [dw,g1]
    by_cases o : p = q
    · have one : 1 ≤ cornerWalk G x c b d := by
        rw [corner]
        have k := single_le_sum (f := fun a => A s a * A t a) (s := N x)
          (fun a _ => mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _))
          (show p ∈ N x by simpa using p'.2.2.2.2.2.symm)
        refine le_trans (le_of_eq ?_) k
        simp [p'.2.2.2.2.1,o ▸ q'.2.2.2.2.1]
      linarith only [three,one]
    have xp := p'.2.2.2.2.2.symm
    have ps := p'.2.2.2.2.1.symm
    have xq := q'.2.2.2.2.2.symm
    have qt := q'.2.2.2.2.1.symm
    have pc : c ≠ p := p'.2.1
    have qd : d ≠ q := q'.2.1
    have pd : d ≠ p := fun e => cd (Diagonal.unique h bs cb.symm cs.symm bd (e ▸ ps.symm))
    have qc : c ≠ q := fun e => cd (Diagonal.unique h bt cb.symm (e ▸ qt.symm) bd dt.symm)
    have pc' : c' ≠ p := fun e => n (Diagonal.unique h cs cc' (e ▸ ps.symm) cb bs.symm ▸ xc')
    have qd' : d' ≠ q := fun e => n (Diagonal.unique h dt dd' (e ▸ qt.symm) bd.symm bt.symm ▸ xd')
    have pd' : d' ≠ p := fun e => e1 (e ▸ ps)
    have qc' : c' ≠ q := fun e => e2 (e ▸ qt)
    have k := cube_count h n (S := {c,d,c',d',p,q}) (by
      intro z m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simpa) fun T m z zT => by
        obtain ⟨a1,a2,a3,a4,a5,a6⟩ := free T m z zT
        simp [a1,a2,a3,a4,a5,a6]
    rw [card_insert_of_notMem (by simp [cd,cc'.ne,cd',pc,qc]),
      card_insert_of_notMem (by simp [dc'.symm,dd'.ne,pd,qd]),
      card_insert_of_notMem (by simp [c'd',pc',qc']),card_insert_of_notMem (by simp [pd',qd']),
      card_insert_of_notMem (by simp [o]),card_singleton] at k
    have k' : (#(cubeSets G x b) : ℚ) ≤ 2 := by
      exact_mod_cast (show #(cubeSets G x b) ≤ 2 by omega)
    linarith only [k',pos]
  · rw [ite_eq_right z]
    linarith only [three,pos]

end Conway99.Correspondence
