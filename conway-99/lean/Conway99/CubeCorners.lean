module

public import Conway99.CappedSpindles

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y u v a b c d c' d' i j p q r s t z k g : V} {S T : Finset V}

local notation "A" => G.adjMatrix ℚ
local notation "Z" => doubleMove G
local notation "N" => _root_.SimpleGraph.neighborFinset G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma cube_corners (h : G.IsSRGWith 99 14 1 2) (w : circuit G x c b d) (cc' : G.Adj c c')
    (xc' : G.Adj x c') (dd' : G.Adj d d') (xd' : G.Adj x d') (cs : G.Adj c s) (bs : G.Adj b s)
    (dt : G.Adj d t) (bt : G.Adj b t) (nct : ¬ G.Adj c' t) (nds : ¬ G.Adj d' s)
    (three : 3 ≤ #(cubeSets G x b)) :
    (∃ z, G.Adj x z ∧ G.Adj z s ∧ G.Adj z t) ∧ ∃ i, G.Adj b i ∧ G.Adj i c' ∧ G.Adj i d' := by
  have n := w.missing h
  have ⟨xb,cd,xc,cb,bd,dx⟩ := w
  obtain ⟨z,xz,rest⟩ := cube_rest h w cc' xc' dd' xd' cs bs dt bt three
  have nxs : ¬ G.Adj x s := fun e => xb (Diagonal.unique h cs xc.symm e.symm cb bs.symm)
  have nxt : ¬ G.Adj x t := fun e => xb (Diagonal.unique h dt dx e.symm bd.symm bt.symm)
  have nsd : ¬ G.Adj s d := fun e => cd (Diagonal.unique h bs cb.symm cs.symm bd e)
  have ntc : ¬ G.Adj t c := fun e => cd (Diagonal.unique h bt cb.symm e bd dt.symm)
  have nsc : ¬ G.Adj s c' := fun e =>
    n ((Diagonal.unique h cc' cs e.symm xc.symm xc'.symm) ▸ bs.symm)
  have ntd : ¬ G.Adj t d' := fun e =>
    n ((Diagonal.unique h dd' dt e.symm dx xd'.symm) ▸ bt.symm)
  obtain ⟨sz,-⟩ := rest s c bs.symm cs.symm xc (by simp) nxs fun m mF mc => by
    simp only [mem_insert,mem_singleton] at mF
    rcases mF with rfl|rfl|rfl|rfl
    · exact (mc rfl).elim
    · exact nsd
    · exact nsc
    · exact fun e => nds e.symm
  obtain ⟨tz,-⟩ := rest t d bt.symm dt.symm dx.symm (by simp) nxt fun m mF md => by
    simp only [mem_insert,mem_singleton] at mF
    rcases mF with rfl|rfl|rfl|rfl
    · exact ntc
    · exact (md rfl).elim
    · exact fun e => nct e.symm
    · exact ntd
  refine ⟨⟨z,xz,sz.symm,tz.symm⟩,?_⟩
  have c'b : c' ≠ b := fun e => n (e ▸ xc')
  have ncb : ¬ G.Adj c' b := fun e => xb (Diagonal.unique h cc' xc.symm xc'.symm cb e)
  obtain ⟨i,q⟩ := fourth h c'b ncb cc'.symm cb
  have ic := q.2.2.2.2.2
  have bi := q.2.2.2.2.1
  have nci : c ≠ i := q.2.1
  refine ⟨i,bi,ic,?_⟩
  by_contra nid
  have nxi : ¬ G.Adj x i := fun e =>
    nci (Diagonal.unique h xc' xc cc'.symm e ic.symm)
  obtain ⟨iz,-⟩ := rest i c' bi.symm ic xc' (by simp) nxi fun m mF mc => by
    simp only [mem_insert,mem_singleton] at mF
    rcases mF with rfl|rfl|rfl|rfl
    · exact fun e => n ((Diagonal.unique h cc' e.symm ic.symm xc.symm xc'.symm) ▸ bi.symm)
    · exact fun e => nct ((Diagonal.unique h bd.symm e.symm bi dt bt) ▸ ic.symm)
    · exact (mc rfl).elim
    · exact nid
  have zb : z ≠ b := fun e => n (e ▸ xz)
  have st : s ≠ t := fun e => nsd (e ▸ dt.symm)
  have si : s ≠ i := fun e => nsc (e ▸ ic)
  have ti : t ≠ i := fun e => nct (e ▸ ic.symm)
  exact common_three h zb sz.symm bs tz.symm bt iz.symm bi st si ti

def capped (w : Walk G) : Prop :=
  ∃ r g k, Coincidence G r w.1.2.1 w.1.2.2.1 g k w.1.1 w.1.2.2.2 ∧ ∃ a e i,
    G.Adj w.1.1 a ∧ G.Adj w.1.2.1 a ∧ G.Adj w.1.1 e ∧ G.Adj g e ∧ G.Adj r i ∧ G.Adj i a ∧ G.Adj i e

open Classical in
noncomputable def capValue (w : Walk G) : ℚ := if capped w then 1 else 0

lemma cap_nonneg (w : Walk G) : 0 ≤ capValue w := by unfold capValue; split <;> norm_num

noncomputable def capSource (h : G.IsSRGWith 99 14 1 2) : Equiv.Perm (Walk G) :=
  (Walk.step h).symm.trans (Function.Involutive.toPerm Walk.reverse Walk.reverse_twice)

lemma capped_source (h : G.IsSRGWith 99 14 1 2) (w : circuit G x c b d)
    (o : Diagonal.directions G x b = 0) (three : 3 ≤ #(cubeSets G x b)) :
    capped (capSource h (Walk.of w)) := by
  have n := w.missing h
  have ⟨xb,cd,xc,cb,bd,dx⟩ := w
  obtain ⟨c',cc',xc'⟩ := Diagonal.triangle h xc.symm
  obtain ⟨d',dd',xd'⟩ := Diagonal.triangle h dx
  obtain ⟨s,cs,bs⟩ := Diagonal.triangle h cb
  obtain ⟨t,dt,bt⟩ := Diagonal.triangle h bd.symm
  have dw := directions_walk h w
  rw [o,prism_walk h w cs bs xd' dd',prism_walk h w.rev dt bt xc' cc'] at dw
  have g1 := adj_nonneg_rat (G := G) d' s
  have g2 := adj_nonneg_rat (G := G) c' t
  have nds : ¬ G.Adj d' s := fun e => by
    rw [show A d' s = 1 by simp [e]] at dw
    push_cast at dw
    linarith only [dw,g2]
  have nct : ¬ G.Adj c' t := fun e => by
    rw [show A c' t = 1 by simp [e]] at dw
    push_cast at dw
    linarith only [dw,g1]
  obtain ⟨⟨z,xz,zs,zt⟩,i,bi,ic,id⟩ := cube_corners h w cc' xc' dd' xd' cs bs dt bt nct nds three
  have co : Coincidence G b c s d t x z :=
    ⟨cb.symm,bs,bd,bt,cs,dt,xc,dx.symm,zs,zt,xz,cd⟩
  have m := co.walk h
  have e : Walk.step h (Walk.reverse (Walk.of m)) = Walk.of w :=
    Walk.step_of h (show circuit G z s c x from m.rot.rot.rot.rev) w bs.symm
  have f : capSource h (Walk.of w) = Walk.of m := by
    change Walk.reverse ((Walk.step h).symm (Walk.of w)) = _
    rw [← e,Equiv.symm_apply_apply]
    rfl
  rw [f]
  exact ⟨b,d,t,co,c',d',i,xc',cc',xd',dd',bi,ic,id⟩

lemma cube_capped (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    (#(cubeSets G x y) : ℚ) ≤ 2 + skewValue h (Walk.reverse (Walk.of w)) +
      skewValue h (Walk.reverse (Walk.of w.rev)) + capValue (capSource h (Walk.of w)) := by
  classical
  have n0 (w : Walk G) : 0 ≤ skewValue h w := by unfold skewValue; split <;> norm_num
  have a := n0 (Walk.reverse (Walk.of w))
  have b := n0 (Walk.reverse (Walk.of w.rev))
  have c := cap_nonneg (capSource h (Walk.of w))
  have e := Diagonal.direction_bounds h (Diagonal.mem_across.mpr ⟨w.1,w.missing h⟩)
  have o : Diagonal.directions G x y = 0 ∨ Diagonal.directions G x y = 1 ∨
      Diagonal.directions G x y = 2 := by omega
  have cap : #(cubeSets G x y) ≤ 3 := by
    obtain ⟨u',uu,xu⟩ := Diagonal.triangle h w.2.2.1.symm
    obtain ⟨v',vv,xv⟩ := Diagonal.triangle h w.2.2.2.2.2
    exact cube_three h w uu xu vv xv
  by_cases t : 3 ≤ #(cubeSets G x y)
  · have three : (#(cubeSets G x y) : ℚ) ≤ 3 := by exact_mod_cast cap
    rcases o with o|o|o
    · have k : capValue (capSource h (Walk.of w)) = 1 := by
        unfold capValue
        exact ite_eq_left (capped_source h w o t)
      linarith only [three,a,b,k]
    · have k := skew_three h w o t
      linarith only [three,k,c]
    · have k := cube_double h w o
      omega
  · have l : (#(cubeSets G x y) : ℚ) ≤ 2 := by exact_mod_cast (show _ ≤ 2 by omega)
    linarith only [l,a,b,c]

end Conway99.Correspondence
