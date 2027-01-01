module

public import Conway99.SkewPrisms

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x u y v r k p q g s a b e f i j : V}

local notation "A" => G.adjMatrix ℚ

lemma prism_lower (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    0 ≤ prismWalk G x u y v := by
  obtain ⟨r,ur,yr⟩ := Diagonal.triangle h w.2.2.2.1
  obtain ⟨q,vq,xq⟩ := Diagonal.triangle h w.2.2.2.2.2
  rw [prism_walk h w ur yr xq vq]
  exact adj_nonneg_rat _ _

lemma flat_prism (h : G.IsSRGWith 99 14 1 2) {w : Walk G}
    (f : Diagonal.directions G w.1.1 w.1.2.2.1 = 0) : walkPrism w = 0 := by
  obtain ⟨x,u,y,v,q,rfl⟩ := walk_cases w
  have d := directions_walk h q
  change Diagonal.directions G x y = 0 at f
  rw [f] at d
  have a := prism_lower h q
  have b := prism_lower h q.rev
  change prismWalk G x u y v = 0
  push_cast at d
  linarith only [d,a,b]

lemma prism_turns (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    walkPrism (Walk.step h w) = 0 ↔ walkPrism w = 0 := by
  constructor
  · intro a
    by_contra n
    exact prism_next h n a
  · intro a
    by_contra n
    rw [← reverse_prism h] at n
    have t := prism_next h n
    rw [Walk.reverse_step,reverse_prism h] at t
    exact t a

lemma rung_form (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (t : runged (Walk.of w))
    (xe : G.Adj x e) (ue : G.Adj u e) (vf : G.Adj v f) (yf : G.Adj y f) : G.Adj e f := by
  have d := directions_walk h w
  have o : Diagonal.directions G x y = 1 := t.1
  have z : prismWalk G x u y v = 0 := t.2
  rw [o,z,prism_walk h w.rev vf yf xe ue] at d
  by_contra n
  simp [n] at d

lemma ahead_prisms (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (t : runged w) (a : ahead h w)
    (t1 : runged (Walk.step h w)) (t2 : runged (Walk.step h (Walk.step h w))) : False := by
  obtain ⟨x,u,y,v,c,rfl⟩ := walk_cases w
  obtain ⟨r,k,p,ur,yr,m,l,e1,e2⟩ := two_steps h c
  have xp := ring_apart h c ur yr m l t.2
  obtain ⟨a,xa,va,ap⟩ := a
  rw [e2] at ap t2
  rw [e1] at t1
  change G.Adj x a at xa
  change G.Adj v a at va
  change G.Adj a p at ap
  obtain ⟨e,xe,ue⟩ := Diagonal.triangle h c.2.2.1
  obtain ⟨f,vf,yf⟩ := Diagonal.triangle h c.2.2.2.2.1.symm
  obtain ⟨i,ki,ri⟩ := Diagonal.triangle h m.2.2.2.2.1.symm
  obtain ⟨j,pj,uj⟩ := Diagonal.triangle h l.2.2.2.2.1.symm
  exact skew_prisms h c ur yr m l xp xa va ap xe ue vf yf ki ri pj uj
    (rung_form h c t xe ue vf yf) (rung_form h m t1 vf yf ki ri) (rung_form h l t2 ki ri pj uj)

lemma ahead_full (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (t : runged w) (a : ahead h w)
    (a' : ahead h (Walk.reverse w)) (t1 : runged (Walk.step h w)) (b : ahead h (Walk.step h w))
    (b' : ahead h (Walk.reverse (Walk.step h w))) : False := by
  obtain ⟨x,u,y,v,c,rfl⟩ := walk_cases w
  obtain ⟨r,k,p,ur,yr,m,l,e1,e2⟩ := two_steps h c
  rw [e1] at t1 b b'
  obtain ⟨r1,k1,q,yr1,rr1,m1,n,f1,f2⟩ := two_steps h m
  have i1 : r1 = u := Diagonal.unique h yr yr1 rr1 c.2.2.2.1.symm ur.symm
  subst i1
  have i2 : k1 = p := fourth_unique h l m1
  subst i2
  have c' : circuit G v y r1 x := c.rot.rot.rot.rev
  obtain ⟨r2,g,s,yr2,ur2,c1,d,g1,g2⟩ := two_steps h c'
  have i3 : r2 = r := Diagonal.unique h c.2.2.2.1 ur2 yr2 ur yr
  subst i3
  have m' : circuit G k r2 y v := m.rot.rot.rot.rev
  obtain ⟨r3,k3,g3,ry3,yy3,m2,c2,h1,h2⟩ := two_steps h m'
  have i4 : r3 = r1 := Diagonal.unique h yr yy3 ry3 c.2.2.2.1.symm ur.symm
  subst i4
  have i5 : k3 = x := fourth_unique h c' m2
  subst i5
  have i6 : g3 = g := fourth_unique h c1 c2
  subst i6
  have w0 : walkPrism (Walk.of c') = 0 := (reverse_prism h (Walk.of c)).trans t.2
  have m0 : walkPrism (Walk.of m') = 0 := (reverse_prism h (Walk.of m)).trans t1.2
  have xp := ring_apart h c ur yr m l t.2
  have vq := ring_apart h m yr1 rr1 l n t1.2
  have vs := ring_apart h c' yr ur c1 d w0
  have kg := ring_apart h m' ry3 yy3 c' c1 m0
  obtain ⟨a,xa,va,ap⟩ := a
  obtain ⟨a2,va2,xa2,as⟩ := a'
  obtain ⟨b,vb,kb,bq⟩ := b
  obtain ⟨b2,kb2,vb2,bg⟩ := b'
  rw [e2] at ap
  rw [f2] at bq
  have g2' : Walk.step h (Walk.step h (Walk.reverse (Walk.of c))) = Walk.of d := g2
  have h2' : Walk.step h (Walk.step h (Walk.reverse (Walk.of m))) = Walk.of c2 := h2
  rw [g2'] at as
  rw [h2'] at bg
  change G.Adj k3 a at xa
  change G.Adj v a at va
  change G.Adj a k1 at ap
  change G.Adj v a2 at va2
  change G.Adj k3 a2 at xa2
  change G.Adj a2 s at as
  change G.Adj v b at vb
  change G.Adj k b at kb
  change G.Adj b q at bq
  change G.Adj k b2 at kb2
  change G.Adj v b2 at vb2
  change G.Adj b2 g3 at bg
  have j1 : a2 = a := Diagonal.unique h c.2.2.2.2.2 va2 xa2 va xa
  have j2 : b2 = b := Diagonal.unique h m.2.2.2.2.2 kb2 vb2 kb vb
  subst j1 j2
  obtain ⟨e,xe,ue⟩ := Diagonal.triangle h c.2.2.1
  obtain ⟨f,vf,yf⟩ := Diagonal.triangle h c.2.2.2.2.1.symm
  obtain ⟨i,ki,ri⟩ := Diagonal.triangle h m.2.2.2.2.1.symm
  exact full_pair h c ur yr m l n c1 d xp vq vs kg xa va ap as vb kb bq bg xe ue vf yf ki ri
    (rung_form h c t xe ue vf yf) (rung_form h m t1 vf yf ki ri)

end Conway99.Correspondence
