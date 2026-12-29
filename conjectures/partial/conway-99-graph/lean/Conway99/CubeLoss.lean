module

public import Conway99.TipPairs

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs prism_count)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b e f k p q r s t : V} {X Y W : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "N" => _root_.SimpleGraph.neighborFinset G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma apex_sum (h : G.IsSRGWith 99 14 1 2) (e : G.Adj u y) (a : G.Adj u r) (b : G.Adj y r)
    (g : V → ℚ) : (∑ i, A i u * A i y * g i) = g r := by
  rw [sum_eq_single r]
  · simp [a.symm,b.symm]
  · intro i _ n
    have m : ¬ (G.Adj i u ∧ G.Adj i y) := fun m =>
      n (Diagonal.unique h e m.1.symm m.2.symm a b)
    have z : A i u * A i y = 0 := by
      rw [_root_.SimpleGraph.adjMatrix_apply,_root_.SimpleGraph.adjMatrix_apply]
      by_cases c : G.Adj i u
      · rw [ite_eq_right fun d => m ⟨c,d⟩,mul_zero]
      · rw [ite_eq_right c,zero_mul]
    rw [z,zero_mul]
  · simp

def prismWalk (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u y v : V) : ℚ :=
  ∑ r, G.adjMatrix ℚ r u * G.adjMatrix ℚ r y *
    ∑ p, G.adjMatrix ℚ p x * G.adjMatrix ℚ p v * G.adjMatrix ℚ p r

def cornerWalk (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u y v : V) : ℚ :=
  ∑ r, G.adjMatrix ℚ r u * G.adjMatrix ℚ r y * ∑ s, G.adjMatrix ℚ s v * G.adjMatrix ℚ s y *
    ∑ a ∈ G.neighborFinset x, G.adjMatrix ℚ r a * G.adjMatrix ℚ s a

lemma prism_walk (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v)
    (ur : G.Adj u r) (yr : G.Adj y r) (xq : G.Adj x q) (vq : G.Adj v q) :
    prismWalk G x u y v = A q r := by
  rw [prismWalk,apex_sum h w.2.2.2.1 ur yr,apex_sum h w.2.2.2.2.2.symm xq vq]

lemma prism_step (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (l : circuit G v y r k)
    (s : G.Adj u r) (m : prismWalk G x u y v ≠ 0) :
    tipWalk G x u y v ≤ 1 ∧ tipWalk G v y r k ≤ 1 := by
  have uy := w.2.2.2.1
  have xu := w.2.2.1
  have yv := w.2.2.2.2.1
  have vx := w.2.2.2.2.2
  have yr := l.2.2.2.1
  have rk := l.2.2.2.2.1
  have kv := l.2.2.2.2.2
  obtain ⟨q,vq,xq⟩ := Diagonal.triangle h vx
  rw [prism_walk h w s yr xq vq,_root_.SimpleGraph.adjMatrix_apply] at m
  have qr : G.Adj q r := by
    by_contra n
    exact m (ite_eq_right n)
  have qk : q = k := by
    have c : q ∈ Diagonal.common G v r := Diagonal.mem_common.mpr ⟨vq,qr.symm⟩
    rw [l.parents h,mem_insert,mem_singleton] at c
    exact c.resolve_left fun e => w.missing h (e ▸ xq)
  subst q
  constructor
  · refine tip_single (c := u) (d := r) (s := y) fun p i j pi ij pj px iy iu jv => ?_
    have ir : i = r := Diagonal.unique h uy iu.symm iy.symm s yr
    subst i
    by_cases e : p = u
    · subst p
      exact ⟨rfl,rfl,Diagonal.unique h s pj ij uy yr.symm⟩
    have jc : j ∈ Diagonal.common G v r := Diagonal.mem_common.mpr ⟨jv.symm,ij⟩
    rw [l.parents h,mem_insert,mem_singleton] at jc
    rcases jc with rfl|rfl
    · exact (e (Diagonal.unique h yr pj.symm pi.symm uy.symm s.symm)).elim
    · have pv : p = v := Diagonal.unique h xq px.symm pj.symm vx.symm kv
      exact (l.missing h (pv ▸ pi)).elim
  · refine tip_single (c := y) (d := u) (s := r) fun p i j pi ij pj pv ir iy jk => ?_
    have iu : i = u := Diagonal.unique h yr iy.symm ir.symm uy.symm s.symm
    subst i
    have pc : p ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨pi.symm,pv.symm⟩
    rw [w.rot.parents h,mem_insert,mem_singleton] at pc
    rcases pc with rfl|rfl
    · exact ⟨rfl,rfl,Diagonal.unique h uy ij pj s yr⟩
    · have jv : j = v := Diagonal.unique h xq pj jk.symm vx.symm kv
      exact (w.rot.missing h (jv ▸ ij)).elim

lemma prism_back (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (l : circuit G v y r k)
    (s : G.Adj u r) (m : prismWalk G v y r k ≠ 0) :
    tipWalk G x u y v ≤ 1 ∧ tipWalk G v y r k ≤ 1 := by
  have uy := w.2.2.2.1
  have xu := w.2.2.1
  have yv := w.2.2.2.2.1
  have vx := w.2.2.2.2.2
  have yr := l.2.2.2.1
  have rk := l.2.2.2.2.1
  have kv := l.2.2.2.2.2
  obtain ⟨q,kq,vq⟩ := Diagonal.triangle h kv
  rw [prism_walk h l uy.symm s.symm vq kq,_root_.SimpleGraph.adjMatrix_apply] at m
  have qu : G.Adj q u := by
    by_contra n
    exact m (ite_eq_right n)
  have xk : G.Adj x k := by
    have c : q ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨qu.symm,vq⟩
    rw [w.rot.parents h,mem_insert,mem_singleton] at c
    rcases c with rfl|rfl
    · exact (l.rot.missing h kq.symm).elim
    · exact kq.symm
  constructor
  · refine tip_single (c := u) (d := r) (s := y) fun p i j pi ij pj px iy iu jv => ?_
    have ir : i = r := Diagonal.unique h uy iu.symm iy.symm s yr
    subst i
    by_cases e : p = u
    · subst p
      exact ⟨rfl,rfl,Diagonal.unique h s pj ij uy yr.symm⟩
    have jc : j ∈ Diagonal.common G v r := Diagonal.mem_common.mpr ⟨jv.symm,ij⟩
    rw [l.parents h,mem_insert,mem_singleton] at jc
    rcases jc with rfl|rfl
    · exact (e (Diagonal.unique h yr pj.symm pi.symm uy.symm s.symm)).elim
    · have pv : p = v := Diagonal.unique h xk px.symm pj.symm vx.symm kv
      exact (l.missing h (pv ▸ pi)).elim
  · refine tip_single (c := y) (d := u) (s := r) fun p i j pi ij pj pv ir iy jk => ?_
    have iu : i = u := Diagonal.unique h yr iy.symm ir.symm uy.symm s.symm
    subst i
    have pc : p ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨pi.symm,pv.symm⟩
    rw [w.rot.parents h,mem_insert,mem_singleton] at pc
    rcases pc with rfl|rfl
    · exact ⟨rfl,rfl,Diagonal.unique h uy ij pj s yr⟩
    · have jv : j = v := Diagonal.unique h xk pj jk.symm vx.symm kv
      exact (w.rot.missing h (jv ▸ ij)).elim

lemma prism_le (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    prismWalk G x u y v ≤ 1 := by
  obtain ⟨r,ur,yr⟩ := Diagonal.triangle h w.2.2.2.1
  obtain ⟨q,vq,xq⟩ := Diagonal.triangle h w.2.2.2.2.2
  rw [prism_walk h w ur yr xq vq,_root_.SimpleGraph.adjMatrix_apply]
  split <;> norm_num

lemma tip_prism (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (l : circuit G v y r k)
    (s : G.Adj u r) : tipWalk G x u y v + tipWalk G v y r k ≤
      3 + (-1/2 * prismWalk G x u y v + -1/2 * prismWalk G v y r k) := by
  have a := prism_le h w
  have b := prism_le h l
  by_cases m : prismWalk G x u y v = 0
  · by_cases n : prismWalk G v y r k = 0
    · rw [m,n]
      linarith only [tip_pair h w l s]
    · obtain ⟨c,d⟩ := prism_back h w l s n
      linarith only [a,b,c,d]
  · obtain ⟨c,d⟩ := prism_step h w l s m
    linarith only [a,b,c,d]

lemma directions_walk (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    (Diagonal.directions G x y : ℚ) = prismWalk G x u y v + prismWalk G x v y u := by
  have third {x u y v : V} (w : circuit G x u y v) : ∃ p q, G.Adj u p ∧ G.Adj x p ∧ G.Adj v q ∧
      G.Adj x q ∧ p ≠ q ∧ Diagonal.tips G x y = {p,q} := by
    obtain ⟨p,up,xp⟩ := Diagonal.triangle h w.2.2.1.symm
    obtain ⟨q,vq,xq⟩ := Diagonal.triangle h w.2.2.2.2.2
    refine ⟨p,q,up,xp,vq,xq,fun e => ?_,?_⟩
    · subst q
      exact w.2.1 (Diagonal.unique h xp w.2.2.1 up.symm w.2.2.2.2.2.symm vq.symm)
    ext i
    rw [Diagonal.mem_tips,mem_insert,mem_singleton]
    constructor
    · rintro ⟨xi,j,m,ij⟩
      rw [w.parents h,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact Or.inl (Diagonal.unique h w.2.2.1 xi ij.symm xp up)
      · exact Or.inr (Diagonal.unique h w.2.2.2.2.2.symm xi ij.symm xq vq)
    · have cu : u ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨w.2.2.1,w.2.2.2.1.symm⟩
      have cv : v ∈ Diagonal.common G x y := Diagonal.mem_common.mpr
        ⟨w.2.2.2.2.2.symm,w.2.2.2.2.1⟩
      rintro (rfl|rfl)
      · exact ⟨xp,u,cu,up.symm⟩
      · exact ⟨xq,v,cv,vq.symm⟩
  obtain ⟨p,q,up,xp,vq,xq,pq,tx⟩ := third w
  have w' : circuit G y u x v :=
    ⟨w.1.symm,w.2.1,w.2.2.2.1.symm,w.2.2.1.symm,w.2.2.2.2.2.symm,w.2.2.2.2.1.symm⟩
  obtain ⟨r,s,ur,yr,vs,ys,rs,ty⟩ := third w'
  have total : (Diagonal.directions G x y : ℚ) = A p r + A p s + (A q r + A q s) := by
    rw [Diagonal.directions,Rigidity.mass,tx,ty,sum_pair pq]
    simp only [Rigidity.hit,sum_pair rs]
    simp [Rigidity.edge]
  have a : A p r = 0 := by
    rw [_root_.SimpleGraph.adjMatrix_apply]
    refine ite_eq_right fun e => w.missing h ?_
    exact Diagonal.unique h up w.2.2.1.symm xp.symm ur e ▸ yr.symm
  have b : A q s = 0 := by
    rw [_root_.SimpleGraph.adjMatrix_apply]
    refine ite_eq_right fun e => w.missing h ?_
    exact Diagonal.unique h vq w.2.2.2.2.2 xq.symm vs e ▸ ys.symm
  rw [total,a,b,prism_walk h w ur yr xq vq,prism_walk h w.rev vs ys xp up]
  ring

lemma prism_around (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (prismWalk G) = 12 * ((prismPairs G).card : ℚ) := by
  have p : (∑ x, ∑ y ∈ Diagonal.across G x, (Diagonal.directions G x y : ℚ)) =
      12 * ((prismPairs G).card : ℚ) := by exact_mod_cast prism_count h
  have d := around_diagonal h fun x y => (Diagonal.directions G x y : ℚ)
  have e : aroundSum G (fun x _ y _ => (Diagonal.directions G x y : ℚ)) =
      aroundSum G (fun x u y v => prismWalk G x u y v + prismWalk G x v y u) :=
    le_antisymm (around_mono fun x u y v w => (directions_walk h w).le)
      (around_mono fun x u y v w => (directions_walk h w).ge)
  rw [around_add,around_rev (prismWalk G),d,p] at e
  linarith only [e]

theorem tip_prism_total (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (tipWalk G) ≤ 24948 - 6 * ((prismPairs G).card : ℚ) := by
  have a := around_right h (tipWalk G)
  have b := around_left h (tipWalk G)
  have c := around_right h (fun x u y v => 3 * 1 + -1/2 * prismWalk G x u y v)
  have e := around_left h (fun x u y v => -1/2 * prismWalk G x u y v)
  have s : aroundSum G (tipWalk G) + aroundSum G (tipWalk G) ≤
      aroundSum G (fun x u y v => 3 * 1 + -1/2 * prismWalk G x u y v) +
        aroundSum G (fun x u y v => -1/2 * prismWalk G x u y v) := by
    nth_rewrite 1 [a]
    rw [b,c,e,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    split
    · next w => linarith only [tip_prism h w.1 w.2.1 w.2.2]
    · norm_num
  rw [around_add,around_scale 3 fun _ _ _ _ => 1,around_scale (-1/2) (prismWalk G),
    around_count h,prism_around h] at s
  linarith only [s]

lemma corner_tip (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (l : circuit G v y r k)
    (s : G.Adj u r) : cornerWalk G v y u x ≤ tipWalk G v y r k + -1 * 1 := by
  have uy := w.2.2.2.1
  have xu := w.2.2.1
  have vx := w.2.2.2.2.2
  have yr := l.2.2.2.1
  have rk := l.2.2.2.2.1
  have kv := l.2.2.2.2.2
  obtain ⟨q,xq,uq⟩ := Diagonal.triangle h xu
  have corner : cornerWalk G v y u x = A q k := by
    rw [cornerWalk,apex_sum h uy.symm yr s,apex_sum h xu xq uq]
    have t (a : V) (m : a ∈ N v) : A r a * A q a = if a = k then A q k else 0 := by
      by_cases c : G.Adj r a
      · have o : a ∈ Diagonal.common G v r := Diagonal.mem_common.mpr ⟨by simpa using m,c⟩
        rw [l.parents h,mem_insert,mem_singleton] at o
        rcases o with rfl|rfl
        · have n : ¬ G.Adj q a := fun e =>
            w.1 (Diagonal.unique h uq xu.symm xq.symm uy e)
          have ne : a ≠ k := l.2.1
          rw [ite_eq_right ne,show A q a = 0 by simp [n],mul_zero]
        · rw [ite_eq_left rfl,show A r a = 1 by simp [c],one_mul]
      · have ne : a ≠ k := fun e => c (e ▸ rk)
        rw [ite_eq_right ne,show A r a = 0 by simp [c],zero_mul]
    rw [sum_congr rfl t,sum_ite_eq',ite_eq_left (by simpa using kv.symm)]
  let f (p i j : V) : ℚ := A p i * A i j * A p j * (edgeWalk G v r p i * edgeWalk G y k i j)
  have n (p i j : V) : 0 ≤ f p i j := mul_nonneg (mul_nonneg (mul_nonneg (adj_nonneg_rat _ _)
    (adj_nonneg_rat _ _)) (adj_nonneg_rat _ _)) (mul_nonneg (walk_nonneg _ _ _ _) (walk_nonneg _ _ _ _))
  have g (p i j : V) : f p i j ≤ ∑ i, ∑ j, f p i j :=
    (single_le_sum (fun j _ => n p i j) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, f p i j) (fun i _ => sum_nonneg fun j _ => n p i j)
        (mem_univ i))
  have yx : y ≠ x := w.1.symm
  have two : f y u r + f x u q ≤ tipWalk G v y r k := by
    calc
      _ ≤ (∑ i, ∑ j, f y i j) + ∑ i, ∑ j, f x i j := add_le_add (g y u r) (g x u q)
      _ = ∑ p ∈ {y,x}, ∑ i, ∑ j, f p i j :=
        (sum_pair (f := fun p => ∑ i, ∑ j, f p i j) yx).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ =>
        sum_nonneg fun i _ => sum_nonneg fun j _ => n p i j
  have one : f y u r = 1 := by
    simp [f,edgeWalk,uy,uy.symm,s,yr,w.2.2.2.2.1,rk]
  have last : f x u q = A q k := by
    simp [f,edgeWalk,xu,uq,xq,vx.symm,s,uy]
  rw [corner]
  linarith only [two,one,last]

theorem corner_total_walk (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (cornerWalk G) ≤ 8316 - 6 * ((prismPairs G).card : ℚ) := by
  have a := around_right h (fun x u y v => cornerWalk G v y u x)
  have b := around_left h (fun x u y v => tipWalk G x u y v + -1 * 1)
  have c : aroundSum G (fun x u y v => cornerWalk G v y u x) ≤
      aroundSum G (fun x u y v => tipWalk G x u y v + -1 * 1) := by
    rw [a,b]
    refine sum_le_sum fun q _ => ?_
    split
    · next w => exact corner_tip h w.1 w.2.1 w.2.2
    · exact le_rfl
  have r1 := around_rot (G := G) fun x u y v => cornerWalk G x v y u
  have r2 := around_rot (G := G) fun x u y v => cornerWalk G u x v y
  have r3 := around_rot (G := G) fun x u y v => cornerWalk G y u x v
  have r4 := around_rev (G := G) (cornerWalk G)
  rw [around_add,around_scale (-1) fun _ _ _ _ => 1,around_count h] at c
  linarith only [c,r1,r2,r3,r4,tip_prism_total h]

lemma match_blocked (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v)
    (ur : G.Adj u r) (yr : G.Adj y r) (m : G.Adj x a) (i : a ≠ u) (ra : G.Adj r a) :
    (∑ b ∈ N y, squareMatches G u v a b) ≤ 2 - A v a := by
  have au : ¬ G.Adj a u := fun e =>
    w.missing h (Diagonal.unique h ur e.symm ra w.2.2.2.1 yr.symm ▸ m)
  have xr : x ≠ r := fun e => w.missing h (e ▸ yr.symm)
  have c : Diagonal.common G a u = {x,r} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (Diagonal.mem_common.mpr ⟨m.symm,w.2.2.1.symm⟩)
        (singleton_subset_iff.mpr (Diagonal.mem_common.mpr ⟨ra.symm,ur⟩))
    · rw [Diagonal.card_common,h.of_not_adj i au,card_pair xr]
  have z (j : V) (e : j ∈ Diagonal.common G a v) (n : j ≠ x) : matchEnd G a y r j = 0 := by
    refine sum_eq_zero fun b s => ite_eq_right fun l => ?_
    have yb : G.Adj y b := by simpa using s
    have bu : b = u := Diagonal.unique h yr yb l.2.2.2.1 w.2.2.2.1.symm ur.symm
    subst b
    have o : j ∈ Diagonal.common G u v := Diagonal.mem_common.mpr
      ⟨l.2.2.2.2.1,(Diagonal.mem_common.mp e).2⟩
    rw [w.rot.parents h,mem_insert,mem_singleton] at o
    rcases o with rfl|rfl
    · exact i (Diagonal.unique h yr l.2.2.2.2.2 ra w.2.2.2.1.symm ur.symm)
    · exact n rfl
  have o (j : V) (e : j ∈ Diagonal.common G a v) :
      matchEnd G a y x j + matchEnd G a y r j ≤ 1 := by
    by_cases n : j = x
    · subst j
      rw [match_same,zero_add]
      exact match_single h _ _ _ _
    · rw [z j e n,add_zero]
      exact match_single h _ _ _ _
  have count : (#(Diagonal.common G a v) : ℚ) ≤ 2 - A v a := by
    rw [Diagonal.card_common,_root_.SimpleGraph.adjMatrix_apply]
    by_cases p : G.Adj a v
    · rw [ite_eq_left p.symm,h.of_adj _ _ p]; norm_num
    · have ne : a ≠ v := fun e => by
        subst a
        exact w.2.1 (Diagonal.unique h yr w.2.2.2.1.symm ur.symm w.2.2.2.2.1 ra)
      rw [ite_eq_right (fun k => p k.symm),h.of_not_adj ne p]; norm_num
  rw [match_count,c,sum_pair xr,← sum_add_distrib]
  refine (sum_le_sum o).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact count

theorem square_blocked (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    (∑ a ∈ N x, ∑ b ∈ N y, squareMatches G u v a b) ≤
      56 + (prismWalk G x u y v + prismWalk G x v y u) + cornerWalk G x u y v := by
  have xu := w.2.2.1
  have uy := w.2.2.2.1
  have yv := w.2.2.2.2.1
  have vx := w.2.2.2.2.2
  obtain ⟨r,ur,yr⟩ := Diagonal.triangle h uy
  obtain ⟨s,vs,ys⟩ := Diagonal.triangle h yv.symm
  obtain ⟨p,up,xp⟩ := Diagonal.triangle h xu.symm
  obtain ⟨q,vq,xq⟩ := Diagonal.triangle h vx
  have rv : ¬ G.Adj r v := fun e => w.2.1 (Diagonal.unique h yr uy.symm ur.symm yv e)
  have su : ¬ G.Adj s u := fun e => w.2.1 (Diagonal.unique h ys uy.symm e yv vs.symm)
  have uv : ¬ G.Adj u v := w.rot.missing h
  have o (i j : V) : A i j = 0 ∨ G.Adj i j ∧ A i j = 1 := by
    rw [_root_.SimpleGraph.adjMatrix_apply]
    by_cases a : G.Adj i j
    · exact Or.inr ⟨a,ite_eq_left a⟩
    · exact Or.inl (ite_eq_right a)
  have t (a : V) (m : a ∈ N x) : (∑ b ∈ N y, squareMatches G u v a b) ≤
      3 - 2 * A u a - 2 * A v a + (if a = u then 11 else 0) + (if a = v then 11 else 0) -
        A r a - A s a + A r a * A v a + A s a * A u a + A r a * A s a := by
    have xa : G.Adj x a := by simpa using m
    by_cases i : a = u
    · subst a
      rw [ite_eq_left rfl,ite_eq_right w.2.1,show A u u = 0 by simp,
        show A v u = 0 by
          have n : ¬ G.Adj v u := fun e => uv e.symm
          simp [n],show A r u = 1 by simp [ur.symm],
        show A s u = 0 by simp [su]]
      linarith only [match_exceptional h w]
    by_cases j : a = v
    · subst a
      have z := match_exceptional h w.rev
      simp_rw [matches_rev u v] at z
      rw [ite_eq_right i,ite_eq_left rfl,show A v v = 0 by simp,show A u v = 0 by simp [uv],
        show A r v = 0 by simp [rv],show A s v = 1 by simp [vs.symm]]
      linarith only [z]
    rw [ite_eq_right i,ite_eq_right j]
    rcases o r a with c|⟨c,c'⟩
    · rcases o s a with e|⟨e,e'⟩
      · rw [c,e]
        linarith only [match_ordinary h w xa i j]
      · have z := match_blocked h w.rev vs ys xa j e
        simp_rw [matches_rev u v] at z
        have va : A v a = 0 := by
          rcases o v a with g|⟨g,-⟩
          · exact g
          · exact (w.missing h (Diagonal.unique h vs g e.symm.symm yv.symm ys.symm ▸ xa)).elim
        rw [c,e',va]
        linarith only [z]
    · have z := match_blocked h w ur yr xa i c
      have ua : A u a = 0 := by
        rcases o u a with g|⟨g,-⟩
        · exact g
        · exact (w.missing h (Diagonal.unique h ur g c uy yr.symm ▸ xa)).elim
      rw [c',ua]
      linarith only [z]
  have two {i : V} (n : x ≠ i) (m : ¬ G.Adj x i) : (∑ a ∈ N x, A i a) = 2 := by
    simp only [_root_.SimpleGraph.adjMatrix_apply,sum_boole]
    have c : (N x).filter (G.Adj i) = Diagonal.common G x i := by ext; simp
    rw [c,Diagonal.card_common,h.of_not_adj n m]
    norm_num
  have xr : x ≠ r := fun e => w.missing h (e ▸ yr.symm)
  have xs : x ≠ s := fun e => w.missing h (e ▸ ys.symm)
  have nxr : ¬ G.Adj x r := fun e =>
    w.1 (Diagonal.unique h ur xu.symm e.symm uy yr.symm)
  have nxs : ¬ G.Adj x s := fun e =>
    w.1 (Diagonal.unique h vs vx e.symm yv.symm ys.symm)
  have single {i j k : V} (e : G.Adj x i) (g : G.Adj x k) (b : G.Adj i k) :
      (∑ a ∈ N x, A j a * A i a) = A k j := by
    have f (a : V) (m : a ∈ N x) : A j a * A i a = if a = k then A k j else 0 := by
      by_cases c : a = k
      · subst a
        rw [ite_eq_left rfl,show A i k = 1 by simp [b],mul_one,adj_flip_rat]
      · have n : ¬ G.Adj i a := fun l =>
          c (Diagonal.unique h e (by simpa using m) l g b)
        rw [ite_eq_right c,show A i a = 0 by simp [n],mul_zero]
    rw [sum_congr rfl f,sum_ite_eq',ite_eq_left (by simpa using g)]
  have corner : cornerWalk G x u y v = ∑ a ∈ N x, A r a * A s a := by
    rw [cornerWalk,apex_sum h uy ur yr,apex_sum h yv.symm vs ys]
  apply (sum_le_sum t).trans
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,common_sum h xu,common_sum h vx.symm,
    two xr nxr,two xs nxs,single vx.symm xq vq,single xu xp up,← corner,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,sum_ite_eq',
    _root_.SimpleGraph.mem_neighborFinset,xu,vx.symm,↓reduceIte]
  rw [prism_walk h w ur yr xq vq,prism_walk h w.rev vs ys xp up,nsmul_eq_mul]
  norm_num
  linarith only

theorem square_moment (h : G.IsSRGWith 99 14 1 2) :
    tr (doubleMove G ∘ₗ doubleMove G) ≤ 925155/4 + 33/8 * ((prismPairs G).card : ℚ) := by
  let g (x y : V) : ℚ := (A * P (A * P (Matrix.single x y 1) * A) * A) x y
  have c : aroundSum G (fun x _ y _ => 8 * g x y) ≤ aroundSum G (fun x u y v =>
      226 * 1 + (prismWalk G x u y v + prismWalk G x v y u) + cornerWalk G x u y v +
        -1 * (cornerLoss G x y + turnedLoss G x y)) := by
    refine around_mono fun x u y v w => ?_
    have e := matched_split h w
    rw [← impulse_projection h w,Matrix.mul_smul,Matrix.smul_mul,map_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] at e
    simp only [g]
    linarith only [e,square_blocked h w]
  have k := around_diagonal h fun x y => g x y
  have l := around_diagonal h fun x y => cornerLoss G x y + turnedLoss G x y
  have s : tr (doubleMove G ∘ₗ doubleMove G) = ∑ x, ∑ y ∈ Diagonal.across G x, g x y :=
    double_square_trace h
  simp only [sum_add_distrib] at l
  rw [loss_swap] at l
  rw [around_scale 8 fun x _ y _ => g x y,k,around_add,around_add,around_add,around_add,
    around_scale 226 fun _ _ _ _ => 1,around_rev (prismWalk G),
    around_scale (-1) fun x _ y _ => cornerLoss G x y + turnedLoss G x y,l,around_count h,
    prism_around h,← s] at c
  linarith only [c,corner_sum h,corner_total_walk h]

lemma thin_cubes (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ 34694 - 3 * ((prismPairs G).card : ℚ) := by
  have a := trim_split h (sandwich G ∘ₗ P)
  linarith only [a,sandwich_tips h,tip_prism_total h,starPart_norm h]

theorem cube_upper (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 750 := by
  have t := edge_rank_test h (thin_cubes h) (f := 5) (g := 2) (l := 206) (t := 19/20)
    (by norm_num) (by norm_num) (by norm_num) (511/5)
  by_contra! e
  have k : (751 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  linarith only [t,k,p,square_moment h,layer_trace h,thin_opposite h]

end Conway99.Correspondence
