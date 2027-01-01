module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma line_neighbor_sum (G : _root_.SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    (∑ i, (G.neighborFinset i ∩ S).card) = ∑ i ∈ S, G.degree i := by
  have count (i : α) : (G.neighborFinset i ∩ S).card =
      ∑ j ∈ S, if G.Adj j i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id,inter_comm]
    congr 1
    ext j
    simp [G.adj_comm]
  simp_rw [count]
  rw [sum_comm]
  simp only [sum_boole,Nat.cast_id,← _root_.SimpleGraph.neighborFinset_eq_filter,
    _root_.SimpleGraph.card_neighborFinset_eq_degree]

private lemma line_cubic_edge [Nonempty α] (G : _root_.SimpleGraph α) [DecidableRel G.Adj]
    (d : ∀ i, G.degree i ≤ 3) (lo : 2 * Fintype.card α ≤ 7 + G.edgeFinset.card)
    (hmin : ∀ i, 2 ≤ G.degree i)
    (hpair : ∀ i j, G.Adj i j → G.degree i = 2 → G.degree j = 2 → False)
    (quad : ∀ i j k l, i ≠ j → G.Adj i k → G.Adj j k → G.Adj i l → G.Adj j l → k = l) :
    ∃ x y, G.Adj x y ∧ G.degree x = 3 ∧ G.degree y = 3 := by
  by_contra! no
  let C := univ.filter (fun i => G.degree i = 3)
  have cubic (i : α) : i ∈ C ↔ G.degree i = 3 := by simp [C]
  have two (i : α) (m : i ∉ C) : G.degree i = 2 := by
    have := mt (cubic i).mpr m
    have := hmin i
    have := d i
    omega
  have other {i j : α} (e : G.Adj i j) (m : i ∉ C) : j ∈ C := by
    by_contra n
    exact hpair i j e (two _ m) (two _ n)
  have apart {i j : α} (e : G.Adj i j) (m : i ∈ C) : j ∉ C :=
    fun n => no i j e ((cubic _).mp m) ((cubic _).mp n)
  have count : (∑ i ∈ C, G.degree i) = C.card * 3 :=
    sum_const_nat fun i hi => (cubic _).mp hi
  have comp : (∑ i ∈ Cᶜ, G.degree i) = Cᶜ.card * 2 :=
    sum_const_nat fun i hi => two _ (mem_compl.mp hi)
  have cross := line_neighbor_sum G C
  rw [← sum_add_sum_compl C] at cross
  have left : (∑ i ∈ C, (G.neighborFinset i ∩ C).card) = 0 := by
    refine sum_eq_zero fun i m => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j h => ?_)
    exact apart ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1) m (mem_inter.mp h).2
  have right : (∑ i ∈ Cᶜ, (G.neighborFinset i ∩ C).card) = ∑ i ∈ Cᶜ, G.degree i := by
    apply sum_congr rfl
    intro i hi
    have incl : G.neighborFinset i ⊆ C :=
      fun j m => other ((G.mem_neighborFinset _ _).mp m) (mem_compl.mp hi)
    rw [inter_eq_left.mpr incl,G.card_neighborFinset_eq_degree]
  rw [left,right,comp,count] at cross
  have total := sum_add_sum_compl C (fun i => G.degree i)
  rw [count,comp,G.sum_degrees_eq_twice_card_edges] at total
  have sizes := card_add_card_compl C
  have cap : C.card ≤ 3 := by omega
  have existsC : C.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty α›
    by_cases ci : i ∈ C
    · exact ⟨i,ci⟩
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (G.neighborFinset i).card by
      rw [G.card_neighborFinset_eq_degree]; have := hmin i; omega)
    exact ⟨j,other ((G.mem_neighborFinset _ _).mp hj) ci⟩
  obtain ⟨x,hx⟩ := existsC
  have link (y : α) : ∃ z, z ∈ G.neighborFinset y ∧ z ≠ x :=
    exists_mem_ne (by rw [G.card_neighborFinset_eq_degree]; exact hmin y) x
  choose z hz nz using link
  have into : (G.neighborFinset x).image z ⊆ C.erase x := by
    intro i hi
    obtain ⟨y,m,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨nz y,other ((G.mem_neighborFinset _ _).mp (hz y))
      (apart ((G.mem_neighborFinset _ _).mp m) hx)⟩
  have inj : Set.InjOn z (G.neighborFinset x) := by
    intro a ma b mb e
    have edges (k : α) : G.Adj (z k) k := ((G.mem_neighborFinset _ _).mp (hz k)).symm
    exact quad (z a) x a b (nz a) (edges a) ((G.mem_neighborFinset _ _).mp ma)
      (by rw [e]; exact edges b) ((G.mem_neighborFinset _ _).mp mb)
  have bound := card_le_card into
  rw [card_image_of_injOn inj,G.card_neighborFinset_eq_degree,(cubic x).mp hx,
    card_erase_of_mem hx] at bound
  omega

private lemma line_radius (G : _root_.SimpleGraph α) [DecidableRel G.Adj]
    (d : ∀ i, G.degree i ≤ 3) (lo : 2 * Fintype.card α ≤ 7 + G.edgeFinset.card)
    (tri : ∀ i j k, G.Adj i j → G.Adj i k → G.Adj j k → False)
    (quad : ∀ i j k l, i ≠ j → G.Adj i k → G.Adj j k → G.Adj i l → G.Adj j l → k = l)
    (five : ∀ a b c e f, G.Adj a b → G.Adj b c → G.Adj c e → G.Adj e f → G.Adj f a → False)
    {x y : α} (xy : G.Adj x y) (dx : G.degree x = 3) (dy : G.degree y = 3) :
    let S := G.neighborFinset x ∪ G.neighborFinset y
    S.card = 6 ∧ (∀ t, t ≠ x → t ≠ y → (G.neighborFinset t ∩ S).card = 1) ∧
      (∀ t ∉ S, G.degree t = 3) ∧ (∑ t ∈ S, G.degree t) = Fintype.card α + 4 := by
  intro S
  have siz : S.card = 6 := by
    have sep : Disjoint (G.neighborFinset x) (G.neighborFinset y) :=
      disjoint_left.mpr fun k a b => tri x y k xy ((G.mem_neighborFinset _ _).mp a)
        ((G.mem_neighborFinset _ _).mp b)
    unfold S
    rw [card_union_of_disjoint sep,G.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree,dx,dy]
  let R (t : α) := (G.neighborFinset t ∩ S).card
  have short (t : α) (tx : t ≠ x) (ty : t ≠ y) : R t ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    have m (z : α) (hz : z ∈ G.neighborFinset t ∩ S) :
        G.Adj t z ∧ (G.Adj x z ∨ G.Adj y z) := by
      simpa only [S,mem_inter,mem_union,_root_.SimpleGraph.mem_neighborFinset] using hz
    obtain ⟨ta,xa|ya⟩ := m a ha
    · obtain ⟨tb,xb|yb⟩ := m b hb
      · exact quad t x a b tx ta xa tb xb
      exact (five x y b t a xy yb tb.symm ta xa.symm).elim
    obtain ⟨tb,xb|yb⟩ := m b hb
    · exact (five x y a t b xy ya ta.symm tb xb.symm).elim
    exact quad t y a b ty ta ya tb yb
  let bound (t : α) := 1 + (if t = x then 2 else 0) + (if t = y then 2 else 0)
  have lim (t : α) (_ : t ∈ univ) : R t ≤ bound t := by
    have small : R t ≤ 3 := (card_le_card inter_subset_left).trans (d t)
    unfold bound
    by_cases tx : t = x
    · rw [ite_eq_left tx]; omega
    by_cases ty : t = y
    · rw [ite_eq_left ty]; omega
    simpa [tx,ty] using short t tx ty
  have sum : (∑ t, bound t) = Fintype.card α + 4 := by
    simp [bound,sum_add_distrib,add_assoc]
  have budget := sum_le_sum lim
  rw [sum] at budget
  have count : (∑ t, R t) = ∑ t ∈ S, G.degree t := line_neighbor_sum G S
  have lb (t : α) (_ : t ∈ Sᶜ) : G.degree t ≤ 3 := d t
  have cap := sum_le_sum lb
  have sc : (∑ _t ∈ Sᶜ, (3 : ℕ)) = (Fintype.card α - 6)*3 := by
    rw [sum_const,smul_eq_mul,card_compl,siz]
  have total := sum_add_sum_compl S (fun t => G.degree t)
  rw [G.sum_degrees_eq_twice_card_edges] at total
  have big := card_le_univ S
  refine ⟨siz,?_,?_,by omega⟩
  · have eq : (∑ t, R t) = ∑ t, bound t := by omega
    intro t tx ty
    have r := (sum_eq_sum_iff_of_le lim).mp eq t (mem_univ t)
    simpa only [R,bound,ite_eq_right tx,ite_eq_right ty,add_zero] using r
  · have eq : (∑ t ∈ Sᶜ, G.degree t) = ∑ _t ∈ Sᶜ, (3 : ℕ) := by omega
    exact fun t mt => (sum_eq_sum_iff_of_le lb).mp eq t (mem_compl.mpr mt)

theorem line_girth [Nonempty α] (G : _root_.SimpleGraph α) [DecidableRel G.Adj]
    (d : ∀ i, G.degree i ≤ 3) (lo : 2 * Fintype.card α ≤ 7 + G.edgeFinset.card)
    (hmin : ∀ i, 2 ≤ G.degree i)
    (hpair : ∀ i j, G.Adj i j → G.degree i = 2 → G.degree j = 2 → False)
    (tri : ∀ i j k, G.Adj i j → G.Adj i k → G.Adj j k → False)
    (quad : ∀ i j k l, i ≠ j → G.Adj i k → G.Adj j k → G.Adj i l → G.Adj j l → k = l) :
    (∃ a b c d e, [a,b,c,d,e].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) ∨
    (Fintype.card α = 14 ∧ ∃ a b c d e f, [a,b,c,d,e,f].Nodup ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e f ∧ G.Adj f a) := by
  by_cases h : ∃ a b c e f, [a,b,c,e,f].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧
      G.Adj c e ∧ G.Adj e f ∧ G.Adj f a
  · exact Or.inl h
  have five (a b c e f : α) (ab : G.Adj a b) (bc : G.Adj b c) (ce : G.Adj c e)
      (ef : G.Adj e f) (fa : G.Adj f a) : False := by
    have ac : a ≠ c := fun p => tri a e f (p.symm ▸ ce) fa.symm ef
    have ae : a ≠ e := fun p => tri a b c ab (p.symm ▸ ce.symm) bc
    have be : b ≠ e := fun p => tri b f a (p.symm ▸ ef) ab.symm fa
    have bf : b ≠ f := fun p => tri b c e bc (p.symm ▸ ef.symm) ce
    have cf : c ≠ f := fun p => tri c a b (p.symm ▸ fa) bc.symm ab
    exact h ⟨a,b,c,e,f,by simp [ab.ne,ac,ae,fa.ne.symm,bc.ne,be,bf,ce.ne,cf,ef.ne],
      ab,bc,ce,ef,fa⟩
  right
  obtain ⟨x,y,xy,dx,dy⟩ := line_cubic_edge G d lo hmin hpair quad
  let S := G.neighborFinset x ∪ G.neighborFinset y
  have sx : x ∈ S := mem_union_right _ ((G.mem_neighborFinset _ _).mpr xy.symm)
  have sy : y ∈ S := mem_union_left _ ((G.mem_neighborFinset _ _).mpr xy)
  obtain ⟨size,meet,outer,count⟩ := line_radius G d lo tri quad five xy dx dy
  have exits (t : α) (tx : t ≠ x) (ty : t ≠ y) :
      ((G.neighborFinset t \ S).card + 1) = G.degree t := by
    rw [← meet t tx ty,card_sdiff_add_card_inter,G.card_neighborFinset_eq_degree]
  have next (t : α) (nt : t ∉ S) (p : α) : ∃ z, z ∉ S ∧ G.Adj t z ∧ z ≠ p := by
    have a := exits t (fun e => nt (e.symm ▸ sx)) (fun e => nt (e.symm ▸ sy))
    rw [outer _ nt] at a
    obtain ⟨z,m,ne⟩ := exists_mem_ne (s := G.neighborFinset t \ S) (by omega) p
    exact ⟨z,(mem_sdiff.mp m).2,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp m).1,ne⟩
  have cubic (t : α) (mt : t ∈ S) : G.degree t = 3 := by
    by_cases tx : t = x
    · exact tx.symm ▸ dx
    by_cases ty : t = y
    · exact ty.symm ▸ dy
    have a := exits t tx ty
    have := hmin t
    obtain ⟨k,mk⟩ := card_pos.mp (show 0 < (G.neighborFinset t \ S).card by omega)
    obtain ⟨tk,nk⟩ := mem_sdiff.mp mk
    obtain ⟨u,nu,_,uk⟩ := next k nk k
    obtain ⟨v,nv,uv,vk⟩ := next u nu k
    by_contra ne
    have t2 : G.degree t = 2 := by have := d t; omega
    have ban (z : α) (nz : z ∉ S) (zk : z ≠ k) : t ∉ G.neighborFinset z := by
      intro tz
      have m := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp tz).symm,nz⟩
      exact zk (card_le_one.mp (show (G.neighborFinset t \ S).card ≤ 1 by omega) z m k mk)
    have := (line_radius G d lo tri quad five uv (outer _ nu) (outer _ nv)).2.2.1
    exact ne (this t fun e => (mem_union.mp e).elim (ban u nu uk) (ban v nv vk))
  have order : Fintype.card α = 14 := by
    have q : ∑ t ∈ S, G.degree t = S.card * 3 := sum_const_nat cubic
    change S.card = 6 at size
    change (∑ t ∈ S, G.degree t) = Fintype.card α + 4 at count
    omega
  refine ⟨order,?_⟩
  obtain ⟨t,_,nt⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset α).card by rw [card_univ,order]; exact size.trans_lt (by decide))
  obtain ⟨u,nu,tu,_⟩ := next t nt t
  have contact (v : α) (nv : v ∉ S) :
      ∃ a ∈ S, G.Adj v a ∧ a ≠ x ∧ a ≠ y ∧ (G.Adj x a ∨ G.Adj y a) := by
    have mv := meet v (fun e => nv (e.symm ▸ sx)) (fun e => nv (e.symm ▸ sy))
    obtain ⟨a,ma⟩ := card_pos.mp (show 0 < (G.neighborFinset v ∩ S).card from
      mv.symm ▸ Nat.zero_lt_one)
    have va := (G.mem_neighborFinset _ _).mp (mem_inter.mp ma).1
    have sa := (mem_inter.mp ma).2
    exact ⟨a,sa,va,fun e => nv (mem_union_left _
      ((G.mem_neighborFinset _ _).mpr (e ▸ va.symm))),fun e => nv (mem_union_right _
      ((G.mem_neighborFinset _ _).mpr (e ▸ va.symm))),by
        simpa only [S,mem_union,_root_.SimpleGraph.mem_neighborFinset] using sa⟩
  obtain ⟨p,sp,tp,px,py,side⟩ := contact t nt
  obtain ⟨q,sq,uq,qx,qy,other⟩ := contact u nu
  have pq : p ≠ q := fun e => tri t u q tu (e ▸ tp) uq
  have out (i j : α) (si : i ∈ S) (nj : j ∉ S) : i ≠ j := fun e => nj (e ▸ si)
  have cycle (a b : α) (sa : a ∈ S) (sb : b ∈ S) (ab : G.Adj a b)
      (pa : p ≠ a) (pb : p ≠ b) (qa : q ≠ a) (qb : q ≠ b)
      (ap : G.Adj a p) (bq : G.Adj b q) :
      [a,p,t,u,q,b].Nodup ∧ G.Adj a p ∧ G.Adj p t ∧ G.Adj t u ∧ G.Adj u q ∧
        G.Adj q b ∧ G.Adj b a := by
    refine ⟨?_,ap,tp.symm,tu,uq,bq.symm,ab.symm⟩
    simp [pa.symm,out a t sa nt,out a u sa nu,qa.symm,ab.ne,out p t sp nt,
      out p u sp nu,pq,pb,tu.ne,(out q t sq nt).symm,(out b t sb nt).symm,
      (out q u sq nu).symm,(out b u sb nu).symm,qb]
  rcases side with xp|yp
  · have yq := other.resolve_left (fun xq => five x p t u q xp tp.symm tu uq xq.symm)
    exact ⟨x,p,t,u,q,y,cycle x y sx sy xy px py qx qy xp yq⟩
  have xq := other.resolve_right (fun yq => five y p t u q yp tp.symm tu uq yq.symm)
  exact ⟨y,p,t,u,q,x,cycle y x sy sx xy.symm py px qy qx yp xq⟩

end Conway99.Correspondence
