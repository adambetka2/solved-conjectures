module

public import Conway99.LineSections

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module

variable {α : Type*} [Fintype α] [DecidableEq α] {G : _root_.SimpleGraph α} [DecidableRel G.Adj]
  {C : Finset α}

lemma line_incidence_sum (G : _root_.SimpleGraph α) [DecidableRel G.Adj] (C : Finset α) :
    2 * (C.biUnion (fun i => G.incidenceFinset i)).card =
      ∑ i ∈ C, (G.degree i + (G.neighborFinset i \ C).card) := by
  let E := C.biUnion (fun i => G.incidenceFinset i)
  have active {e : Sym2 α} (me : e ∈ E) : e ∈ G.edgeSet := by
    obtain ⟨i,_,mi⟩ := mem_biUnion.mp me
    exact (_root_.SimpleGraph.mem_incidenceFinset.mp mi).1
  have two (e : Sym2 α) (me : e ∈ E) :
      (univ.filter (fun i => e ∈ G.incidenceFinset i)).card = 2 := by
    obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
    have ed : s(a,b) ∈ G.edgeSet := active me
    have eq : univ.filter (fun i => s(a,b) ∈ G.incidenceFinset i) = {a,b} := by
      ext i
      simp only [mem_filter,mem_univ,true_and,_root_.SimpleGraph.mem_incidenceFinset,mem_insert,mem_singleton]
      change (s(a,b) ∈ G.edgeSet ∧ i ∈ s(a,b)) ↔ _
      rw [Sym2.mem_iff,and_iff_right ed]
    change (univ.filter (fun i => s(a,b) ∈ G.incidenceFinset i)).card = 2
    rw [eq,card_pair ((G.mem_edgeSet.mp ed).ne)]
  let d (i : α) := (E.filter fun e => e ∈ G.incidenceFinset i).card
  have total : 2 * E.card = ∑ i, d i := by
    rw [mul_comm,← sum_const_nat (s := E) (m := 2) two]
    simp only [d,card_filter]
    rw [sum_comm]
  have inside (i : α) (mi : i ∈ C) : d i = G.degree i := by
    have eq : E.filter (fun e => e ∈ G.incidenceFinset i) = G.incidenceFinset i := by
      ext e
      exact mem_filter.trans (and_iff_right_of_imp (fun h => mem_biUnion.mpr ⟨i,mi,h⟩))
    unfold d
    rw [eq,G.card_incidenceFinset_eq_degree]
  have outside (i : α) (mi : i ∈ Cᶜ) : d i = (C.filter (G.Adj i)).card := by
    symm
    refine card_bij (fun j _ => s(i,j)) ?_ ?_ ?_
    · intro j mj
      obtain ⟨mc,adj⟩ := mem_filter.mp mj
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mc,?_⟩,
        _root_.SimpleGraph.mem_incidenceFinset.mpr ((G.mem_incidenceSet _ _).mpr adj)⟩
      rw [Sym2.eq_swap]
      exact _root_.SimpleGraph.mem_incidenceFinset.mpr ((G.mem_incidenceSet _ _).mpr adj.symm)
    · intro j _ k _ e
      rcases Sym2.eq_iff.mp e with h|h
      · exact h.2
      exact h.2.trans h.1
    intro e me
    obtain ⟨m,inc⟩ := mem_filter.mp me
    obtain ⟨j,mj,k⟩ := mem_biUnion.mp m
    have n : i ≠ j := by rintro rfl; exact mem_compl.mp mi mj
    have eq : s(i,j) = e := by
      have u : i ∈ e := (_root_.SimpleGraph.mem_incidenceFinset.mp inc).2
      have w : j ∈ e := (_root_.SimpleGraph.mem_incidenceFinset.mp k).2
      obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
      change i ∈ s(a,b) at u
      change j ∈ s(a,b) at w
      change s(i,j) = s(a,b)
      rw [Sym2.mem_iff] at u w
      rw [Sym2.eq_iff]
      grind
    exact ⟨j,mem_filter.mpr ⟨mj,G.mem_edgeSet.mp (eq.symm ▸ active m)⟩,eq⟩
  have ex (i : α) : (Cᶜ.filter fun j => G.Adj j i) = G.neighborFinset i \ C := by
    ext j
    simp [G.adj_comm,and_comm]
  rw [total,← sum_add_sum_compl C,sum_congr rfl inside,sum_congr rfl outside,sum_add_distrib]
  simp only [← ex,card_filter]
  rw [sum_comm (s := Cᶜ)]

lemma line_out_degree {i : α} (d : G.degree i ≤ 3) (inner : 2 ≤ (G.neighborFinset i ∩ C).card) :
    (G.neighborFinset i \ C).card ≤ 1 := by
  have t := card_sdiff_add_card_inter (G.neighborFinset i) C
  rw [G.card_neighborFinset_eq_degree] at t
  omega

lemma line_inner_pair {x i j : α} (ij : i ≠ j) (xi : G.Adj x i) (xj : G.Adj x j)
    (mi : i ∈ C) (mj : j ∈ C) : 2 ≤ (G.neighborFinset x ∩ C).card :=
  one_lt_card.mpr ⟨i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xi,mi⟩,
    j,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xj,mj⟩,ij⟩

lemma line_saturated (d : ∀ i, G.degree i ≤ 3)
    (budget : 2 * C.card ≤ (C.biUnion (fun i => G.incidenceFinset i)).card)
    (inner : ∀ i ∈ C, 2 ≤ (G.neighborFinset i ∩ C).card) :
    ∀ i ∈ C, G.degree i = 3 ∧ (G.neighborFinset i ∩ C).card = 2 ∧
      (G.neighborFinset i \ C).card = 1 := by
  have lo : C.card * 4 ≤ ∑ i ∈ C, (G.degree i + (G.neighborFinset i \ C).card) := by
    rw [← line_incidence_sum]
    omega
  intro i mi
  have eq : G.degree i + (G.neighborFinset i \ C).card = 4 := by
    have le (x) (mx : x ∈ C) : G.degree x + (G.neighborFinset x \ C).card ≤ 4 :=
      Nat.add_le_add (d x) (line_out_degree (d x) (inner x mx))
    refine le_antisymm (le i mi) ?_
    by_contra! h
    have r := sum_lt_sum (s := C) (g := fun _ => 4) le ⟨i,mi,h⟩
    rw [sum_const,smul_eq_mul] at r
    exact (not_lt_of_ge lo) r
  have hi := d i
  have ho := line_out_degree hi (inner i mi)
  have t := card_sdiff_add_card_inter (G.neighborFinset i) C
  rw [G.card_neighborFinset_eq_degree] at t
  omega

lemma line_outside_bound (d : ∀ i, G.degree i ≤ 3)
    (inner : ∀ i ∈ C, 2 ≤ (G.neighborFinset i ∩ C).card)
    (outside : ∀ i ∉ C, ∃ x ∈ C, G.Adj i x) : Fintype.card α ≤ 2 * C.card := by
  have sub : Cᶜ ⊆ C.biUnion (fun i => G.neighborFinset i \ C) := by
    intro i hi
    have n := mem_compl.mp hi
    obtain ⟨x,m,e⟩ := outside i n
    exact mem_biUnion.mpr ⟨x,m,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,n⟩⟩
  have r := ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum (g := fun _ => 1) (fun i hi => line_out_degree (d i) (inner i hi)))
  rw [card_compl,sum_const,smul_eq_mul,mul_one] at r
  omega

lemma line_six_inner (a b c d e f : α) (nd : [a,b,c,d,e,f].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fa : G.Adj f a) :
    ∀ i ∈ ({a,b,c,d,e,f} : Finset α),
      2 ≤ (G.neighborFinset i ∩ ({a,b,c,d,e,f} : Finset α)).card := by
  let C : Finset α := {a,b,c,d,e,f}
  have inner (i) (mi : i ∈ C) : 2 ≤ (G.neighborFinset i ∩ C).card := by
    simp only [C,mem_insert,mem_singleton] at mi
    simp at nd
    rcases mi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact line_inner_pair (by grind) ab fa.symm (by simp [C]) (by simp [C])
    · exact line_inner_pair (by grind) bc ab.symm (by simp [C]) (by simp [C])
    · exact line_inner_pair (by grind) cd bc.symm (by simp [C]) (by simp [C])
    · exact line_inner_pair (by grind) de cd.symm (by simp [C]) (by simp [C])
    · exact line_inner_pair (by grind) ef de.symm (by simp [C]) (by simp [C])
    exact line_inner_pair (by grind) fa ef.symm (by simp [C]) (by simp [C])
  exact inner

lemma line_five_inner (a b c d e : α) (nd : [a,b,c,d,e].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a) :
    ∀ i ∈ ({a,b,c,d,e} : Finset α),
      2 ≤ (G.neighborFinset i ∩ ({a,b,c,d,e} : Finset α)).card := by
  let C : Finset α := {a,b,c,d,e}
  have inner (i) (mi : i ∈ C) : 2 ≤ (G.neighborFinset i ∩ C).card := by
    simp only [C,mem_insert,mem_singleton] at mi
    simp at nd
    rcases mi with rfl|rfl|rfl|rfl|rfl
    · exact line_inner_pair (by grind) ab ea.symm (by simp [C]) (by simp [C])
    · exact line_inner_pair (by grind) bc ab.symm (by simp [C]) (by simp [C])
    · exact line_inner_pair (by grind) cd bc.symm (by simp [C]) (by simp [C])
    · exact line_inner_pair (by grind) de cd.symm (by simp [C]) (by simp [C])
    exact line_inner_pair (by grind) ea de.symm (by simp [C]) (by simp [C])
  exact inner

theorem line_six_false (G : _root_.SimpleGraph α) [DecidableRel G.Adj]
    (deg : ∀ i, G.degree i ≤ 3) (order : Fintype.card α = 14)
    (a b c d e f : α) (nd : [a,b,c,d,e,f].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fa : G.Adj f a)
    (outside : ∀ i ∉ ({a,b,c,d,e,f} : Finset α),
      ∃ x ∈ ({a,b,c,d,e,f} : Finset α), G.Adj i x) : False := by
  let C : Finset α := {a,b,c,d,e,f}
  have size : C.card = 6 := by simpa [C] using List.toFinset_card_of_nodup nd
  have inner := line_six_inner a b c d e f nd ab bc cd de ef fa
  have := line_outside_bound deg inner outside
  change Fintype.card α ≤ 2 * C.card at this
  omega

lemma line_unique_neighbor (card : C.card = 5)
    (inner : ∀ i ∈ C, 2 ≤ (G.neighborFinset i ∩ C).card)
    (tri : ∀ i j k, G.Adj i j → G.Adj i k → G.Adj j k → False)
    (quad : ∀ i j k l, i ≠ j → G.Adj i k → G.Adj j k → G.Adj i l → G.Adj j l → k = l)
    {i j y : α} (mi : i ∈ C) (mj : j ∈ C) (ny : y ∉ C)
    (yi : G.Adj y i) (yj : G.Adj y j) : i = j := by
  by_contra ij
  have n : ¬ G.Adj i j := tri _ _ _ yi yj
  have dis : Disjoint (G.neighborFinset i ∩ C) (G.neighborFinset j ∩ C) := by
    refine disjoint_left.mpr fun k a b => ?_
    have ik := (G.mem_neighborFinset _ _).mp (mem_inter.mp a).1
    have jk := (G.mem_neighborFinset _ _).mp (mem_inter.mp b).1
    exact ny ((quad i j k y ij ik jk yi.symm yj.symm) ▸ (mem_inter.mp a).2)
  have incl : (G.neighborFinset i ∩ C) ∪ (G.neighborFinset j ∩ C) ⊆ C \ {i,j} := by
    intro k mk
    rcases mem_union.mp mk with u|u
    · obtain ⟨p,q⟩ := mem_inter.mp u
      have ik := (G.mem_neighborFinset _ _).mp p
      refine mem_sdiff.mpr ⟨q,?_⟩
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨ik.ne.symm,fun e => n (e ▸ ik)⟩
    obtain ⟨p,q⟩ := mem_inter.mp u
    have jk := (G.mem_neighborFinset _ _).mp p
    refine mem_sdiff.mpr ⟨q,?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => n (e ▸ jk.symm),jk.ne.symm⟩
  have r := card_le_card incl
  rw [card_union_of_disjoint dis,card_sdiff_of_subset (insert_subset mi (singleton_subset_iff.mpr mj)),card,card_pair ij] at r
  have := inner i mi
  have := inner j mj
  omega

lemma line_outer_false (deg : ∀ i, G.degree i ≤ 3) (lo : ∀ i, 2 ≤ G.degree i)
    (card : C.card = 5)
    (inner : ∀ i ∈ C, 2 ≤ (G.neighborFinset i ∩ C).card)
    (budget : 2 * C.card ≤ (C.biUnion (fun i => G.incidenceFinset i)).card)
    (tri : ∀ i j k, G.Adj i j → G.Adj i k → G.Adj j k → False)
    (quad : ∀ i j k l, i ≠ j → G.Adj i k → G.Adj j k → G.Adj i l → G.Adj j l → k = l)
    (outs : ∀ i j, i ∉ C → j ∉ C → (∃ x ∈ C, G.Adj i x) → (∃ y ∈ C, G.Adj j y) →
      ¬ G.Adj i j)
    (unique : ∀ i j, i ∉ C → j ∉ C → (∀ x ∈ C, ¬ G.Adj i x) → (∀ y ∈ C, ¬ G.Adj j y) →
      i = j) : False := by
  have sat := line_saturated deg budget inner
  choose f hf using fun i : ↥C =>
    card_pos.mp (show 0 < (G.neighborFinset i.val \ C).card by rw [(sat i.val i.property).2.2]; decide)
  have nf (i : ↥C) := (mem_sdiff.mp (hf i)).2
  have edge (i : ↥C) := ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hf i)).1).symm
  have one := @line_unique_neighbor α _ _ G _ C card inner tri quad
  have next (i : ↥C) : ∃ j, G.Adj (f i) j ∧ j ∉ C ∧ ∀ x ∈ C, ¬ G.Adj j x := by
    obtain ⟨j,mj,ne⟩ := exists_mem_ne (s := G.neighborFinset (f i))
      (show 1 < (G.neighborFinset (f i)).card from lo (f i)) i.val
    have e := (G.mem_neighborFinset _ _).mp mj
    have nj : j ∉ C := fun m => ne (one m i.property (nf i) e (edge i))
    refine ⟨j,e,nj,fun x mx h => ?_⟩
    exact outs _ _ (nf i) nj ⟨_,i.property,edge i⟩ ⟨x,mx,h⟩ e
  choose g hg using next
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < C.card by omega)
  let a : ↥C := ⟨i,mi⟩
  have maps (b : ↥C) : f b ∈ G.neighborFinset (g a) := by
    have e := unique (g a) (g b) (hg a).2.1 (hg b).2.1 (hg a).2.2 (hg b).2.2
    exact (G.mem_neighborFinset _ _).mpr (e.symm ▸ (hg b).1.symm)
  have inj : Function.Injective f := by
    intro b c e
    exact Subtype.ext (one b.property c.property (nf b) (edge b) (e.symm ▸ edge c))
  have r := card_le_card_of_injOn (s := (univ : Finset ↥C)) f (fun b _ => maps b) inj.injOn
  rw [card_univ,Fintype.card_coe,card,G.card_neighborFinset_eq_degree] at r
  have := deg (g a)
  omega

variable {V W : Type*} [AddCommGroup W] [Module ℚ W]
  {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)} {L : α → Submodule ℚ W}

theorem line_five_false (_l : BranchLines v Q L G)
    (hd : finrank ℚ W = 7) (budget : LineSectionBound L G)
    (deg : ∀ i, G.degree i ≤ 3) (lo : ∀ i, 2 ≤ G.degree i)
    (tri : ∀ i j k, G.Adj i j → G.Adj i k → G.Adj j k → False)
    (quad : ∀ i j k l, i ≠ j → G.Adj i k → G.Adj j k → G.Adj i l → G.Adj j l → k = l)
    (a b c d e : α) (nd : [a,b,c,d,e].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a)
    (T : Submodule ℚ W) (td : finrank ℚ T = 5)
    (tc : ∀ x ∈ ({a,b,c,d,e} : Finset α), L x ≤ T)
    (outs : ∀ i j, i ∉ ({a,b,c,d,e} : Finset α) → j ∉ ({a,b,c,d,e} : Finset α) →
      (∃ x ∈ ({a,b,c,d,e} : Finset α), G.Adj i x) →
      (∃ y ∈ ({a,b,c,d,e} : Finset α), G.Adj j y) → ¬ G.Adj i j)
    (unique : ∀ i j, i ∉ ({a,b,c,d,e} : Finset α) → j ∉ ({a,b,c,d,e} : Finset α) →
      (∀ x ∈ ({a,b,c,d,e} : Finset α), ¬ G.Adj i x) →
      (∀ y ∈ ({a,b,c,d,e} : Finset α), ¬ G.Adj j y) → i = j) : False := by
  let C : Finset α := {a,b,c,d,e}
  have size : C.card = 5 := by simpa [C] using List.toFinset_card_of_nodup nd
  have inner := line_five_inner a b c d e nd ab bc cd de ea
  exact line_outer_false deg lo size inner (budget C T (by omega) tc) tri quad outs unique

variable [Module.Finite ℚ W]

omit [Fintype α] [DecidableRel G.Adj] in
lemma line_path_extend (l : BranchLines v Q L G) {A : Finset α} {i j : α} {n : ℕ}
    (p : ∃ T : Submodule ℚ W, finrank ℚ T ≤ n ∧ ∀ x ∈ A, L x ≤ T)
    (e : G.Adj i j) (m : j ∈ A) :
    ∃ T : Submodule ℚ W, finrank ℚ T ≤ n+1 ∧ ∀ x ∈ insert i A, L x ≤ T := by
  obtain ⟨T,td,tc⟩ := p
  obtain ⟨_,u,nu,ui,uj⟩ := (l.adj i j).mp e
  have pos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr
    (show L i ⊓ T ≠ ⊥ from (Submodule.ne_bot_iff _).mpr ⟨_,⟨ui,tc j m uj⟩,nu⟩))
  rw [finrank_bot] at pos
  have z := Submodule.finrank_sup_add_finrank_inf_eq (L i) T
  rw [l.dim] at z
  refine ⟨L i ⊔ T,by omega,fun x mx => ?_⟩
  rcases mem_insert.mp mx with rfl|u
  · exact le_sup_left
  exact (tc _ u).trans le_sup_right

omit [Fintype α] [DecidableRel G.Adj] in
lemma line_path_cover (l : BranchLines v Q L G) {a b c d e : α}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) :
    ∃ T : Submodule ℚ W, finrank ℚ T ≤ 6 ∧ ∀ x ∈ ({a,b,c,d,e} : Finset α), L x ≤ T := by
  have r : ∃ T : Submodule ℚ W, finrank ℚ T ≤ 2 ∧ ∀ x ∈ ({e} : Finset α), L x ≤ T :=
    ⟨L e,(l.dim e).le,by simp⟩
  have u := line_path_extend l r de (mem_singleton_self e)
  have w := line_path_extend l u cd (mem_insert_self _ _)
  have y := line_path_extend l w bc (mem_insert_self _ _)
  exact line_path_extend l y ab (mem_insert_self _ _)

lemma line_five_degrees (l : BranchLines v Q L G) (hd : finrank ℚ W = 7)
    (budget : LineSectionBound L G) (deg : ∀ i, G.degree i ≤ 3)
    (a b c d e : α) (nd : [a,b,c,d,e].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a) :
    ∀ i ∈ ({a,b,c,d,e} : Finset α), G.degree i = 3 := by
  obtain ⟨T,td,tc⟩ := line_path_cover l ab bc cd de
  have inner := line_five_inner a b c d e nd ab bc cd de ea
  exact fun i mi => (line_saturated deg (budget _ T (by omega) tc) inner i mi).1

lemma line_six_degrees (s : LineSpace v Q) (l : BranchLines v Q L G) (hd : finrank ℚ W = 7)
    (budget : LineSectionBound L G) (deg : ∀ i, G.degree i ≤ 3)
    (a b c d e f : α) (nd : [a,b,c,d,e,f].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fa : G.Adj f a) :
    ∀ i ∈ ({a,b,c,d,e,f} : Finset α), G.degree i = 3 := by
  obtain ⟨T,td,tc⟩ := line_path_cover l ab bc cd de
  obtain ⟨_,i,ni,ie,fi⟩ := (l.adj e f).mp ef
  obtain ⟨_,j,nj,fj,ja⟩ := (l.adj f a).mp fa
  have na : v i ∉ L a := by
    intro m
    have := line_two s l ni fi ie m ef.ne.symm fa.ne
    simp at nd
    grind
  have t : Submodule.span ℚ {v j} ≤ L f := (Submodule.span_singleton_le_iff_mem _ _).mpr fj
  have u : Submodule.span ℚ {v j} ≤ L a := (Submodule.span_singleton_le_iff_mem _ _).mpr ja
  have le : L f ≤ T := by
    rw [← branch_extend (finrank_span_singleton nj) t (l.dim f).le fi (fun h => na (u h))]
    exact sup_le (u.trans (tc a (by simp))) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (tc e (by simp) ie))
  have cov : ∀ x ∈ ({a,b,c,d,e,f} : Finset α), L x ≤ T := by
    intro x m
    by_cases q : x = f
    · exact q.symm ▸ le
    exact tc x (by simpa [q] using m)
  have inner := line_six_inner a b c d e f nd ab bc cd de ef fa
  exact fun x mx => (line_saturated deg (budget _ T (by omega) cov) inner x mx).1

end Conway99.Correspondence
