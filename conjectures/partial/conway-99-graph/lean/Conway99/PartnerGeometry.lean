module

public import Conway99.PrismDeletion

@[expose] public section
set_option autoImplicit false

namespace Conway99.PrismRank

open Finset Rigidity Diagonal Matrix

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma partner_mem_bases (h : G.IsSRGWith 99 14 1 2) {L : Lines G} (P : Partners L) :
    (L.val, P.val.val) ∈ bases G :=
  (prism_iff h L P.val).mp P.property

lemma partner_disjoint_root (h : G.IsSRGWith 99 14 1 2) {L : Lines G} (P : Partners L) :
    Disjoint L.val P.val.val :=
  (mem_bases.mp (partner_mem_bases h P)).2.2.1

lemma root_hit_partner (h : G.IsSRGWith 99 14 1 2) {L : Lines G} (P : Partners L)
    {x : V} (hx : x ∈ L.val) : hit G P.val.val x = 1 :=
  base_hit h (partner_mem_bases h P) hx

lemma partner_hit_root (h : G.IsSRGWith 99 14 1 2) {L : Lines G} (P : Partners L)
    {y : V} (hy : y ∈ P.val.val) : hit G L.val y = 1 :=
  base_hit h (bases_swap (partner_mem_bases h P)) hy

lemma partner_exists_root_neighbor (h : G.IsSRGWith 99 14 1 2) {L : Lines G} (P : Partners L)
    {y : V} (hy : y ∈ P.val.val) :
    ∃ x ∈ L.val, G.Adj x y ∧ ∀ x' ∈ L.val, G.Adj x' y → x' = x := by
  have h1 := partner_hit_root h P hy
  obtain ⟨x, hx, yx⟩ := hit_pos.mp (show 0 < hit G L.val y by omega)
  refine ⟨x, hx, yx.symm, fun x' hx' x'y => ?_⟩
  rw [hit_eq] at h1
  have hcard : (L.val ∩ G.neighborFinset y).card ≤ 1 := by omega
  exact card_le_one.mp hcard x' (mem_inter.mpr ⟨hx', (G.mem_neighborFinset _ _).mpr x'y.symm⟩)
    x (mem_inter.mpr ⟨hx, (G.mem_neighborFinset _ _).mpr yx⟩)

lemma root_exists_partner_neighbor (h : G.IsSRGWith 99 14 1 2) {L : Lines G} (P : Partners L)
    {x : V} (hx : x ∈ L.val) :
    ∃ y ∈ P.val.val, G.Adj x y ∧ ∀ y' ∈ P.val.val, G.Adj x y' → y' = y := by
  have h1 := root_hit_partner h P hx
  obtain ⟨y, hy, xy⟩ := hit_pos.mp (show 0 < hit G P.val.val x by omega)
  refine ⟨y, hy, xy, fun y' hy' xy' => ?_⟩
  rw [hit_eq] at h1
  have hcard : (P.val.val ∩ G.neighborFinset x).card ≤ 1 := by omega
  exact card_le_one.mp hcard y' (mem_inter.mpr ⟨hy', (G.mem_neighborFinset _ _).mpr xy'⟩)
    y (mem_inter.mpr ⟨hy, (G.mem_neighborFinset _ _).mpr xy⟩)

theorem partners_pairwise_disjoint (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {P Q : Partners L} (hne : P ≠ Q) : Disjoint P.val.val Q.val.val := by
  rw [disjoint_left]
  intro y hyP hyQ
  obtain ⟨x, hxL, xy, hxuniq⟩ := partner_exists_root_neighbor h P hyP
  have herase : 0 < (L.val.erase x).card := by
    rw [card_erase_of_mem hxL, (triangle L).card_eq]
    omega
  obtain ⟨x', hx'e⟩ := card_pos.mp herase
  obtain ⟨hx'x, hx'L⟩ := mem_erase.mp hx'e
  have hnx'y : ¬ G.Adj y x' := fun h' => hx'x (hxuniq x' hx'L h'.symm)
  have hyx' : y ≠ x' := fun e => disjoint_left.mp (partner_disjoint_root h P) hx'L (e ▸ hyP)
  have hacross : x' ∈ across G y := mem_across.mpr ⟨hyx', hnx'y⟩
  have hxx' : G.Adj x x' := (triangle L).isClique hxL hx'L hx'x.symm
  have hxcom : x ∈ common G y x' := mem_common.mpr ⟨xy.symm, hxx'.symm⟩
  obtain ⟨u, huP, x'u, _⟩ := root_exists_partner_neighbor h P hx'L
  have huy : u ≠ y := fun e => hnx'y (e ▸ x'u).symm
  have hux : u ≠ x := fun e => disjoint_left.mp (partner_disjoint_root h P) hxL (e ▸ huP)
  have hyu : G.Adj y u := (triangle P.val).isClique hyP huP huy.symm
  have hucom : u ∈ common G y x' := mem_common.mpr ⟨hyu, x'u⟩
  obtain ⟨u', hu'Q, x'u', _⟩ := root_exists_partner_neighbor h Q hx'L
  have hu'y : u' ≠ y := fun e => hnx'y (e ▸ x'u').symm
  have hu'x : u' ≠ x := fun e => disjoint_left.mp (partner_disjoint_root h Q) hxL (e ▸ hu'Q)
  have hyu' : G.Adj y u' := (triangle Q.val).isClique hyQ hu'Q hu'y.symm
  have hu'com : u' ∈ common G y x' := mem_common.mpr ⟨hyu', x'u'⟩
  have hpair : common G y x' = {x, u} :=
    (eq_of_subset_of_card_le (insert_subset hxcom (singleton_subset_iff.mpr hucom))
      (by rw [two h hacross, card_pair hux.symm])).symm
  rw [hpair, mem_insert, mem_singleton] at hu'com
  have huu' : u' = u := hu'com.resolve_left hu'x
  obtain ⟨a, ya, ua, hPeq⟩ := line_triple (triangle P.val) hyP huP huy.symm
  obtain ⟨b, yb, ub, hQeq⟩ := line_triple (triangle Q.val) hyQ (huu' ▸ hu'Q) huy.symm
  have hab : a = b := unique h hyu ya ua yb ub
  exact hne (Subtype.ext (Subtype.ext (by rw [hPeq, hQeq, hab])))

theorem card_partners_le_twelve (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    Fintype.card (Partners L) ≤ 12 := by
  obtain ⟨x, hxL⟩ := card_pos.mp (show 0 < L.val.card by rw [(triangle L).card_eq]; omega)
  have hex : ∀ P : Partners L, ∃ y ∈ G.neighborFinset x \ L.val, y ∈ P.val.val := by
    intro P
    obtain ⟨y, hyP, xy, _⟩ := root_exists_partner_neighbor h P hxL
    exact ⟨y, mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr xy,
      disjoint_right.mp (partner_disjoint_root h P) hyP⟩, hyP⟩
  choose f hfN hfP using hex
  let g : Partners L → ↥(G.neighborFinset x \ L.val) := fun P => ⟨f P, hfN P⟩
  have hinj : Function.Injective g := by
    intro P Q hPQ
    by_contra hne
    have hf : f P = f Q := congrArg Subtype.val hPQ
    exact disjoint_left.mp (partners_pairwise_disjoint h hne) (hfP P) (hf ▸ hfP Q)
  have hle := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_coe] at hle
  have hinter : G.neighborFinset x ∩ L.val = L.val.erase x := by
    ext y
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_erase]
    constructor
    · rintro ⟨xy, hyL⟩
      exact ⟨xy.ne.symm, hyL⟩
    · rintro ⟨yx, hyL⟩
      exact ⟨(triangle L).isClique hxL hyL yx.symm, hyL⟩
  have hcard : (G.neighborFinset x \ L.val).card = 12 := by
    have h1 := card_sdiff_add_card_inter (G.neighborFinset x) L.val
    rw [hinter, card_erase_of_mem hxL, (triangle L).card_eq,
      SimpleGraph.card_neighborFinset_eq_degree, h.regular x] at h1
    omega
  omega

lemma partner_mate_props (h : G.IsSRGWith 99 14 1 2) {L : Lines G} (P : Partners L)
    {x y w : V} (hx : x ∈ L.val) (hy : y ∈ P.val.val) (xy : G.Adj x y)
    (xw : G.Adj x w) (yw : G.Adj y w) :
    w ∉ L.val ∧ w ∉ P.val.val := by
  constructor
  · intro hw
    have h1 := partner_hit_root h P hy
    rw [hit_eq] at h1
    have hsub : ({x, w} : Finset V) ⊆ L.val ∩ G.neighborFinset y := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hx, (G.mem_neighborFinset _ _).mpr xy.symm⟩
      · exact mem_inter.mpr ⟨hw, (G.mem_neighborFinset _ _).mpr yw⟩
    have := card_le_card hsub
    rw [card_pair xw.ne] at this
    omega
  · intro hw
    have h1 := root_hit_partner h P hx
    rw [hit_eq] at h1
    have hsub : ({y, w} : Finset V) ⊆ P.val.val ∩ G.neighborFinset x := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hy, (G.mem_neighborFinset _ _).mpr xy⟩
      · exact mem_inter.mpr ⟨hw, (G.mem_neighborFinset _ _).mpr xw⟩
    have := card_le_card hsub
    rw [card_pair yw.ne] at this
    omega

theorem partner_vertex_unique_outside_neighbor (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {P Q : Partners L} (hne : P ≠ Q) {x y w z : V}
    (hx : x ∈ L.val) (hy : y ∈ P.val.val) (xy : G.Adj x y)
    (xw : G.Adj x w) (yw : G.Adj y w) (hz : z ∈ Q.val.val) :
    G.Adj y z ↔ z = w := by
  constructor
  · intro yz
    obtain ⟨x', hx'L, x'z, _⟩ := partner_exists_root_neighbor h Q hz
    by_cases heq : x' = x
    · subst heq
      exact unique h xy x'z yz xw yw
    · obtain ⟨x₀, hx₀, x₀y, hxuniq⟩ := partner_exists_root_neighbor h P hy
      have hx₀eq : x₀ = x := (hxuniq x hx xy).symm
      subst x₀
      have hnx'y : ¬ G.Adj y x' := fun h' => heq (hxuniq x' hx'L h'.symm)
      have hyx' : y ≠ x' := fun e => disjoint_left.mp (partner_disjoint_root h P) hx'L (e ▸ hy)
      have hacross : x' ∈ across G y := mem_across.mpr ⟨hyx', hnx'y⟩
      have hxx' : G.Adj x x' := (triangle L).isClique hx hx'L (Ne.symm heq)
      have hxcom : x ∈ common G y x' := mem_common.mpr ⟨xy.symm, hxx'.symm⟩
      obtain ⟨u, huP, x'u, _⟩ := root_exists_partner_neighbor h P hx'L
      have huy : u ≠ y := fun e => hnx'y (e ▸ x'u).symm
      have hux : u ≠ x := fun e => disjoint_left.mp (partner_disjoint_root h P) hx (e ▸ huP)
      have hyu : G.Adj y u := (triangle P.val).isClique hy huP huy.symm
      have hucom : u ∈ common G y x' := mem_common.mpr ⟨hyu, x'u⟩
      have hzcom : z ∈ common G y x' := mem_common.mpr ⟨yz, x'z⟩
      have hzx : z ≠ x := fun e => disjoint_left.mp (partner_disjoint_root h Q) hx (e ▸ hz)
      have hpair : common G y x' = {x, u} :=
        (eq_of_subset_of_card_le (insert_subset hxcom (singleton_subset_iff.mpr hucom))
          (by rw [two h hacross, card_pair hux.symm])).symm
      rw [hpair, mem_insert, mem_singleton] at hzcom
      have hzu : z = u := hzcom.resolve_left hzx
      exact (disjoint_left.mp (partners_pairwise_disjoint h hne) (hzu ▸ huP) hz).elim
  · rintro rfl
    exact yw

lemma partner_hit_other (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {P Q : Partners L} (hne : P ≠ Q) {x y w : V}
    (hx : x ∈ L.val) (hy : y ∈ P.val.val) (xy : G.Adj x y)
    (xw : G.Adj x w) (yw : G.Adj y w) :
    hit G Q.val.val y = if w ∈ Q.val.val then 1 else 0 := by
  unfold hit
  have he : ∀ z ∈ Q.val.val, edge G y z = if z = w then 1 else 0 := by
    intro z hz
    simp [edge, partner_vertex_unique_outside_neighbor h hne hx hy xy xw yw hz]
  rw [sum_congr rfl he, sum_ite_eq']

theorem partner_mass_eq_three_of_ge_two (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {P Q : Partners L} (hne : P ≠ Q) (hge : 2 ≤ mass G P.val.val Q.val.val) :
    mass G P.val.val Q.val.val = 3 := by
  have hdPQ := partners_pairwise_disjoint h hne
  have hhit_le : ∀ y ∈ P.val.val, hit G Q.val.val y ≤ 1 :=
    fun y hy => outsider h (triangle Q.val) (disjoint_left.mp hdPQ hy)
  let S := P.val.val.filter fun y => 0 < hit G Q.val.val y
  have hScard : (S.card : ℤ) = mass G P.val.val Q.val.val := by
    unfold mass S
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun y hy => ?_
    have h0 := hit_nonneg (G := G) Q.val.val y
    have h1 := hhit_le y hy
    split_ifs <;> omega
  obtain ⟨y₁, hy₁S, y₂, hy₂S, hy12⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨hy₁P, hpos₁⟩ := mem_filter.mp hy₁S
  obtain ⟨hy₂P, hpos₂⟩ := mem_filter.mp hy₂S
  obtain ⟨y₃, hy13, hy23, hPeq⟩ := line_triple (triangle P.val) hy₁P hy₂P hy12
  have hy₃P : y₃ ∈ P.val.val := by rw [hPeq]; simp
  have hy1y2 : G.Adj y₁ y₂ := (triangle P.val).isClique hy₁P hy₂P hy12
  obtain ⟨x₁, hx₁L, hx1y1, hx₁uniq⟩ := partner_exists_root_neighbor h P hy₁P
  obtain ⟨x₂, hx₂L, hx2y2, hx₂uniq⟩ := partner_exists_root_neighbor h P hy₂P
  obtain ⟨x₃, hx₃L, hx3y3, hx₃uniq⟩ := partner_exists_root_neighbor h P hy₃P
  have hx12 : x₁ ≠ x₂ := by
    rintro rfl
    obtain ⟨_, _, _, huniq⟩ := root_exists_partner_neighbor h P hx₁L
    exact hy12 ((huniq y₁ hy₁P hx1y1).trans (huniq y₂ hy₂P hx2y2).symm)
  have hx13 : x₁ ≠ x₃ := by
    rintro rfl
    obtain ⟨_, _, _, huniq⟩ := root_exists_partner_neighbor h P hx₁L
    exact hy13.ne ((huniq y₁ hy₁P hx1y1).trans (huniq y₃ hy₃P hx3y3).symm)
  have hx23 : x₂ ≠ x₃ := by
    rintro rfl
    obtain ⟨_, _, _, huniq⟩ := root_exists_partner_neighbor h P hx₂L
    exact hy23.ne ((huniq y₂ hy₂P hx2y2).trans (huniq y₃ hy₃P hx3y3).symm)
  have hx1x2 : G.Adj x₁ x₂ := (triangle L).isClique hx₁L hx₂L hx12
  have hx1x3 : G.Adj x₁ x₃ := (triangle L).isClique hx₁L hx₃L hx13
  have hx2x3 : G.Adj x₂ x₃ := (triangle L).isClique hx₂L hx₃L hx23
  obtain ⟨w₁, hw₁Q, hy1w1⟩ := hit_pos.mp hpos₁
  obtain ⟨w₁', hx1w1', hy1w1'⟩ := Diagonal.triangle h hx1y1
  have hw1eq : w₁ = w₁' :=
    (partner_vertex_unique_outside_neighbor h hne hx₁L hy₁P hx1y1 hx1w1' hy1w1' hw₁Q).mp hy1w1
  have hx1w1 : G.Adj x₁ w₁ := hw1eq ▸ hx1w1'
  obtain ⟨w₂, hw₂Q, hy2w2⟩ := hit_pos.mp hpos₂
  obtain ⟨w₂', hx2w2', hy2w2'⟩ := Diagonal.triangle h hx2y2
  have hw2eq : w₂ = w₂' :=
    (partner_vertex_unique_outside_neighbor h hne hx₂L hy₂P hx2y2 hx2w2' hy2w2' hw₂Q).mp hy2w2
  have hx2w2 : G.Adj x₂ w₂ := hw2eq ▸ hx2w2'
  have hw12 : w₁ ≠ w₂ := by
    rintro rfl
    obtain ⟨_, _, _, huniq⟩ := partner_exists_root_neighbor h Q hw₁Q
    exact hx12 ((huniq x₁ hx₁L hx1w1).trans (huniq x₂ hx₂L hx2w2).symm)
  obtain ⟨w₃, hw13, hw23, hQeq⟩ := line_triple (triangle Q.val) hw₁Q hw₂Q hw12
  have hw₃Q : w₃ ∈ Q.val.val := by rw [hQeq]; simp
  have hw1w2 : G.Adj w₁ w₂ := (triangle Q.val).isClique hw₁Q hw₂Q hw12
  have hx3w3 : G.Adj x₃ w₃ := by
    obtain ⟨z, hzQ, hx3z, _⟩ := root_exists_partner_neighbor h Q hx₃L
    rw [hQeq, mem_insert, mem_insert, mem_singleton] at hzQ
    rcases hzQ with rfl | rfl | rfl
    · obtain ⟨_, _, _, huniq⟩ := partner_exists_root_neighbor h Q hw₁Q
      exact (hx13 ((huniq x₁ hx₁L hx1w1).trans (huniq x₃ hx₃L hx3z).symm)).elim
    · obtain ⟨_, _, _, huniq⟩ := partner_exists_root_neighbor h Q hw₂Q
      exact (hx23 ((huniq x₂ hx₂L hx2w2).trans (huniq x₃ hx₃L hx3z).symm)).elim
    · exact hx3z
  have hx1y2 : y₂ ∈ across G x₁ := mem_across.mpr
    ⟨fun e => disjoint_left.mp (partner_disjoint_root h P) hx₁L (e ▸ hy₂P),
     fun a => hx12 (hx₂uniq x₁ hx₁L a)⟩
  have hcom1 : common G x₁ y₂ = {x₂, y₁} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · exact insert_subset (mem_common.mpr ⟨hx1x2, hx2y2.symm⟩)
        (singleton_subset_iff.mpr (mem_common.mpr ⟨hx1y1, hy1y2.symm⟩))
    · have hne' : x₂ ≠ y₁ := fun e => disjoint_left.mp (partner_disjoint_root h P) hx₂L (e ▸ hy₁P)
      rw [two h hx1y2, card_pair hne']
  have htips1 : tips G x₁ y₂ = {x₃, w₁} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · exact insert_subset (mem_tips.mpr ⟨hx1x3, x₂, by rw [hcom1]; simp, hx2x3.symm⟩)
        (singleton_subset_iff.mpr (mem_tips.mpr ⟨hx1w1, y₁, by rw [hcom1]; simp, hy1w1.symm⟩))
    · have hne' : x₃ ≠ w₁ := fun e => disjoint_left.mp (partner_disjoint_root h Q) hx₃L (e ▸ hw₁Q)
      rw [tips_card h hx1y2, card_pair hne']
  have htips2 : tips G y₂ x₁ = {w₂, y₃} := by
    have hcom1' : common G y₂ x₁ = {x₂, y₁} := by rw [common_symm, hcom1]
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · exact insert_subset (mem_tips.mpr ⟨hy2w2, x₂, by rw [hcom1']; simp, hx2w2.symm⟩)
        (singleton_subset_iff.mpr (mem_tips.mpr ⟨hy23, y₁, by rw [hcom1']; simp, hy13.symm⟩))
    · have hne' : w₂ ≠ y₃ := fun e => disjoint_left.mp hdPQ (e ▸ hy₃P) hw₂Q
      rw [tips_card h (reverse hx1y2), card_pair hne']
  have hdir1 : directions G x₁ y₂ = 2 := by
    apply le_antisymm (direction_bounds h hx1y2).2
    rw [directions, htips1, htips2]
    have hne1 : x₃ ≠ w₁ := fun e => disjoint_left.mp (partner_disjoint_root h Q) hx₃L (e ▸ hw₁Q)
    have hne2 : w₂ ≠ y₃ := fun e => disjoint_left.mp hdPQ (e ▸ hy₃P) hw₂Q
    have h1 : 1 ≤ hit G ({w₂, y₃} : Finset V) x₃ :=
      hit_pos.mpr ⟨y₃, by simp, hx3y3⟩
    have h2 : 1 ≤ hit G ({w₂, y₃} : Finset V) w₁ :=
      hit_pos.mpr ⟨w₂, by simp, hw1w2⟩
    unfold mass
    rw [sum_pair hne1]
    omega
  have hx1w3 : w₃ ∈ across G x₁ := by
    refine mem_across.mpr
      ⟨fun e => disjoint_left.mp (partner_disjoint_root h Q) hx₁L (e ▸ hw₃Q), fun a => ?_⟩
    obtain ⟨_, _, _, huniq⟩ := partner_exists_root_neighbor h Q hw₃Q
    exact hx13 ((huniq x₁ hx₁L a).trans (huniq x₃ hx₃L hx3w3).symm)
  have hcom2 : common G x₁ w₃ = tips G x₁ y₂ := by
    rw [htips1]
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · exact insert_subset (mem_common.mpr ⟨hx1x3, hx3w3.symm⟩)
        (singleton_subset_iff.mpr (mem_common.mpr ⟨hx1w1, hw13.symm⟩))
    · have hne' : x₃ ≠ w₁ := fun e => disjoint_left.mp (partner_disjoint_root h Q) hx₃L (e ▸ hw₁Q)
      rw [two h hx1w3, card_pair hne']
  have hdir2 : 0 < directions G x₁ w₃ :=
    (prism_exists h hx1w3).mpr ⟨(L.val, Q.val.val), partner_mem_bases h Q, hx₁L, hw₃Q⟩
  have hturn := frame_closes h hx1y2 hx1w3 hcom2 hdir1 hdir2
  rw [turn, htips2] at hturn
  have hne2 : w₂ ≠ y₃ := fun e => disjoint_left.mp hdPQ (e ▸ hy₃P) hw₂Q
  have hw3y3 : G.Adj w₃ y₃ := by
    unfold hit at hturn
    rw [sum_pair hne2] at hturn
    by_contra hna
    simp [edge, hna] at hturn
    split_ifs at hturn <;> omega
  have hpos₃ : 0 < hit G Q.val.val y₃ := hit_pos.mpr ⟨w₃, hw₃Q, hw3y3.symm⟩
  have hhit1 : hit G Q.val.val y₁ = 1 := by have := hhit_le y₁ hy₁P; omega
  have hhit2 : hit G Q.val.val y₂ = 1 := by have := hhit_le y₂ hy₂P; omega
  have hhit3 : hit G Q.val.val y₃ = 1 := by have := hhit_le y₃ hy₃P; omega
  unfold mass
  rw [hPeq, sum_insert (by simp [hy12, hy13.ne]), sum_pair hy23.ne, hhit1, hhit2, hhit3]
  norm_num

theorem partner_mass_ne_two (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {P Q : Partners L} (hne : P ≠ Q) : mass G P.val.val Q.val.val ≠ 2 := by
  intro h2
  have := partner_mass_eq_three_of_ge_two h hne (by omega)
  omega

def partnerGraph (L : Lines G) : SimpleGraph (Partners L) where
  Adj P Q := P ≠ Q ∧ 0 < mass G P.val.val Q.val.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [mass_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma partnerGraph_adj_iff (L : Lines G) (P Q : Partners L) :
    (partnerGraph L).Adj P Q ↔ P ≠ Q ∧ ∃ y ∈ P.val.val, ∃ z ∈ Q.val.val, G.Adj y z := by
  simp [partnerGraph, mass_pos]

def saturated (L : Lines G) (P : Partners L) : Prop :=
  ∀ y ∈ P.val.val, ∃ Q : Partners L, Q ≠ P ∧ ∃ z ∈ Q.val.val, G.Adj y z

def partnerUnion (L : Lines G) (S : Finset (Partners L)) : Finset V :=
  S.biUnion fun P => P.val.val

lemma mem_partnerUnion {L : Lines G} {S : Finset (Partners L)} {v : V} :
    v ∈ partnerUnion L S ↔ ∃ P ∈ S, v ∈ P.val.val := by
  simp [partnerUnion]

lemma card_partnerUnion (h : G.IsSRGWith 99 14 1 2) (L : Lines G) (S : Finset (Partners L)) :
    (partnerUnion L S).card = 3 * S.card := by
  unfold partnerUnion
  rw [card_biUnion]
  · simp_rw [fun P : Partners L => (triangle P.val).card_eq]
    rw [sum_const, smul_eq_mul, mul_comm]
  · intro P _ Q _ hne
    exact partners_pairwise_disjoint h hne

lemma disjoint_root_partnerUnion (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (S : Finset (Partners L)) : Disjoint L.val (partnerUnion L S) := by
  rw [disjoint_right]
  intro v hv
  obtain ⟨P, _, hvP⟩ := mem_partnerUnion.mp hv
  exact disjoint_right.mp (partner_disjoint_root h P) hvP

lemma hit_partnerUnion (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (S : Finset (Partners L)) (v : V) :
    hit G (partnerUnion L S) v = ∑ P ∈ S, hit G P.val.val v := by
  unfold hit partnerUnion
  rw [sum_biUnion]
  intro P _ Q _ hne
  exact partners_pairwise_disjoint h hne

lemma mass_root_partnerUnion (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (S : Finset (Partners L)) : mass G L.val (partnerUnion L S) = 3 * S.card := by
  unfold mass
  simp_rw [hit_partnerUnion h L S]
  rw [sum_comm]
  have h1 : ∀ P ∈ S, ∑ x ∈ L.val, hit G P.val.val x = 3 := by
    intro P _
    exact (mem_bases.mp (partner_mem_bases h P)).2.2.2
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_comm]

lemma mass_root_self (L : Lines G) : mass G L.val L.val = 6 := by
  unfold mass
  rw [sum_congr rfl fun x hx => inside L hx, sum_const, (triangle L).card_eq]
  norm_num

lemma saturated_iff_mate_in_union (h : G.IsSRGWith 99 14 1 2) {L : Lines G} (P : Partners L) :
    saturated L P ↔ ∀ x ∈ L.val, ∀ y ∈ P.val.val, G.Adj x y →
      ∀ w, G.Adj x w → G.Adj y w → w ∈ partnerUnion L univ := by
  constructor
  · intro hsat x hx y hy xy w xw yw
    obtain ⟨Q, hQP, z, hzQ, yz⟩ := hsat y hy
    have hzw := (partner_vertex_unique_outside_neighbor h hQP.symm hx hy xy xw yw hzQ).mp yz
    exact mem_partnerUnion.mpr ⟨Q, mem_univ Q, hzw ▸ hzQ⟩
  · intro hmate y hy
    obtain ⟨x, hxL, xy, _⟩ := partner_exists_root_neighbor h P hy
    obtain ⟨w, xw, yw⟩ := Diagonal.triangle h xy
    obtain ⟨Q, _, hwQ⟩ := mem_partnerUnion.mp (hmate x hxL y hy xy w xw yw)
    have hQP : Q ≠ P := by
      rintro rfl
      exact (partner_mate_props h Q hxL hy xy xw yw).2 hwQ
    exact ⟨Q, hQP, w, hwQ, yw⟩

lemma non_partner_neighbor_mate (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {x v w : V} (hx : x ∈ L.val) (hv : v ∉ L.val) (hvU : v ∉ partnerUnion L univ)
    (xv : G.Adj x v) (xw : G.Adj x w) (vw : G.Adj v w) (P : Partners L) :
    hit G P.val.val v = if w ∈ P.val.val then 1 else 0 := by
  unfold hit
  have he : ∀ z ∈ P.val.val, edge G v z = if z = w then 1 else 0 := by
    intro z hz
    by_cases hzw : z = w
    · subst hzw; simp [edge, vw]
    · simp only [edge, hzw, ↓reduceIte, ite_eq_right_iff]
      intro vz
      obtain ⟨x', hx'L, x'z, _⟩ := partner_exists_root_neighbor h P hz
      by_cases heq : x' = x
      · subst heq
        exact (hzw (unique h xv x'z vz xw vw)).elim
      · have hxv : hit G L.val v ≤ 1 := outsider h (triangle L) hv
        have hnx'v : ¬ G.Adj v x' := by
          intro vx'
          rw [hit_eq] at hxv
          have hsub : ({x, x'} : Finset V) ⊆ L.val ∩ G.neighborFinset v := by
            intro a ha
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact mem_inter.mpr ⟨hx, (G.mem_neighborFinset _ _).mpr xv.symm⟩
            · exact mem_inter.mpr ⟨hx'L, (G.mem_neighborFinset _ _).mpr vx'⟩
          have := card_le_card hsub
          rw [card_pair (Ne.symm heq)] at this
          omega
        have hvx' : v ≠ x' := fun e => hv (e ▸ hx'L)
        have hxx' : G.Adj x x' := (triangle L).isClique hx hx'L (Ne.symm heq)
        have hzx : z ≠ x := fun e => disjoint_left.mp (partner_disjoint_root h P) hx (e ▸ hz)
        obtain ⟨u, huP, xu, _⟩ := root_exists_partner_neighbor h P hx
        have hux' : ¬ G.Adj u x' := by
          intro ux'
          have h1 := partner_hit_root h P huP
          rw [hit_eq] at h1
          have hsub : ({x, x'} : Finset V) ⊆ L.val ∩ G.neighborFinset u := by
            intro a ha
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact mem_inter.mpr ⟨hx, (G.mem_neighborFinset _ _).mpr xu.symm⟩
            · exact mem_inter.mpr ⟨hx'L, (G.mem_neighborFinset _ _).mpr ux'⟩
          have := card_le_card hsub
          rw [card_pair (Ne.symm heq)] at this
          omega
        have huz : u ≠ z := fun e => hux' (e ▸ x'z.symm)
        have hzu : G.Adj z u := (triangle P.val).isClique hz huP huz.symm
        have hnv : ¬ G.Adj z x := fun zx => hux' (by
          have h1 := partner_hit_root h P hz
          rw [hit_eq] at h1
          have hsub : ({x, x'} : Finset V) ⊆ L.val ∩ G.neighborFinset z := by
            intro a ha
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact mem_inter.mpr ⟨hx, (G.mem_neighborFinset _ _).mpr zx⟩
            · exact mem_inter.mpr ⟨hx'L, (G.mem_neighborFinset _ _).mpr x'z.symm⟩
          have := card_le_card hsub
          rw [card_pair (Ne.symm heq)] at this
          omega)
        have hzx_ac : x ∈ across G z := mem_across.mpr ⟨hzx, hnv⟩
        have hx'com : x' ∈ common G z x := mem_common.mpr ⟨x'z.symm, hxx'⟩
        have hucom : u ∈ common G z x := mem_common.mpr ⟨hzu, xu⟩
        have hvcom : v ∈ common G z x := mem_common.mpr ⟨vz.symm, xv⟩
        have hux'ne : u ≠ x' := fun e => disjoint_left.mp (partner_disjoint_root h P) hx'L (e ▸ huP)
        have hpair : common G z x = {x', u} :=
          (eq_of_subset_of_card_le (insert_subset hx'com (singleton_subset_iff.mpr hucom))
            (by rw [two h hzx_ac, card_pair hux'ne.symm])).symm
        rw [hpair, mem_insert, mem_singleton] at hvcom
        have hvu : v = u := hvcom.resolve_left hvx'
        exact (hvU (mem_partnerUnion.mpr ⟨P, mem_univ P, hvu ▸ huP⟩)).elim
  rw [sum_congr rfl he, sum_ite_eq']

open scoped Classical

noncomputable def partnerComps (L : Lines G) :
    Finset (partnerGraph L).ConnectedComponent :=
  univ.image (partnerGraph L).connectedComponentMk

noncomputable def compSet (L : Lines G) (C : (partnerGraph L).ConnectedComponent) :
    Finset (Partners L) :=
  univ.filter fun P => (partnerGraph L).connectedComponentMk P = C

def IsClosedComp (L : Lines G) (C : (partnerGraph L).ConnectedComponent) : Prop :=
  ∀ P ∈ compSet L C, saturated L P

noncomputable def closedComps (L : Lines G) :
    Finset (partnerGraph L).ConnectedComponent :=
  (partnerComps L).filter (IsClosedComp L)

noncomputable def saturatedPartners (L : Lines G) : Finset (Partners L) :=
  univ.filter (saturated L)

noncomputable def unsaturatedPartners (L : Lines G) : Finset (Partners L) :=
  univ.filter fun P => ¬ saturated L P

lemma mem_partnerComps (L : Lines G) (C : (partnerGraph L).ConnectedComponent) :
    C ∈ partnerComps L := by
  obtain ⟨P, rfl⟩ := SimpleGraph.ConnectedComponent.exists.mp ⟨C, rfl⟩
  exact mem_image.mpr ⟨P, mem_univ P, rfl⟩

lemma mem_compSet {L : Lines G} {C : (partnerGraph L).ConnectedComponent} {P : Partners L} :
    P ∈ compSet L C ↔ (partnerGraph L).connectedComponentMk P = C := by
  simp [compSet]

lemma compSet_nonempty (L : Lines G) (C : (partnerGraph L).ConnectedComponent) :
    (compSet L C).Nonempty := by
  obtain ⟨P, rfl⟩ := SimpleGraph.ConnectedComponent.exists.mp ⟨C, rfl⟩
  exact ⟨P, mem_compSet.mpr rfl⟩

lemma compSet_disjoint (L : Lines G) {C₁ C₂ : (partnerGraph L).ConnectedComponent}
    (hne : C₁ ≠ C₂) : Disjoint (compSet L C₁) (compSet L C₂) := by
  rw [disjoint_left]
  intro P h1 h2
  exact hne ((mem_compSet.mp h1).symm.trans (mem_compSet.mp h2))

lemma mem_closedComps {L : Lines G} {C : (partnerGraph L).ConnectedComponent} :
    C ∈ closedComps L ↔ IsClosedComp L C := by
  simp [closedComps, mem_partnerComps]

lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] {S : Finset α}
    (f : α → α) (hmem : ∀ a ∈ S, f a ∈ S) (hne : ∀ a ∈ S, f a ≠ a)
    (hinv : ∀ a ∈ S, f (f a) = a) : Even S.card := by
  have hz : ((S.card : ℕ) : ZMod 2) = 0 := by
    rw [show ((S.card : ℕ) : ZMod 2) = ∑ _a ∈ S, (1 : ZMod 2) by simp]
    exact Finset.sum_involution (fun a _ => f a) (fun _ _ => by decide)
      (fun a ha _ hfa => (hne a ha hfa).elim) hmem hinv
  exact (ZMod.natCast_eq_zero_iff_even).mp hz

theorem closedComp_even_card (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {C : (partnerGraph L).ConnectedComponent} (hC : IsClosedComp L C) :
    Even (compSet L C).card := by
  obtain ⟨x, hxL⟩ := card_pos.mp (show 0 < L.val.card by rw [(triangle L).card_eq]; omega)
  have hmate : ∀ P : Partners L, P ∈ compSet L C →
      ∃ Q ∈ compSet L C, Q ≠ P ∧
        ∃ y ∈ P.val.val, ∃ w ∈ Q.val.val, G.Adj x y ∧ G.Adj x w ∧ G.Adj y w := by
    intro P hP
    obtain ⟨y, hyP, xy, _⟩ := root_exists_partner_neighbor h P hxL
    obtain ⟨w, xw, yw⟩ := Diagonal.triangle h xy
    have hsat := hC P hP
    obtain ⟨Q, hQP, z, hzQ, yz⟩ := hsat y hyP
    have hzw := (partner_vertex_unique_outside_neighbor h hQP.symm hxL hyP xy xw yw hzQ).mp yz
    have hadj : (partnerGraph L).Adj P Q :=
      (partnerGraph_adj_iff L P Q).mpr ⟨hQP.symm, y, hyP, z, hzQ, yz⟩
    have hQ : Q ∈ compSet L C :=
      mem_compSet.mpr ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans
        (mem_compSet.mp hP))
    exact ⟨Q, hQ, hQP, y, hyP, w, hzw ▸ hzQ, xy, xw, yw⟩
  let f : Partners L → Partners L := fun P =>
    if hP : P ∈ compSet L C then Classical.choose (hmate P hP) else P
  refine even_card_of_fpf_involution f ?_ ?_ ?_
  · intro P hP
    rw [show f P = Classical.choose (hmate P hP) from dite_eq_left hP]
    exact (Classical.choose_spec (hmate P hP)).1
  · intro P hP
    rw [show f P = Classical.choose (hmate P hP) from dite_eq_left hP]
    exact (Classical.choose_spec (hmate P hP)).2.1
  · intro P hP
    have hfP : f P = Classical.choose (hmate P hP) := dite_eq_left hP
    have hspec1 := Classical.choose_spec (hmate P hP)
    set Q := Classical.choose (hmate P hP)
    have hQ : Q ∈ compSet L C := hspec1.1
    obtain ⟨y, hyP, w, hwQ, xy, xw, yw⟩ := hspec1.2.2
    have hfQ : f Q = Classical.choose (hmate Q hQ) := dite_eq_left hQ
    have hspec2 := Classical.choose_spec (hmate Q hQ)
    set R := Classical.choose (hmate Q hQ)
    obtain ⟨w', hw'Q, y', hy'R, xw', xy', w'y'⟩ := hspec2.2.2
    obtain ⟨_, _, _, hQuniq⟩ := root_exists_partner_neighbor h Q hxL
    have hww' : w' = w := (hQuniq w' hw'Q xw').trans (hQuniq w hwQ xw).symm
    subst hww'
    have hyy' : y' = y := unique h xw' xy' w'y' xy yw.symm
    subst hyy'
    rw [hfP, hfQ]
    by_contra hRP
    exact disjoint_left.mp (partners_pairwise_disjoint h hRP) hy'R hyP

theorem closedComp_two_le_card (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {C : (partnerGraph L).ConnectedComponent} (hC : IsClosedComp L C) :
    2 ≤ (compSet L C).card := by
  obtain ⟨k, hk⟩ := closedComp_even_card h hC
  have hpos := card_pos.mpr (compSet_nonempty L C)
  omega

theorem closedComp_hit_eq_three (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {C : (partnerGraph L).ConnectedComponent} (hC : IsClosedComp L C)
    {v : V} (hv : v ∈ partnerUnion L (compSet L C)) :
    hit G (partnerUnion L (compSet L C)) v = 3 := by
  obtain ⟨P, hPC, hvP⟩ := mem_partnerUnion.mp hv
  obtain ⟨x, hxL, xv, _⟩ := partner_exists_root_neighbor h P hvP
  obtain ⟨w, xw, vw⟩ := Diagonal.triangle h xv
  obtain ⟨Q₀, hQ₀P, z, hzQ₀, vz⟩ := hC P hPC v hvP
  have hzw := (partner_vertex_unique_outside_neighbor h hQ₀P.symm hxL hvP xv xw vw hzQ₀).mp vz
  have hwQ₀ : w ∈ Q₀.val.val := hzw ▸ hzQ₀
  have hadj : (partnerGraph L).Adj P Q₀ :=
    (partnerGraph_adj_iff L P Q₀).mpr ⟨hQ₀P.symm, v, hvP, z, hzQ₀, vz⟩
  have hQ₀C : Q₀ ∈ (compSet L C).erase P :=
    mem_erase.mpr ⟨hQ₀P, mem_compSet.mpr
      ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans
        (mem_compSet.mp hPC))⟩
  rw [hit_partnerUnion h L (compSet L C) v, ← add_sum_erase _ _ hPC, inside P.val hvP]
  have hrest : ∑ Q ∈ (compSet L C).erase P, hit G Q.val.val v = 1 := by
    rw [sum_eq_single Q₀]
    · rw [partner_hit_other h hQ₀P.symm hxL hvP xv xw vw, ite_eq_left hwQ₀]
    · intro Q hQ hQQ₀
      have hQP : P ≠ Q := (mem_erase.mp hQ).1.symm
      rw [partner_hit_other h hQP hxL hvP xv xw vw]
      have hwQ : w ∉ Q.val.val :=
        fun hm => disjoint_left.mp (partners_pairwise_disjoint h hQQ₀) hm hwQ₀
      simp [hwQ]
    · intro hno
      exact (hno hQ₀C).elim
  omega

theorem closedComp_mass (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {C : (partnerGraph L).ConnectedComponent} (hC : IsClosedComp L C) :
    mass G (partnerUnion L (compSet L C)) (partnerUnion L (compSet L C)) =
      9 * (compSet L C).card := by
  unfold mass
  rw [sum_congr rfl fun v hv => closedComp_hit_eq_three h hC hv, sum_const,
    card_partnerUnion h L (compSet L C), nsmul_eq_mul]
  push_cast
  ring

omit [Fintype V] in
lemma mark_mul_self (A : Finset V) (v : V) : mark A v * mark A v = mark A v := by
  unfold mark
  split <;> norm_num

omit [Fintype V] in
lemma mark_mul_disjoint {A B : Finset V} (hd : Disjoint A B) (v : V) :
    mark A v * mark B v = 0 := by
  unfold mark
  by_cases ha : v ∈ A
  · simp [ha, disjoint_left.mp hd ha]
  · simp [ha]

theorem partnerUnion_moment_sq (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (S : Finset (Partners L)) :
    ∑ v : V, ((S.card : ℤ) + 3 * (S.card : ℤ) * mark L.val v -
        (S.card : ℤ) * hit G L.val v + 6 * mark (partnerUnion L S) v -
        2 * hit G (partnerUnion L S) v) ^ 2 =
      28 * (9 * (S.card : ℤ) - mass G (partnerUnion L S) (partnerUnion L S)) := by
  set p : ℤ := (S.card : ℤ)
  set U : Finset V := partnerUnion L S
  have hUcard : (U.card : ℤ) = 3 * p := by
    rw [show U = partnerUnion L S from rfl, card_partnerUnion h L S]
    push_cast
    rfl
  have hLcard : (L.val.card : ℤ) = 3 := by
    exact_mod_cast (triangle L).card_eq
  have hdLU : Disjoint L.val U := disjoint_root_partnerUnion h L S
  have hLUinter : ((L.val ∩ U).card : ℤ) = 0 := by
    rw [disjoint_iff_inter_eq_empty.mp hdLU, card_empty, Nat.cast_zero]
  have hmLL : mass G L.val L.val = 6 := mass_root_self L
  have hmLU : mass G L.val U = 3 * p := mass_root_partnerUnion h L S
  have hmUL : mass G U L.val = 3 * p := by rw [mass_symm, hmLU]
  have h1 : ∑ _v : V, (1 : ℤ) = 99 := by
    rw [sum_const, card_univ, h.card]
    norm_num
  have hma : ∑ v : V, mark L.val v = 3 := by rw [mark_sum, hLcard]
  have hmc : ∑ v : V, mark U v = 3 * p := by rw [mark_sum, hUcard]
  have hhb : ∑ v : V, hit G L.val v = 42 := by rw [total h, hLcard]; norm_num
  have hhd : ∑ v : V, hit G U v = 42 * p := by rw [total h, hUcard]; ring
  have ha2 : ∑ v : V, mark L.val v * mark L.val v = 3 := by
    simp_rw [mark_mul_self]; exact hma
  have hc2 : ∑ v : V, mark U v * mark U v = 3 * p := by
    simp_rw [mark_mul_self]; exact hmc
  have hac : ∑ v : V, mark L.val v * mark U v = 0 := by
    simp_rw [mark_mul_disjoint hdLU]; simp
  have hab : ∑ v : V, mark L.val v * hit G L.val v = 6 := by
    rw [sum_mark_hit, hmLL]
  have had : ∑ v : V, mark L.val v * hit G U v = 3 * p := by
    rw [sum_mark_hit, hmLU]
  have hcb : ∑ v : V, mark U v * hit G L.val v = 3 * p := by
    rw [sum_mark_hit, hmUL]
  have hcd : ∑ v : V, mark U v * hit G U v = mass G U U := sum_mark_hit U U
  have hb2 : ∑ v : V, hit G L.val v * hit G L.val v = 48 := by
    rw [moment h, inter_self, hLcard, hmLL]; norm_num
  have hbd : ∑ v : V, hit G L.val v * hit G U v = 15 * p := by
    rw [moment h, hLUinter, hLcard, hUcard, hmLU]; ring
  have hd2 : ∑ v : V, hit G U v * hit G U v = 18 * p * p + 36 * p - mass G U U := by
    rw [moment h, inter_self, hUcard]; ring
  have hexp : ∀ v : V,
      (p + 3 * p * mark L.val v - p * hit G L.val v + 6 * mark U v - 2 * hit G U v) ^ 2 =
        p ^ 2 * 1 +
        (9 * p ^ 2) * (mark L.val v * mark L.val v) +
        (p ^ 2) * (hit G L.val v * hit G L.val v) +
        36 * (mark U v * mark U v) +
        4 * (hit G U v * hit G U v) +
        (6 * p ^ 2) * mark L.val v +
        (-2 * p ^ 2) * hit G L.val v +
        (12 * p) * mark U v +
        (-4 * p) * hit G U v +
        (-6 * p ^ 2) * (mark L.val v * hit G L.val v) +
        (36 * p) * (mark L.val v * mark U v) +
        (-12 * p) * (mark L.val v * hit G U v) +
        (-12 * p) * (mark U v * hit G L.val v) +
        (4 * p) * (hit G L.val v * hit G U v) +
        (-24) * (mark U v * hit G U v) := fun v => by ring
  rw [sum_congr rfl fun v _ => hexp v]
  simp only [sum_add_distrib, ← mul_sum, h1, ha2, hb2, hc2, hd2, hma, hhb, hmc, hhd,
    hab, hac, had, hcb, hbd, hcd]
  ring

theorem closedComp_int_identity (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {C : (partnerGraph L).ConnectedComponent} (hC : IsClosedComp L C) (v : V) :
    ((compSet L C).card : ℤ) + 3 * ((compSet L C).card : ℤ) * mark L.val v -
      ((compSet L C).card : ℤ) * hit G L.val v + 6 * mark (partnerUnion L (compSet L C)) v -
      2 * hit G (partnerUnion L (compSet L C)) v = 0 := by
  have hsq := partnerUnion_moment_sq h L (compSet L C)
  rw [closedComp_mass h hC] at hsq
  have hzero : ∑ u : V, (((compSet L C).card : ℤ) +
      3 * ((compSet L C).card : ℤ) * mark L.val u -
      ((compSet L C).card : ℤ) * hit G L.val u +
      6 * mark (partnerUnion L (compSet L C)) u -
      2 * hit G (partnerUnion L (compSet L C)) u) ^ 2 = 0 := by
    linarith
  have hv := (sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg _).mp hzero v (mem_univ v)
  exact pow_eq_zero_iff two_ne_zero |>.mp hv

theorem closedComp_exterior_hit (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {C : (partnerGraph L).ConnectedComponent} (hC : IsClosedComp L C)
    {v : V} (hd : distant G L.val v) :
    2 * hit G (partnerUnion L (compSet L C)) v = (compSet L C).card := by
  have hvU : v ∉ partnerUnion L (compSet L C) := by
    intro hvU
    obtain ⟨P, _, hvP⟩ := mem_partnerUnion.mp hvU
    have h1 := partner_hit_root h P hvP
    have h0 := hd.2
    omega
  have hid := closedComp_int_identity h hC v
  rw [mark_zero L.val hd.1, mark_zero _ hvU, hd.2] at hid
  linarith

lemma seidel_mulVec_indicator (A : Finset V) (v : V) :
    (seidel G *ᵥ fun u => if u ∈ A then (1 : ZMod 7) else 0) v =
      (mark A v : ZMod 7) + 2 * (hit G A v : ZMod 7) - (A.card : ZMod 7) := by
  simp only [mulVec, dotProduct, seidel, of_apply, mul_ite, mul_one, mul_zero, ← sum_filter,
    filter_mem_eq_inter, univ_inter]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq,
    mark, hit, Int.cast_sum, sum_const, nsmul_eq_mul, mul_one]
  by_cases hv : v ∈ A <;> simp [hv]

theorem closedComp_seidel_eq (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {C : (partnerGraph L).ConnectedComponent} (hC : IsClosedComp L C) :
    seidel G *ᵥ (fun u => if u ∈ partnerUnion L (compSet L C) then (1 : ZMod 7) else 0) =
      (3 * ((compSet L C).card : ZMod 7)) •
        (seidel G *ᵥ fun u => if u ∈ L.val then (1 : ZMod 7) else 0) := by
  funext v
  rw [Pi.smul_apply, smul_eq_mul, seidel_mulVec_indicator, seidel_mulVec_indicator,
    card_partnerUnion h L (compSet L C), (triangle L).card_eq]
  have hid := congrArg (Int.cast : ℤ → ZMod 7) (closedComp_int_identity h hC v)
  push_cast at hid ⊢
  have h7 : (7 : ZMod 7) = 0 := by decide
  linear_combination -hid + ((mark (partnerUnion L (compSet L C)) v : ZMod 7) +
    ((compSet L C).card : ZMod 7) - ((compSet L C).card : ZMod 7) * (hit G L.val v : ZMod 7)) * h7

lemma rook_three_clique {S : Finset (Fin 3 × Fin 3)} (hS : rook.IsNClique 3 S) :
    (∃ i : Fin 3, S = univ.image fun j => (i, j)) ∨
    (∃ j : Fin 3, S = univ.image fun i => (i, j)) := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by rw [hS.card_eq]; omega)
  have h1 : rook.Adj a b := hS.isClique ha hb hab
  have he : ((S.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hS.card_eq]
  obtain ⟨c, hc⟩ := card_eq_one.mp he
  have hcm : c ∈ (S.erase a).erase b := by rw [hc]; simp
  obtain ⟨hcb, hca, hcS⟩ := (show c ≠ b ∧ c ≠ a ∧ c ∈ S by simpa only [mem_erase] using hcm)
  have h2 : rook.Adj a c := hS.isClique ha hcS hca.symm
  have h3 : rook.Adj b c := hS.isClique hb hcS hcb.symm
  change (a.1 ≠ b.1 ∧ a.2 = b.2) ∨ (a.2 ≠ b.2 ∧ a.1 = b.1) at h1
  change (a.1 ≠ c.1 ∧ a.2 = c.2) ∨ (a.2 ≠ c.2 ∧ a.1 = c.1) at h2
  change (b.1 ≠ c.1 ∧ b.2 = c.2) ∨ (b.2 ≠ c.2 ∧ b.1 = c.1) at h3
  have hS3 : S = {a, b, c} := by
    rw [← insert_erase ha, ← insert_erase (mem_erase.mpr ⟨hab.symm, hb⟩), hc]
  rcases h1 with ⟨hab1, hab2⟩ | ⟨hab2, hab1⟩
  · right
    refine ⟨a.2, eq_of_subset_of_card_le ?_ ?_⟩
    · intro p hp
      rw [hS3, mem_insert, mem_insert, mem_singleton] at hp
      have hc2 : c.2 = a.2 := by
        rcases h2 with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact h'.symm
        · rcases h3 with ⟨_, h''⟩ | ⟨_, h''⟩
          · exact h''.symm.trans hab2.symm
          · exact (hab1 (h'.trans h''.symm)).elim
      rcases hp with hpa | hpb | hpc
      · rw [hpa]; exact mem_image.mpr ⟨a.1, mem_univ _, Prod.ext rfl rfl⟩
      · rw [hpb]; exact mem_image.mpr ⟨b.1, mem_univ _, Prod.ext rfl hab2⟩
      · rw [hpc]; exact mem_image.mpr ⟨c.1, mem_univ _, Prod.ext rfl hc2.symm⟩
    · rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ,
        Fintype.card_fin, hS.card_eq]
  · left
    refine ⟨a.1, eq_of_subset_of_card_le ?_ ?_⟩
    · intro p hp
      rw [hS3, mem_insert, mem_insert, mem_singleton] at hp
      have hc1 : c.1 = a.1 := by
        rcases h2 with ⟨_, h'⟩ | ⟨_, h'⟩
        · rcases h3 with ⟨_, h''⟩ | ⟨_, h''⟩
          · exact (hab2 (h'.trans h''.symm)).elim
          · exact (hab1.trans h'').symm
        · exact h'.symm
      rcases hp with hpa | hpb | hpc
      · rw [hpa]; exact mem_image.mpr ⟨a.2, mem_univ _, Prod.ext rfl rfl⟩
      · rw [hpb]; exact mem_image.mpr ⟨b.2, mem_univ _, Prod.ext hab1 rfl⟩
      · rw [hpc]; exact mem_image.mpr ⟨c.2, mem_univ _, Prod.ext hc1.symm rfl⟩
    · rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_univ,
        Fintype.card_fin, hS.card_eq]

lemma grid_row_closedComp (h : G.IsSRGWith 99 14 1 2) {L : Lines G} {R : Finset V}
    (e : rook ≃g G.induce (R : Set V)) (i₀ : Fin 3)
    (hL : L.val = univ.image fun j : Fin 3 => (e (i₀, j)).val) :
    ∃ C ∈ closedComps L, (compSet L C).card = 2 ∧
      L.val ∪ partnerUnion L (compSet L C) = R := by
  let f : Fin 3 × Fin 3 → V := fun p => (e p).val
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hf_adj : ∀ p q, G.Adj (f p) (f q) ↔ rook.Adj p q := fun p q => e.map_rel_iff
  let row : Fin 3 → Finset V := fun i => univ.image fun j : Fin 3 => f (i, j)
  have hrow_card : ∀ i, (row i).card = 3 := fun i => by
    rw [card_image_of_injective _ (fun j₁ j₂ h => congrArg Prod.snd (hf_inj h)),
      card_univ, Fintype.card_fin]
  have hrow_clique : ∀ i, G.IsNClique 3 (row i) := by
    intro i
    refine ⟨?_, hrow_card i⟩
    intro u hu v hv huv
    obtain ⟨j₁, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j₂, _, rfl⟩ := mem_image.mp hv
    have hj : j₁ ≠ j₂ := fun h' => huv (by rw [h'])
    exact (hf_adj _ _).mpr (Or.inr ⟨hj, rfl⟩)
  have hrow_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (row i₁) (row i₂) := by
    intro i₁ i₂ hne
    rw [disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨j₁, _, rfl⟩ := mem_image.mp hv₁
    obtain ⟨j₂, _, hEq⟩ := mem_image.mp hv₂
    exact hne (congrArg Prod.fst (hf_inj hEq)).symm
  have hrow_mass : ∀ i₁ i₂, i₁ ≠ i₂ → mass G (row i₁) (row i₂) = 3 := by
    intro i₁ i₂ hne
    unfold mass hit
    rw [sum_image (fun j₁ _ j₂ _ h => congrArg Prod.snd (hf_inj h))]
    have hhit : ∀ j₁ : Fin 3, ∑ y ∈ row i₂, edge G (f (i₁, j₁)) y = 1 := by
      intro j₁
      rw [sum_image (fun j₂ _ j₃ _ h => congrArg Prod.snd (hf_inj h))]
      rw [sum_eq_single j₁]
      · simp only [edge]
        exact ite_eq_left ((hf_adj (i₁, j₁) (i₂, j₁)).mpr (Or.inl ⟨hne, rfl⟩))
      · intro j₂ _ hjne
        simp only [edge, ite_eq_right_iff]
        intro hadj
        rcases (hf_adj (i₁, j₁) (i₂, j₂)).mp hadj with ⟨_, h2⟩ | ⟨_, h1⟩
        · exact (hjne h2.symm).elim
        · exact (hne h1).elim
      · simp
    rw [sum_congr rfl fun j₁ _ => hhit j₁]
    simp
  let i₁ : Fin 3 := i₀ + 1
  let i₂ : Fin 3 := i₀ + 2
  have h01 : i₀ ≠ i₁ := by fin_cases i₀ <;> decide
  have h02 : i₀ ≠ i₂ := by fin_cases i₀ <;> decide
  have h12 : i₁ ≠ i₂ := by fin_cases i₀ <;> decide
  let M₁ : Lines G := ⟨row i₁, SimpleGraph.mem_cliqueFinset_iff.mpr (hrow_clique i₁)⟩
  let M₂ : Lines G := ⟨row i₂, SimpleGraph.mem_cliqueFinset_iff.mpr (hrow_clique i₂)⟩
  have hP₁ : gram G L M₁ = 4 := (prism_iff h L M₁).mpr
    (mem_bases.mpr ⟨triangle L, hrow_clique i₁, hL ▸ hrow_disj i₀ i₁ h01,
      hL ▸ hrow_mass i₀ i₁ h01⟩)
  have hP₂ : gram G L M₂ = 4 := (prism_iff h L M₂).mpr
    (mem_bases.mpr ⟨triangle L, hrow_clique i₂, hL ▸ hrow_disj i₀ i₂ h02,
      hL ▸ hrow_mass i₀ i₂ h02⟩)
  let P₁ : Partners L := ⟨M₁, hP₁⟩
  let P₂ : Partners L := ⟨M₂, hP₂⟩
  have hPne : P₁ ≠ P₂ := by
    intro hEq
    have hrowEq : row i₁ = row i₂ := congrArg (fun P => P.val.val) hEq
    have hf0 : f (i₁, 0) ∈ row i₂ := hrowEq ▸ mem_image.mpr ⟨0, mem_univ _, rfl⟩
    exact disjoint_left.mp (hrow_disj i₁ i₂ h12) (mem_image.mpr ⟨0, mem_univ _, rfl⟩) hf0
  have hadj12 : (partnerGraph L).Adj P₁ P₂ := ⟨hPne, by rw [show P₁.val.val = row i₁ from rfl,
    show P₂.val.val = row i₂ from rfl, hrow_mass i₁ i₂ h12]; decide⟩
  have hsat1 : saturated L P₁ := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact ⟨P₂, hPne.symm, f (i₂, j), mem_image.mpr ⟨j, mem_univ _, rfl⟩,
      (hf_adj _ _).mpr (Or.inl ⟨h12, rfl⟩)⟩
  have hsat2 : saturated L P₂ := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact ⟨P₁, hPne, f (i₁, j), mem_image.mpr ⟨j, mem_univ _, rfl⟩,
      (hf_adj _ _).mpr (Or.inl ⟨h12.symm, rfl⟩)⟩
  have hstep : ∀ {A B : Partners L}, (A = P₁ ∨ A = P₂) → (partnerGraph L).Adj A B →
      B = P₁ ∨ B = P₂ := by
    intro A B hA hAB
    obtain ⟨hneAB, y, hyA, z, hzB, yz⟩ := (partnerGraph_adj_iff L A B).mp hAB
    rcases hA with rfl | rfl
    · right
      obtain ⟨j, _, rfl⟩ := mem_image.mp hyA
      have hx : f (i₀, j) ∈ L.val := hL ▸ mem_image.mpr ⟨j, mem_univ _, rfl⟩
      have hxy : G.Adj (f (i₀, j)) (f (i₁, j)) := (hf_adj _ _).mpr (Or.inl ⟨h01, rfl⟩)
      have hxw : G.Adj (f (i₀, j)) (f (i₂, j)) := (hf_adj _ _).mpr (Or.inl ⟨h02, rfl⟩)
      have hyw : G.Adj (f (i₁, j)) (f (i₂, j)) := (hf_adj _ _).mpr (Or.inl ⟨h12, rfl⟩)
      have hzw := (partner_vertex_unique_outside_neighbor h hneAB hx hyA hxy hxw hyw hzB).mp yz
      by_contra hBP₂
      exact disjoint_left.mp (partners_pairwise_disjoint h hBP₂) (hzw ▸ hzB)
        (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    · left
      obtain ⟨j, _, rfl⟩ := mem_image.mp hyA
      have hx : f (i₀, j) ∈ L.val := hL ▸ mem_image.mpr ⟨j, mem_univ _, rfl⟩
      have hxy : G.Adj (f (i₀, j)) (f (i₂, j)) := (hf_adj _ _).mpr (Or.inl ⟨h02, rfl⟩)
      have hxw : G.Adj (f (i₀, j)) (f (i₁, j)) := (hf_adj _ _).mpr (Or.inl ⟨h01, rfl⟩)
      have hyw : G.Adj (f (i₂, j)) (f (i₁, j)) := (hf_adj _ _).mpr (Or.inl ⟨h12.symm, rfl⟩)
      have hzw := (partner_vertex_unique_outside_neighbor h hneAB hx hyA hxy hxw hyw hzB).mp yz
      by_contra hBP₁
      exact disjoint_left.mp (partners_pairwise_disjoint h hBP₁) (hzw ▸ hzB)
        (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
  have hwalk : ∀ {A B : Partners L}, (partnerGraph L).Walk A B →
      (A = P₁ ∨ A = P₂) → (B = P₁ ∨ B = P₂) := by
    intro A B w
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun hA => ih (hstep hA hadj)
  let C := (partnerGraph L).connectedComponentMk P₁
  have hcomp : compSet L C = {P₁, P₂} := by
    ext Q
    rw [mem_compSet, SimpleGraph.ConnectedComponent.eq, mem_insert, mem_singleton]
    constructor
    · intro hreach
      obtain ⟨w⟩ := hreach.symm
      exact hwalk w (Or.inl rfl)
    · rintro (rfl | rfl)
      · exact SimpleGraph.Reachable.refl _
      · exact hadj12.symm.reachable
  have hclosed : C ∈ closedComps L := by
    rw [mem_closedComps]
    intro Q hQ
    rw [hcomp, mem_insert, mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact hsat1
    · exact hsat2
  refine ⟨C, hclosed, by rw [hcomp, card_pair hPne], ?_⟩
  ext v
  simp only [mem_union, mem_partnerUnion, hcomp, mem_insert, mem_singleton]
  constructor
  · rintro (hvL | ⟨Q, rfl | rfl, hvQ⟩)
    · rw [hL] at hvL
      obtain ⟨j, _, rfl⟩ := mem_image.mp hvL
      exact (e (i₀, j)).property
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hvQ
      exact (e (i₁, j)).property
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hvQ
      exact (e (i₂, j)).property
  · intro hvR
    obtain ⟨⟨i, j⟩, hij⟩ := e.surjective ⟨v, hvR⟩
    have hvf : f (i, j) = v := congrArg Subtype.val hij
    have hi : i = i₀ ∨ i = i₁ ∨ i = i₂ := by fin_cases i₀ <;> fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · left; rw [hL]; exact mem_image.mpr ⟨j, mem_univ _, hvf⟩
    · right; exact ⟨P₁, Or.inl rfl, mem_image.mpr ⟨j, mem_univ _, hvf⟩⟩
    · right; exact ⟨P₂, Or.inr rfl, mem_image.mpr ⟨j, mem_univ _, hvf⟩⟩

theorem grid_gives_closedComp (h : G.IsSRGWith 99 14 1 2) {L : Lines G} {R : Finset V}
    (gR : R ∈ grids G) (hLR : L.val ⊆ R) :
    ∃ C ∈ closedComps L, (compSet L C).card = 2 ∧
      L.val ∪ partnerUnion L (compSet L C) = R := by
  obtain ⟨e⟩ := (grid_iff h).mp gR
  let S₀ : Finset (Fin 3 × Fin 3) := univ.filter fun p => (e p).val ∈ L.val
  have hS₀img : S₀.image (fun p => (e p).val) = L.val := by
    ext v
    simp only [mem_image, S₀, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hvL
      obtain ⟨p, hp⟩ := e.surjective ⟨v, hLR hvL⟩
      have hpv : (e p).val = v := congrArg Subtype.val hp
      exact ⟨p, hpv.symm ▸ hvL, hpv⟩
  have hf_inj : Function.Injective (fun p : Fin 3 × Fin 3 => (e p).val) :=
    Subtype.val_injective.comp e.injective
  have hS₀card : S₀.card = 3 := by
    have := congrArg Finset.card hS₀img
    rw [card_image_of_injective _ hf_inj, (triangle L).card_eq] at this
    exact this
  have hS₀clique : rook.IsNClique 3 S₀ := by
    refine ⟨?_, hS₀card⟩
    intro p hp q hq hpq
    have hpL : (e p).val ∈ L.val := (mem_filter.mp hp).2
    have hqL : (e q).val ∈ L.val := (mem_filter.mp hq).2
    have hne : (e p).val ≠ (e q).val := fun h' => hpq (hf_inj h')
    exact e.map_rel_iff.mp ((triangle L).isClique hpL hqL hne)
  rcases rook_three_clique hS₀clique with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · apply grid_row_closedComp h e i₀
    rw [← hS₀img, hi₀, image_image]
    rfl
  · let swap : rook ≃g rook :=
      { toEquiv := Equiv.prodComm (Fin 3) (Fin 3)
        map_rel_iff' := by
          rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
          change (a₂ ≠ b₂ ∧ a₁ = b₁) ∨ (a₁ ≠ b₁ ∧ a₂ = b₂) ↔
            (a₁ ≠ b₁ ∧ a₂ = b₂) ∨ (a₂ ≠ b₂ ∧ a₁ = b₁)
          exact or_comm }
    apply grid_row_closedComp h (swap.trans e) j₀
    rw [← hS₀img, hj₀, image_image]
    rfl

theorem closedComp_card_two_iff_grid (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {C : (partnerGraph L).ConnectedComponent} (hC : C ∈ closedComps L) :
    (compSet L C).card = 2 ↔ L.val ∪ partnerUnion L (compSet L C) ∈ grids G := by
  have hcl := mem_closedComps.mp hC
  have hdisj := disjoint_root_partnerUnion h L (compSet L C)
  constructor
  · intro h2
    refine mem_grids.mpr ⟨?_, ?_⟩
    · rw [card_union_of_disjoint hdisj, (triangle L).card_eq,
        card_partnerUnion h L (compSet L C), h2]
    · intro x hx
      unfold hit
      rw [sum_union hdisj]
      change hit G L.val x + hit G (partnerUnion L (compSet L C)) x = 4
      rcases mem_union.mp hx with hxL | hxU
      · rw [inside L hxL, hit_partnerUnion h L (compSet L C) x,
          sum_congr rfl fun P _ => root_hit_partner h P hxL, sum_const, h2]
        norm_num
      · obtain ⟨P, _, hxP⟩ := mem_partnerUnion.mp hxU
        rw [partner_hit_root h P hxP, closedComp_hit_eq_three h hcl hxU]
        norm_num
  · intro gR
    have hcard := (mem_grids.mp gR).1
    rw [card_union_of_disjoint hdisj, (triangle L).card_eq,
      card_partnerUnion h L (compSet L C)] at hcard
    omega

theorem gridCount_le_closedComps (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    ((grids G).filter fun R => L.val ⊆ R).card ≤ (closedComps L).card := by
  have hex : ∀ R : ↥((grids G).filter fun R => L.val ⊆ R),
      ∃ C ∈ closedComps L, L.val ∪ partnerUnion L (compSet L C) = R.val := by
    intro R
    obtain ⟨gR, hLR⟩ := mem_filter.mp R.property
    obtain ⟨C, hC, _, hEq⟩ := grid_gives_closedComp h gR hLR
    exact ⟨C, hC, hEq⟩
  choose g hgC hgEq using hex
  let φ : ↥((grids G).filter fun R => L.val ⊆ R) → ↥(closedComps L) := fun R => ⟨g R, hgC R⟩
  have hinj : Function.Injective φ := by
    intro R₁ R₂ h12
    have hg : g R₁ = g R₂ := congrArg Subtype.val h12
    exact Subtype.ext ((hgEq R₁).symm.trans (hg ▸ hgEq R₂))
  have := Fintype.card_le_of_injective φ hinj
  simpa only [Fintype.card_coe] using this

theorem closedComps_card_two_eq_gridCount (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    ((closedComps L).filter fun C => (compSet L C).card = 2).card =
      ((grids G).filter fun R => L.val ⊆ R).card := by
  apply le_antisymm
  · let φ : ↥((closedComps L).filter fun C => (compSet L C).card = 2) →
        ↥((grids G).filter fun R => L.val ⊆ R) := fun C =>
      ⟨L.val ∪ partnerUnion L (compSet L C.val),
        mem_filter.mpr ⟨(closedComp_card_two_iff_grid h (mem_filter.mp C.property).1).mp
          (mem_filter.mp C.property).2, subset_union_left⟩⟩
    have hinj : Function.Injective φ := by
      intro C₁ C₂ h12
      have hU : L.val ∪ partnerUnion L (compSet L C₁.val) =
          L.val ∪ partnerUnion L (compSet L C₂.val) := congrArg Subtype.val h12
      obtain ⟨P, hPC₁⟩ := compSet_nonempty L C₁.val
      obtain ⟨v, hvP⟩ := card_pos.mp (show 0 < P.val.val.card by rw [(triangle P.val).card_eq]; omega)
      have hv1 : v ∈ L.val ∪ partnerUnion L (compSet L C₁.val) :=
        mem_union_right _ (mem_partnerUnion.mpr ⟨P, hPC₁, hvP⟩)
      rw [hU, mem_union] at hv1
      have hv2 : v ∈ partnerUnion L (compSet L C₂.val) :=
        hv1.resolve_left (disjoint_right.mp (partner_disjoint_root h P) hvP)
      obtain ⟨Q, hQC₂, hvQ⟩ := mem_partnerUnion.mp hv2
      have hPQ : P = Q := by
        by_contra hne
        exact disjoint_left.mp (partners_pairwise_disjoint h hne) hvP hvQ
      exact Subtype.ext ((mem_compSet.mp hPC₁).symm.trans (hPQ ▸ mem_compSet.mp hQC₂))
    have := Fintype.card_le_of_injective φ hinj
    simpa only [Fintype.card_coe] using this
  · have hex : ∀ R : ↥((grids G).filter fun R => L.val ⊆ R),
        ∃ C ∈ (closedComps L).filter fun C => (compSet L C).card = 2,
          L.val ∪ partnerUnion L (compSet L C) = R.val := by
      intro R
      obtain ⟨gR, hLR⟩ := mem_filter.mp R.property
      obtain ⟨C, hC, h2, hEq⟩ := grid_gives_closedComp h gR hLR
      exact ⟨C, mem_filter.mpr ⟨hC, h2⟩, hEq⟩
    choose g hgC hgEq using hex
    let ψ : ↥((grids G).filter fun R => L.val ⊆ R) →
        ↥((closedComps L).filter fun C => (compSet L C).card = 2) := fun R => ⟨g R, hgC R⟩
    have hinj : Function.Injective ψ := by
      intro R₁ R₂ h12
      have hg : g R₁ = g R₂ := congrArg Subtype.val h12
      exact Subtype.ext ((hgEq R₁).symm.trans (hg ▸ hgEq R₂))
    have := Fintype.card_le_of_injective ψ hinj
    simpa only [Fintype.card_coe] using this

theorem card_lines_eq (h : G.IsSRGWith 99 14 1 2) : Fintype.card (Lines G) = 231 := by
  let f (x y : V) (L : Lines G) : ℤ := if x ∈ L.val ∧ y ∈ L.val ∧ x ≠ y then 1 else 0
  have he (x y : V) : edge G x y = ∑ L : Lines G, f x y L := by
    by_cases xy : G.Adj x y
    · obtain ⟨z, xz, yz⟩ := Diagonal.triangle h xy
      let L₀ : Lines G := ⟨{x, y, z}, SimpleGraph.mem_cliqueFinset_iff.mpr
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)⟩
      rw [sum_eq_single L₀]
      · simp [edge, xy, f, L₀, xy.ne]
      · intro M _ hM
        simp only [f, ite_eq_right_iff]
        rintro ⟨hxM, hyM, hxy⟩
        obtain ⟨u, xu, yu, hMeq⟩ := line_triple (triangle M) hxM hyM hxy
        exact (hM (Subtype.ext (by rw [hMeq, unique h xy xu yu xz yz]))).elim
      · simp
    · rw [edge, ite_eq_right xy]
      symm
      refine sum_eq_zero fun L _ => ?_
      simp only [f, ite_eq_right_iff]
      rintro ⟨hxL, hyL, hxy⟩
      exact (xy ((triangle L).isClique hxL hyL hxy)).elim
  have hline (L : Lines G) : ∑ x : V, ∑ y : V, f x y L = 6 := by
    have hr (x : V) : ∑ y : V, f x y L = if x ∈ L.val then 2 else 0 := by
      by_cases m : x ∈ L.val
      · have d : univ.filter (fun y => x ∈ L.val ∧ y ∈ L.val ∧ x ≠ y) = L.val.erase x := by
          ext y
          simp [m, ne_comm, and_comm]
        rw [ite_eq_left m]
        unfold f
        rw [sum_boole, d, card_erase_of_mem m, (triangle L).card_eq]
        norm_num
      · simp [f, m]
    simp_rw [hr, ← sum_filter]
    simp [(triangle L).card_eq]
  have htot : (∑ x : V, ∑ y : V, edge G x y) = ∑ L : Lines G, ∑ x : V, ∑ y : V, f x y L := by
    simp_rw [he, sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Lines G)))]
  simp_rw [degree h, hline] at htot
  simp only [sum_const, card_univ, h.card, nsmul_eq_mul] at htot
  omega

theorem grid_line_count (h : G.IsSRGWith 99 14 1 2) {R : Finset V} (gR : R ∈ grids G) :
    ((univ : Finset (Lines G)).filter fun L => L.val ⊆ R).card = 6 := by
  let f (x y : V) (L : Lines G) : ℤ := if x ∈ L.val ∧ y ∈ L.val ∧ x ≠ y then 1 else 0
  have he (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R) :
      edge G x y = ∑ L ∈ (univ : Finset (Lines G)).filter (fun L => L.val ⊆ R), f x y L := by
    by_cases xy : G.Adj x y
    · obtain ⟨z, xz, yz⟩ := Diagonal.triangle h xy
      have hzR : z ∈ R := grid_closure h gR hx hy xy.ne (mem_common.mpr ⟨xz, yz⟩)
      let L₀ : Lines G := ⟨{x, y, z}, SimpleGraph.mem_cliqueFinset_iff.mpr
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)⟩
      have hL₀R : L₀.val ⊆ R :=
        insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hzR))
      rw [sum_eq_single L₀]
      · simp [edge, xy, f, L₀, xy.ne]
      · intro M _ hM
        simp only [f, ite_eq_right_iff]
        rintro ⟨hxM, hyM, hxy⟩
        obtain ⟨u, xu, yu, hMeq⟩ := line_triple (triangle M) hxM hyM hxy
        exact (hM (Subtype.ext (by rw [hMeq, unique h xy xu yu xz yz]))).elim
      · intro hno
        exact (hno (mem_filter.mpr ⟨mem_univ L₀, hL₀R⟩)).elim
    · rw [edge, ite_eq_right xy]
      symm
      refine sum_eq_zero fun L _ => ?_
      simp only [f, ite_eq_right_iff]
      rintro ⟨hxL, hyL, hxy⟩
      exact (xy ((triangle L).isClique hxL hyL hxy)).elim
  have hline (L : Lines G) (hLR : L.val ⊆ R) : ∑ x ∈ R, ∑ y ∈ R, f x y L = 6 := by
    have hr (x : V) (hx : x ∈ R) : ∑ y ∈ R, f x y L = if x ∈ L.val then 2 else 0 := by
      by_cases m : x ∈ L.val
      · have d : R.filter (fun y => x ∈ L.val ∧ y ∈ L.val ∧ x ≠ y) = L.val.erase x := by
          ext y
          simp only [mem_filter, mem_erase, m, true_and]
          exact ⟨fun ⟨_, hyL, hxy⟩ => ⟨hxy.symm, hyL⟩,
            fun ⟨hyx, hyL⟩ => ⟨hLR hyL, hyL, hyx.symm⟩⟩
        rw [ite_eq_left m]
        unfold f
        rw [sum_boole, d, card_erase_of_mem m, (triangle L).card_eq]
        norm_num
      · simp [f, m]
    rw [sum_congr rfl fun x hx => hr x hx, ← sum_filter,
      show R.filter (· ∈ L.val) = L.val by ext y; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hLR h, h⟩⟩,
      sum_const, (triangle L).card_eq]
    norm_num
  have htot : mass G R R =
      ∑ L ∈ (univ : Finset (Lines G)).filter (fun L => L.val ⊆ R), ∑ x ∈ R, ∑ y ∈ R, f x y L := by
    unfold mass hit
    rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => he x hx y hy]
    simp_rw [sum_comm (s := R) (t := (univ : Finset (Lines G)).filter (fun L => L.val ⊆ R))]
  rw [grid_mass gR, sum_congr rfl fun L hL => hline L (mem_filter.mp hL).2,
    sum_const, nsmul_eq_mul] at htot
  omega

end Conway99.PrismRank
