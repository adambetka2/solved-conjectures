module

public import Conway99.HangingModel

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section InvolutionLabelling

lemma exists_equiv_of_involution {X : Type*} [Fintype X] [DecidableEq X] (p : X → X)
    (hp : ∀ x, p (p x) = x) (hne : ∀ x, p x ≠ x) (n : ℕ) (hcard : Fintype.card X = 2 * n) :
    ∃ e : X ≃ Fin n × Bool, ∀ x, e (p x) = ((e x).1, !(e x).2) := by
  classical
  let r : Setoid X :=
    { r := fun x y => y = x ∨ y = p x
      iseqv :=
        ⟨fun x => Or.inl rfl,
          fun {x y} h => by
            rcases h with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (hp x).symm,
          fun {x y z} h1 h2 => by
            rcases h1 with rfl | rfl
            · exact h2
            · rcases h2 with rfl | rfl
              · exact Or.inr rfl
              · exact Or.inl (hp x)⟩ }
  have hout : ∀ x : X, (Quotient.mk r x).out = x ∨ (Quotient.mk r x).out = p x := by
    intro x
    have h : r.r (Quotient.mk r x).out x := Quotient.exact (Quotient.out_eq (Quotient.mk r x))
    rcases h with h | h
    · exact Or.inl h.symm
    · right
      have h2 := congrArg p h
      rw [hp] at h2
      exact h2.symm
  have hmk : ∀ x : X, Quotient.mk r (p x) = Quotient.mk r x :=
    fun x => Quotient.sound (Or.inr (hp x).symm)
  let E : X ≃ Quotient r × Bool :=
    { toFun := fun x => (Quotient.mk r x, decide (x ≠ (Quotient.mk r x).out))
      invFun := fun qb => if qb.2 then p qb.1.out else qb.1.out
      left_inv := by
        intro x
        rcases hout x with h | h
        · simp [h]
        · have hx : x ≠ p x := (hne x).symm
          simp [h, hx, hp]
      right_inv := by
        rintro ⟨q, b⟩
        cases b
        · simp [Quotient.out_eq]
        · have h1 : Quotient.mk r (p q.out) = q := by rw [hmk, Quotient.out_eq]
          simp [h1, hne] }
  have hcardQ : Fintype.card (Quotient r) = n := by
    have h := Fintype.card_congr E
    rw [Fintype.card_prod, Fintype.card_bool, hcard] at h
    omega
  let eq : Quotient r ≃ Fin n := Fintype.equivFinOfCardEq hcardQ
  refine ⟨E.trans (Equiv.prodCongr eq (Equiv.refl Bool)), ?_⟩
  intro x
  have hx : x ≠ p x := (hne x).symm
  change (eq (Quotient.mk r (p x)), decide (p x ≠ (Quotient.mk r (p x)).out)) =
    (eq (Quotient.mk r x), !decide (x ≠ (Quotient.mk r x).out))
  rw [hmk]
  rcases hout x with h | h
  · simp [h, hne]
  · simp [h, hx]

end InvolutionLabelling

section HangingLabelling

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma Pt.eq_or_eq_partner_of_fst_eq {a b : Pt} (h : a.1 = b.1) : b = a ∨ b = a.partner := by
  rcases a with ⟨i, s⟩
  rcases b with ⟨j, t⟩
  simp only at h
  subst h
  cases s <;> cases t <;> simp [Pt.partner]

theorem exists_hangingIso {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (u : V) :
    ∃ (H : Pr → Pr → Prop) (hsymm : ∀ w z, H w z → H z w) (hirr : ∀ w, ¬ H w w)
      (iso : SimpleGraph.Iso G (hangingGraph H hsymm hirr)), iso u = none := by
  classical
  obtain ⟨_, _, hloc⟩ := conway99_local_structure hG
  obtain ⟨hNu, hNdeg1, _, hMu, hMtoN, hMnonadj, _⟩ := hloc u
  have hNcard : Fintype.card {a : V // G.Adj u a} = 2 * 7 := by
    rw [Fintype.card_subtype]
    exact hNu
  have hpart : ∀ a : {a : V // G.Adj u a}, ∃ b : {a : V // G.Adj u a},
      G.Adj a.1 b.1 ∧ ∀ c : {a : V // G.Adj u a}, G.Adj a.1 c.1 → c = b := by
    intro a
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (hNdeg1 a.1 (G.mem_neighborFinset.mpr a.2))
    have hbmem : b ∈ (G.neighborFinset u).filter (G.Adj a.1) := by rw [hb]; simp
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hbmem
    refine ⟨⟨b, hbmem.1⟩, hbmem.2, ?_⟩
    intro c hc
    have hcmem : c.1 ∈ (G.neighborFinset u).filter (G.Adj a.1) :=
      Finset.mem_filter.mpr ⟨G.mem_neighborFinset.mpr c.2, hc⟩
    rw [hb, Finset.mem_singleton] at hcmem
    exact Subtype.ext hcmem
  choose pN hpN_adj hpN_uniq using hpart
  have hpp : ∀ a, pN (pN a) = a := fun a => (hpN_uniq (pN a) a (G.symm (hpN_adj a))).symm
  have hpne : ∀ a, pN a ≠ a := by
    intro a h
    have h2 := hpN_adj a
    rw [h] at h2
    exact G.loopless _ h2
  obtain ⟨e, he⟩ := exists_equiv_of_involution pN hpp hpne 7 hNcard
  have he' : ∀ a, e (pN a) = Pt.partner (e a) := he
  have hpr : ∀ w : {w : V // w ≠ u ∧ ¬ G.Adj u w}, ∃ pr : Pr,
      ∀ c : {a : V // G.Adj u a}, pr.has (e c) ↔ G.Adj w.1 c.1 := by
    intro w
    have hwM : w.1 ∈ nonNeighborFinset G u := (mem_nonNeighborFinset G).mpr w.2
    obtain ⟨a, b, hab, hfilt⟩ := Finset.card_eq_two.mp (hMtoN w.1 hwM)
    have ha : a ∈ (G.neighborFinset u).filter (G.Adj w.1) := by rw [hfilt]; simp
    have hb : b ∈ (G.neighborFinset u).filter (G.Adj w.1) := by rw [hfilt]; simp
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ha hb
    have hnab : ¬ G.Adj a b :=
      hMnonadj w.1 hwM a (G.mem_neighborFinset.mpr ha.1) b (G.mem_neighborFinset.mpr hb.1)
        ha.2 hb.2 hab
    have hfst : (e ⟨a, ha.1⟩).1 ≠ (e ⟨b, hb.1⟩).1 := by
      intro h
      rcases Pt.eq_or_eq_partner_of_fst_eq h with h1 | h1
      · have := e.injective h1
        exact hab (congrArg Subtype.val this).symm
      · rw [← he'] at h1
        have := e.injective h1
        apply hnab
        have hadj := hpN_adj ⟨a, ha.1⟩
        rw [← this] at hadj
        exact hadj
    have hchar : ∀ c : {a : V // G.Adj u a}, (c = ⟨a, ha.1⟩ ∨ c = ⟨b, hb.1⟩) ↔ G.Adj w.1 c.1 := by
      intro c
      constructor
      · rintro (rfl | rfl)
        · exact ha.2
        · exact hb.2
      · intro hc
        have hcmem : c.1 ∈ (G.neighborFinset u).filter (G.Adj w.1) :=
          Finset.mem_filter.mpr ⟨G.mem_neighborFinset.mpr c.2, hc⟩
        rw [hfilt, Finset.mem_insert, Finset.mem_singleton] at hcmem
        rcases hcmem with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
    rcases lt_or_gt_of_ne hfst with hlt | hgt
    · refine ⟨⟨(e ⟨a, ha.1⟩, e ⟨b, hb.1⟩), hlt⟩, ?_⟩
      intro c
      rw [← hchar c]
      change (e c = e ⟨a, ha.1⟩ ∨ e c = e ⟨b, hb.1⟩) ↔ _
      rw [e.apply_eq_iff_eq, e.apply_eq_iff_eq]
    · refine ⟨⟨(e ⟨b, hb.1⟩, e ⟨a, ha.1⟩), hgt⟩, ?_⟩
      intro c
      rw [← hchar c]
      change (e c = e ⟨b, hb.1⟩ ∨ e c = e ⟨a, ha.1⟩) ↔ _
      rw [e.apply_eq_iff_eq, e.apply_eq_iff_eq, or_comm]
  choose pairOf hpairOf using hpr
  have hpair_inj : Function.Injective pairOf := by
    intro w w' h
    have hwM : w.1 ∈ nonNeighborFinset G u := (mem_nonNeighborFinset G).mpr w.2
    have hwM' : w'.1 ∈ nonNeighborFinset G u := (mem_nonNeighborFinset G).mpr w'.2
    apply Subtype.ext
    apply commonNeighbors_injOn_nonNeighbors hG u hwM hwM'
    ext x
    simp only [SimpleGraph.mem_commonNeighborFinset]
    constructor
    · rintro ⟨hux, hwx⟩
      refine ⟨hux, ?_⟩
      have h1 := (hpairOf w ⟨x, hux⟩).mpr hwx
      rw [h] at h1
      exact (hpairOf w' ⟨x, hux⟩).mp h1
    · rintro ⟨hux, hwx⟩
      refine ⟨hux, ?_⟩
      have h1 := (hpairOf w' ⟨x, hux⟩).mpr hwx
      rw [← h] at h1
      exact (hpairOf w ⟨x, hux⟩).mp h1
  have hMcard : Fintype.card {w : V // w ≠ u ∧ ¬ G.Adj u w} = Fintype.card Pr := by
    rw [card_Pr, Fintype.card_subtype, ← hMu]
    congr 1
    ext x
    simp [mem_nonNeighborFinset]
  have hpair_bij : Function.Bijective pairOf :=
    (Fintype.bijective_iff_injective_and_card pairOf).mpr ⟨hpair_inj, hMcard⟩
  let fM : {w : V // w ≠ u ∧ ¬ G.Adj u w} ≃ Pr := Equiv.ofBijective pairOf hpair_bij
  let H : Pr → Pr → Prop := fun p q => G.Adj (fM.symm p).1 (fM.symm q).1
  let instH : DecidableRel H := Classical.decRel H
  have hsymm : ∀ w z, H w z → H z w := fun w z h => G.symm h
  have hirr : ∀ w, ¬ H w w := fun w h => G.loopless _ h
  let φ : V → HV := fun x =>
    if h1 : x = u then none
    else if h2 : G.Adj u x then some (Sum.inl (e ⟨x, h2⟩))
    else some (Sum.inr (fM ⟨x, h1, h2⟩))
  have hφu : φ u = none := by simp [φ]
  have hφN : ∀ (x : V) (h : G.Adj u x), φ x = some (Sum.inl (e ⟨x, h⟩)) := by
    intro x h
    have hx : x ≠ u := (G.ne_of_adj h).symm
    simp [φ, hx, h]
  have hφM : ∀ (x : V) (h1 : x ≠ u) (h2 : ¬ G.Adj u x),
      φ x = some (Sum.inr (fM ⟨x, h1, h2⟩)) := by
    intro x h1 h2
    simp [φ, h1, h2]
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    by_cases hx : x = u
    · by_cases hy : y = u
      · rw [hx, hy]
      · exfalso
        rw [hx, hφu] at hxy
        by_cases hy2 : G.Adj u y
        · rw [hφN y hy2] at hxy
          simp at hxy
        · rw [hφM y hy hy2] at hxy
          simp at hxy
    · by_cases hx2 : G.Adj u x
      · rw [hφN x hx2] at hxy
        by_cases hy : y = u
        · rw [hy, hφu] at hxy
          simp at hxy
        · by_cases hy2 : G.Adj u y
          · rw [hφN y hy2] at hxy
            have h1 : e ⟨x, hx2⟩ = e ⟨y, hy2⟩ := by simpa using hxy
            exact congrArg Subtype.val (e.injective h1)
          · rw [hφM y hy hy2] at hxy
            simp at hxy
      · rw [hφM x hx hx2] at hxy
        by_cases hy : y = u
        · rw [hy, hφu] at hxy
          simp at hxy
        · by_cases hy2 : G.Adj u y
          · rw [hφN y hy2] at hxy
            simp at hxy
          · rw [hφM y hy hy2] at hxy
            have h1 : fM ⟨x, hx, hx2⟩ = fM ⟨y, hy, hy2⟩ := by simpa using hxy
            exact congrArg Subtype.val (fM.injective h1)
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [hG.card_eq, card_HV]⟩
  have hrel : ∀ x y : V, hangingAdj H (φ x) (φ y) ↔ G.Adj x y := by
    intro x y
    by_cases hx : x = u
    · subst hx
      rw [hφu]
      by_cases hy : y = x
      · subst hy
        rw [hφu]
        exact ⟨fun h => h.elim, fun h => (G.loopless _ h).elim⟩
      · by_cases hy2 : G.Adj x y
        · rw [hφN y hy2]
          exact ⟨fun _ => hy2, fun _ => trivial⟩
        · rw [hφM y hy hy2]
          exact ⟨fun h => h.elim, fun h => (hy2 h).elim⟩
    · by_cases hx2 : G.Adj u x
      · rw [hφN x hx2]
        by_cases hy : y = u
        · subst hy
          rw [hφu]
          exact ⟨fun _ => G.symm hx2, fun _ => trivial⟩
        · by_cases hy2 : G.Adj u y
          · rw [hφN y hy2]
            change e ⟨y, hy2⟩ = Pt.partner (e ⟨x, hx2⟩) ↔ G.Adj x y
            rw [← he']
            constructor
            · intro h
              have h1 := e.injective h
              have hadj := hpN_adj ⟨x, hx2⟩
              rw [← h1] at hadj
              exact hadj
            · intro h
              rw [hpN_uniq ⟨x, hx2⟩ ⟨y, hy2⟩ h]
          · rw [hφM y hy hy2]
            change (fM ⟨y, hy, hy2⟩).has (e ⟨x, hx2⟩) ↔ G.Adj x y
            rw [show fM ⟨y, hy, hy2⟩ = pairOf ⟨y, hy, hy2⟩ from rfl, hpairOf ⟨y, hy, hy2⟩ ⟨x, hx2⟩]
            exact ⟨fun h => G.symm h, fun h => G.symm h⟩
      · rw [hφM x hx hx2]
        by_cases hy : y = u
        · subst hy
          rw [hφu]
          exact ⟨fun h => h.elim, fun h => (hx2 (G.symm h)).elim⟩
        · by_cases hy2 : G.Adj u y
          · rw [hφN y hy2]
            change (fM ⟨x, hx, hx2⟩).has (e ⟨y, hy2⟩) ↔ G.Adj x y
            rw [show fM ⟨x, hx, hx2⟩ = pairOf ⟨x, hx, hx2⟩ from rfl, hpairOf ⟨x, hx, hx2⟩ ⟨y, hy2⟩]
          · rw [hφM y hy hy2]
            change G.Adj (fM.symm (fM ⟨x, hx, hx2⟩)).1 (fM.symm (fM ⟨y, hy, hy2⟩)).1 ↔ G.Adj x y
            rw [fM.symm_apply_apply, fM.symm_apply_apply]
  let iso : SimpleGraph.Iso G (hangingGraph H hsymm hirr) :=
    { toEquiv := Equiv.ofBijective φ hφ_bij
      map_rel_iff' := fun {a b} => hrel a b }
  exact ⟨H, hsymm, hirr, iso, hφu⟩

theorem exists_hangingConds_of_isConway99 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    ∃ (H : Pr → Pr → Prop) (_ : DecidableRel H),
      (∀ w z, H w z → H z w) ∧ (∀ w, ¬ H w w) ∧ HangingConds H := by
  classical
  have hcard : 0 < Fintype.card V := by rw [hG.card_eq]; omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hcard
  obtain ⟨H, hsymm, hirr, iso, -⟩ := exists_hangingIso hG u
  let instH : DecidableRel H := Classical.decRel H
  have hconway : IsConway99 (hangingGraph H hsymm hirr) := hG.iso_congr iso
  exact ⟨H, inferInstance, hsymm, hirr, (hangingGraph_isStronglyRegular_iff H hsymm hirr).mp hconway⟩

theorem conway99Problem_iff_hangingConds :
    Conway99Problem ↔
      ∃ (H : Pr → Pr → Prop) (_ : DecidableRel H),
        (∀ w z, H w z → H z w) ∧ (∀ w, ¬ H w w) ∧ HangingConds H := by
  constructor
  · rintro ⟨G, inst, hG⟩
    exact exists_hangingConds_of_isConway99 hG
  · rintro ⟨H, inst, hsymm, hirr, hC⟩
    exact conway99Problem_of_isConway99
      ((hangingGraph_isStronglyRegular_iff H hsymm hirr).mpr hC)

lemma HangingConds.congr {H H' : Pr → Pr → Prop} [DecidableRel H] [DecidableRel H']
    (h : ∀ w z, H w z ↔ H' w z) (hC : HangingConds H) : HangingConds H' := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    rw [← hC.deg w]
    exact congrArg Finset.card (Finset.filter_congr fun z _ => (h w z).symm)
  · intro w a
    rw [← hC.point w a]
    exact congrArg Finset.card (Finset.filter_congr fun z _ => and_congr (h w z).symm Iff.rfl)
  · intro w z hwz
    have h1 := hC.pair w z hwz
    have h2 : (Finset.univ.filter (fun y : Pr => H' w y ∧ H' z y)).card =
        (Finset.univ.filter (fun y : Pr => H w y ∧ H z y)).card :=
      congrArg Finset.card
        (Finset.filter_congr fun y _ => and_congr (h w y).symm (h z y).symm)
    rw [h2, h1]
    by_cases hH : H w z
    · rw [ite_eq_left hH, ite_eq_left ((h w z).mp hH)]
    · rw [ite_eq_right hH, ite_eq_right (fun h' => hH ((h w z).mpr h'))]

def HangingSolution (H : Pr → Pr → Bool) : Prop :=
  (∀ w z, H w z = true → H z w = true) ∧ (∀ w, H w w = false) ∧
    HangingConds (fun w z => H w z = true)

theorem conway99Problem_iff_exists_hangingSolution :
    Conway99Problem ↔ ∃ H : Pr → Pr → Bool, HangingSolution H := by
  rw [conway99Problem_iff_hangingConds]
  constructor
  · rintro ⟨H, inst, hsymm, hirr, hC⟩
    refine ⟨fun w z => decide (H w z), ?_, ?_, ?_⟩
    · intro w z h
      simp only [decide_eq_true_eq] at h ⊢
      exact hsymm w z h
    · intro w
      simp only [decide_eq_false_iff_not]
      exact hirr w
    · exact HangingConds.congr (fun w z => by simp) hC
  · rintro ⟨H, hsymm, hirr, hC⟩
    refine ⟨fun w z => H w z = true, inferInstance, hsymm, ?_, hC⟩
    intro w h
    rw [hirr w] at h
    exact Bool.false_ne_true h

end HangingLabelling

end Conway99
