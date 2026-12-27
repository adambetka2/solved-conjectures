module

public import Conway99.Hanging
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section HangingModel

abbrev Pt := Fin 7 × Bool

def Pt.partner (a : Pt) : Pt := (a.1, !a.2)

abbrev Pr := {x : Pt × Pt // x.1.1 < x.2.1}

def Pr.has (w : Pr) (a : Pt) : Prop := a = w.1.1 ∨ a = w.1.2

instance Pr.hasDecidable (w : Pr) (a : Pt) : Decidable (w.has a) :=
  inferInstanceAs (Decidable (_ ∨ _))

abbrev HV := Option (Pt ⊕ Pr)

lemma Pt.partner_partner (a : Pt) : a.partner.partner = a := by
  rcases a with ⟨i, b⟩
  cases b <;> rfl

lemma Pt.partner_ne (a : Pt) : a.partner ≠ a := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [Pt.partner]

set_option maxRecDepth 100000 in
lemma card_Pr : Fintype.card Pr = 84 := by decide

set_option maxRecDepth 100000 in
lemma card_Pr_has : ∀ a : Pt, (Finset.univ.filter (fun w : Pr => w.has a)).card = 12 := by decide

set_option maxRecDepth 100000 in
lemma card_Pt_has : ∀ w : Pr, (Finset.univ.filter (fun a : Pt => w.has a)).card = 2 := by decide

set_option maxRecDepth 100000 in
lemma Pr.not_has_partner : ∀ (w : Pr) (a : Pt), w.has a → ¬ w.has a.partner := by decide

set_option maxRecDepth 100000 in
lemma card_Pr_has_two : ∀ a b : Pt, a ≠ b → b ≠ a.partner →
    (Finset.univ.filter (fun w : Pr => w.has a ∧ w.has b)).card = 1 := by decide

def hangingAdj (H : Pr → Pr → Prop) : HV → HV → Prop
  | none, some (Sum.inl _) => True
  | some (Sum.inl _), none => True
  | some (Sum.inl a), some (Sum.inl b) => b = a.partner
  | some (Sum.inl a), some (Sum.inr w) => w.has a
  | some (Sum.inr w), some (Sum.inl a) => w.has a
  | some (Sum.inr w), some (Sum.inr z) => H w z
  | _, _ => False

instance hangingAdjDecidable (H : Pr → Pr → Prop) [DecidableRel H] :
    DecidableRel (hangingAdj H)
  | none, none => inferInstanceAs (Decidable False)
  | none, some (Sum.inl _) => inferInstanceAs (Decidable True)
  | none, some (Sum.inr _) => inferInstanceAs (Decidable False)
  | some (Sum.inl _), none => inferInstanceAs (Decidable True)
  | some (Sum.inl a), some (Sum.inl b) => inferInstanceAs (Decidable (b = a.partner))
  | some (Sum.inl a), some (Sum.inr w) => inferInstanceAs (Decidable (w.has a))
  | some (Sum.inr _), none => inferInstanceAs (Decidable False)
  | some (Sum.inr w), some (Sum.inl a) => inferInstanceAs (Decidable (w.has a))
  | some (Sum.inr w), some (Sum.inr z) => inferInstanceAs (Decidable (H w z))

def hangingGraph (H : Pr → Pr → Prop) (hsymm : ∀ w z, H w z → H z w) (hirr : ∀ w, ¬ H w w) :
    SimpleGraph HV where
  Adj := hangingAdj H
  symm := by
    intro x y h
    rcases x with _ | a | w <;> rcases y with _ | b | z
    · exact h
    · trivial
    · exact h
    · trivial
    · change a = b.partner
      have hb : b = a.partner := h
      rw [hb, Pt.partner_partner]
    · exact h
    · exact h
    · exact h
    · exact hsymm w z h
  loopless := by
    intro x h
    rcases x with _ | a | w
    · exact h
    · exact Pt.partner_ne a (Eq.symm h)
    · exact hirr w h

instance hangingGraphDecidableRel (H : Pr → Pr → Prop) [DecidableRel H]
    (hsymm : ∀ w z, H w z → H z w) (hirr : ∀ w, ¬ H w w) :
    DecidableRel (hangingGraph H hsymm hirr).Adj :=
  hangingAdjDecidable H

lemma card_filter_HV (p : HV → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (if p none then 1 else 0) +
      (Finset.univ.filter (fun a : Pt => p (some (Sum.inl a)))).card +
      (Finset.univ.filter (fun w : Pr => p (some (Sum.inr w)))).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  ring

structure HangingConds (H : Pr → Pr → Prop) [DecidableRel H] : Prop where
  deg : ∀ w : Pr, (Finset.univ.filter (fun z : Pr => H w z)).card = 12
  point : ∀ (w : Pr) (a : Pt), (Finset.univ.filter (fun z : Pr => H w z ∧ z.has a)).card =
    if w.has a then 1 else if w.has a.partner then 1 else 2
  pair : ∀ w z : Pr, w ≠ z →
    (Finset.univ.filter (fun a : Pt => w.has a ∧ z.has a)).card +
      (Finset.univ.filter (fun y : Pr => H w y ∧ H z y)).card = if H w z then 1 else 2

variable (H : Pr → Pr → Prop) [DecidableRel H] (hsymm : ∀ w z, H w z → H z w)
  (hirr : ∀ w, ¬ H w w)

lemma hanging_degree (x : HV) :
    (hangingGraph H hsymm hirr).degree x =
      (Finset.univ.filter (fun z : HV => hangingAdj H x z)).card := rfl

lemma hanging_common (x y : HV) :
    ((hangingGraph H hsymm hirr).commonNeighborFinset x y).card =
      (Finset.univ.filter (fun z : HV => hangingAdj H x z ∧ hangingAdj H y z)).card := by
  unfold SimpleGraph.commonNeighborFinset SimpleGraph.neighborFinset
  rw [← Finset.filter_and]
  rfl

lemma hanging_degree_none : (hangingGraph H hsymm hirr).degree none = 14 := by
  rw [hanging_degree, card_filter_HV]
  change (if False then 1 else 0) + (Finset.univ.filter (fun _ : Pt => True)).card +
    (Finset.univ.filter (fun _ : Pr => False)).card = 14
  simp

lemma hanging_degree_inl (a : Pt) : (hangingGraph H hsymm hirr).degree (some (Sum.inl a)) = 14 := by
  rw [hanging_degree, card_filter_HV]
  change (if True then 1 else 0) + (Finset.univ.filter (fun b : Pt => b = a.partner)).card +
    (Finset.univ.filter (fun w : Pr => w.has a)).card = 14
  rw [card_Pr_has a]
  simp [Finset.filter_eq']

lemma hanging_degree_inr (w : Pr) :
    (hangingGraph H hsymm hirr).degree (some (Sum.inr w)) =
      2 + (Finset.univ.filter (fun z : Pr => H w z)).card := by
  rw [hanging_degree, card_filter_HV]
  change (if False then 1 else 0) + (Finset.univ.filter (fun a : Pt => w.has a)).card +
    (Finset.univ.filter (fun z : Pr => H w z)).card = _
  rw [card_Pt_has w]
  simp

lemma hanging_common_none_inl (a : Pt) :
    ((hangingGraph H hsymm hirr).commonNeighborFinset none (some (Sum.inl a))).card = 1 := by
  rw [hanging_common, card_filter_HV]
  change (if (False ∧ True) then 1 else 0) +
    (Finset.univ.filter (fun b : Pt => True ∧ b = a.partner)).card +
    (Finset.univ.filter (fun w : Pr => False ∧ w.has a)).card = 1
  simp [Finset.filter_eq']

lemma hanging_common_none_inr (w : Pr) :
    ((hangingGraph H hsymm hirr).commonNeighborFinset none (some (Sum.inr w))).card = 2 := by
  rw [hanging_common, card_filter_HV]
  change (if (False ∧ False) then 1 else 0) +
    (Finset.univ.filter (fun a : Pt => True ∧ w.has a)).card +
    (Finset.univ.filter (fun z : Pr => False ∧ H w z)).card = 2
  have h := card_Pt_has w
  simp only [true_and, false_and]
  rw [h]
  simp

lemma hanging_common_inl_inl (a b : Pt) :
    ((hangingGraph H hsymm hirr).commonNeighborFinset (some (Sum.inl a)) (some (Sum.inl b))).card =
      1 + (Finset.univ.filter (fun c : Pt => c = a.partner ∧ c = b.partner)).card +
        (Finset.univ.filter (fun w : Pr => w.has a ∧ w.has b)).card := by
  rw [hanging_common, card_filter_HV]
  change (if (True ∧ True) then 1 else 0) +
    (Finset.univ.filter (fun c : Pt => c = a.partner ∧ c = b.partner)).card +
    (Finset.univ.filter (fun w : Pr => w.has a ∧ w.has b)).card = _
  simp

lemma hanging_common_inr_inl (w : Pr) (a : Pt) :
    ((hangingGraph H hsymm hirr).commonNeighborFinset (some (Sum.inr w)) (some (Sum.inl a))).card =
      (if w.has a.partner then 1 else 0) +
        (Finset.univ.filter (fun z : Pr => H w z ∧ z.has a)).card := by
  rw [hanging_common, card_filter_HV]
  change (if (False ∧ True) then 1 else 0) +
    (Finset.univ.filter (fun c : Pt => w.has c ∧ c = a.partner)).card +
    (Finset.univ.filter (fun z : Pr => H w z ∧ z.has a)).card = _
  have hpt : (Finset.univ.filter (fun c : Pt => w.has c ∧ c = a.partner)).card =
      if w.has a.partner then 1 else 0 := by
    by_cases h : w.has a.partner
    · have : Finset.univ.filter (fun c : Pt => w.has c ∧ c = a.partner) = {a.partner} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact fun hc => hc.2
        · rintro rfl
          exact ⟨h, rfl⟩
      rw [this]
      simp [h]
    · have : Finset.univ.filter (fun c : Pt => w.has c ∧ c = a.partner) = ∅ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        rintro hc rfl
        exact h hc
      rw [this]
      simp [h]
  rw [hpt]
  simp

lemma hanging_common_inr_inr (w z : Pr) :
    ((hangingGraph H hsymm hirr).commonNeighborFinset (some (Sum.inr w)) (some (Sum.inr z))).card =
      (Finset.univ.filter (fun a : Pt => w.has a ∧ z.has a)).card +
        (Finset.univ.filter (fun y : Pr => H w y ∧ H z y)).card := by
  rw [hanging_common, card_filter_HV]
  change (if (False ∧ False) then 1 else 0) +
    (Finset.univ.filter (fun a : Pt => w.has a ∧ z.has a)).card +
    (Finset.univ.filter (fun y : Pr => H w y ∧ H z y)).card = _
  simp

lemma card_HV : Fintype.card HV = 99 := by
  rw [Fintype.card_option, Fintype.card_sum, card_Pr]
  simp

lemma filter_partner_partner_card (a b : Pt) :
    (Finset.univ.filter (fun c : Pt => c = a.partner ∧ c = b.partner)).card =
      if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    simp [Finset.filter_eq']
  · have : Finset.univ.filter (fun c : Pt => c = a.partner ∧ c = b.partner) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl hc
      apply h
      have := congrArg Pt.partner hc
      rwa [Pt.partner_partner, Pt.partner_partner] at this
    rw [this]
    simp [h]

lemma filter_has_partner_card (a : Pt) :
    (Finset.univ.filter (fun w : Pr => w.has a ∧ w.has a.partner)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ h
  exact Pr.not_has_partner w a h.1 h.2

theorem hangingGraph_isStronglyRegular_iff :
    IsStronglyRegular (hangingGraph H hsymm hirr) 99 14 1 2 ↔ HangingConds H := by
  constructor
  · intro hG
    refine ⟨?_, ?_, ?_⟩
    · intro w
      have h := hG.degree_eq (some (Sum.inr w))
      rw [hanging_degree_inr] at h
      omega
    · intro w a
      have hc := hanging_common_inr_inl H hsymm hirr w a
      by_cases hwa : w.has a
      · have hadj : (hangingGraph H hsymm hirr).Adj (some (Sum.inr w)) (some (Sum.inl a)) := hwa
        have h1 := hG.card_commonNeighborFinset_adj hadj
        have hnp := Pr.not_has_partner w a hwa
        rw [hc, ite_eq_right hnp] at h1
        rw [ite_eq_left hwa]
        omega
      · have hnadj : ¬ (hangingGraph H hsymm hirr).Adj (some (Sum.inr w)) (some (Sum.inl a)) := hwa
        have hne : (some (Sum.inr w) : HV) ≠ some (Sum.inl a) := by simp
        have h2 := hG.card_commonNeighborFinset_not_adj hne hnadj
        rw [hc] at h2
        rw [ite_eq_right hwa]
        by_cases hp : w.has a.partner
        · rw [ite_eq_left hp] at h2 ⊢
          omega
        · rw [ite_eq_right hp] at h2 ⊢
          omega
    · intro w z hwz
      have hc := hanging_common_inr_inr H hsymm hirr w z
      by_cases hH : H w z
      · have hadj : (hangingGraph H hsymm hirr).Adj (some (Sum.inr w)) (some (Sum.inr z)) := hH
        have h1 := hG.card_commonNeighborFinset_adj hadj
        rw [hc] at h1
        rw [ite_eq_left hH]
        exact h1
      · have hnadj : ¬ (hangingGraph H hsymm hirr).Adj (some (Sum.inr w)) (some (Sum.inr z)) := hH
        have hne : (some (Sum.inr w) : HV) ≠ some (Sum.inr z) := by
          intro h
          apply hwz
          simpa using h
        have h2 := hG.card_commonNeighborFinset_not_adj hne hnadj
        rw [hc] at h2
        rw [ite_eq_right hH]
        exact h2
  · intro hC
    have hpoint_adj : ∀ (w : Pr) (a : Pt), w.has a →
        ((hangingGraph H hsymm hirr).commonNeighborFinset (some (Sum.inr w))
          (some (Sum.inl a))).card = 1 := by
      intro w a hwa
      rw [hanging_common_inr_inl, hC.point w a, ite_eq_left hwa, ite_eq_right (Pr.not_has_partner w a hwa)]
    have hpoint_nadj : ∀ (w : Pr) (a : Pt), ¬ w.has a →
        ((hangingGraph H hsymm hirr).commonNeighborFinset (some (Sum.inr w))
          (some (Sum.inl a))).card = 2 := by
      intro w a hwa
      rw [hanging_common_inr_inl, hC.point w a, ite_eq_right hwa]
      by_cases hp : w.has a.partner
      · rw [ite_eq_left hp, ite_eq_left hp]
      · rw [ite_eq_right hp, ite_eq_right hp]
    refine ⟨card_HV, ?_, ?_, ?_⟩
    · intro x
      rcases x with _ | a | w
      · exact hanging_degree_none H hsymm hirr
      · exact hanging_degree_inl H hsymm hirr a
      · rw [hanging_degree_inr, hC.deg w]
    · intro x y hxy
      rcases x with _ | a | w <;> rcases y with _ | b | z
      · exact (hxy : False).elim
      · exact hanging_common_none_inl H hsymm hirr b
      · exact (hxy : False).elim
      · rw [SimpleGraph.commonNeighborFinset_comm]
        exact hanging_common_none_inl H hsymm hirr a
      · have hb : b = a.partner := hxy
        rw [hanging_common_inl_inl, filter_partner_partner_card, hb, filter_has_partner_card]
        have hne : a ≠ a.partner := (Pt.partner_ne a).symm
        rw [ite_eq_right hne]
      · rw [SimpleGraph.commonNeighborFinset_comm]
        exact hpoint_adj z a hxy
      · exact (hxy : False).elim
      · exact hpoint_adj w b hxy
      · have hwz : w ≠ z := by
          rintro rfl
          exact hirr w hxy
        have hH : H w z := hxy
        rw [hanging_common_inr_inr, hC.pair w z hwz, ite_eq_left hH]
    · intro x y hne hxy
      rcases x with _ | a | w <;> rcases y with _ | b | z
      · exact (hne rfl).elim
      · exact (hxy trivial).elim
      · exact hanging_common_none_inr H hsymm hirr z
      · exact (hxy trivial).elim
      · have hb : b ≠ a.partner := hxy
        have hab : a ≠ b := by
          intro h
          apply hne
          rw [h]
        rw [hanging_common_inl_inl, filter_partner_partner_card, ite_eq_right hab,
          card_Pr_has_two a b hab hb]
      · rw [SimpleGraph.commonNeighborFinset_comm]
        exact hpoint_nadj z a hxy
      · rw [SimpleGraph.commonNeighborFinset_comm]
        exact hanging_common_none_inr H hsymm hirr w
      · exact hpoint_nadj w b hxy
      · have hwz : w ≠ z := by
          intro h
          apply hne
          rw [h]
        have hH : ¬ H w z := hxy
        rw [hanging_common_inr_inr, hC.pair w z hwz, ite_eq_right hH]

end HangingModel



end Conway99
