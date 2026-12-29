module

public import Frankl.RetainedRows

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}

namespace Exchange

abbrev Row (α : Type u) := Finset α

variable {s : Row α → Row α} {q r : Row α → Bool} {v : Row α → Bool → Row α}
variable {a b : Fin n → Row α}

def Flip (F : Finset (Row α)) (s : Row α → Row α) : Prop :=
  ∀ A ∈ F, s A ∈ F ∧ s (s A) = A

def orient (s : Row α → Row α) (a : Fin n → Row α) (t : Bool) :=
  fun i => if t then s (a i) else a i

def Code (F G : Finset (Row α)) (s : Row α → Row α) (n : ℕ) : Prop :=
  ∃ e : (Fin n → Row α) → (Fin n → Row α) × Bool,
    Set.InjOn e ↑(words F n) ∧ ∀ a ∈ words F n, ∀ i,
      ∃ B ∈ G, (e a).1 i = orient s a (e a).2 i ∪ B

structure Rule (F G : Finset (Row α)) (s : Row α → Row α)
    (q r : Row α → Bool) (v : Row α → Bool → Row α) : Prop where
  flip : Flip F s
  reverse : ∀ A ∈ F, q (s A) = !(q A)
  union : ∀ A ∈ F, ∀ t, ∃ B ∈ G, v A t = A ∪ B
  read : ∀ A ∈ F, ∀ B ∈ F, ∀ t u, v A t = v B u →
    q A = q B ∧ (q A = false → t = u) ∧ (r A = r B → A = B) ∧ (q A = false → A = B)

def need (p : Fin n → Bool) := univ.filter fun i => p i = true

def space (p : Fin n → Bool) := univ.filter fun i => p i = false

def sign (q : Row α → Bool) (a : Fin n → Row α) : Bool :=
  decide ((space (q ∘ a)).card < (need (q ∘ a)).card)

theorem Rule.oriented (h : Rule F G s q r v) (ha : a ∈ words F n) :
    orient s a (sign q a) ∈ words F n ∧
    (need (q ∘ orient s a (sign q a))).card ≤ (space (q ∘ orient s a (sign q a))).card := by
  have hm := Fintype.mem_piFinset.mp ha
  by_cases hx : (space (q ∘ a)).card < (need (q ∘ a)).card
  · have hs : sign q a = true := by simp [sign, hx]
    have he : q ∘ orient s a (sign q a) = fun i => !(q (a i)) := by
      funext i
      simpa only [Function.comp_apply, orient, hs, ite_true] using h.reverse (a i) (hm i)
    rw [he]
    constructor
    · exact Fintype.mem_piFinset.mpr fun i => by
        simpa [orient, hs] using (h.flip _ (hm i)).1
    · simpa [need, space, Function.comp_def] using hx.le
  · have hs : sign q a = false := by simp [sign, hx]
    have he : orient s a (sign q a) = a := by funext i; simp [hs, orient]
    rw [he]
    exact ⟨ha, Nat.le_of_not_gt hx⟩

theorem route (p : Fin n → Bool) (h : (need p).card ≤ (space p).card) :
    ∃ move : (Fin n → Bool) → Fin n → Bool, ∀ a b : Fin n → Bool,
      (∀ j, p j = false → move a j = move b j) → ∀ i, p i = true → a i = b i := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥(need p)) (β := ↥(space p)) (by simpa)
  let send (a : Fin n → Bool) (j : Fin n) :=
    decide (∃ i : ↥(need p), (e i).val = j ∧ a i.val = true)
  have read (a : Fin n → Bool) (i : ↥(need p)) : send a (e i).val = a i.val := by
    apply Bool.eq_iff_iff.mpr
    simp only [send, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, ha⟩
      exact (e.injective (Subtype.ext hk) : k = i) ▸ ha
    · exact fun ha => ⟨i, rfl, ha⟩
  refine ⟨send, fun a b he i hi => ?_⟩
  let t : ↥(need p) := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  exact (read a t).symm.trans ((he _ (mem_filter.mp (e t).property).2).trans (read b t))

theorem Rule.code (h : Rule F G s q r v) (n : ℕ) : Code F G s n := by
  classical
  choose! send read using fun p : Fin n → Bool => route p
  let t (a : Fin n → Row α) := orient s a (sign q a)
  let bits (a : Fin n → Row α) := send (q ∘ t a) (r ∘ t a)
  let e (a : Fin n → Row α) := ((fun i => v (t a i) (bits a i)), sign q a)
  refine ⟨e, ?_, fun a ha i => h.union _ (Fintype.mem_piFinset.mp (h.oriented ha).1 i) _⟩
  intro a ha b hb he
  have ea := h.oriented ha
  have eb := h.oriented hb
  have hr (i : Fin n) := h.read (t a i) (Fintype.mem_piFinset.mp ea.1 i)
    (t b i) (Fintype.mem_piFinset.mp eb.1 i) (bits a i) (bits b i)
    (congrFun (congrArg Prod.fst he) i)
  have hc : q ∘ t a = q ∘ t b := funext fun i => (hr i).1
  have hn : ∀ j, (q ∘ t a) j = false →
      send (q ∘ t a) (r ∘ t a) j = send (q ∘ t a) (r ∘ t b) j := by
    intro j hj
    conv => rhs; rw [hc]
    exact (hr j).2.1 hj
  have ht : t a = t b := by
    funext i
    cases hx : q (t a i) with
    | false => exact (hr i).2.2.2 hx
    | true => exact (hr i).2.2.1 (read (q ∘ t a) ea.2 _ _ hn i hx)
  have hs : sign q a = sign q b := congrArg Prod.snd he
  funext i
  have hi := congrFun ht i
  cases hx : sign q b with
  | false => simpa [t, orient, hs, hx] using hi
  | true =>
    have hh : s (a i) = s (b i) := by simpa [t, orient, hs, hx] using hi
    exact (h.flip _ (Fintype.mem_piFinset.mp ha i)).2.symm.trans
      ((congrArg s hh).trans (h.flip _ (Fintype.mem_piFinset.mp hb i)).2)

theorem Code.card (h : Code F G s n) (hf : Flip F s) :
    F.card ^ n ≤ (F ⊻ G).card ^ n * 2 := by
  obtain ⟨e, he, hu⟩ := h
  have hm : Set.MapsTo e ↑(words F n) ↑(words (F ⊻ G) n ×ˢ (univ : Finset Bool)) := by
    intro a ha
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, mem_univ _⟩
    obtain ⟨B, hb, hi⟩ := hu a ha i
    have hg := Fintype.mem_piFinset.mp ha i
    have ho : orient s a (e a).2 i ∈ F := by
      simp only [orient]
      split
      · exact (hf _ hg).1
      · exact hg
    exact mem_sups.mpr ⟨_, ho, B, hb, hi.symm⟩
  simpa only [words_card, card_product, card_univ, Fintype.card_bool] using
    card_le_card_of_injOn e hm he

theorem sufficient (hf : Flip F s) (h : ∀ n : ℕ, Code F G s (n+1)) :
    F.card ≤ (F ⊻ G).card := by
  by_contra! hgap
  obtain ⟨n, hn⟩ := label_gap hgap 2
  rw [copies_card, copies_card] at hn
  exact hn.not_ge ((h n).card hf)

end Exchange

end Frankl
