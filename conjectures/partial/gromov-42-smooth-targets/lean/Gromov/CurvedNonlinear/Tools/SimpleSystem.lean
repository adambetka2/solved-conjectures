module

public import Gromov.Curved.GradedLevels

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

variable {n q : ℕ} {P Q : Ideal (Pol n q)}
    {W : Submodule (Pol n q) (Row n q)}

abbrev scalars (W : Submodule (Pol n q) (Row n q)) := multipliers W (valueRow q)

def admissible (P : Ideal (Pol n q)) (W : Submodule (Pol n q) (Row n q)) :=
  System (horizontal q) (Ambient.next q) W ∧ equations row ≤ W ∧ scalars W ≤ P

theorem maximal_system (hi : I n q ≤ P) :
    ∃ W, Maximal (admissible P) W := by
  classical
  have hh : admissible P (equations row) := ⟨⟨next_product _,equations_closed _⟩,le_rfl,hi⟩
  suffices ∃ W, equations row ≤ W ∧ Maximal (admissible P) W by
    obtain ⟨W,_,h⟩ := this
    exact ⟨W,h⟩
  apply zorn_le_nonempty₀ {W | admissible P W} _ _ hh
  intro c hc hch y hy
  have : Nonempty ↥c := ⟨y,hy⟩
  have hd := hch.directedOn.directed_val
  let V := fun i : ↥c => i.val
  refine ⟨⨆ i, V i,⟨⟨next_product _,?_⟩,(hc hy).2.1.trans (le_iSup V ⟨y,hy⟩),?_⟩,
    fun z hz => le_iSup V ⟨z,hz⟩⟩
  · intro i w hw
    obtain ⟨j,hj⟩ := (Submodule.mem_iSup_of_directed V hd).mp hw
    exact le_iSup V j ((hc j.property).1.closed i w hj)
  · intro a ha
    choose j hj using fun s => (Submodule.mem_iSup_of_directed V hd).mp (ha s)
    obtain ⟨k,hk⟩ := hd.finite_le j
    exact (hc k.property).2.2 (show Clears k.val (valueRow q) a from fun s => hk s (hj s))

theorem saturated (h : Maximal (admissible P) W) (hQ : Q.IsPrime)
    (hi : scalars W ≤ Q) (hl : Q ≤ P) : sat W hQ = W := by
  have hm : scalars (sat W hQ) ≤ Q := by
    intro a ha
    by_contra he
    exact annihilator_le hQ (fun s => cancel_sat hQ he (ha s)) hi
  exact le_antisymm (h.2 ⟨h.1.1.saturate hQ,h.1.2.1.trans (le_sat _ _),hm.trans hl⟩
    (le_sat _ _)) (le_sat _ _)

theorem support_eq (h : Maximal (admissible P) W)
    (hm : Q ∈ (scalars W).minimalPrimes) (hl : Q ≤ P) :
    (scalars W).radical = Q := by
  refine le_antisymm (hm.1.1.isRadical.radical_le_iff.mpr hm.1.2) ?_
  intro f hf
  obtain ⟨b,hb,k,hk⟩ := separate_component hm hf
  refine ⟨k,show Clears W (valueRow q) (f ^ k) from fun s => ?_⟩
  rw [← saturated h hm.1.1 hm.1.2 hl]
  refine ⟨b^k,mt (hm.1.1.mem_of_pow_mem _) hb,?_⟩
  have he := hk s
  rw [mul_pow,mul_smul,smul_comm] at he
  exact he

theorem support (hp : P.IsPrime) (h : Maximal (admissible P) W) :
    (scalars W).radical ∈ (scalars W).minimalPrimes ∧ (scalars W).radical ≤ P := by
  obtain ⟨Q,hm,hl⟩ := Ideal.exists_minimalPrimes_le h.1.2.2
  rw [support_eq h hm hl]
  exact ⟨hm,hl⟩

abbrev err (Q : Ideal (Pol n q)) (i : Finset Q × ℕ) :=
  errors (Ambient.next (n := n) q) (valueRow q) (Subtype.val '' (i.1 : Set Q)) i.2

lemma err_mono (Q : Ideal (Pol n q)) : Monotone (err Q) := by
  intro i j hij
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,l,hl,s,rfl⟩
  exact Submodule.subset_span ⟨a,Set.image_mono (Finset.coe_subset.mpr hij.1) ha,
    l,hl.trans hij.2,s,rfl⟩

def spread (Q : Ideal (Pol n q)) := ⨆ i, err Q i

lemma basic_spread {a : Pol n q} (ha : a ∈ Q) (l : List (Fin n)) (s : SymSlot n) :
    a • word (Ambient.next q) l (valueRow q s) ∈ spread Q :=
  le_iSup (err Q) ({⟨a,ha⟩},l.length)
    (Submodule.subset_span ⟨a,⟨⟨a,ha⟩,Finset.mem_singleton_self _,rfl⟩,l,le_rfl,s,rfl⟩)

lemma spread_system (hs : Stable (horizontal q) Q) :
    System (horizontal q) (Ambient.next q) (spread Q) := by
  classical
  refine ⟨next_product _,fun i w hw => ?_⟩
  obtain ⟨j,hj⟩ := (Submodule.mem_iSup_of_directed (err Q) (err_mono Q).directed_le).mp hw
  clear hw
  unfold err errors at hj
  induction hj using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨_,⟨a,_,rfl⟩,l,_,s,rfl⟩ := hw
    rw [next_product]
    exact (spread Q).add_mem (basic_spread (hs i _ a.property) l s)
      (basic_spread a.property (i::l) s)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x hx ih =>
    rw [next_product]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (le_iSup (err Q) j hx))
      (Submodule.smul_mem _ _ ih)

lemma sup_system (hW : System (horizontal q) (Ambient.next q) W)
    {V : Submodule (Pol n q) (Row n q)} (hV : System (horizontal q) (Ambient.next q) V) :
    System (horizontal q) (Ambient.next q) (W ⊔ V) := by
  refine ⟨next_product _,fun i w hw => ?_⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hW.closed i _ hx,_,hV.closed i _ hy,rfl⟩

theorem absorb (hp : P.IsPrime) (h : Maximal (admissible P) W)
    (hs : Stable (horizontal q) Q) (hl : Q ≤ (scalars W).radical) : spread Q ≤ W := by
  classical
  have hi : scalars (W ⊔ spread Q) ≤ P := by
    intro a ha
    by_contra he
    have hex (s : SymSlot n) : ∃ j, a • valueRow q s ∈ W ⊔ err Q j := by
      obtain ⟨x,hx,y,hy,heq⟩ := Submodule.mem_sup.mp (ha s)
      obtain ⟨j,hj⟩ := (Submodule.mem_iSup_of_directed (err Q) (err_mono Q).directed_le).mp hy
      exact ⟨j,Submodule.mem_sup.mpr ⟨x,hx,y,hj,heq⟩⟩
    choose j hj using hex
    obtain ⟨k,hk⟩ := (directed_id (α := Finset Q × ℕ) (r := (· ≤ ·))).finite_le j
    apply annihilator_le hp _ h.1.2.2
    apply Descent.descend h.1.1 hp ((Finset.finite_toSet k.1).image Subtype.val) k.2
    · rw [saturated h hp h.1.2.2 le_rfl]
      intro t ht
      clear ht
      apply Set.Subset.trans _ hl
      induction t with
      | zero => rintro _ ⟨x,_,rfl⟩; exact x.property
      | succ t ih =>
        rw [generations]
        exact Set.iUnion_subset fun i => Set.image_subset_iff.mpr fun x hx => hs i x (ih hx)
    exact fun s => ⟨a,he,sup_le_sup_left (err_mono Q (hk s)) W (hj s)⟩
  exact le_sup_right.trans (h.2 ⟨sup_system h.1.1 (spread_system hs),
    h.1.2.1.trans le_sup_left,hi⟩ le_sup_left)

lemma cell_word (s : SymSlot n) (a : MI n) :
    ∃ l, cell q s a = word (Ambient.next q) l (valueRow q s) := by
  induction a using mi_induction with
  | base => exact ⟨[],rfl⟩
  | step a i ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨i::l,?_⟩
    rw [word,← hl]
    simp [cell,next_single,Universal.inc]

lemma all_rows {a : Pol n q} (ha : a ∈ Q) (w : Row n q) : a • w ∈ spread Q := by
  apply distribute
  intro s m
  rw [smul_apply,smul_eq_mul]
  obtain ⟨l,hl⟩ := cell_word (q := q) s m
  rw [hl]
  exact basic_spread (Q.mul_mem_right _ ha) l s

def kills (W : Submodule (Pol n q) (Row n q)) : Ideal (Pol n q) where
  carrier := {a | ∀ w, a • w ∈ W}
  zero_mem' := fun w => by simp
  add_mem' := fun {a b} ha hb w => by rw [add_smul]; exact W.add_mem (ha w) (hb w)
  smul_mem' := fun r _ ha w => by rw [smul_eq_mul,mul_smul]; exact W.smul_mem r (ha w)

lemma kills_stable (h : System (horizontal q) (Ambient.next q) W) :
    Stable (horizontal q) (kills W) := by
  intro i a ha w
  have he := h.closed i _ (ha w)
  rw [next_product] at he
  exact (W.add_mem_iff_left (ha _)).mp he

theorem annihilator (hp : P.IsPrime) (h : Maximal (admissible P) W) :
    kills W = core (horizontal q) (scalars W).radical := by
  refine le_antisymm (into_core ?_ (kills_stable h.1.1))
    (fun a ha w => absorb hp h core_stable core_le (all_rows ha w))
  exact fun a ha => Ideal.le_radical (show Clears W (valueRow q) a from fun s => ha _)

theorem cancellation (hp : P.IsPrime) (h : Maximal (admissible P) W)
    {a : Pol n q} (ha : a ∉ (scalars W).radical) {w : Row n q} (hw : a • w ∈ W) :
    w ∈ W := by
  obtain ⟨hm,hl⟩ := support hp h
  exact (saturated h hm.1.1 hm.1.2 hl).le ⟨a,ha,hw⟩

theorem stable_case (hp : P.IsPrime) (h : Maximal (admissible P) W)
    (hs : Stable (horizontal q) (scalars W).radical) {w : Row n q} (hw : w ∉ W)
    (a : Pol n q) : a • w ∈ W ↔ a ∈ (scalars W).radical := by
  constructor
  · intro ha
    by_contra he
    exact hw (cancellation hp h he ha)
  · intro ha
    have hh : a ∈ kills W := by
      rw [annihilator hp h]
      exact into_core le_rfl hs ha
    exact hh w

lemma nil_step (hs : System (horizontal q) (Ambient.next q) W)
    {w : Row n q} {a : Pol n q} {k : ℕ} (hw : a^k • w ∈ W) (i : Fin n) :
    a^(k+1) • Ambient.next q i w ∈ W := by
  have he := hs.closed i _ (W.smul_mem a hw)
  rw [← mul_smul,← pow_succ',next_product,Derivation.leibniz_pow,Nat.add_sub_cancel,
    smul_eq_mul,nsmul_eq_mul,← mul_assoc,mul_right_comm,mul_smul] at he
  exact (W.add_mem_iff_right (W.smul_mem _ hw)).mp he

theorem nil_action (h : Maximal (admissible P) W)
    {a : Pol n q} (ha : a ∈ (scalars W).radical) (w : Row n q) :
    ∃ k : ℕ, a^k • w ∈ W := by
  classical
  obtain ⟨b,hb⟩ := ha
  have hw (l : List (Fin n)) (s : SymSlot n) :
      a^(b+l.length) • word (Ambient.next q) l (valueRow q s) ∈ W := by
    induction l with
    | nil => exact hb s
    | cons i l ih =>
      rw [List.length_cons,← Nat.add_assoc]
      exact nil_step h.1.1 ih i
  have hc (j : Universal.Slot n) : ∃ k : ℕ, a^k • cell q j.1 j.2 ∈ W := by
    obtain ⟨l,hl⟩ := cell_word (q := q) j.1 j.2
    exact ⟨b+l.length,hl.symm ▸ hw l j.1⟩
  choose k hk using hc
  let m := w.support.sup k
  refine ⟨m,?_⟩
  apply distribute
  intro s d
  rw [smul_apply,smul_eq_mul,mul_smul,smul_comm]
  by_cases ht : (s,d) ∈ w.support
  · have hl : k (s,d) ≤ m := Finset.le_sup ht
    apply W.smul_mem
    rw [← Nat.sub_add_cancel hl,pow_add,mul_smul]
    exact W.smul_mem _ (hk (s,d))
  simp [Finsupp.notMem_support_iff.mp ht]

theorem row_support (hp : P.IsPrime) (h : Maximal (admissible P) W)
    {w : Row n q} (hw : w ∉ W) (a : Pol n q) :
    (∃ k : ℕ, a^k • w ∈ W) ↔ a ∈ (scalars W).radical := by
  refine ⟨?_,fun ha => nil_action h ha w⟩
  rintro ⟨k,hk⟩
  by_contra he
  exact hw (cancellation hp h (mt ((support hp h).1.1.1.mem_of_pow_mem k) he) hk)

theorem finite_kernel (hp : P.IsPrime) (h : Maximal (admissible P) W)
    (F : Finset (Pol n q)) (hf : ∀ a ∈ F, a ∈ (scalars W).radical) :
    ∃ w ∉ W, ∀ a ∈ F, a • w ∈ W := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have he : ¬∀ s, valueRow q s ∈ W :=
      fun he => hp.one_notMem (h.1.2.2 (show Clears W (valueRow q) 1 from fun s =>
        by rw [one_smul]; exact he s))
    obtain ⟨s,hs⟩ := not_forall.mp he
    exact ⟨_,hs,by simp⟩
  | @insert a F _ ih =>
    obtain ⟨v,hv,hh⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have ht := nil_action h (hf a (Finset.mem_insert_self _ _)) v
    have hk := Nat.find_spec ht
    generalize hm : Nat.find ht = k at hk
    cases k with
    | zero => simp [hv] at hk
    | succ k =>
      refine ⟨a^k • v,Nat.find_min ht (by omega),fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|hb
      · rwa [← mul_smul,← pow_succ']
      rw [smul_comm]
      exact W.smul_mem _ (hh b hb)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
