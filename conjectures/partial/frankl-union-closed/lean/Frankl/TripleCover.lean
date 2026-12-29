module

public import Frankl.AssemblyPower
public import Frankl.StateSums

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {S T P Q : Finset α} {D E H : Finset (Finset α)}

variable {ι : Type u} [Fintype ι] {C : ι → Finset (Finset α)}

namespace Phase

variable {β : Type u} [DecidableEq β] {V : Finset β} {r : ℕ}


abbrev Core (ι : Type u) (r : ℕ) := ι × Fin r × Fin 3

abbrev Slots (ι : Type u) (r : ℕ) := Option (Core ι r)

def expand (C : ι → Finset (Finset α)) (r : ℕ) (V : Finset β) (i : Core ι r) :=
  tensor (C i.1) (state V i.2.2)

def padded (C : ι → Finset (Finset α)) (r : ℕ) (V : Finset β) :
    Slots ι r → Finset (Finset (α ⊕ β))
  | none => {∅}
  | some i => expand C r V i

def forced : Slots ι r → Bool
  | none => false
  | some i => decide (i.2.2 = 2)

def screen (T : Finset α) (V : Finset β) (i j k : Slots ι r) :=
  tensor T.powerset (if (forced i || forced j || forced k) then {V} else V.powerset)

omit [Fintype ι] in
theorem padded_mem (ht : ∀ i, C i ⊆ T.powerset) {i : Slots ι r} {X : Finset (α ⊕ β)}
    (hx : X ∈ padded C r V i) :
    ∃ a ⊆ T, ∃ b ⊆ V, X = a.disjSum b ∧ (forced i = true → b = V) := by
  cases i with
  | none =>
    rw [padded, mem_singleton] at hx
    exact ⟨∅, empty_subset _, ∅, empty_subset _, by simp [hx], by simp [forced]⟩
  | some i =>
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_tensor.mp hx
    refine ⟨a, mem_powerset.mp (ht _ ha), b, mem_powerset.mp (state_mem V _ hb), rfl, ?_⟩
    intro hi
    simp only [forced, decide_eq_true_eq] at hi
    change b ∈ state V i.2.2 at hb
    rw [hi] at hb
    exact mem_singleton.mp hb

omit [Fintype ι] in
theorem screen_mem {i j k : Slots ι r} {b : Finset β} (ha : A ⊆ T) (hb : b ⊆ V)
    (hf : (forced i || forced j || forced k) = true → b = V) :
    A.disjSum b ∈ screen T V i j k := by
  refine mem_tensor.mpr ⟨_, mem_powerset.mpr ha, b, ?_, rfl⟩
  split
  · exact mem_singleton.mpr (hf ‹_›)
  · exact mem_powerset.mpr hb

omit [Fintype ι] in
theorem screen_sub {i j k : Slots ι r} : screen T V i j k ⊆ tensor T.powerset V.powerset := by
  apply tensor_mono (Subset.refl _)
  split <;> simp

omit [Fintype ι] in
theorem screen_absorb {i j k : Slots ι r} {X Y : Finset (α ⊕ β)}
    (hx : X ∈ screen T V i j k) (hy : Y ∈ tensor T.powerset V.powerset) :
    X ∪ Y ∈ screen T V i j k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_tensor.mp hx
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_tensor.mp hy
  rw [disjSum_union]
  refine mem_tensor.mpr ⟨_, power_closed T ha hc, _, ?_, rfl⟩
  split at hb <;> rename_i hh
  · rw [ite_eq_left hh, mem_singleton, mem_singleton.mp hb]
    exact union_eq_left.mpr (mem_powerset.mp hd)
  · rw [ite_eq_right hh]
    exact power_closed V hb hd

omit [Fintype ι] in
theorem screen_three (ht : ∀ i, C i ⊆ T.powerset) {i j k : Slots ι r}
    {X Y Z : Finset (α ⊕ β)} (hx : X ∈ padded C r V i) (hy : Y ∈ padded C r V j)
    (hz : Z ∈ padded C r V k) : X ∪ Y ∪ Z ∈ screen T V i j k := by
  obtain ⟨a, ha, b, hb, rfl, hi⟩ := padded_mem ht hx
  obtain ⟨c, hc, d, hd, rfl, hj⟩ := padded_mem ht hy
  obtain ⟨e, he, f, hf, rfl, hk⟩ := padded_mem ht hz
  rw [disjSum_union, disjSum_union]
  apply screen_mem (union_subset (union_subset ha hc) he) (union_subset (union_subset hb hd) hf)
  simp only [Bool.or_eq_true]
  rintro ((h | h) | h)
  · rw [hi h, union_eq_left.mpr hd, union_eq_left.mpr hf]
  · rw [hj h, union_eq_right.mpr hb, union_eq_left.mpr hf]
  · rw [hk h, union_eq_right.mpr (union_subset hb hd)]

theorem screen_control (h : PairWitness C) (ht : ∀ i, C i ⊆ T.powerset)
    (r : ℕ) (V : Finset β) :
    Control (padded C r V) (screen T V) (tensor T.powerset V.powerset) := by
  refine ⟨?_, ?_, ?_, fun _ _ _ => screen_sub, tensor_closed (power_closed T) (power_closed V),
    fun _ _ _ _ hx _ hy => screen_absorb hx hy, fun _ _ _ _ hx _ hy _ hz => screen_three ht hx hy hz⟩
  · rintro (_ | i)
    · simp [padded]
    · exact tensor_holds (h.inhabited _) (state_nonempty _ _)
  · rintro (_ | i)
    · simp [padded]
    · exact tensor_closed (h.closed _) (state_closed _ _)
  · intro i X hx
    obtain ⟨a, ha, b, hb, rfl, -⟩ := padded_mem ht hx
    exact mem_tensor.mpr ⟨a, mem_powerset.mpr ha, b, mem_powerset.mpr hb, rfl⟩

end Phase

end Frankl
