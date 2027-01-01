module

public import Conway99.NeighborFrames

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Petersen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x i k j l b u v : V}

def isOpen (G : _root_.SimpleGraph V) (x i k : V) : Prop :=
  G.Adj x i ∧ G.Adj x k ∧ i ≠ k ∧ ¬ G.Adj i k

instance (x i k : V) : Decidable (isOpen G x i k) := by unfold isOpen; infer_instance

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma isOpen.symm (o : isOpen G x i k) : isOpen G x k i :=
  ⟨o.2.1,o.1,o.2.2.1.symm,fun a => o.2.2.2 a.symm⟩

lemma open_circuit (h : G.IsSRGWith 99 14 1 2) (o : isOpen G x i k) :
    circuit G x i (corner G x i k) k := label_circuit h o.1 o.2.1 o.2.2.1 o.2.2.2

lemma circuit_open (h : G.IsSRGWith 99 14 1 2) (q : circuit G x i u k) : isOpen G x i k :=
  ⟨q.2.2.1,q.2.2.2.2.2.symm,q.2.1,q.rot.missing h⟩

lemma corner_closed (h : G.IsSRGWith 99 14 1 2) (o : ¬ isOpen G x i k) : corner G x i k = x := by
  have e : ¬ ∃ u, circuit G x i u k := fun ⟨u,q⟩ => o (circuit_open h q)
  rw [corner,dite_eq_right e]

lemma corner_far (h : G.IsSRGWith 99 14 1 2) : ¬ G.Adj x (corner G x i k) := by
  by_cases o : isOpen G x i k
  · exact (open_circuit h o).missing h
  rw [corner_closed h o]
  exact G.irrefl

lemma corner_touch (h : G.IsSRGWith 99 14 1 2) (o : isOpen G x i k) (a : G.Adj x j) :
    G.Adj j (corner G x i k) ↔ j = i ∨ j = k := by
  have q := open_circuit h o
  constructor
  · intro e
    have m : j ∈ Diagonal.common G x (corner G x i k) := Diagonal.mem_common.mpr ⟨a,e.symm⟩
    rwa [q.parents h,mem_insert,mem_singleton] at m
  rintro (rfl|rfl)
  · exact q.2.2.2.1
  exact q.2.2.2.2.1.symm

lemma meet_cases (x i k j l : V) : meet G x i k j l = 0 ∨ meet G x i k j l = 1 := by
  unfold meet
  split <;> simp

lemma meet_nonneg (x i k j l : V) : 0 ≤ meet G x i k j l := by
  rcases meet_cases (G := G) x i k j l with e|e <;> omega

lemma meet_one : meet G x i k j l = 1 ↔ G.Adj (corner G x i k) (corner G x j l) := by
  unfold meet
  split <;> simp_all

lemma meet_open (h : G.IsSRGWith 99 14 1 2) (e : meet G x i k j l = 1) :
    isOpen G x i k ∧ isOpen G x j l := by
  have a := meet_one.mp e
  constructor
  · by_contra o
    rw [corner_closed h o] at a
    exact corner_far h a
  · by_contra o
    rw [corner_closed h o] at a
    exact corner_far h a.symm

lemma meet_closed (h : G.IsSRGWith 99 14 1 2) (o : ¬ isOpen G x j l) : meet G x i k j l = 0 :=
  (meet_cases x i k j l).resolve_right fun e => o (meet_open h e).2

lemma corner_label (h : G.IsSRGWith 99 14 1 2) (o : isOpen G x j b) (p : isOpen G x j l)
    (e : corner G x j b = corner G x j l) : b = l := by
  have t := (corner_touch h o o.2.1).mpr (.inr rfl)
  rw [e,corner_touch h p o.2.1] at t
  exact t.resolve_left o.2.2.1.symm

lemma row_card (h : G.IsSRGWith 99 14 1 2) (x i k j : V) (S : Finset V)
    (p : ∀ b, meet G x i k j b = 1 → corner G x j b ∈ S) : ∑ b, meet G x i k j b ≤ #S := by
  have e : ∑ b, meet G x i k j b = #{b | meet G x i k j b = 1} := by
    rw [card_filter]
    push_cast
    exact sum_congr rfl fun b _ => by
      rcases meet_cases (G := G) x i k j b with e|e <;> rw [e] <;> norm_num
  rw [e]
  have c := card_le_card_of_injOn (s := {b | meet G x i k j b = 1}) (t := S) (corner G x j)
    (fun b m => p b (mem_filter.mp m).2)
    (fun b m c n q => corner_label h (meet_open h (mem_filter.mp m).2).2
      (meet_open h (mem_filter.mp n).2).2 q)
  exact_mod_cast c

lemma row_two (h : G.IsSRGWith 99 14 1 2) (o : isOpen G x i k) (a : G.Adj x j) (n : j ≠ i)
    (m : j ≠ k) : ∑ b, meet G x i k j b ≤ 2 := by
  have f : ¬ G.Adj j (corner G x i k) := by
    rw [corner_touch h o a]
    exact fun e => e.elim n m
  have g : j ≠ corner G x i k := fun e => corner_far h (e ▸ a)
  have c := Diagonal.two h (Diagonal.mem_across.mpr ⟨g,f⟩)
  have r := row_card h x i k j (Diagonal.common G j (corner G x i k)) fun b e => by
    have q := open_circuit h (meet_open h e).2
    exact Diagonal.mem_common.mpr ⟨q.2.2.2.1,meet_one.mp e⟩
  rw [c] at r
  exact_mod_cast r

lemma row_mate (h : G.IsSRGWith 99 14 1 2) (o : isOpen G x i k) (a : G.Adj x j) (e : G.Adj i j) :
    ∑ b, meet G x i k j b ≤ 1 := by
  have n : j ≠ i := e.ne.symm
  have m : j ≠ k := fun t => o.2.2.2 (t ▸ e)
  have f : ¬ G.Adj j (corner G x i k) := by
    rw [corner_touch h o a]
    exact fun e => e.elim n m
  have g : j ≠ corner G x i k := fun e => corner_far h (e ▸ a)
  have c := Diagonal.two h (Diagonal.mem_across.mpr ⟨g,f⟩)
  have im : i ∈ Diagonal.common G j (corner G x i k) :=
    Diagonal.mem_common.mpr ⟨e.symm,((corner_touch h o o.1).mpr (.inl rfl)).symm⟩
  have r := row_card h x i k j ((Diagonal.common G j (corner G x i k)).erase i) fun b e => by
    have q := open_circuit h (meet_open h e).2
    exact mem_erase.mpr ⟨fun t => corner_far h (t.symm ▸ o.1),
      Diagonal.mem_common.mpr ⟨q.2.2.2.1,meet_one.mp e⟩⟩
  rw [card_erase_of_mem im,c] at r
  exact_mod_cast r

lemma row_same (h : G.IsSRGWith 99 14 1 2) (o : isOpen G x i k) : ∑ b, meet G x i k i b ≤ 1 := by
  have a := (corner_touch h o o.1).mpr (.inl rfl)
  have r := row_card h x i k i (Diagonal.common G i (corner G x i k)) fun b e => by
    have q := open_circuit h (meet_open h e).2
    exact Diagonal.mem_common.mpr ⟨q.2.2.2.1,meet_one.mp e⟩
  rw [Diagonal.card_common,h.of_adj _ _ a] at r
  exact_mod_cast r

lemma same_exists (h : G.IsSRGWith 99 14 1 2) (o : isOpen G x i k) : ∃ l, meet G x i k i l = 1 := by
  have a := (corner_touch h o o.1).mpr (.inl rfl)
  obtain ⟨p,b,c⟩ := Diagonal.triangle h a
  have f : ¬ G.Adj x p := by
    intro d
    have t := (corner_touch h o d).mp c.symm
    rcases t with t|t
    · exact b.ne t.symm
    exact o.2.2.2 (t ▸ b)
  have n : x ≠ p := fun e => corner_far h (e ▸ c.symm)
  have w := Diagonal.two h (Diagonal.mem_across.mpr ⟨n,f⟩)
  obtain ⟨l,m,g⟩ := exists_mem_ne (by rw [w]; norm_num) i
  have z := Diagonal.mem_common.mp m
  have q : circuit G x i p l := ⟨n,g.symm,o.1,b,z.2,z.1.symm⟩
  exact ⟨l,meet_one.mpr (by rw [corner_unique h q]; exact c)⟩

lemma mate_exists (h : G.IsSRGWith 99 14 1 2) (o : isOpen G x i k) (a : G.Adj x j)
    (e : G.Adj i j) : ∃ l, meet G x i k j l = 1 := by
  have n : j ≠ i := e.ne.symm
  have m : j ≠ k := fun t => o.2.2.2 (t ▸ e)
  have f : ¬ G.Adj j (corner G x i k) := by
    rw [corner_touch h o a]
    exact fun e => e.elim n m
  have g : j ≠ corner G x i k := fun e => corner_far h (e ▸ a)
  have c := Diagonal.two h (Diagonal.mem_across.mpr ⟨g,f⟩)
  obtain ⟨p,r,s⟩ := exists_mem_ne (by rw [c]; norm_num) i
  obtain ⟨t,w⟩ := Diagonal.mem_common.mp r
  have q : ¬ G.Adj x p := by
    intro d
    rcases (corner_touch h o d).mp w.symm with y|y
    · exact s y
    subst y
    exact o.2.2.1 (Diagonal.unique h a o.1 e.symm o.2.1 t)
  have y : x ≠ p := fun e => by subst e; exact corner_far h w.symm
  have z := Diagonal.two h (Diagonal.mem_across.mpr ⟨y,q⟩)
  obtain ⟨l,u,v⟩ := exists_mem_ne (by rw [z]; norm_num) j
  have d := Diagonal.mem_common.mp u
  exact ⟨l,meet_one.mpr (by rw [corner_unique h ⟨y,v.symm,a,t,d.2,d.1.symm⟩]; exact w)⟩

end Conway99.Correspondence
