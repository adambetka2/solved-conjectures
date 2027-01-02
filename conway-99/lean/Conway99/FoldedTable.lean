module

public import Conway99.PairTable
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.FinRange

@[expose] public section
set_option autoImplicit false

namespace Conway99.FoldedTable

open Finset PairTable

abbrev Bit := ZMod 2
abbrev Axis := Fin 5
abbrev Column := Bit × Bit × Bit
abbrev Word := {x : Axis → Bit // ∑ i, x i = 0}
abbrev Point := Word × Word
abbrev Label := {s : Sym Column 5 // s.val.sum = 0}

def columns (p q : Point) (i : Axis) : Column :=
  (p.2.val i - p.1.val i, q.1.val i - p.1.val i, q.2.val i - p.1.val i)

def Orbital (T : Table Word Label) : Prop :=
  ∀ p q, (T.color p q).val.val = univ.val.map (columns p q)

def FoldedTarget : Prop :=
  Fintype.card Label = 99 ∧ (∃ T, Orbital T) ∧
  ∀ T, Orbital T → InvarianceTarget T ∧ MultiplicationTarget T


private theorem shift_sum (s : Sym Column 5) (c : Column) :
    (Sym.map (fun x => x + c) s).val.sum = s.val.sum + c := by
  have hc : (5 : ℕ) • c = c := by
    have h5 : (5 : Bit) = 1 := by rfl
    ext <;> simp [nsmul_eq_mul, h5]
  change (s.val.map (fun x => x + c)).sum = _
  rw [Multiset.sum_map_add (f := fun i : Column => i) (g := fun _ => c),
    Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, s.property, hc]

def shift : Label × Column ≃ Sym Column 5 where
  toFun x := Sym.map (fun y => y + x.2) x.1.val
  invFun s := (⟨Sym.map (fun y => y + -s.val.sum) s,
    by rw [shift_sum, add_neg_cancel]⟩, s.val.sum)
  left_inv := by
    rintro ⟨s,c⟩
    apply Prod.ext
    · apply Subtype.ext
      simp only [shift_sum, s.property, zero_add, Sym.map_map, Function.comp_def,
        add_neg_cancel_right, Sym.map_id']
    · simp only [shift_sum, s.property, zero_add]
  right_inv := by
    intro s
    simp

theorem card_label : Fintype.card Label = 99 := by
  have h := Fintype.card_congr shift
  have hc : Fintype.card Column = 8 := by simp [Column, Bit, ZMod.card]
  rw [Fintype.card_prod, Sym.card_sym_eq_choose, hc] at h
  norm_num [Nat.choose] at h
  omega

def color (p q : Point) : Label :=
  ⟨⟨univ.val.map (columns p q), by simp [Axis]⟩, by
    change (univ.val.map (columns p q)).sum = 0
    rw [← Finset.sum_eq_multiset_sum]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, columns, Finset.sum_sub_distrib,
      p.1.property, p.2.property, q.1.property, q.2.property]⟩

def origin : Word := ⟨fun _ => 0, by simp⟩

private theorem list_columns (s : Sym Column 5) :
    ∃ f : Axis → Column, univ.val.map f = s.val := by
  obtain ⟨s,h⟩ := s
  obtain ⟨l,rfl⟩ := Quotient.exists_rep s
  change l.length = 5 at h
  suffices ∀ n, l.length = n → ∃ f : Fin n → Column, univ.val.map f = (l : Multiset Column) from
    this 5 h
  rintro _ rfl
  exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]⟩

theorem color_onto (s : Label) : ∃ p q, color p q = s := by
  obtain ⟨f,h⟩ := list_columns s.val
  have hsum : ∑ i, f i = 0 := by rw [Finset.sum_eq_multiset_sum, h, s.property]
  let a : Word := ⟨fun i => (f i).1, by rw [← Prod.fst_sum, hsum]; rfl⟩
  let b : Word := ⟨fun i => (f i).2.1, by rw [← Prod.fst_sum, ← Prod.snd_sum, hsum]; rfl⟩
  let c : Word := ⟨fun i => (f i).2.2, by rw [← Prod.snd_sum, ← Prod.snd_sum, hsum]; rfl⟩
  refine ⟨(origin,a), (b,c), Subtype.ext (Subtype.ext ?_)⟩
  change univ.val.map (columns (origin,a) (b,c)) = s.val.val
  simpa [columns, origin, a, b, c] using h

def move (a b : Word) (π : Equiv.Perm Axis) : Equiv.Perm Word where
  toFun x := ⟨fun i => (x.val (π i) - a.val (π i)) + b.val i, by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp π x.val,
      Equiv.sum_comp π a.val, x.property, a.property, b.property]
    simp⟩
  invFun x := ⟨fun i => (x.val (π.symm i) - b.val (π.symm i)) + a.val i, by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp π.symm x.val,
      Equiv.sum_comp π.symm b.val, x.property, b.property, a.property]
    simp⟩
  left_inv := by intro x; ext i; simp
  right_inv := by intro x; ext i; simp

def act (a b : Word) (π : Equiv.Perm Axis) : Equiv.Perm Point :=
  Equiv.prodCongr (move a b π) (move a b π)

theorem color_act (a b : Word) (π : Equiv.Perm Axis) (p q : Point) :
    color (act a b π p) (act a b π q) = color p q := by
  apply Subtype.ext
  apply Subtype.ext
  change univ.val.map (columns (act a b π p) (act a b π q)) = univ.val.map (columns p q)
  have he : columns (act a b π p) (act a b π q) = columns p q ∘ π := by
    funext i
    simp [columns, act, move]
  rw [he, Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe]
  exact π.ofFn_comp_perm _

private theorem reorder (f g : Axis → Column)
    (h : univ.val.map f = univ.val.map g) :
    ∃ π : Equiv.Perm Axis, ∀ i, f (π i) = g i := by
  have hc (c : Column) : Fintype.card {i // g i = c} = Fintype.card {i // f i = c} := by
    have hh := congrArg (Multiset.count c) h.symm
    rw [Multiset.count_map, Multiset.count_map] at hh
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [@eq_comm _ c] at hh
    exact hh
  let e (c : Column) := Fintype.equivOfCardEq (hc c)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

theorem orbit {p q r s : Point} (h : color p q = color r s) :
    ∃ π : Equiv.Perm Axis, act p.1 r.1 π p = r ∧ act p.1 r.1 π q = s := by
  obtain ⟨π,hπ⟩ := reorder (columns p q) (columns r s)
    (congrArg (fun x : Label => x.val.val) h)
  have hh (i : Axis) := hπ i
  simp only [columns, Prod.mk.injEq] at hh
  refine ⟨π, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · ext i; simp [act,move]
  · ext i; simp [act,move,(hh i).1]
  · ext i; simp [act,move,(hh i).2.1]
  · ext i; simp [act,move,(hh i).2.2]

noncomputable def rep (s : Label) : Point × Point :=
  Classical.choose (show ∃ r : Point × Point, color r.1 r.2 = s by
    obtain ⟨p,q,h⟩ := color_onto s
    exact ⟨(p,q),h⟩)

theorem rep_color (s : Label) : color (rep s).1 (rep s).2 = s := by
  unfold rep
  exact Classical.choose_spec (p := fun r : Point × Point => color r.1 r.2 = s) _

noncomputable def table : Table Word Label where
  color := color
  onto := color_onto
  mul a b i := ∑ t, a (color (rep i).1 t) * b (color t (rep i).2)
  entry := by
    intro a b p q
    obtain ⟨π,hp,hq⟩ := orbit (rep_color (color p q))
    let σ := act (rep (color p q)).1.1 p.1 π
    rw [← Equiv.sum_comp σ (fun t => a (color p t) * b (color t q))]
    apply Finset.sum_congr rfl
    intro t _
    change σ _ = p at hp
    change σ _ = q at hq
    have h₁ := color_act (rep (color p q)).1.1 p.1 π (rep (color p q)).1 t
    have h₂ := color_act (rep (color p q)).1.1 p.1 π t (rep (color p q)).2
    rw [show act _ _ π _ = p from hp] at h₁
    rw [show act _ _ π _ = q from hq] at h₂
    exact congrArg₂ (· * ·) (congrArg a h₁.symm) (congrArg b h₂.symm)
  tr a i := a (color (rep i).2 (rep i).1)
  transpose := by
    intro a p q
    obtain ⟨π,hp,hq⟩ := orbit (rep_color (color p q))
    have hh := color_act (rep (color p q)).1.1 p.1 π (rep (color p q)).2 (rep (color p q)).1
    rw [hp,hq] at hh
    exact congrArg a hh.symm

private theorem color_eq {T : Table Word Label} (h : Orbital T) (p q : Point) :
    T.color p q = color p q := Subtype.ext (Subtype.ext (h p q))

theorem cylinders {T : Table Word Label} (h : Orbital T) : Cylinders T := by
  constructor
  · refine ⟨fun i => if (rep i).1.1 = (rep i).2.1 then 1 else 0, ?_⟩
    intro p q
    rw [color_eq h]
    obtain ⟨π,hp,hq⟩ := orbit (rep_color (color p q))
    have he := (move (rep (color p q)).1.1 p.1 π).injective.eq_iff
      (a := (rep (color p q)).1.1) (b := (rep (color p q)).2.1)
    rw [show move _ _ π _ = p.1 from congrArg Prod.fst hp,
        show move _ _ π _ = q.1 from congrArg Prod.fst hq] at he
    simp only [he]
  · refine ⟨fun i => if (rep i).1.swap = (rep i).2 then 1 else 0, ?_⟩
    intro p q
    rw [color_eq h]
    obtain ⟨π,hp,hq⟩ := orbit (rep_color (color p q))
    have he := (act (rep (color p q)).1.1 p.1 π).injective.eq_iff
      (a := (rep (color p q)).1.swap) (b := (rep (color p q)).2)
    rw [show act _ _ π _ = p.swap from congrArg Prod.swap hp, hq] at he
    simp only [he]

def neighbor (a : Word) (i : Axis) : Word :=
  ⟨fun j => (1 - if j = i then 1 else 0) + a.val j, by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, a.property]
    simp only [sum_ite_eq', mem_univ, ite_true, add_zero]
    rfl⟩

private theorem neighbor_inj (a : Word) : Function.Injective (neighbor a) := by
  intro i j h
  by_contra hn
  have hh := congrArg (fun w : Word => w.val i) h
  simp [neighbor,hn] at hh

private theorem move_origin (a : Word) (π : Equiv.Perm Axis) :
    move origin a π origin = a := by
  ext i
  simp [move]

private theorem move_neighbor (a : Word) (π : Equiv.Perm Axis) :
    move origin a π (neighbor origin 0) = neighbor a (π.symm 0) := by
  ext i
  simp [move, neighbor, origin, π.eq_symm_apply]

def base : Point := (origin,origin)

def nextPoint (a : Word) (i : Axis) : Point := (neighbor a i, neighbor a i)

def d : Label := color base base

def e : Label := color base (nextPoint origin 0)

private theorem act_base (a : Word) (π : Equiv.Perm Axis) :
    act origin a π base = (a,a) :=
  Prod.ext (move_origin a π) (move_origin a π)

private theorem act_next (a : Word) (π : Equiv.Perm Axis) :
    act origin a π (nextPoint origin 0) = nextPoint a (π.symm 0) :=
  Prod.ext (move_neighbor a π) (move_neighbor a π)

theorem identity_color (p q : Point) :
    color p q = d ↔ p = q ∧ p.1 = p.2 := by
  constructor
  · intro h
    obtain ⟨π,hp,hq⟩ := orbit (show color base base = color p q from h.symm)
    change act origin p.1 π base = p at hp
    change act origin p.1 π base = q at hq
    rw [act_base] at hp hq
    exact ⟨hp.symm.trans hq, congrArg Prod.snd hp⟩
  · rintro ⟨rfl,h⟩
    have hh := color_act origin p.1 (Equiv.refl _) base base
    have he : (p.1,p.1) = p := Prod.ext rfl h
    rwa [act_base, he] at hh

theorem edge_color (p q : Point) :
    color p q = e ↔ p.1 = p.2 ∧ ∃ i, nextPoint p.1 i = q := by
  constructor
  · intro h
    obtain ⟨π,hp,hq⟩ := orbit (show color base (nextPoint origin 0) = color p q from h.symm)
    change act origin p.1 π base = p at hp
    change act origin p.1 π (nextPoint origin 0) = q at hq
    rw [act_base] at hp
    rw [act_next] at hq
    exact ⟨congrArg Prod.snd hp, _, hq⟩
  · rintro ⟨h,i,rfl⟩
    have hh := color_act origin p.1 (Equiv.swap 0 i) base (nextPoint origin 0)
    have he : (p.1,p.1) = p := Prod.ext rfl h
    rwa [act_base, he, act_next, Equiv.symm_swap, Equiv.swap_apply_left] at hh

theorem diagonal {T : Table Word Label} (h : Orbital T) : Diagonal T d e 5 := by
  refine ⟨fun p q => by rw [color_eq h, identity_color], ?_, ?_⟩
  · intro p q hh
    rw [color_eq h, edge_color] at hh
    obtain ⟨_,i,rfl⟩ := hh
    rfl
  · intro p
    simp only [color_eq h, edge_color]
    by_cases hp : p.1 = p.2
    · have hset : univ.filter (fun q => p.1 = p.2 ∧ ∃ i, nextPoint p.1 i = q) =
          univ.image (nextPoint p.1) := by
        ext q
        simp [hp]
      have inj : Function.Injective (nextPoint p.1) :=
        fun _ _ he => neighbor_inj p.1 (congrArg Prod.fst he)
      rw [Finset.sum_boole, hset, Finset.card_image_of_injective _ inj,
        Finset.card_univ, Fintype.card_fin, ite_eq_left hp]
    · simp [hp]

theorem folded_table : FoldedTarget := by
  refine ⟨card_label, ⟨table, fun _ _ => rfl⟩, ?_⟩
  intro T h
  have : Nontrivial Word :=
    ⟨neighbor origin 0, neighbor origin 1, fun he => zero_ne_one (neighbor_inj origin he)⟩
  exact ⟨no_invariant T (cylinders h), no_products T (by norm_num : (5 : ℕ) ≠ 1) (diagonal h)⟩

end Conway99.FoldedTable
