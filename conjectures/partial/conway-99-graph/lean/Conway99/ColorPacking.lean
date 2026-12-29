module

public import Conway99.TernaryLines

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : V → ZMod 3}

lemma shift_one {i : ZMod 3} {x : V} (hx : c x = i) (a : shift G c i x = 0)
    {L M : Face G} (l : L ∈ lines G c i) (m : M ∈ lines G c i)
    (u : x ∈ L.val) (v : x ∈ M.val) : L = M := by
  have b := shift_count G c i x
  rw [a, show color c i x = 1 by simp [color, hx]] at b
  have d : ((lines G c i).filter fun T => x ∈ T.val).card = 1 := by omega
  obtain ⟨T, ht⟩ := card_eq_one.mp d
  exact (mem_singleton.mp (ht ▸ mem_filter.mpr ⟨l,u⟩ : L ∈ ({T} : Finset _))).trans
    (mem_singleton.mp (ht ▸ mem_filter.mpr ⟨m,v⟩ : M ∈ ({T} : Finset _))).symm

variable (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c x + c y + c z = 0)
include p

lemma edge_line (h : G.IsSRGWith 99 14 1 2) {i : ZMod 3} {x y : V}
    (a : G.Adj x y) (hx : c x = i) (hy : c y = i) :
    ∃ L ∈ lines G c i, x ∈ L.val ∧ y ∈ L.val := by
  obtain ⟨z, xz, yz⟩ := Diagonal.triangle h a
  let L : Face G := ⟨{x,y,z}, _root_.SimpleGraph.mem_cliqueFinset_iff.mpr
    (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨a, xz, yz⟩)⟩
  have b : x ∈ L.val := by simp [L]
  have d : y ∈ L.val := by simp [L]
  exact ⟨L, equal_line p b d a.ne hx hy, b, d⟩

lemma isolated (h : G.IsSRGWith 99 14 1 2) {i : ZMod 3} {x y : V}
    (a : G.Adj x y) (e : shift G c i x = -1) : c y ≠ i := by
  have hx : c x = i := by
    by_contra t
    rw [shift_else t] at e
    contradiction
  intro hy
  obtain ⟨L, m, l, _⟩ := edge_line p h a hx hy
  have s := shift_count G c i x
  rw [e, show color c i x = 1 by simp [color, hx]] at s
  have := card_pos.mpr (show ((lines G c i).filter fun T => x ∈ T.val).Nonempty from
    ⟨L, mem_filter.mpr ⟨m, l⟩⟩)
  omega

lemma packed (h : G.IsSRGWith 99 14 1 2) {i : ZMod 3} (a : ∀ x, shift G c i x = 0) :
    ∃ s : Packing.Family G ↥(lines G c i), ∀ t, c (s.site t) = i := by
  let f (L : Face G) : Fin 3 ≃ ↥L.val :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, (triangle_face L).card_eq])).symm
  let g (t : ↥(lines G c i) × Fin 3) : V := (f t.1.val t.2).val
  have mem (L : ↥(lines G c i)) (b : Fin 3) : g (L,b) ∈ L.val.val := (f L.val b).property
  have label (t : ↥(lines G c i) × Fin 3) : c (g t) = i :=
    at_line t.1.property (mem _ _)
  have inj : Function.Injective g := by
    rintro ⟨L,b⟩ ⟨M,d⟩ e
    have q : L = M := Subtype.ext (shift_one (label (L,b)) (a _) L.property M.property
      (mem L b) (e.symm ▸ mem M d))
    subst M
    have u : b = d := (f L.val).injective (Subtype.ext e)
    rw [u]
  refine ⟨⟨⟨g, inj⟩, ?_⟩, label⟩
  intro L M b d
  change G.Adj (g (L,b)) (g (M,d)) ↔ _
  constructor
  · intro r
    obtain ⟨T,m,l,n⟩ := edge_line p h r (label _) (label _)
    have u := shift_one (label (L,b)) (a _) L.property m (mem L b) l
    have v := shift_one (label (M,d)) (a _) M.property m (mem M d) n
    have q : L = M := Subtype.ext (u.trans v.symm)
    exact ⟨q, fun e => r.ne (by rw [q, e])⟩
  · rintro ⟨rfl, e⟩
    exact (triangle_face L.val).isClique (mem L b) (mem L d)
      (fun z => e (congrArg Prod.snd (inj z)))

theorem no_flat (h : G.IsSRGWith 99 14 1 2) (n : ∀ i, size c i = 33)
    (e : ∀ i x, shift G c i x = 0) : False := by
  have len (i : ZMod 3) : Fintype.card ↥(lines G c i) = 11 := by
    have w := deviation_eq G c i
    simp only [deviation, e, sum_const_zero, n] at w
    rw [Fintype.card_coe]
    omega
  obtain ⟨s, hs⟩ := packed p h (e 0)
  obtain ⟨t, ht⟩ := packed p h (e 1)
  have dis : Disjoint (Set.range s.site) (Set.range t.site) := by
    apply Set.disjoint_range_iff.mpr
    intro x y he
    exact zero_ne_one ((hs x).symm.trans ((congrArg c he).trans (ht y)))
  have b := s.bound t h dis
  rw [len, len] at b
  omega

end Conway99.Ternary
