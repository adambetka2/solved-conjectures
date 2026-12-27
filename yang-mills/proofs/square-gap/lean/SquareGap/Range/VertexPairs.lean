module

public import SquareGap.Range.EdgeDeletion

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Count
variable {L T : ℕ} [NeZero L] [NeZero T]

def leg (x : Site4 L T) (d : Port) : Link4 L T :=
  (if d.2 then x else backSite4 x d.1,d.1)

def side (x y : Site4 L T) (m : Fin 4) : Prop :=
  x = y ∨ x = stepSite4 y m

instance (x y : Site4 L T) (m : Fin 4) : Decidable (side x y m) := by
  unfold side
  infer_instance

def touches (x : Site4 L T) (p : Plaq L T) : Prop :=
  side x p.1 p.2.2 ∨ side x (stepSite4 p.1 p.2.1) p.2.2

instance (x : Site4 L T) (p : Plaq L T) : Decidable (touches x p) := by
  unfold touches
  infer_instance

def cornerPair (x : Site4 L T) (p : Plaq L T) : Pair :=
  ((p.2.1, decide (side x p.1 p.2.2)),(p.2.2, decide (side x p.1 p.2.1)))

theorem corner_mem (x : Site4 L T) {p : Plaq L T} (hp : p ∈ plaqs L T) :
    cornerPair x p ∈ pairs :=
  mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_plaqs.mp hp)).2⟩

theorem side_step {x y : Site4 L T} {i j : Fin 4} :
    side (backSite4 x i) y j ↔ side x (stepSite4 y i) j := by
  have hh (z : Site4 L T) : backSite4 x i = z ↔ x = stepSite4 z i := by
    constructor
    · rintro rfl; rw [stepSite4_backSite4]
    rintro rfl
    rw [backSite4_stepSite4]
  unfold side
  rw [hh,hh,stepSite4_comm y j i]

theorem sides_disjoint (hL : 3 ≤ L) (hT : 3 ≤ T) {x y : Site4 L T} {i j : Fin 4}
    (hne : i ≠ j) (h : side x y j) (k : side x (stepSite4 y i) j) : False := by
  have hL' : 2 ≤ L := by omega
  have hT' : 2 ≤ T := by omega
  rcases h with rfl|rfl <;> rcases k with h|h
  · exact stepSite4_ne_self hL' hT' _ i h.symm
  · exact step_step_ne hL hT _ i j h.symm
  · exact hne (step_dir hL' hT' h.symm)
  rw [stepSite4_comm] at h
  exact stepSite4_ne_self hL' hT' _ _ h.symm

theorem side_or (x y : Site4 L T) (i j : Fin 4) :
    (side x y j ∨ side x (stepSite4 y i) j) ↔
      (side x y i ∨ side x (stepSite4 y j) i) := by
  unfold side
  rw [stepSite4_comm y i j]
  tauto

theorem side_leg (hL : 3 ≤ L) (hT : 3 ≤ T) {x y : Site4 L T} {i j : Fin 4}
    (hne : i ≠ j) (t : Bool) :
    side (if t then x else backSite4 x i) y j ↔
      (side x y j ∨ side x (stepSite4 y i) j) ∧ t = decide (side x y j) := by
  have hh := sides_disjoint (x := x) (y := y) hL hT hne
  cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true, side_step]
  all_goals by_cases h : side x y j <;> simp_all

theorem leg_mem (hL : 3 ≤ L) (hT : 3 ≤ T) {x : Site4 L T} {p : Plaq L T}
    (hp : p ∈ plaqs L T) (d : Port) :
    leg x d ∈ edges p ↔ touches x p ∧ d ∈ ports (cornerPair x p) := by
  have hne : p.2.1 ≠ p.2.2 := ne_of_lt (mem_filter.mp (mem_plaqs.mp hp)).2
  obtain ⟨i,t⟩ := d
  simp only [leg, edges, mem_links, touches, ports, cornerPair, mem_insert, mem_singleton, Prod.mk.injEq]
  by_cases hi : i = p.2.1
  · subst i
    simp only [hne, false_and, or_false, true_and]
    exact side_leg hL hT hne t
  by_cases hj : i = p.2.2
  · subst i
    simp only [hi, false_and, false_or, true_and]
    rw [side_or x p.1 p.2.1 p.2.2]
    exact side_leg hL hT hne.symm t
  simp [hi,hj]

theorem unique_corner (hL : 3 ≤ L) (hT : 3 ≤ T) {x : Site4 L T} {p q : Plaq L T}
    (hp : p ∈ plaqs L T) (hq : q ∈ plaqs L T)
    (htp : touches x p) (htq : touches x q) (he : cornerPair x p = cornerPair x q) :
    p = q := by
  let a := (cornerPair x p).1
  let b := (cornerPair x p).2
  have hn : leg x a ≠ leg x b := fun h =>
    (ne_of_lt (mem_filter.mp (mem_plaqs.mp hp)).2) (congrArg Prod.snd h)
  apply plaquette_unique hL hT (mem_plaqs.mp hp) (mem_plaqs.mp hq) hn
  · exact (leg_mem hL hT hp a).mpr ⟨htp,mem_insert_self _ _⟩
  · exact (leg_mem hL hT hp b).mpr ⟨htp,mem_insert_of_mem (mem_singleton_self _)⟩
  · exact (leg_mem hL hT hq a).mpr ⟨htq,by rw [← he]; exact mem_insert_self _ _⟩
  exact (leg_mem hL hT hq b).mpr ⟨htq,by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)⟩

def around (x : Site4 L T) (X : Finset (Plaq L T)) : Finset Pair :=
  (X.filter (touches x)).image (cornerPair x)

theorem around_subset (x : Site4 L T) {X : Finset (Plaq L T)} (hx : X ⊆ plaqs L T) :
    around x X ⊆ pairs := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  exact corner_mem x (hx (mem_filter.mp hp).1)

theorem around_inj (hL : 3 ≤ L) (hT : 3 ≤ T) (x : Site4 L T) {X : Finset (Plaq L T)}
    (hx : X ⊆ plaqs L T) : Set.InjOn (cornerPair x) ↑(X.filter (touches x)) := by
  intro p hp q hq he
  obtain ⟨hp,htp⟩ := mem_filter.mp hp
  obtain ⟨hq,htq⟩ := mem_filter.mp hq
  exact unique_corner hL hT (hx hp) (hx hq) htp htq he

theorem around_parity (hL : 3 ≤ L) (hT : 3 ≤ T) (x : Site4 L T) {X : Finset (Plaq L T)}
    (hx : X ⊆ plaqs L T) (d : Port) :
    d ∈ parity ports (around x X) ↔ leg x d ∈ parity edges X := by
  rw [mem_parity, mem_parity, around, filter_image, card_image_iff.mpr
    ((around_inj hL hT x hx).mono (by exact_mod_cast filter_subset _ _))]
  apply Iff.of_eq
  congr 2
  ext p
  simp only [mem_filter]
  exact ⟨fun ⟨⟨hp,ht⟩,hd⟩ => ⟨hp,(leg_mem hL hT (hx hp) d).mpr ⟨ht,hd⟩⟩,
    fun ⟨hp,hd⟩ => by
      obtain ⟨ht,hd⟩ := (leg_mem hL hT (hx hp) d).mp hd
      exact ⟨⟨hp,ht⟩,hd⟩⟩

theorem around_disjoint (hL : 3 ≤ L) (hT : 3 ≤ T) (x : Site4 L T) {A X : Finset (Plaq L T)}
    (ha : A ⊆ X) (hx : X ⊆ plaqs L T) : Disjoint (around x A) (around x (X \ A)) := by
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  obtain ⟨q,hq,heq⟩ := mem_image.mp he'
  obtain ⟨hp,htp⟩ := mem_filter.mp hp
  obtain ⟨hq,htq⟩ := mem_filter.mp hq
  obtain ⟨hq,hqa⟩ := mem_sdiff.mp hq
  exact hqa ((unique_corner hL hT (hx hq) (hx (ha hp)) htq htp heq).symm ▸ hp)

theorem parity_sdiff {A X : Finset (Plaq L T)} (ha : A ⊆ X) (hx : EvenFaces X) :
    parity edges (X \ A) = parity edges A := by
  ext e
  have hn : e ∉ parity edges X := by rw [hx]; simp
  rw [mem_parity, ← union_sdiff_of_subset ha, filter_union, card_union_of_disjoint
    (by exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_filter.mp h').1).2 (mem_filter.mp h).1),
    Nat.not_odd_iff_even, Nat.even_add] at hn
  rw [mem_parity,mem_parity,← Nat.not_even_iff_odd,← Nat.not_even_iff_odd, hn]

end Results.YMSquareBound.Range.Count
