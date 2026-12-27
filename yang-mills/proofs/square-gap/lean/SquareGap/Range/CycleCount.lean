module

public import SquareGap.Range.VertexPairs
public import SquareGap.Range.SurfaceCover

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

theorem image_le {I J : Type*} [DecidableEq J] {B : Finset I} {f : I → J}
    (hi : Set.InjOn f ↑B) {C : Finset (Finset J)} :
    (∑ Y ∈ B.powerset with Y.image f ∈ C, rate ^ Y.card) ≤
      ∑ Z ∈ C, rate ^ Z.card := by
  have hh {Y : Finset I} (hy : Y ∈ B.powerset.filter fun Y => Y.image f ∈ C) :
      Y ⊆ B := mem_powerset.mp (mem_filter.mp hy).1
  refine sum_le_sum_of_injOn (fun Y => Y.image f) ?_ ?_ ?_ (fun _ _ _ => pow_nonneg rate_pos.le _)
  · intro Y hy Z hz he
    have hs {P Q : Finset I} (hp : P ⊆ B) (hq : Q ⊆ B)
        (he : P.image f = Q.image f) : P ⊆ Q := by
      intro i h
      obtain ⟨j,hj,hij⟩ := mem_image.mp (he ▸ mem_image_of_mem f h : f i ∈ Q.image f)
      exact hi (hq hj) (hp h) hij ▸ hj
    exact Subset.antisymm (hs (hh hy) (hh hz) he) (hs (hh hz) (hh hy) he.symm)
  · intro Z hz
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hy).2
  intro Y hy
  rw [card_image_iff.mpr (hi.mono (by exact_mod_cast hh hy))]

theorem around_complete (hL : 3 ≤ L) (hT : 3 ≤ T) (x : Site4 L T)
    {A X : Finset (Plaq L T)} (ha : A ⊆ X) (hx : X ⊆ plaqs L T) (he : EvenFaces X) :
    around x (X \ A) ∈ completions (around x A) := by
  have hw : X \ A ⊆ plaqs L T := sdiff_subset.trans hx
  refine mem_filter.mpr ⟨mem_powerset.mpr (fun z hz => mem_sdiff.mpr
    ⟨around_subset x hw hz, fun hz' => disjoint_left.mp (around_disjoint hL hT x ha hx) hz' hz⟩),?_⟩
  ext d
  rw [around_parity hL hT x hw, around_parity hL hT x (ha.trans hx), parity_sdiff ha he]

theorem cycle_cover (hL : 3 ≤ L) (hT : 3 ≤ T) (p : Plaq L T) : Cover (cycles p) rate := by
  classical
  rintro A ha ⟨X,hx,hax,hne⟩
  obtain ⟨hx0,_,_,hm⟩ := mem_filter.mp hx
  have hs := hax.trans (mem_powerset.mp hx0)
  obtain ⟨⟨x,i⟩,hi⟩ := ne_empty_iff_nonempty.mp (hm A hax ha hne)
  have hn : (parity ports (around x A)).Nonempty :=
    ⟨(i,true),(around_parity hL hT x hs _).mpr hi⟩
  let B := ((plaqs L T) \ A).filter (touches x)
  let C := completions (around x A)
  refine ⟨B.powerset.filter (fun Y => Y.image (cornerPair x) ∈ C), ?_, ?_, ?_⟩
  · intro Y hy
    obtain ⟨hb,hc⟩ := mem_filter.mp hy
    constructor
    · by_contra! h
      have hh := (mem_filter.mp hc).2
      have hh' : parity ports ∅ = ∅ := by ext; simp
      simp only [h, image_empty, hh'] at hh
      exact hn.ne_empty hh.symm
    exact disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp (mem_filter.mp (mem_powerset.mp hb h')).1).2 h
  · exact (image_le (around_inj hL hT x sdiff_subset) (C := C)).trans
      (local_count _ (around_subset x hs) hn)
  intro Z hz haz
  obtain ⟨hz0,_,he,_⟩ := mem_filter.mp hz
  have hzs := mem_powerset.mp hz0
  refine ⟨(Z \ A).filter (touches x), mem_filter.mpr ⟨mem_powerset.mpr ?_,
    around_complete hL hT x haz hzs he⟩, (filter_subset _ _).trans sdiff_subset⟩
  exact filter_subset_filter _ (sdiff_subset_sdiff hzs Subset.rfl)

theorem cycle_count : CycleCount := by
  classical
  intro L T _ _ hL hT p _
  exact cover_root rate_pos.le (cycle_cover hL hT p) p (fun _ hx => (mem_filter.mp hx).2.1)

theorem proper_odd {X : Finset (Plaq L T)} (hc : Sheet.Connected X)
    (A : Finset (Plaq L T)) (ha : A ⊆ X) (hpos : A.Nonempty) (hne : A ≠ X) : ¬ EvenFaces A := by
  intro h
  obtain ⟨e,⟨p,hp,hep,hu⟩,_⟩ := hc A ha hpos hne
  have hh : A.filter (fun q => e ∈ edges q) = {p} := by
    ext q
    simp only [mem_filter, mem_singleton]
    exact ⟨fun hq => hu q hq.1 hq.2, by rintro rfl; exact ⟨hp,hep⟩⟩
  have hm : e ∈ parity edges A := by rw [mem_parity, hh, card_singleton]; exact odd_one
  rw [h] at hm
  exact notMem_empty _ hm

theorem minimal_of_connected {X : Finset (Plaq L T)} (hc : Sheet.Connected X)
    (he : EvenFaces X) : Minimal X := ⟨he,proper_odd hc⟩

end Results.YMSquareBound.Range.Count
