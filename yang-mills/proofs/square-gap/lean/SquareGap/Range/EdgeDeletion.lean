module

public import SquareGap.Range.SignBounds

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
open scoped symmDiff

theorem W_zero : 2170 ≤ 1000 * W pairs ∅ ∧ 1000 * W pairs ∅ ≤ 2171 := by
  simpa using W_bounds ∅

theorem W_two {D : Finset Port} (h : D.card = 2) :
    1333 ≤ 1000 * W pairs D ∧ 1000 * W pairs D ≤ 1422 := by
  have hh := W_bounds D
  rw [h] at hh
  cases hs : separate D <;> norm_num [hs] at hh <;> constructor <;> linarith

theorem ports_two {e : Pair} (he : e ∈ pairs) : (ports e).card = 2 := by
  exact card_pair fun h => (ne_of_lt (mem_filter.mp he).2) (congrArg Prod.fst h)

theorem W_edge {e : Pair} (he : e ∈ pairs) : 1421 ≤ 1000 * W pairs (ports e) := by
  have h := W_bounds (ports e)
  rw [ports_two he, separate_ports he] at h
  norm_num at h
  exact h.1

theorem incident {F : Finset Pair} (hF : F ⊆ pairs) {D : Finset Port}
    (hD : D = parity ports F) {p : Port} (hp : p ∈ D) :
    ∃ e ∈ F, ∃ a : Port, p ≠ a ∧ ports e = {p,a} := by
  rw [hD, mem_parity] at hp
  obtain ⟨e,he⟩ := card_pos.mp hp.pos
  obtain ⟨hef,hep⟩ := mem_filter.mp he
  refine ⟨e,hef,?_⟩
  have h : e.1 ≠ e.2 := fun hh =>
    (ne_of_lt (mem_filter.mp (hF hef)).2) (congrArg Prod.fst hh)
  simp only [ports, mem_insert, mem_singleton] at hep
  rcases hep with rfl|rfl
  · exact ⟨e.2,h,rfl⟩
  exact ⟨e.1,h.symm, by ext; simp [ports, or_comm]⟩

theorem W_erase {F : Finset Pair} (hF : F ⊆ pairs) {D : Finset Port}
    {e : Pair} (he : e ∈ F) (h : W pairs D - rate * W pairs (D ∆ ports e) ≤ 1 - rate ^ 2) :
    W (pairs \ F) D ≤ 1 := by
  refine (W_mono (B := pairs.erase e) ?_ D).trans ?_
  · intro f hf
    exact mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hf).2 he, (mem_sdiff.mp hf).1⟩
  rw [← W_delete (hF he)] at h
  exact (mul_le_mul_iff_right₀ (show 0 < 1 - rate ^ 2 by norm_num [rate])).mp (by simpa using h)

theorem W_erase_two {F : Finset Pair} (hF : F ⊆ pairs) {D : Finset Port}
    {e f : Pair} (he : e ∈ F) (hf : f ∈ F) (hne : f ≠ e)
    (h : W pairs D - rate * (W pairs (D ∆ ports e) + W pairs (D ∆ ports f)) +
      rate ^ 2 * W pairs (D ∆ ports e ∆ ports f) ≤ (1 - rate ^ 2) ^ 2) :
    W (pairs \ F) D ≤ 1 := by
  refine (W_mono (B := (pairs.erase f).erase e) ?_ D).trans ?_
  · intro g hg
    have hh := mem_sdiff.mp hg
    apply mem_erase.mpr
    exact ⟨by rintro rfl; exact hh.2 he,mem_erase.mpr ⟨by rintro rfl; exact hh.2 hf,hh.1⟩⟩
  apply (mul_le_mul_iff_right₀ (show 0 < (1 - rate ^ 2) ^ 2 by norm_num [rate])).mp
  rw [mul_one, sq (1 - rate ^ 2), mul_assoc,
    W_delete (mem_erase.mpr ⟨hne.symm,hF he⟩), mul_sub, W_delete (hF hf),
    mul_left_comm _ rate, W_delete (hF hf)]
  linarith only [h]

theorem four_swap {D : Finset Port} (h : D.card = 4) {p a : Port} (hp : p ∈ D) (hne : p ≠ a) :
    (D ∆ {p,a}).card = 2 ∨ (D ∆ {p,a}).card = 4 := by
  by_cases ha : a ∈ D
  · left
    have he : D ∆ {p,a} = D \ {p,a} := by ext; simp only [mem_symmDiff]; grind
    rw [he, card_sdiff_of_subset (insert_subset hp (singleton_subset_iff.mpr ha)), h, card_pair hne]
  right
  have he : D ∆ {p,a} = insert a (D.erase p) := by ext; simp [mem_symmDiff]; grind
  rw [he, card_insert_of_notMem (by simp [ha]), card_erase_of_mem hp, h]

theorem W_four {F : Finset Pair} (hF : F ⊆ pairs) {D : Finset Port}
    (hD : D = parity ports F) (h : D.card = 4) : W (pairs \ F) D ≤ 1 := by
  obtain ⟨p,hp⟩ := card_pos.mp (h ▸ by decide : 0 < D.card)
  obtain ⟨e,he,a,hne,heq⟩ := incident hF hD hp
  apply W_erase hF he
  have hd := W_bounds D
  norm_num [h] at hd
  rw [heq]
  have hw := W_bounds (D ∆ {p,a})
  rcases four_swap h hp hne with hh|hh
  · have hh' := W_two hh
    unfold rate
    linarith
  norm_num [hh] at hw
  unfold rate
  linarith

theorem W_two_delete {F : Finset Pair} (hF : F ⊆ pairs) {D : Finset Port}
    (hD : D = parity ports F) (h : D.card = 2) : W (pairs \ F) D ≤ 1 := by
  have hw := (W_two h).2
  by_cases hh : ∃ e ∈ F, D = ports e
  · obtain ⟨e,he,hd⟩ := hh
    apply W_erase hF he
    rw [← hd, symmDiff_self]
    change W pairs D - rate * W pairs ∅ ≤ 1 - rate ^ 2
    unfold rate
    linarith only [hw, W_zero.1]
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp h
  obtain ⟨e,he,a,hpa,heq⟩ := incident hF hD (mem_insert_self p {q})
  obtain ⟨f,hf,b,hqb,hfq⟩ := incident hF hD (mem_insert_of_mem (mem_singleton_self q))
  have hqa : q ≠ a := by rintro rfl; exact hh ⟨e,he,heq.symm⟩
  have hpb : p ≠ b := by rintro rfl; exact hh ⟨f,hf,by rw [hfq]; ext; simp [or_comm]⟩
  have hne : f ≠ e := by
    rintro rfl
    have hm : p ∈ ports f := heq ▸ mem_insert_self _ _
    simp [hfq,hpq,hpb] at hm
  have hs : ({p,q} : Finset Port) ∆ ports e = {q,a} := by
    rw [heq]
    ext
    simp [mem_symmDiff]
    grind
  have ht : ({p,q} : Finset Port) ∆ ports f = {p,b} := by
    rw [hfq]
    ext
    simp [mem_symmDiff]
    grind
  apply W_erase_two hF he hf hne
  rw [hs, ht]
  by_cases hab : a = b
  · subst b
    have hu : ({q,a} : Finset Port) ∆ ports f = ∅ := by simp [hfq]
    rw [hu, ← hfq, ← heq]
    unfold rate
    linarith only [hw, W_edge (hF hf), W_edge (hF he), W_zero.2]
  have hu : ({q,a} : Finset Port) ∆ ports f = {a,b} := by
    rw [hfq]
    ext
    simp [mem_symmDiff]
    grind
  rw [hu]
  unfold rate
  linarith only [hw, (W_two (card_pair hqa)).1, (W_two (card_pair hpb)).1,
    (W_two (card_pair hab)).2]

theorem local_count : LocalCount := by
  intro F hF hp
  unfold completions
  rw [← W_sum]
  by_cases h : (parity ports F).card = 2
  · exact W_two_delete hF rfl h
  by_cases h4 : (parity ports F).card = 4
  · exact W_four hF rfl h4
  refine (W_mono sdiff_subset _).trans ?_
  have hw := W_bounds (parity ports F)
  have hn := hp.ne_empty
  simp only [card_eq_zero, hn, h, h4, ite_false] at hw
  linarith

end Results.YMSquareBound.Range.Count
