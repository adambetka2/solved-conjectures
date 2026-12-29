module

public import Frankl.MaskWeights
public import Frankl.RelativeAverage

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {T C : Finset α}

def cell (F : Finset (Finset α)) (W B : Finset α) :=
  W.powerset.filter fun A => B ∪ A ∈ F

@[simp] theorem mem_cell : A ∈ cell F W B ↔ A ⊆ W ∧ B ∪ A ∈ F := by
  simp [cell]

theorem cell_support (F : Finset (Finset α)) (W B : Finset α) : ground (cell F W B) ⊆ W := by
  intro x hx
  obtain ⟨A, ha, hxa⟩ := mem_ground.mp hx
  exact (mem_cell.mp ha).1 hxa

theorem cell_closed (hc : InfClosed (↑F : Set (Finset α))) (W B : Finset α) :
    InfClosed (↑(cell F W B) : Set (Finset α)) := by
  intro A ha L hl
  obtain ⟨hs, he⟩ := mem_cell.mp ha
  refine mem_cell.mpr ⟨inter_subset_left.trans hs, ?_⟩
  change B ∪ A ∩ L ∈ F
  rw [union_comm B, inter_union_distrib_right, union_comm A, union_comm L]
  exact hc he (mem_cell.mp hl).2

theorem cell_anti (h : Strips F T) (hd : Disjoint T W) (hb : B ⊆ T) (hc : C ⊆ B) :
    cell F W B ⊆ cell F W C := by
  intro A ha
  obtain ⟨hs, he⟩ := mem_cell.mp ha
  have hh := h.remove he ((sdiff_subset (t := C)).trans hb)
  have he' : Disjoint A (B \ C) :=
    (hd.symm.mono hs (sdiff_subset.trans hb))
  rw [union_sdiff_distrib, Finset.sdiff_sdiff_eq_self hc, sdiff_eq_self_of_disjoint he'] at hh
  exact mem_cell.mpr ⟨hs, hh⟩

theorem cell_filter (F : Finset (Finset α)) (hd : Disjoint B W) :
    (F.filter fun A => A \ W = B) = (cell F W B).image (fun A => B ∪ A) := by
  ext A
  constructor
  · intro h
    obtain ⟨ha, he⟩ := mem_filter.mp h
    subst B
    exact mem_image.mpr ⟨A ∩ W, mem_cell.mpr ⟨inter_subset_right,
      by rw [sdiff_union_inter]; exact ha⟩, sdiff_union_inter _ _⟩
  · intro h
    obtain ⟨L, hl, rfl⟩ := mem_image.mp h
    obtain ⟨hs, he⟩ := mem_cell.mp hl
    exact mem_filter.mpr ⟨he, by rw [union_sdiff_distrib,
      sdiff_eq_self_of_disjoint hd, sdiff_eq_empty_iff_subset.mpr hs, union_empty]⟩

theorem cell_sum (h : ground F \ W ⊆ T) (hd : Disjoint T W)
    {M : Type*} [AddCommMonoid M] (f : Finset α → M) :
    (∑ B ∈ T.powerset, ∑ A ∈ cell F W B, f A) = ∑ A ∈ F, f (A ∩ W) := by
  have hs : ∀ A ∈ F, A \ W ∈ T.powerset :=
    fun _ ha => mem_powerset.mpr ((sdiff_subset_sdiff (mem_subset_ground ha) Subset.rfl).trans h)
  rw [← sum_fiberwise_of_maps_to hs]
  apply sum_congr rfl
  intro B hb
  have hbw := hd.mono_left (mem_powerset.mp hb)
  rw [cell_filter _ hbw]
  have hi : ∀ A ∈ cell F W B, (B ∪ A) ∩ W = A := by
    intro A ha
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hbw, empty_union,
      inter_eq_left.mpr (mem_cell.mp ha).1]
  have hinj : Set.InjOn (fun A => B ∪ A) (↑(cell F W B) : Set (Finset α)) :=
    fun A ha L hl he => (hi A ha).symm.trans <| (congrArg (· ∩ W) he).trans (hi L hl)
  rw [sum_image hinj]
  exact sum_congr rfl fun A ha => congrArg f (hi A ha).symm

theorem cell_sum_card (h : ground F \ W ⊆ T) (hd : Disjoint T W) :
    (∑ B ∈ T.powerset, (cell F W B).card) = F.card := by
  simpa using cell_sum h hd (fun _ => (1 : ℕ))

noncomputable def cellMass (F : Finset (Finset α)) (W B : Finset α) : ℝ :=
  (cell F W B).card

noncomputable def cellHull (F : Finset (Finset α)) (W B : Finset α) : ℝ :=
  (hull (cell F W B)).card

theorem cell_table (h : Strips F T) (hd : Disjoint T W) :
    Table T (cellMass F W) (cellHull F W) where
  mass _ _ := Nat.cast_nonneg _
  size _ _ := Nat.cast_nonneg _
  support B _ hp := by
    have hh : cell F W B ⊆ hull (cell F W B) := fun A ha => mem_hull.mpr ⟨A, ha, Subset.rfl⟩
    exact hp.trans_le (Nat.cast_le.mpr <| card_le_card hh)
  anti B hb C hc := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro A ha
    obtain ⟨L, hl, has⟩ := mem_hull.mp ha
    exact mem_hull.mpr ⟨L, cell_anti h hd hb hc hl, has⟩

open Real

theorem cell_lower (h : Strips F T) (hd : Disjoint T W) (hg : ground F \ W ⊆ T)
    (hc : InfClosed (↑F : Set (Finset α))) (hv : ∀ i ∈ T, G.card ≤ 2 * degree G i) :
    G.card * ((F.card : ℝ) * log F.card + 2 * (∑ A ∈ F, ((A ∩ W).card : ℝ)) * log 2) ≤
      2 * F.card * ∑ R ∈ G, log (∑ B ∈ (T ∩ R).powerset, cellHull F W B) := by
  have hh := weighted_projection G (cell_table h hd) hv
  have he : (∑ B ∈ T.powerset, cellMass F W B) = F.card := by
    simp only [cellMass, ← Nat.cast_sum, cell_sum_card hg hd]
  rw [he] at hh
  refine le_trans ?_ hh
  gcongr
  rw [← cell_sum hg hd (fun A => (A.card : ℝ)), mul_sum, sum_mul]
  exact sum_le_sum (fun B _ => relative_average (cell_closed hc W B))

end Frankl
