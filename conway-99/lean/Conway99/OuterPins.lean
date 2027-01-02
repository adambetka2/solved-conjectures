module

public import Conway99.OuterPrincipal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Rigidity Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T E F S : Finset V} {X : Matrix V V ℚ} {i j x y z u v : V}

open Classical in
noncomputable def outerAllowed (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (u : V) : Finset V :=
  (outerPoints G T \ outerLabels G T u).filter fun z =>
    ∀ a b, circuit G u a z b → a ∈ outerPoints G T ∨ b ∈ outerPoints G T

noncomputable def outerNext (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (u v : V) := outerAllowed G T v \ G.neighborFinset u

def OuterOneBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T E F : Finset V, G.IsNClique 3 T → OuterSamples G T E F →
      ∀ u ∈ triangleFringe G T, finrank ℚ (outerTest G T E F) ≤
        535 + finrank ℚ (outerPin (outerPrincipal G T F) u)

lemma outer_allowed_size (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (w : u ∈ triangleFringe G T) : (outerAllowed G T u).card ≤ 50 := by
  unfold outerAllowed
  refine (card_filter_le _ _).trans ?_
  rw [card_sdiff_of_subset (show outerLabels G T u ⊆ outerPoints G T from inter_subset_left),
    outer_size h t,fringe_outer_size h t w]

lemma outer_pin_support (h : G.IsSRGWith 99 14 1 2) (w : u ∈ triangleFringe G T)
    (p : X ∈ outerPrincipal G T F) (z : V) (n : z ∉ outerAllowed G T u) : X z u = 0 := by
  obtain ⟨s,_,e,f,_⟩ := (dual_iff h).mp p.1.1.1
  by_contra r
  have m : z ∈ outerPoints G T := by
    by_contra k
    exact r (p.2.2 z k u (fun a => disjoint_left.mp outer_disjoint a w))
  apply n
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,fun b => r (e (outer_label_mem.mp b).2.symm)⟩,?_⟩
  intro a b c
  by_contra! q
  exact r ((s.apply u z).trans ((f c).trans (p.2.2 _ q.1 _ q.2)))

theorem outer_one_cost (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (s : OuterSamples G T E F) (w : u ∈ triangleFringe G T) :
    finrank ℚ (outerTest G T E F) ≤ 486 + ((outerAllowed G T u).card - 1) +
      finrank ℚ (outerPin (outerPrincipal G T F) u) := by
  have a := outer_principal_bound h T E F t s
  have b := outer_pin_cost h (show outerPrincipal G T F ≤ centeredDual G from fun _ p => p.1.1)
    u (outerAllowed G T u) (fun _ p => outer_pin_support h w p)
  omega

theorem outer_one_bound : OuterOneBound := by
  intro V _ _ G _ h T E F t s u w
  have a := outer_one_cost h t s w
  have b := outer_allowed_size h t w
  omega

theorem outer_two_cost (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (s : OuterSamples G T E F) (w : u ∈ triangleFringe G T) (q : v ∈ triangleFringe G T)
    (e : G.Adj u v) :
    finrank ℚ (outerTest G T E F) ≤ 486 + ((outerAllowed G T u).card - 1) +
      ((outerNext G T u v).card - 1) + finrank ℚ (outerPin (outerPin (outerPrincipal G T F) u) v) := by
  have a := outer_one_cost h t s w
  have b := outer_pin_cost h (show outerPin (outerPrincipal G T F) u ≤ centeredDual G from
      fun _ p => p.1.1.1) v (outerNext G T u v) (by
    intro Y p i n
    by_cases g : G.Adj u i
    · exact outer_pin_block h p.1.1.1.1 (outer_pin_zero p) g e
    exact outer_pin_support h q p.1 i (fun m => n (mem_sdiff.mpr ⟨m,by simpa using g⟩)))
  omega

lemma outer_next_size (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (w : u ∈ triangleFringe G T) (q : v ∈ triangleFringe G T) (e : G.Adj u v) :
    (outerNext G T u v).card ≤ 41 := by
  have a : outerNext G T u v ⊆ outerPoints G T \ (outerLabels G T u ∪ outerLabels G T v) := by
    intro i p
    obtain ⟨m,n⟩ := mem_sdiff.mp p
    obtain ⟨k,l⟩ := mem_sdiff.mp (mem_filter.mp m).1
    exact mem_sdiff.mpr ⟨k,fun r => (mem_union.mp r).elim (fun b => n (mem_inter.mp b).2) l⟩
  have b : outerLabels G T u ∩ outerLabels G T v ⊆ common G u v :=
    fun _ m => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp m).1).2,(mem_inter.mp (mem_inter.mp m).2).2⟩
  have d := card_le_card b
  rw [one h e] at d
  have c := card_union_add_card_inter (outerLabels G T u) (outerLabels G T v)
  rw [fringe_outer_size h t w,fringe_outer_size h t q] at c
  have f := card_le_card a
  rw [card_sdiff_of_subset (show outerLabels G T u ∪ outerLabels G T v ⊆ outerPoints G T from
    union_subset inter_subset_left inter_subset_left),outer_size h t] at f
  omega

theorem outer_two_bound (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (s : OuterSamples G T E F) (w : u ∈ triangleFringe G T) (q : v ∈ triangleFringe G T)
    (e : G.Adj u v) :
    finrank ℚ (outerTest G T E F) ≤
      575 + finrank ℚ (outerPin (outerPin (outerPrincipal G T F) u) v) := by
  have a := outer_two_cost h t s w q e
  have b := outer_allowed_size h t w
  have c := outer_next_size h t w q e
  omega

theorem outer_pin_targets (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (s : OuterSamples G T E F) (w : u ∈ triangleFringe G T) :
    (finrank ℚ (outerPin (outerPrincipal G T F) u) ≤ 14 →
      finrank ℚ (outerTest G T E F) < 550) ∧
    (finrank ℚ (outerPin (outerPrincipal G T F) u) ≤ 64 →
      finrank ℚ (outerTest G T E F) < 600) ∧
    ((outerAllowed G T u).card ≤ 47 →
      (finrank ℚ (outerPin (outerPrincipal G T F) u) ≤ 17 →
        finrank ℚ (outerTest G T E F) < 550) ∧
      (finrank ℚ (outerPin (outerPrincipal G T F) u) ≤ 67 →
        finrank ℚ (outerTest G T E F) < 600)) := by
  have a := outer_one_cost h t s w
  have b := outer_one_bound h T E F t s u w
  omega

end Conway99.Correspondence
