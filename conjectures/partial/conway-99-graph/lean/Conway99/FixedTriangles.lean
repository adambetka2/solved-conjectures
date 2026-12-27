module

public import Conway99.DihedralPairs
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section FixedTriangles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def fixedTriangles (g : SimpleGraph.Aut G) : Finset (Finset V) :=
  G.triangleFinset.filter fun Δ => Δ.image (fun v => g v) = Δ

theorem image_mem_triangleFinset (g : SimpleGraph.Aut G) {Δ : Finset V}
    (h : Δ ∈ G.triangleFinset) : Δ.image (fun v => g v) ∈ G.triangleFinset := by
  rw [SimpleGraph.mem_triangleFinset] at h ⊢
  have hinj : Function.Injective (fun v => g v) := fun x y hxy => g.toEquiv.injective hxy
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    exact h.1
  · intro u hu v hv huv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    have hne : u' ≠ v' := fun e => huv (by rw [e])
    exact (g.map_rel_iff).mpr (h.2 u' hu' v' hv' hne)

theorem three_dvd_card_fixedTriangles (hG : IsConway99 G) (g : SimpleGraph.Aut G)
    (h3 : g ^ 3 = 1) : 3 ∣ (fixedTriangles g).card := by
  have h231 : G.triangleFinset.card = 231 := (conway99_local_structure hG).2.1
  have hggg := apply_apply_apply g h3
  let f : {Δ // Δ ∈ G.triangleFinset} → {Δ // Δ ∈ G.triangleFinset} :=
    fun Δ => ⟨Δ.1.image (fun v => g v), image_mem_triangleFinset g Δ.2⟩
  have hf : f^[3 ^ 1] = id := by
    funext Δ
    apply Subtype.ext
    show ((Δ.1.image (fun v => g v)).image (fun v => g v)).image (fun v => g v) = Δ.1
    rw [Finset.image_image, Finset.image_image]
    refine (Finset.image_congr (fun v _ => ?_)).trans Finset.image_id
    exact hggg v
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) hf
  have hcardX : Fintype.card {Δ // Δ ∈ G.triangleFinset} = 231 := by
    rw [Fintype.card_coe, h231]
  have hfix : ∀ inst : Fintype (Function.fixedPoints f),
      @Fintype.card _ inst = (fixedTriangles g).card := by
    intro inst
    rw [@Fintype.card_of_subtype _ _
      (Finset.univ.filter fun x : {Δ // Δ ∈ G.triangleFinset} => f x = x)
      (fun x => by simp [Function.mem_fixedPoints, Function.IsFixedPt]) inst]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      have hx' : f x = x := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨x.2, congrArg Subtype.val hx'⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro Δ hΔ
      obtain ⟨hΔ1, hΔ2⟩ := Finset.mem_filter.mp hΔ
      exact ⟨⟨Δ, hΔ1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hΔ2⟩, rfl⟩
  rw [hcardX, hfix] at hmod
  unfold Nat.ModEq at hmod
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem fixedTriangle_eq (g : SimpleGraph.Aut G) (hggg : ∀ v, g (g (g v)) = v) {Δ : Finset V}
    (hcard : Δ.card = 3) (hΔ : Δ.image (fun v => g v) = Δ) {v : V} (hv : v ∈ Δ)
    (hgv : g v ≠ v) : Δ = {v, g v, g (g v)} := by
  have h1 : g v ∈ Δ := by
    have h := Finset.mem_image_of_mem (fun v => g v) hv
    rwa [hΔ] at h
  have h2 : g (g v) ∈ Δ := by
    have h := Finset.mem_image_of_mem (fun v => g v) h1
    rwa [hΔ] at h
  have hne1 : v ≠ g v := fun e => hgv e.symm
  have hne2 : g v ≠ g (g v) := fun e => hgv (g.toEquiv.injective e).symm
  have hne3 : v ≠ g (g v) := by
    intro e
    have h : g v = g (g (g v)) := congrArg (fun w => g w) e
    rw [hggg] at h
    exact hgv h
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hv
    · exact h1
    · exact h2
  · have hnot : v ∉ ({g v, g (g v)} : Finset V) := by simp [hne1, hne3]
    rw [hcard, Finset.card_insert_of_notMem hnot, Finset.card_pair hne2]

theorem orbit_mem_fixedTriangles (g : SimpleGraph.Aut G) (hggg : ∀ v, g (g (g v)) = v) (v : V)
    (hv : G.Adj v (g v)) : ({v, g v, g (g v)} : Finset V) ∈ fixedTriangles g := by
  have hne1 : v ≠ g v := G.ne_of_adj hv
  have hne2 : g v ≠ g (g v) := fun e => hne1 (g.toEquiv.injective e)
  have hne3 : v ≠ g (g v) := by
    intro e
    have h : g v = g (g (g v)) := congrArg (fun w => g w) e
    rw [hggg] at h
    exact hne1 h.symm
  have a1 : G.Adj (g v) (g (g v)) := (g.map_rel_iff).mpr hv
  have a2 : G.Adj (g (g v)) v := by
    have h := (g.map_rel_iff).mpr a1
    rwa [hggg] at h
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rw [SimpleGraph.mem_triangleFinset]
    refine ⟨?_, ?_⟩
    · have hnot : v ∉ ({g v, g (g v)} : Finset V) := by simp [hne1, hne3]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hne2]
    · intro u hu w hw huw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      · exact absurd rfl huw
      · exact hv
      · exact (G.adj_comm _ _).mp a2
      · exact (G.adj_comm _ _).mp hv
      · exact absurd rfl huw
      · exact a1
      · exact a2
      · exact (G.adj_comm _ _).mp a1
      · exact absurd rfl huw
  · ext w
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (hggg _)
    · rintro (rfl | rfl | rfl)
      · exact ⟨_, Or.inr (Or.inr rfl), hggg _⟩
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩

theorem card_moved_eq_three_mul (g : SimpleGraph.Aut G) (h3 : g ^ 3 = 1)
    (hfree : fixedFinset g = ∅) :
    (movedToNeighborFinset g).card = 3 * (fixedTriangles g).card := by
  have hfv : ∀ v, g v ≠ v := by
    intro v hv
    have h0 : v ∈ fixedFinset g := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [hfree] at h0
    exact absurd h0 (Finset.notMem_empty v)
  have hggg := apply_apply_apply g h3
  have hbi : movedToNeighborFinset g = (fixedTriangles g).biUnion id := by
    ext v
    simp only [movedToNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, id]
    constructor
    · intro hv
      exact ⟨_, orbit_mem_fixedTriangles g hggg v hv, by simp⟩
    · rintro ⟨Δ, hΔ, hvΔ⟩
      obtain ⟨htri, hfix⟩ := Finset.mem_filter.mp hΔ
      rw [SimpleGraph.mem_triangleFinset] at htri
      have h1 : g v ∈ Δ := by
        have h := Finset.mem_image_of_mem (fun v => g v) hvΔ
        rwa [hfix] at h
      exact htri.2 v hvΔ (g v) h1 (fun e => hfv v e.symm)
  have hcard3 : ∀ Δ ∈ fixedTriangles g, (id Δ).card = 3 := by
    intro Δ hΔ
    exact ((SimpleGraph.mem_triangleFinset G).mp (Finset.mem_filter.mp hΔ).1).1
  rw [hbi, Finset.card_biUnion, Finset.sum_const_nat hcard3, Nat.mul_comm]
  intro Δ₁ h₁ Δ₂ h₂ hne
  show Disjoint Δ₁ Δ₂
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  apply hne
  obtain ⟨t1, f1⟩ := Finset.mem_filter.mp h₁
  obtain ⟨t2, f2⟩ := Finset.mem_filter.mp h₂
  rw [fixedTriangle_eq g hggg ((SimpleGraph.mem_triangleFinset G).mp t1).1 f1 hv1 (hfv v),
    fixedTriangle_eq g hggg ((SimpleGraph.mem_triangleFinset G).mp t2).1 f2 hv2 (hfv v)]

theorem card_fixedTriangles_of_free (hG : IsConway99 G) (g : SimpleGraph.Aut G)
    (h3 : g ^ 3 = 1) (hfree : fixedFinset g = ∅) :
    (fixedTriangles g).card = 6 ∨ (fixedTriangles g).card = 27 := by
  obtain ⟨s, hs⟩ := three_dvd_card_fixedTriangles hG g h3
  have hm := card_moved_eq_three_mul g h3 hfree
  obtain ⟨m, hm7⟩ := cyclic_trace_identity hG g (n := 3) (by norm_num) h3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hm7
  have e0 : g ^ 0 = 1 := pow_zero _
  have e1 : g ^ 1 = g := pow_one _
  have e2 : g ^ 2 = g⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    exact h3
  have hmoved1 : (movedToNeighborFinset (1 : SimpleGraph.Aut G)).card = 0 := by
    rw [Finset.card_eq_zero]
    refine Finset.filter_eq_empty_iff.mpr fun v _ => ?_
    exact G.not_adj_self v
  have hle : (movedToNeighborFinset g).card ≤ 99 := by
    rw [← hG.card_eq]
    exact Finset.card_le_univ _
  rw [e0, e1, e2, card_moved_inv, fixedFinset_inv_eq, hmoved1, fixedFinset_one,
    Finset.card_univ, hG.card_eq, hfree, Finset.card_empty, hm] at hm7
  rw [hm] at hle
  omega

theorem fixedFinset_mem_fixedTriangles (hG : IsConway99 G) (g : SimpleGraph.Aut G)
    (h3 : g ^ 3 = 1) (hcard : (fixedFinset g).card = 3) : fixedFinset g ∈ fixedTriangles g := by
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rw [SimpleGraph.mem_triangleFinset]
    refine ⟨hcard, ?_⟩
    intro u hu v hv huv
    exact adj_of_fixed_of_pow_three hG g h3 (le_of_eq hcard) (mem_filter.mp hu).2
      (mem_filter.mp hv).2 huv
  · ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hgx : g x = x := (mem_filter.mp hx).2
      rw [hgx]
      exact hx
    · intro hw
      exact ⟨w, hw, (mem_filter.mp hw).2⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem fixedTriangle_subset_fixed (g : SimpleGraph.Aut G) (hggg : ∀ v, g (g (g v)) = v)
    {Δ : Finset V} (hcard : Δ.card = 3) (hΔ : Δ.image (fun v => g v) = Δ) {v : V} (hv : v ∈ Δ)
    (hgv : g v = v) : ∀ w ∈ Δ, g w = w := by
  have hmem : ∀ w ∈ Δ, g w ∈ Δ := by
    intro w hw
    have h := Finset.mem_image_of_mem (fun v => g v) hw
    rwa [hΔ] at h
  have hinj : ∀ x y, g x = g y → x = y := fun x y hxy => g.toEquiv.injective hxy
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  intro w hw
  by_contra hne
  have hwv : w ≠ v := fun e => hne (by rw [e, hgv])
  have h1 := hmem w hw
  have h2 := hmem (g w) h1
  have hgw_v : g w ≠ v := fun e => hwv (hinj _ _ (e.trans hgv.symm))
  have hggw_v : g (g w) ≠ v := fun e => hgw_v (hinj _ _ (e.trans hgv.symm))
  have hggw_gw : g (g w) ≠ g w := fun e => hne (hinj _ _ e)
  have hggw_w : g (g w) ≠ w := by
    intro e
    have h := congrArg (fun u => g u) e
    simp only [hggg] at h
    exact hne h.symm
  have hfour : ({v, w, g w, g (g w)} : Finset V) ⊆ {x, y, z} := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hv
    · exact hw
    · exact h1
    · exact h2
  have hc4 : ({v, w, g w, g (g w)} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun e => hggw_gw e.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => hne e.symm, fun e => hggw_w e.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => hwv e.symm, fun e => hgw_v e.symm, fun e => hggw_v e.symm⟩
  have hle := Finset.card_le_card hfour
  rw [hc4, hcard] at hle
  omega

theorem card_moved_add_three (hG : IsConway99 G) (g : SimpleGraph.Aut G) (h3 : g ^ 3 = 1)
    (hcard : (fixedFinset g).card = 3) :
    (movedToNeighborFinset g).card + 3 = 3 * (fixedTriangles g).card := by
  have hggg := apply_apply_apply g h3
  have hF := fixedFinset_mem_fixedTriangles hG g h3 hcard
  have hnofix : ∀ Δ ∈ (fixedTriangles g).erase (fixedFinset g), ∀ v ∈ Δ, g v ≠ v := by
    intro Δ hΔ v hv hgv
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hΔ
    obtain ⟨htri, hfix⟩ := Finset.mem_filter.mp hmem
    have hc3 := ((SimpleGraph.mem_triangleFinset G).mp htri).1
    have hall := fixedTriangle_subset_fixed g hggg hc3 hfix hv hgv
    apply hne
    refine Finset.eq_of_subset_of_card_le (fun w hw => mem_filter.mpr ⟨mem_univ _, hall w hw⟩) ?_
    rw [hcard, hc3]
  have hbi : movedToNeighborFinset g =
      ((fixedTriangles g).erase (fixedFinset g)).biUnion id := by
    ext v
    simp only [movedToNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, id]
    constructor
    · intro hv
      refine ⟨_, Finset.mem_erase.mpr ⟨?_, orbit_mem_fixedTriangles g hggg v hv⟩, by simp⟩
      intro e
      have hvF : v ∈ fixedFinset g := by
        rw [← e]
        simp
      exact G.ne_of_adj hv ((mem_filter.mp hvF).2).symm
    · rintro ⟨Δ, hΔ, hvΔ⟩
      have hgv := hnofix Δ hΔ v hvΔ
      obtain ⟨htri, hfix⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hΔ).2
      rw [SimpleGraph.mem_triangleFinset] at htri
      have h1 : g v ∈ Δ := by
        have h := Finset.mem_image_of_mem (fun v => g v) hvΔ
        rwa [hfix] at h
      exact htri.2 v hvΔ (g v) h1 (fun e => hgv e.symm)
  have hcard3 : ∀ Δ ∈ (fixedTriangles g).erase (fixedFinset g), (id Δ).card = 3 := by
    intro Δ hΔ
    exact ((SimpleGraph.mem_triangleFinset G).mp
      (Finset.mem_filter.mp (Finset.mem_erase.mp hΔ).2).1).1
  have hdisj : ∀ Δ₁ ∈ (fixedTriangles g).erase (fixedFinset g),
      ∀ Δ₂ ∈ (fixedTriangles g).erase (fixedFinset g), Δ₁ ≠ Δ₂ →
        Disjoint (id Δ₁) (id Δ₂) := by
    intro Δ₁ h₁ Δ₂ h₂ hne
    show Disjoint Δ₁ Δ₂
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    apply hne
    obtain ⟨t1, f1⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp h₁).2
    obtain ⟨t2, f2⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp h₂).2
    rw [fixedTriangle_eq g hggg ((SimpleGraph.mem_triangleFinset G).mp t1).1 f1 hv1
        (hnofix Δ₁ h₁ v hv1),
      fixedTriangle_eq g hggg ((SimpleGraph.mem_triangleFinset G).mp t2).1 f2 hv2
        (hnofix Δ₂ h₂ v hv2)]
  rw [hbi, Finset.card_biUnion hdisj, Finset.sum_const_nat hcard3, Finset.card_erase_of_mem hF]
  have hpos : 0 < (fixedTriangles g).card := Finset.card_pos.mpr ⟨_, hF⟩
  omega

theorem card_fixedTriangles_of_fixed (hG : IsConway99 G) (g : SimpleGraph.Aut G)
    (h3 : g ^ 3 = 1) (hcard : (fixedFinset g).card = 3) :
    (fixedTriangles g).card = 3 ∨ (fixedTriangles g).card = 24 := by
  obtain ⟨s, hs⟩ := three_dvd_card_fixedTriangles hG g h3
  have hm := card_moved_add_three hG g h3 hcard
  obtain ⟨m, hm7⟩ := cyclic_trace_identity hG g (n := 3) (by norm_num) h3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hm7
  have e0 : g ^ 0 = 1 := pow_zero _
  have e1 : g ^ 1 = g := pow_one _
  have e2 : g ^ 2 = g⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    exact h3
  have hmoved1 : (movedToNeighborFinset (1 : SimpleGraph.Aut G)).card = 0 := by
    rw [Finset.card_eq_zero]
    refine Finset.filter_eq_empty_iff.mpr fun v _ => ?_
    exact G.not_adj_self v
  have hle : (movedToNeighborFinset g).card ≤ 99 := by
    rw [← hG.card_eq]
    exact Finset.card_le_univ _
  rw [e0, e1, e2, card_moved_inv, fixedFinset_inv_eq, hmoved1, fixedFinset_one,
    Finset.card_univ, hG.card_eq, hcard] at hm7
  omega

theorem card_fixedTriangles_of_orderOf_three (hG : IsConway99 G) (g : SimpleGraph.Aut G)
    (hord : orderOf g = 3) :
    (fixedTriangles g).card ∈ ({3, 6, 24, 27} : Finset ℕ) := by
  have h3 : g ^ 3 = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  have h1 : g ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hord
    norm_num at hord
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases card_fixedFinset_of_pow_three hG g h3 h1 with h0 | hc
  · rcases card_fixedTriangles_of_free hG g h3 (Finset.card_eq_zero.mp h0) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases card_fixedTriangles_of_fixed hG g h3 hc with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))

theorem card_neg_closed_three_eq (T : Finset (ZMod 3)) (h0 : (0 : ZMod 3) ∉ T)
    (hneg : ∀ t, t ∈ T ↔ -t ∈ T) :
    T.card = 2 * (if (1 : ZMod 3) ∈ T then 1 else 0) := by
  by_cases h1 : (1 : ZMod 3) ∈ T
  · have hpos : 0 < T.card := Finset.card_pos.mpr ⟨1, h1⟩
    rcases card_neg_closed_three T h0 hneg with h | h
    · omega
    · simp only [h1, ↓reduceIte]
      omega
  · have h2 : (2 : ZMod 3) ∉ T := by
      intro h
      have h' := (hneg 2).mp h
      rw [show (-2 : ZMod 3) = 1 from by decide] at h'
      exact h1 h'
    have hT : T = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
      rcases zmod_three_cases t with rfl | rfl | rfl
      · exact h0 ht
      · exact h1 ht
      · exact h2 ht
    rw [hT]
    decide

theorem dihedralChart_sum_diag (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) (C : FreeChart G 33 (ZMod 3))
    (hact : C.act = threeAct c) (hfull : C.rest = ∅) :
    ∑ i, C.R i i = 12 ∨ ∑ i, C.R i i = 54 := by
  have hc3 : c ^ 3 = 1 := by rw [← hc]; exact pow_orderOf_eq_one c
  have hfree : fixedFinset c = ∅ := fixedFinset_eq_empty_of_order_two_three hG a c ha hc
  have hact1 : C.act 1 = c := by rw [hact, threeAct_one]
  have hmoved := C.card_moved (1 : ZMod 3)
  rw [hfull, Finset.filter_empty, Finset.card_empty, zero_add, ZMod.card, hact1,
    card_moved_eq_three_mul c hc3 hfree] at hmoved
  have hdiag : ∀ i, C.R i i = 2 * (if (1 : ZMod 3) ∈ C.S i i then 1 else 0) := fun i =>
    card_neg_closed_three_eq (C.S i i) (C.zero_notMem_S i) (fun t => C.mem_S_neg i i t)
  have hsum : ∑ i, C.R i i = 2 * ∑ i, (if (1 : ZMod 3) ∈ C.S i i then 1 else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hdiag i
  rcases card_fixedTriangles_of_free hG c hc3 hfree with h6 | h27
  · left
    omega
  · right
    omega

theorem exists_dihedralData_lines (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (N : Fin 33 → Fin 33 → ℕ) (π : Fin 33 → Fin 33) (p : Fin 33),
      DihedralData N π p ∧ (∑ i, N i i = 12 ∨ ∑ i, N i i = 54) := by
  obtain ⟨C, π, p, hact, hfull, -, h⟩ := exists_dihedralChart hG a c ha hc
  exact ⟨C.R, π, p, h, dihedralChart_sum_diag hG a c ha hc C hact hfull⟩

theorem exists_pairData_lines (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ), PairData P M T E ∧
      (E + ∑ a, P a a = 6 ∨ E + ∑ a, P a a = 27) := by
  obtain ⟨N, π, p, h, hN⟩ := exists_dihedralData_lines hG a c ha hc
  obtain ⟨P, M, T, E, hp, htr, -⟩ := h.pairData_trace
  refine ⟨P, M, T, E, hp, ?_⟩
  rcases hN with h12 | h54
  · left
    omega
  · right
    omega

end FixedTriangles

end Conway99
