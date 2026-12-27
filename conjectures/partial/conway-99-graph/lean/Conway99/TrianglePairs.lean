module

public import Conway99.TriangleGram
public import Conway99.SrgSpectral

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def trianglePairs (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : Finset (Finset (Finset V)) :=
  (G.triangleFinset.powersetCard 2).filter fun p =>
    ∀ L ∈ p, ∀ M ∈ p, L ≠ M → Disjoint L M ∧ crossEdges G L M = m

def linked (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (L M : Triangle G) : ℤ :=
  if Disjoint L.1 M.1 ∧ crossEdges G L.1 M.1 = m then 1 else 0

theorem linked_comm (m : ℕ) (L M : Triangle G) : linked G m L M = linked G m M L := by
  unfold linked
  simp only [disjoint_comm (a := L.1), crossEdges_comm L.1]

theorem not_disjoint_self (L : Triangle G) : ¬ Disjoint L.1 L.1 := by
  intro h
  have h1 := triangle_card L
  rw [disjoint_self.mp h] at h1
  simp at h1

theorem linked_self (m : ℕ) (L : Triangle G) : linked G m L L = 0 :=
  ite_eq_right fun h => not_disjoint_self L h.1

theorem sum_linked (m : ℕ) :
    ∑ L, ∑ M, linked G m L M = 2 * ((trianglePairs G m).card : ℤ) := by
  let O : Finset (Finset V × Finset V) := (G.triangleFinset ×ˢ G.triangleFinset).filter
    fun x => Disjoint x.1 x.2 ∧ crossEdges G x.1 x.2 = m
  have h1 : ∑ L, ∑ M, linked G m L M = (O.card : ℤ) := by
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    rw [← Finset.sum_coe_sort G.triangleFinset]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [← Finset.sum_coe_sort G.triangleFinset]
    rfl
  have h2 : O = (trianglePairs G m).biUnion fun p => p.offDiag := by
    ext ⟨L, M⟩
    simp only [O, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_offDiag,
      trianglePairs, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hL, hM⟩, hd, hc⟩
      have hne : L ≠ M := by
        rintro rfl
        exact not_disjoint_self ⟨L, hL⟩ hd
      refine ⟨{L, M}, ⟨⟨?_, Finset.card_pair hne⟩, ?_⟩, by simp, by simp, hne⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hL
        · exact hM
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact ⟨hd, hc⟩
        · exact ⟨hd.symm, by rw [crossEdges_comm]; exact hc⟩
        · exact absurd rfl hxy
    · rintro ⟨p, ⟨⟨hp, -⟩, h⟩, hL, hM, hne⟩
      exact ⟨⟨hp hL, hp hM⟩, h L hL M hM hne⟩
  have h3 : O.card = (trianglePairs G m).card * 2 := by
    rw [h2, Finset.card_biUnion]
    · refine Finset.sum_const_nat fun p hp => ?_
      have hp2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
      rw [Finset.offDiag_card, hp2]
    · intro p hp q hq hpq
      change Disjoint p.offDiag q.offDiag
      rw [Finset.disjoint_left]
      rintro ⟨L, M⟩ h4 h5
      rw [Finset.mem_offDiag] at h4 h5
      apply hpq
      have hp2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
      have hq2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).2
      have h6 : ∀ r : Finset (Finset V), r.card = 2 → L ∈ r → M ∈ r → ({L, M} : Finset _) = r := by
        intro r hr hL hM
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hL
          · exact hM
        · rw [hr, Finset.card_pair h4.2.2]
      rw [← h6 p hp2 h4.1 h4.2.1, ← h6 q hq2 h5.1 h5.2.1]
  rw [h1, h3]
  push_cast
  ring

theorem gram_self (L : Triangle G) : triangleGram G L L = 4 := by
  simp only [triangleGram, Matrix.of_apply, Finset.inter_self, triangle_card, crossEdges_eq_sum]
  rw [Finset.sum_congr rfl fun u hu => neighborsIn_of_mem L hu, Finset.sum_const, triangle_card]
  norm_num

theorem gram_values (hG : IsConway99 G) (L M : Triangle G) :
    triangleGram G L M ^ 2 - triangleGram G L M =
      12 * (if L = M then 1 else 0) + 2 * linked G 2 L M + 6 * linked G 3 L M ∧
    triangleGram G L M ^ 3 - triangleGram G L M =
      60 * (if L = M then 1 else 0) - 6 * linked G 3 L M := by
  by_cases hLM : L = M
  · subst hLM
    simp [gram_self, linked_self]
  · by_cases hd : Disjoint L.1 M.1
    · have h1 := crossEdges_disjoint hG L M hd
      have h2 : (L.1 ∩ M.1).card = 0 := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty]
      simp only [triangleGram, Matrix.of_apply, h2, linked, hd, hLM, true_and, ↓reduceIte]
      interval_cases crossEdges G L.1 M.1 <;> norm_num
    · obtain ⟨h1, h2⟩ := crossEdges_meet hG L M hLM hd
      simp [triangleGram, linked, hd, hLM, h1, h2]

theorem gram_comm (L M : Triangle G) : triangleGram G L M = triangleGram G M L :=
  congrFun (congrFun (triangleGram_symm (G := G)) M) L

theorem sum_gram (hG : IsConway99 G) (L : Triangle G) : ∑ M, triangleGram G M L = 0 := by
  have h := congrFun (congrFun (ones_mul_gram hG Unit) ()) L
  simpa [Matrix.mul_apply, ones] using h

theorem sum_gram_mul (hG : IsConway99 G) (L M : Triangle G) :
    ∑ J, triangleGram G L J * triangleGram G J M = 21 * triangleGram G L M := by
  have h := congrFun (congrFun (triangleGram_sq hG) L) M
  rwa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h

theorem sum_linked_line (hG : IsConway99 G) (L : Triangle G) :
    ∑ M, linked G 2 M L + 3 * ∑ M, linked G 3 M L = 36 := by
  have h1 := sum_gram_mul hG L L
  have h2 : ∑ M, triangleGram G L M * triangleGram G M L = ∑ M, triangleGram G M L ^ 2 :=
    Finset.sum_congr rfl fun M _ => by rw [gram_comm L M, sq]
  have h3 : ∑ M, (triangleGram G M L ^ 2 - triangleGram G M L) =
      ∑ M, (12 * (if M = L then 1 else 0) + 2 * linked G 2 M L + 6 * linked G 3 M L) :=
    Finset.sum_congr rfl fun M _ => (gram_values hG M L).1
  rw [Finset.sum_sub_distrib, sum_gram hG, ← h2, h1, gram_self, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h3
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h3
  linarith

theorem card_triangle (hG : IsConway99 G) : Fintype.card (Triangle G) = 231 := by
  rw [Fintype.card_coe]
  exact (conway99_local_structure hG).2.1

theorem trianglePairs_identity (hG : IsConway99 G) :
    (trianglePairs G 2).card + 3 * (trianglePairs G 3).card = 4158 := by
  have h1 : ∑ L, (∑ M, linked G 2 M L + 3 * ∑ M, linked G 3 M L) = 231 * 36 := by
    rw [Finset.sum_congr rfl fun L _ => sum_linked_line hG L, Finset.sum_const, Finset.card_univ,
      card_triangle hG]
    norm_num
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, sum_linked,
    Finset.sum_comm (f := fun L M => linked G 3 M L), sum_linked] at h1
  omega

def gramMoment (G : SimpleGraph V) [DecidableRel G.Adj] (J : Triangle G) : ℤ :=
  ∑ L, ∑ M, triangleGram G L J * triangleGram G M J * triangleGram G L M ^ 2

theorem sum_gramMoment (hG : IsConway99 G) :
    ∑ J, gramMoment G J = 21 * (13860 - 12 * ((trianglePairs G 3).card : ℤ)) := by
  have h1 : ∑ J, gramMoment G J = 21 * ∑ L, ∑ M, triangleGram G L M ^ 3 := by
    unfold gramMoment
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun J _ => by rw [gram_comm M J],
      sum_gram_mul hG]
    ring
  have h2 : ∑ L, ∑ M, triangleGram G L M ^ 3 =
      ∑ L, ∑ M, (triangleGram G L M + (60 * (if L = M then 1 else 0) - 6 * linked G 3 L M)) :=
    Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun M _ => by
      rw [← (gram_values hG L M).2]
      ring
  have h3 : ∀ L, ∑ M, triangleGram G L M = 0 := by
    intro L
    rw [Finset.sum_congr rfl fun M _ => gram_comm L M]
    exact sum_gram hG L
  rw [h1, h2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h3, sum_linked,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    card_triangle hG]
  norm_num
  ring

theorem four_dvd_gramMoment (hG : IsConway99 G) (J : Triangle G) : 4 ∣ gramMoment G J := by
  set s : Triangle G → ℤ := fun L => triangleGram G L J with hs
  let g : Triangle G → Triangle G → ℤ := fun L M =>
    s L * s M * (linked G 2 L M + 3 * linked G 3 L M)
  have h1 : gramMoment G J = ∑ L, ∑ M, s L * s M * triangleGram G L M +
      (12 * ∑ L, s L ^ 2 + 2 * ∑ L, ∑ M, g L M) := by
    have h2 : ∀ L M, s L * s M * triangleGram G L M ^ 2 = s L * s M * triangleGram G L M +
        (12 * (if L = M then s L * s M else 0) + 2 * g L M) := by
      intro L M
      have h := (gram_values hG L M).1
      have h' : triangleGram G L M ^ 2 = triangleGram G L M +
        (12 * (if L = M then 1 else 0) + 2 * linked G 2 L M + 6 * linked G 3 L M) := by linarith
      rw [h']
      by_cases hLM : L = M
      · simp only [g, hLM, ↓reduceIte]
        ring
      · simp only [g, hLM, ↓reduceIte]
        ring
    unfold gramMoment
    rw [Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun M _ => h2 L M]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, sq]
  have h3 : ∑ L, ∑ M, s L * s M * triangleGram G L M = 1764 := by
    have h4 : ∀ L, ∑ M, s L * s M * triangleGram G L M = 21 * (triangleGram G J L * s L) := by
      intro L
      have h5 := sum_gram_mul hG L J
      rw [gram_comm J L]
      change _ = 21 * (s L * s L)
      rw [Finset.sum_congr rfl fun M _ => (by ring :
        s L * s M * triangleGram G L M = s L * (triangleGram G L M * s M)), ← Finset.mul_sum]
      change s L * (∑ M, triangleGram G L M * triangleGram G M J) = _
      rw [h5]
      change s L * (21 * s L) = _
      ring
    rw [Finset.sum_congr rfl fun L _ => h4 L, ← Finset.mul_sum]
    change 21 * (∑ L, triangleGram G J L * triangleGram G L J) = _
    rw [sum_gram_mul hG, gram_self]
    norm_num
  have h6 : (2 : ℤ) ∣ ∑ L, ∑ M, g L M := by
    have h7 : ((∑ L, ∑ M, g L M : ℤ) : ZMod 2) = 0 := by
      rw [← Finset.sum_product', Int.cast_sum]
      refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x _
        have h8 : g x.2 x.1 = g x.1 x.2 := by
          simp only [g]
          rw [linked_comm 2, linked_comm 3]
          ring
        change ((g x.1 x.2 : ℤ) : ZMod 2) + ((g x.2 x.1 : ℤ) : ZMod 2) = 0
        rw [h8]
        exact CharTwo.add_self_eq_zero _
      · intro x _ hx hxx
        apply hx
        have h8 : x.2 = x.1 := congrArg Prod.fst hxx
        change ((g x.1 x.2 : ℤ) : ZMod 2) = 0
        rw [h8]
        simp [g, linked_self]
      · intro x _
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      · intro x _
        rfl
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h7
  obtain ⟨w, hw⟩ := h6
  rw [h1, h3, hw]
  exact ⟨441 + 3 * ∑ L, s L ^ 2 + w, by ring⟩

theorem profile_sq (hG : IsConway99 G) (u : V) (L : Triangle G) :
    profile G u L ^ 2 = 2 + 18 * incidence G u L - profile G u L := by
  simp only [profile, incidence, Matrix.of_apply]
  by_cases h : u ∈ L.1
  · simp only [h, ↓reduceIte, neighborsIn_of_mem L h]
    norm_num
  · have h1 := neighborsIn_le_one hG L h
    simp only [h, ↓reduceIte]
    interval_cases neighborsIn G u L.1 <;> norm_num

theorem sum_profile_gram (hG : IsConway99 G) (u : V) (J : Triangle G) :
    ∑ L, profile G u L * triangleGram G L J = 21 * profile G u J := by
  have h := congrFun (congrFun (profile_mul_gram hG) u) J
  rwa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h

theorem sum_profile_profile (hG : IsConway99 G) (L M : Triangle G) :
    ∑ v, profile G v L * profile G v M = 63 * triangleGram G L M := by
  have h := congrFun (congrFun (profile_gram hG) L) M
  rwa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h

theorem profile_triple_bound (hG : IsConway99 G) (u : V) (J : Triangle G) :
    2268 ≤ ∑ v, (∑ L, profile G v L * profile G u L * triangleGram G L J) ^ 2 := by
  let t : V → Triangle G → ℤ := fun v L => 3 * (if v ∈ L.1 then 1 else 0) - neighborsIn G v L.1
  have ht : ∀ v L, profile G v L = 1 + 3 * t v L := fun _ _ => rfl
  let c : Triangle G → ℤ := fun L => -7 * (if L = J then 1 else 0) - t u L * triangleGram G L J
  let z : V → ℤ := fun v => ∑ L, profile G v L * c L
  have hz3 : ∀ v, ∑ L, profile G v L * profile G u L * triangleGram G L J = -3 * z v := by
    intro v
    have h1 : ∀ L, profile G v L * profile G u L * triangleGram G L J =
        -3 * (profile G v L * c L) + (profile G v L * triangleGram G L J -
          21 * (if L = J then profile G v L else 0)) := by
      intro L
      rw [ht u L]
      by_cases hL : L = J
      · simp only [c, hL, ↓reduceIte]
        ring
      · simp only [c, hL, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl fun L _ => h1 L, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_profile_gram hG, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp [z]
  have hzu : z u = profile G u J := by
    have h1 := hz3 u
    have h2 : ∑ L, profile G u L * profile G u L * triangleGram G L J =
        2 * ∑ L, triangleGram G L J + 18 * ∑ L, incidence G u L * triangleGram G L J -
          ∑ L, profile G u L * triangleGram G L J := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [← sq, profile_sq hG]
      ring
    have h3 : ∑ L, incidence G u L * triangleGram G L J = profile G u J := by
      have h := congrFun (congrFun (incidence_mul_gram hG) u) J
      rwa [Matrix.mul_apply] at h
    rw [h2, sum_gram hG, h3, sum_profile_gram hG] at h1
    linarith
  have hmod : ∀ v, ∃ w, z v = 1 + 3 * w := by
    intro v
    refine ⟨t u J + ∑ L, (t v L - t u L) * c L, ?_⟩
    have h1 : z v = z u + 3 * ∑ L, (t v L - t u L) * c L := by
      simp only [z]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [ht v L, ht u L]
      ring
    rw [h1, hzu, ht]
    ring
  have hzsum : ∑ v, z v = 0 := by
    simp only [z]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun L _ => ?_
    have h := congrFun (congrFun (ones_mul_profile hG Unit) ()) L
    simp only [Matrix.mul_apply, ones, Matrix.of_apply, one_mul, Matrix.zero_apply] at h
    rw [← Finset.sum_mul, h, zero_mul]
  have hlow : 198 ≤ ∑ v, z v ^ 2 := by
    have h1 : 0 ≤ ∑ v, (z v - 1) * (z v + 2) := by
      refine Finset.sum_nonneg fun v _ => ?_
      obtain ⟨w, hw⟩ := hmod v
      rw [hw]
      rcases le_or_gt 0 w with h | h
      · nlinarith
      · nlinarith
    have h2 : ∑ v, (z v - 1) * (z v + 2) = ∑ v, z v ^ 2 + ∑ v, z v - 2 * 99 := by
      have h3 : (99 : ℤ) = ∑ _v : V, 1 := by
        rw [Finset.sum_const, Finset.card_univ, hG.card_eq]
        norm_num
      rw [h3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [h2, hzsum] at h1
    linarith
  have hdiv : ∑ v, z v ^ 2 = 63 * ∑ L, ∑ M, c L * c M * triangleGram G L M := by
    have h1 : ∀ v, z v ^ 2 = ∑ L, ∑ M, c L * c M * (profile G v L * profile G v M) := by
      intro v
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun M _ => by ring
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [← Finset.mul_sum, sum_profile_profile hG]
    ring
  have h9 : ∑ v, (∑ L, profile G v L * profile G u L * triangleGram G L J) ^ 2 =
      9 * ∑ v, z v ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [hz3 v]; ring
  rw [h9]
  omega

theorem sum_profile_triple (hG : IsConway99 G) (J : Triangle G) :
    ∑ u, ∑ v, (∑ L, profile G v L * profile G u L * triangleGram G L J) ^ 2 =
      3969 * gramMoment G J := by
  have h1 : ∀ u v, (∑ L, profile G v L * profile G u L * triangleGram G L J) ^ 2 =
      ∑ L, ∑ M, triangleGram G L J * triangleGram G M J *
        ((profile G v L * profile G v M) * (profile G u L * profile G u M)) := by
    intro u v
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun M _ => by ring
  calc ∑ u, ∑ v, (∑ L, profile G v L * profile G u L * triangleGram G L J) ^ 2
      = ∑ u, ∑ L, ∑ M, triangleGram G L J * triangleGram G M J *
          (63 * triangleGram G L M * (profile G u L * profile G u M)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_congr rfl fun v _ => h1 u v, Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun M _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, sum_profile_profile hG]
    _ = 3969 * gramMoment G J := by
        unfold gramMoment
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_profile_profile hG]
        ring

theorem gramMoment_ge (hG : IsConway99 G) (J : Triangle G) : 60 ≤ gramMoment G J := by
  have h1 : ∑ _u : V, (2268 : ℤ) ≤ 3969 * gramMoment G J := by
    rw [← sum_profile_triple hG]
    exact Finset.sum_le_sum fun u _ => profile_triple_bound hG u J
  rw [Finset.sum_const, Finset.card_univ, hG.card_eq, nsmul_eq_mul] at h1
  push_cast at h1
  have h2 := four_dvd_gramMoment hG J
  omega

theorem trianglePairs_three_le (hG : IsConway99 G) : (trianglePairs G 3).card ≤ 1100 := by
  have h1 : ∑ _J : Triangle G, (60 : ℤ) ≤ ∑ J, gramMoment G J :=
    Finset.sum_le_sum fun J _ => gramMoment_ge hG J
  rw [sum_gramMoment hG, Finset.sum_const, Finset.card_univ, card_triangle hG, nsmul_eq_mul] at h1
  push_cast at h1
  omega

theorem trianglePairs_two_ge (hG : IsConway99 G) : 858 ≤ (trianglePairs G 2).card := by
  have h1 := trianglePairs_identity hG
  have h2 := trianglePairs_three_le hG
  omega

end Conway99
