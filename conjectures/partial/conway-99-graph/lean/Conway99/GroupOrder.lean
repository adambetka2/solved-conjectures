module

public import Conway99.OrderFive
public import Conway99.HangingLabelling
public import Mathlib.GroupTheory.Sylow

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section GroupOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem orderOf_ne_four {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (ρ : SimpleGraph.Aut G) : orderOf ρ ≠ 4 := by
  intro h4
  have hσord : orderOf (ρ ^ 2) = 2 := by
    rw [orderOf_pow' ρ (by norm_num : (2 : ℕ) ≠ 0), h4]
    decide
  obtain ⟨hfix1, _, hflip⟩ := involution_fixed_structure hG (ρ ^ 2) hσord
  have hσapply : ∀ x : V, (ρ ^ 2) x = ρ (ρ x) := fun x => by
    rw [pow_two, SimpleGraph.Aut.mul_apply]
  have hρ4 : ∀ x : V, ρ (ρ (ρ (ρ x))) = x := by
    intro x
    have hpow : ρ ^ 4 = 1 := by rw [← h4]; exact pow_orderOf_eq_one ρ
    have h := congrArg (fun τ : SimpleGraph.Aut G => τ x) hpow
    simpa [pow_succ, SimpleGraph.Aut.mul_apply] using h
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hfix1
  have huσ : (ρ ^ 2) u = u := by
    have hm : u ∈ fixedFinset (ρ ^ 2) := by rw [hu]; simp
    exact (Finset.mem_filter.mp hm).2
  have hρu : ρ u = u := by
    have hm : ρ u ∈ fixedFinset (ρ ^ 2) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hσapply, ← hσapply u, huσ]
    rw [hu, Finset.mem_singleton] at hm
    exact hm
  let f : {a : V // G.Adj u a} → {a : V // G.Adj u a} :=
    fun a => ⟨ρ a.1, (adj_fixed_iff ρ hρu a.1).mpr a.2⟩
  have hff : ∀ a, f (f (f (f a))) = a := fun a => Subtype.ext (hρ4 a.1)
  have hfne : ∀ a, f (f a) ≠ a := by
    intro a h
    have h1 : ρ (ρ a.1) = a.1 := congrArg Subtype.val h
    have hadj := hflip u a.1 huσ a.2
    rw [hσapply, h1] at hadj
    exact G.loopless _ hadj
  have hcard : Fintype.card {a : V // G.Adj u a} = 2 * 7 := by
    rw [Fintype.card_subtype]
    exact hG.degree_eq u
  obtain ⟨e, he⟩ := exists_equiv_of_involution (fun a => f (f a)) hff hfne 7 hcard
  have hfinj : Function.Injective f := by
    intro a b h
    have := congrArg (fun x => f (f (f x))) h
    simpa [hff] using this
  let fbar : Fin 7 → Fin 7 := fun i => (e (f (e.symm (i, false)))).1
  have hkey : ∀ x, (e (f x)).1 = fbar (e x).1 := by
    intro x
    have hx : e.symm ((e x).1, (e x).2) = x := by simp
    rcases hb : (e x).2 with _ | _
    · have hx' : x = e.symm ((e x).1, false) := by rw [← hb]; exact hx.symm
      change (e (f x)).1 = (e (f (e.symm ((e x).1, false)))).1
      rw [← hx']
    · set y := e.symm ((e x).1, false) with hy
      have hxy : x = f (f y) := by
        apply e.injective
        rw [he y, hy, Equiv.apply_symm_apply]
        ext
        · rfl
        · simp [hb]
      change (e (f x)).1 = (e (f y)).1
      rw [hxy, he (f y)]
  have hbar2 : ∀ i, fbar (fbar i) = i := by
    intro i
    change fbar (e (f (e.symm (i, false)))).1 = i
    rw [← hkey, he]
    simp
  have hbarne : ∀ i, fbar i ≠ i := by
    intro i h
    set y := e.symm (i, false) with hy
    have h1 : (e (f y)).1 = (e y).1 := by
      rw [hy, Equiv.apply_symm_apply]
      exact h
    have h2 : e (f y) = e y ∨ e (f y) = e (f (f y)) := by
      rw [he y]
      rcases hfy : e (f y) with ⟨j, b⟩
      rcases hey : e y with ⟨j', b'⟩
      rw [hfy, hey] at h1
      simp only at h1
      subst h1
      cases b <;> cases b' <;> simp
    rcases h2 with h2 | h2
    · have h3 := e.injective h2
      have h4' : f (f y) = y := by rw [h3, h3]
      exact hfne y h4'
    · have h3 := hfinj (e.injective h2)
      have h4' : f (f y) = y := by rw [← h3, ← h3]
      exact hfne y h4'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hiter : fbar^[2 ^ 1] = id := by
    funext i
    simp [hbar2]
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := fbar) (p := 2) (n := 1) hiter
  have hempty : Fintype.card (Function.fixedPoints fbar) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun x => hbarne x.1 x.2⟩
  rw [hempty, Fintype.card_fin] at hmod
  exact absurd hmod (by decide)

theorem eq_of_commuting_involutions {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ τ : SimpleGraph.Aut G) (hσ : orderOf σ = 2) (hτ : orderOf τ = 2)
    (hcomm : σ * τ = τ * σ) : σ = τ := by
  by_contra hne
  obtain ⟨hfixσ, _, hflipσ⟩ := involution_fixed_structure hG σ hσ
  obtain ⟨_, _, hflipτ⟩ := involution_fixed_structure hG τ hτ
  have hσ2 : σ * σ = 1 := by
    have := pow_orderOf_eq_one σ
    rwa [hσ, pow_two] at this
  have hτ2 : τ * τ = 1 := by
    have := pow_orderOf_eq_one τ
    rwa [hτ, pow_two] at this
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hfixσ
  have huσ : σ u = u := by
    have hm : u ∈ fixedFinset σ := by rw [hu]; simp
    exact (Finset.mem_filter.mp hm).2
  have huτ : τ u = u := by
    have hm : τ u ∈ fixedFinset σ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h := congrArg (fun π : SimpleGraph.Aut G => π u) hcomm
      simp only [SimpleGraph.Aut.mul_apply] at h
      rw [h, huσ]
    rw [hu, Finset.mem_singleton] at hm
    exact hm
  obtain ⟨_, _, hloc⟩ := conway99_local_structure hG
  obtain ⟨hNu, hNdeg1, _⟩ := hloc u
  have hagree : ∀ a : V, G.Adj u a → σ a = τ a := by
    intro a ha
    have h1 := hNdeg1 a (G.mem_neighborFinset.mpr ha)
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
    have hσm : σ a ∈ (G.neighborFinset u).filter (G.Adj a) :=
      Finset.mem_filter.mpr
        ⟨G.mem_neighborFinset.mpr ((adj_fixed_iff σ huσ a).mpr ha), hflipσ u a huσ ha⟩
    have hτm : τ a ∈ (G.neighborFinset u).filter (G.Adj a) :=
      Finset.mem_filter.mpr
        ⟨G.mem_neighborFinset.mpr ((adj_fixed_iff τ huτ a).mpr ha), hflipτ u a huτ ha⟩
    rw [hz, Finset.mem_singleton] at hσm hτm
    rw [hσm, hτm]
  have hπ2 : (σ * τ) ^ 2 = 1 := by
    rw [pow_two]
    calc σ * τ * (σ * τ) = σ * (τ * σ) * τ := by simp only [mul_assoc]
      _ = σ * (σ * τ) * τ := by rw [hcomm]
      _ = (σ * σ) * (τ * τ) := by simp only [mul_assoc]
      _ = 1 := by rw [hσ2, hτ2, mul_one]
  have hπne : σ * τ ≠ 1 := by
    intro h
    apply hne
    have h1 : σ * τ * τ = τ := by rw [h, one_mul]
    rw [mul_assoc, hτ2, mul_one] at h1
    exact h1
  have hπord : orderOf (σ * τ) = 2 := orderOf_eq_prime hπ2 hπne
  obtain ⟨hfixπ, _, _⟩ := involution_fixed_structure hG (σ * τ) hπord
  have hpos : 0 < (G.neighborFinset u).card := by rw [hNu]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have hua : G.Adj u a := G.mem_neighborFinset.mp ha
  have hπu : (σ * τ) u = u := by
    rw [SimpleGraph.Aut.mul_apply, huτ, huσ]
  have hπa : (σ * τ) a = a := by
    rw [SimpleGraph.Aut.mul_apply, ← hagree a hua]
    have h := congrArg (fun π : SimpleGraph.Aut G => π a) hσ2
    simpa [SimpleGraph.Aut.mul_apply] using h
  have h2 : 1 < (fixedFinset (σ * τ)).card :=
    Finset.one_lt_card.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπu⟩, a,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπa⟩, G.ne_of_adj hua⟩
  omega

theorem not_four_dvd_card_aut {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G) :
    ¬ 4 ∣ Nat.card (SimpleGraph.Aut G) := by
  intro h4
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 2 (n := 2) (by simpa using h4)
  have hord : ∀ x : K, x ≠ 1 → orderOf (x : SimpleGraph.Aut G) = 2 := by
    intro x hx
    have hdvd : orderOf x ∣ 2 ^ 2 := by
      rw [← hK]
      exact orderOf_dvd_natCard x
    obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rw [← Subgroup.orderOf_coe] at hjeq
    interval_cases j
    · exfalso
      apply hx
      have h1 : orderOf x = 1 := by rw [← Subgroup.orderOf_coe]; simpa using hjeq
      exact orderOf_eq_one_iff.mp h1
    · simpa using hjeq
    · exact (orderOf_ne_four hG (x : SimpleGraph.Aut G) (by simpa using hjeq)).elim
  have hcardK : 2 < Nat.card K := by rw [hK]; norm_num
  have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hcardK
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hcardK
  have hpair : ∃ x y : K, x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y := by
    by_cases ha : a = 1
    · refine ⟨b, c, ?_, ?_, hbc⟩
      · rintro rfl
        exact hab ha
      · rintro rfl
        exact hac ha
    · by_cases hb : b = 1
      · refine ⟨a, c, ha, ?_, hac⟩
        rintro rfl
        exact hbc hb
      · exact ⟨a, b, ha, hb, hab⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := hpair
  have hx2 : x * x = 1 := by
    have h := hord x hx
    have h1 : (x : SimpleGraph.Aut G) ^ 2 = 1 := by rw [← h]; exact pow_orderOf_eq_one _
    apply Subtype.ext
    simpa [pow_two] using h1
  have hy2 : y * y = 1 := by
    have h := hord y hy
    have h1 : (y : SimpleGraph.Aut G) ^ 2 = 1 := by rw [← h]; exact pow_orderOf_eq_one _
    apply Subtype.ext
    simpa [pow_two] using h1
  have hxy2 : x * y * (x * y) = 1 := by
    by_cases h1 : x * y = 1
    · rw [h1, one_mul]
    · have h := hord (x * y) h1
      have h2 : ((x * y : K) : SimpleGraph.Aut G) ^ 2 = 1 := by
        rw [← h]; exact pow_orderOf_eq_one _
      apply Subtype.ext
      simpa [pow_two] using h2
  have hcomm : x * y = y * x := by
    have h1 : x * (x * y * (x * y)) * y = x * y := by rw [hxy2, mul_one]
    have h2 : x * (x * y * (x * y)) * y = (x * x) * (y * x) * (y * y) := by
      simp only [mul_assoc]
    rw [h2, hx2, hy2, one_mul, mul_one] at h1
    exact h1.symm
  have hcomm' : (x : SimpleGraph.Aut G) * (y : SimpleGraph.Aut G) =
      (y : SimpleGraph.Aut G) * (x : SimpleGraph.Aut G) := by
    have := congrArg (fun z : K => (z : SimpleGraph.Aut G)) hcomm
    simpa using this
  have heq := eq_of_commuting_involutions hG (x : SimpleGraph.Aut G) (y : SimpleGraph.Aut G)
    (hord x hx) (hord y hy) hcomm'
  exact hxy (Subtype.ext heq)

theorem not_121_dvd_card_aut {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G) :
    ¬ 121 ∣ Nat.card (SimpleGraph.Aut G) := by
  intro h
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 11 (n := 2) (by simpa using h)
  have hfree : ∀ x : K, x ≠ 1 → ∀ v : V, (x : SimpleGraph.Aut G) v ≠ v := by
    intro x hx v hv
    have hdvd : orderOf x ∣ 11 ^ 2 := by
      rw [← hK]
      exact orderOf_dvd_natCard x
    obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hdvd
    rw [← Subgroup.orderOf_coe] at hjeq
    have hnofix : ∀ y : SimpleGraph.Aut G, orderOf y = 11 → y v ≠ v := by
      intro y hy hyv
      have h0 := (fixed_card_exact_of_prime_order hG y).1 hy
      have hm : v ∈ fixedFinset y := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hyv⟩
      rw [Finset.card_eq_zero] at h0
      rw [h0] at hm
      simp at hm
    interval_cases j
    · apply hx
      have h1 : orderOf x = 1 := by rw [← Subgroup.orderOf_coe]; simpa using hjeq
      exact orderOf_eq_one_iff.mp h1
    · exact hnofix (x : SimpleGraph.Aut G) (by simpa using hjeq) hv
    · have h121 : orderOf (x : SimpleGraph.Aut G) = 121 := by simpa using hjeq
      have h11 : orderOf ((x : SimpleGraph.Aut G) ^ 11) = 11 := by
        rw [orderOf_pow' _ (by norm_num : (11 : ℕ) ≠ 0), h121]
        decide
      apply hnofix _ h11
      rw [SimpleGraph.Aut.pow_apply]
      exact Function.iterate_fixed hv 11
  have hcardV : 0 < Fintype.card V := by rw [hG.card_eq]; omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hcardV
  have hinj : Function.Injective (fun x : K => (x : SimpleGraph.Aut G) v) := by
    intro x y hxy
    by_contra hne
    have hne1 : y⁻¹ * x ≠ 1 := by
      intro h1
      apply hne
      have := inv_mul_eq_one.mp h1
      exact this.symm
    apply hfree (y⁻¹ * x) hne1 v
    have hxy' : (x : SimpleGraph.Aut G) v = (y : SimpleGraph.Aut G) v := hxy
    rw [Subgroup.coe_mul, Subgroup.coe_inv, SimpleGraph.Aut.mul_apply, hxy',
      SimpleGraph.Aut.inv_apply, SimpleGraph.Iso.symm_apply_apply]
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [hK, Nat.card_eq_fintype_card, hG.card_eq] at hle
  omega

theorem not_49_dvd_card_aut {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G) :
    ¬ 49 ∣ Nat.card (SimpleGraph.Aut G) := by
  intro h
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 7 (n := 2) (by simpa using h)
  have hcommK : ∀ x y : K, x * y = y * x :=
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 7) hK).is_comm.comm
  have hpow7 : ∀ x : K, x ≠ 1 → ∃ y : K, orderOf (y : SimpleGraph.Aut G) = 7 ∧
      ∀ v : V, (x : SimpleGraph.Aut G) v = v → (y : SimpleGraph.Aut G) v = v := by
    intro x hx
    have hdvd : orderOf x ∣ 7 ^ 2 := by
      rw [← hK]
      exact orderOf_dvd_natCard x
    obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hdvd
    rw [← Subgroup.orderOf_coe] at hjeq
    interval_cases j
    · exfalso
      apply hx
      have h1 : orderOf x = 1 := by rw [← Subgroup.orderOf_coe]; simpa using hjeq
      exact orderOf_eq_one_iff.mp h1
    · exact ⟨x, by simpa using hjeq, fun v hv => hv⟩
    · have h49 : orderOf (x : SimpleGraph.Aut G) = 49 := by simpa using hjeq
      refine ⟨x ^ 7, ?_, ?_⟩
      · rw [Subgroup.coe_pow, orderOf_pow' _ (by norm_num : (7 : ℕ) ≠ 0), h49]
        decide
      · intro v hv
        rw [Subgroup.coe_pow, SimpleGraph.Aut.pow_apply]
        exact Function.iterate_fixed hv 7
  have hcardK : 1 < Nat.card K := by rw [hK]; norm_num
  have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hcardK
  obtain ⟨x0, hx0⟩ := Fintype.exists_ne_of_one_lt_card hcardK 1
  obtain ⟨y0, hy0, _⟩ := hpow7 x0 hx0
  have hfix1 := (fixed_card_exact_of_prime_order hG (y0 : SimpleGraph.Aut G)).2.1 hy0
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hfix1
  have huy0 : (y0 : SimpleGraph.Aut G) u = u := by
    have hm : u ∈ fixedFinset (y0 : SimpleGraph.Aut G) := by rw [hu]; simp
    exact (Finset.mem_filter.mp hm).2
  have hfixu : ∀ z : K, (z : SimpleGraph.Aut G) u = u := by
    intro z
    have hm : (z : SimpleGraph.Aut G) u ∈ fixedFinset (y0 : SimpleGraph.Aut G) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hc := congrArg (fun w : K => (w : SimpleGraph.Aut G) u) (hcommK y0 z)
      simp only [Subgroup.coe_mul, SimpleGraph.Aut.mul_apply] at hc
      rw [hc, huy0]
    rw [hu, Finset.mem_singleton] at hm
    exact hm
  have hNu : (G.neighborFinset u).card = 14 := hG.degree_eq u
  have hpos : 0 < (G.neighborFinset u).card := by rw [hNu]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have hua : G.Adj u a := G.mem_neighborFinset.mp ha
  have hinj : Function.Injective (fun z : K =>
      (⟨(z : SimpleGraph.Aut G) a, (adj_fixed_iff (z : SimpleGraph.Aut G) (hfixu z) a).mpr hua⟩ :
        {b : V // G.Adj u b})) := by
    intro z z' hzz
    by_contra hne
    have hne1 : z'⁻¹ * z ≠ 1 := by
      intro h1
      apply hne
      have := inv_mul_eq_one.mp h1
      exact this.symm
    obtain ⟨y, hy, hyfix⟩ := hpow7 (z'⁻¹ * z) hne1
    have hza : (z : SimpleGraph.Aut G) a = (z' : SimpleGraph.Aut G) a :=
      congrArg Subtype.val hzz
    have hwa : ((z'⁻¹ * z : K) : SimpleGraph.Aut G) a = a := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, SimpleGraph.Aut.mul_apply, hza,
        SimpleGraph.Aut.inv_apply, SimpleGraph.Iso.symm_apply_apply]
    have hwu : ((z'⁻¹ * z : K) : SimpleGraph.Aut G) u = u := hfixu _
    have hy1 := (fixed_card_exact_of_prime_order hG (y : SimpleGraph.Aut G)).2.1 hy
    have h2 : 1 < (fixedFinset (y : SimpleGraph.Aut G)).card :=
      Finset.one_lt_card.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyfix u hwu⟩, a,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyfix a hwa⟩, G.ne_of_adj hua⟩
    omega
  have hle := Nat.card_le_card_of_injective _ hinj
  have h14 : Nat.card {b : V // G.Adj u b} = 14 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hNu
  rw [hK, h14] at hle
  omega

end GroupOrder

end Conway99
