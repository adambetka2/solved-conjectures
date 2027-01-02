module

public import Conway99.ResidueSpan
public import Conway99.TernaryMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x u v : V → ℤ} {a b k : ℤ}

local notation "A" => G.adjMatrix ℤ
local notation "S" => PrismRank.seidel G

def modSeven (x : V → ℤ) : V → 𝔽 := fun i => x i

structure SeidelSplit (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x u v : V → ℤ) (a b : ℤ) : Prop where
  diff : x = u - v
  plus : ∀ i, (G.adjMatrix ℤ *ᵥ u) i = 3 * u i + a
  minus : ∀ i, (G.adjMatrix ℤ *ᵥ v) i = -4 * v i + 2 * b


lemma seidel_cast (x : V → ℤ) (i : V) :
    (S *ᵥ modSeven x) i = ((x i + 2 * (A *ᵥ x) i - ∑ j, x j : ℤ) : 𝔽) := by
  rw [residue_seidel_apply]
  simp only [modSeven, _root_.SimpleGraph.adjMatrix_mulVec_apply, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_sum, Int.cast_ofNat]

lemma seidel_kernel_iff (x : V → ℤ) :
    modSeven x ∈ LinearMap.ker (S).mulVecLin ↔
      ∀ i, (7 : ℤ) ∣ x i + 2 * (A *ᵥ x) i - ∑ j, x j := by
  rw [LinearMap.mem_ker, mulVecLin_apply, funext_iff]
  simp only [seidel_cast, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]

omit [DecidableEq V] in
lemma SeidelSplit.formula (p : SeidelSplit G x u v a b) (i : V) :
    7 * u i = (A *ᵥ x) i + 4 * x i - a + 2 * b := by
  rw [p.diff, mulVec_sub, Pi.sub_apply, Pi.sub_apply, p.plus, p.minus]
  ring

omit [DecidableEq V] in
lemma SeidelSplit.unique {u' v' : V → ℤ} (p : SeidelSplit G x u v a b)
    (q : SeidelSplit G x u' v' a b) : u = u' ∧ v = v' := by
  have t : u = u' := by
    funext i
    have hp := p.formula i
    have hq := q.formula i
    omega
  subst u'
  exact ⟨rfl, sub_right_inj.mp (p.diff.symm.trans q.diff)⟩

omit [DecidableEq V] in
theorem SeidelSplit.moments (h : G.IsSRGWith 99 14 1 2) (p : SeidelSplit G x u v a b) :
    (∑ i, u i) = 9 * a ∧ (∑ i, v i) = 11 * b ∧ u ⬝ᵥ v = a * b := by
  have hu := Ternary.neighbor_total h u
  have hv := Ternary.neighbor_total h v
  simp only [p.plus, p.minus, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    h.card, nsmul_eq_mul, Nat.cast_ofNat] at hu hv
  have eu : ∑ i, u i = 9 * a := by omega
  have ev : ∑ i, v i = 11 * b := by omega
  refine ⟨eu, ev, ?_⟩
  have c := Ternary.symmetric_sum G u v
  simp only [p.plus, p.minus, mul_add, add_mul, sum_add_distrib, mul_left_comm (u _),
    mul_assoc, ← mul_sum, ← sum_mul, eu, ev] at c
  unfold dotProduct
  linarith

lemma seidel_formula_split (h : G.IsSRGWith 99 14 1 2) (s : ∑ i, x i = 9 * a - 11 * b)
    (f : ∀ i, 7 * u i = (A *ᵥ x) i + 4 * x i - a + 2 * b) :
    SeidelSplit G x u (u - x) a b := by
  have p : (7 : ℤ) • u = A *ᵥ x + (4 : ℤ) • x - Function.const V a + Function.const V (2 * b) :=
    funext f
  have q (i : V) : (A *ᵥ u) i = 3 * u i + a := by
    have r := congrArg (fun y => (A *ᵥ y) i) p
    simp only [mulVec_add, mulVec_sub, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, _root_.SimpleGraph.adjMatrix_mulVec_const_apply_of_regular h.regular,
      Nat.cast_ofNat, Ternary.neighbor_twice h, s] at r
    have := f i
    omega
  refine ⟨by simp, q, fun i => ?_⟩
  rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply, q]
  have := f i
  omega

theorem seidel_split_iff (h : G.IsSRGWith 99 14 1 2) (s : ∑ i, x i = 9 * a - 11 * b) :
    modSeven x ∈ LinearMap.ker (S).mulVecLin ↔ ∃ u v, SeidelSplit G x u v a b := by
  rw [seidel_kernel_iff]
  constructor
  · intro p
    have d (i : V) : ∃ t : ℤ, 7 * t = (A *ᵥ x) i + 4 * x i - a + 2 * b := by
      obtain ⟨r, hr⟩ := p i
      exact ⟨(r + x i + a - b) / 2, by omega⟩
    choose u hu using d
    exact ⟨u, u - x, seidel_formula_split h s hu⟩
  · rintro ⟨u, v, p⟩ i
    exact ⟨2 * u i - x i - a + b, by have := p.formula i; omega⟩

lemma seidel_mass (h : G.IsSRGWith 99 14 1 2)
    (p : modSeven x ∈ LinearMap.range (S).mulVecLin) : (7 : ℤ) ∣ ∑ i, x i := by
  rw [← residue_overlap_eq h] at p
  have t := residue_centered h (residue_plus_three p.1)
  simp only [modSeven, ← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] at t
  exact t

lemma seidel_orthogonal (p : modSeven x ∈ LinearMap.range (S).mulVecLin)
    (q : modSeven u ∈ LinearMap.ker (S).mulVecLin) : (7 : ℤ) ∣ x ⬝ᵥ u := by
  have t : modSeven x ⬝ᵥ modSeven u = 0 := by
    obtain ⟨y, hy⟩ := p
    rw [LinearMap.mem_ker, mulVecLin_apply] at q
    rw [← hy, mulVecLin_apply, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      PrismRank.seidel_symm, q, zero_dotProduct]
  simp only [dotProduct, modSeven, ← Int.cast_mul, ← Int.cast_sum,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] at t
  exact t

lemma seidel_centered_lift (h : G.IsSRGWith 99 14 1 2)
    (p : modSeven x ∈ LinearMap.range (S).mulVecLin) :
    ∃ z : V → ℤ, ∑ i, z i = 0 ∧ S *ᵥ modSeven z = modSeven x := by
  obtain ⟨y, hy⟩ := p
  let w := y - Function.const V (∑ i, y i)
  have sw : ∑ i, w i = 0 := by
    simp only [w, Pi.sub_apply, Function.const_apply, sum_sub_distrib, sum_const,
      card_univ, h.card, nsmul_eq_mul]
    rw [show (↑(99 : ℕ) : 𝔽) = 1 by decide, one_mul, sub_self]
  have hw : S *ᵥ w = modSeven x := by
    rw [← hy, mulVecLin_apply]
    funext i
    rw [residue_seidel_apply, sw, residue_seidel_apply]
    simp only [w, mulVec_sub, Pi.sub_apply, _root_.SimpleGraph.adjMatrix_mulVec_const_apply_of_regular
      h.regular, Function.const_apply]
    rw [show (↑(14 : ℕ) : 𝔽) = 0 by decide]
    ring
  choose z hz using fun i => ZMod.intCast_surjective (w i)
  have dz : (7 : ℤ) ∣ ∑ i, z i := by
    have e : ((∑ i, z i : ℤ) : 𝔽) = 0 := by rw [Int.cast_sum]; simp only [hz, sw]
    simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] using e
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (by rw [h.card]; decide : 0 < Fintype.card V)
  refine ⟨z - Pi.single j (∑ i, z i), ?_, ?_⟩
  · simp [sum_sub_distrib]
  · suffices e : modSeven (z - Pi.single j (∑ i, z i)) = w by rw [e, hw]
    funext i
    have t : ((∑ i, z i : ℤ) : 𝔽) = 0 := by
      simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] using dz
    simp only [modSeven, Pi.sub_apply, Pi.single_apply, Int.cast_sub, hz, Int.cast_ite,
      Int.cast_zero, t, ite_self, sub_zero]

theorem seidel_image_iff (h : G.IsSRGWith 99 14 1 2) (s : ∑ i, x i = 7 * k) :
    modSeven x ∈ LinearMap.range (S).mulVecLin ↔
      ∃ c d : V → ℤ, ∑ i, c i = k ∧ ∑ i, d i = k ∧
        x = (A *ᵥ c + (4 : ℤ) • c) - (A *ᵥ d - (3 : ℤ) • d) := by
  constructor
  · intro p
    obtain ⟨z, sz, hz⟩ := seidel_centered_lift h p
    have hd (i : V) : ∃ t : ℤ, x i = 2 * (A *ᵥ z) i + 8 * z i + 7 * t := by
      have q := congrFun hz i
      rw [seidel_cast, sz] at q
      have e : ((x i - (z i + 2 * (A *ᵥ z) i - 0) : ℤ) : 𝔽) = 0 := by
        rw [Int.cast_sub, q, modSeven, sub_self]
      simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] at e
      obtain ⟨t, ht⟩ := e
      exact ⟨t - z i, by omega⟩
    choose d ed using hd
    have sd : ∑ i, d i = k := by
      have a := sum_congr (s₁ := univ) rfl (fun i _ => ed i)
      rw [s, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
        Ternary.neighbor_total h, sz] at a
      omega
    refine ⟨(2 : ℤ) • z + d, d, ?_, sd, ?_⟩
    · simp [sum_add_distrib, ← mul_sum, sz, sd]
    · funext i
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [ed i]
      ring
  · rintro ⟨c, d, sc, sd, rfl⟩
    refine ⟨(4 : 𝔽) • modSeven (c - d), ?_⟩
    rw [mulVecLin_apply, mulVec_smul]
    funext i
    rw [Pi.smul_apply, smul_eq_mul, seidel_cast, mulVec_sub]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, sc, sd,
      modSeven, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have t : (7 : 𝔽) = 0 := by decide
    linear_combination (((A *ᵥ c) i : 𝔽) - ((A *ᵥ d) i : 𝔽) - (d i : 𝔽)) * t

end Conway99.Correspondence
