module

public import Conway99.Involutions
public import Conway99.RootPairs
public import Conway99.SecondNeighborhood
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem trace_zero_of_cube {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ}
    (hY : Y.IsHermitian) (hcube : Y * Y * Y = (98 : ℝ) • Y) (hint : ∃ z : ℤ, Y.trace = z) :
    Y.trace = 0 := by
  classical
  have heig : ∀ i, ∃ s : ℤ, hY.eigenvalues i = Real.sqrt 98 * s := by
    intro i
    set e : n → ℝ := ⇑(hY.eigenvectorBasis i)
    set l := hY.eigenvalues i
    have h1 : Y *ᵥ e = l • e := hY.mulVec_eigenvectorBasis i
    have h2 : (Y * Y * Y) *ᵥ e = (l ^ 3) • e := by
      simp only [← mulVec_mulVec, h1, mulVec_smul, smul_smul]
      congr 1
      ring
    rw [hcube, smul_mulVec, h1, smul_smul] at h2
    have hne : e ≠ 0 := by
      have := hY.eigenvectorBasis.orthonormal.ne_zero i
      intro h0
      apply this
      ext u
      exact congrFun h0 u
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hne
    have h3 : 98 * l = l ^ 3 := by
      have := congrFun h2 u
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_right_cancel₀ hu this
    have h98 : Real.sqrt 98 ^ 2 = 98 := Real.sq_sqrt (by norm_num)
    have h4 : l * (l - Real.sqrt 98) * (l + Real.sqrt 98) = 0 := by
      have : l * (l - Real.sqrt 98) * (l + Real.sqrt 98) = l ^ 3 - l * Real.sqrt 98 ^ 2 := by ring
      rw [this, h98]
      linarith
    rcases mul_eq_zero.mp h4 with h5 | h5
    · rcases mul_eq_zero.mp h5 with h6 | h6
      · exact ⟨0, by rw [h6]; simp⟩
      · exact ⟨1, by rw [Int.cast_one, mul_one]; linarith⟩
    · exact ⟨-1, by rw [Int.cast_neg, Int.cast_one]; linarith⟩
  choose s hs using heig
  have htr : Y.trace = Real.sqrt 98 * ((∑ i, s i : ℤ) : ℝ) := by
    rw [hY.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id, hs]
    push_cast
    rw [Finset.mul_sum]
  obtain ⟨z, hz⟩ := hint
  have hirr : Irrational (Real.sqrt 98) := by
    have hsq : ¬ IsSquare (98 : ℕ) := by
      rintro ⟨r, hr⟩
      have : r ≤ 10 := by nlinarith
      interval_cases r <;> omega
    have := (irrational_sqrt_natCast_iff (n := 98)).mpr hsq
    simpa using this
  by_cases hk : (∑ i, s i : ℤ) = 0
  · rw [htr, hk]
    simp
  · exfalso
    apply hirr
    refine ⟨(z : ℚ) / (∑ i, s i : ℤ), ?_⟩
    have hk' : ((∑ i, s i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, ← hz, htr]
    field_simp

section OddRoot

variable (σ : SimpleGraph.Aut G) (hσ : ∀ x, σ (σ x) = x) {b : V → ℤ}

include hσ in
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem adj_swap (x y : V) : G.Adj x (σ y) ↔ G.Adj y (σ x) := by
  rw [← SimpleGraph.Iso.map_rel_iff σ (a := x) (b := σ y), hσ, G.adj_comm]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem sum_sigma (hodd : ∀ v, b (σ v) = -b v) (p : V → Prop) [DecidablePred p] :
    ∑ y, (if b y = 1 ∧ p (σ y) then (1 : ℤ) else 0) = ∑ q, (if b q = -1 ∧ p q then 1 else 0) := by
  have h := Equiv.sum_comp σ.toEquiv (fun q => if b q = -1 ∧ p q then (1 : ℤ) else 0)
  rw [← h]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : σ.toEquiv y = σ y := rfl
  rw [h1, hodd y]
  congr 1
  apply propext
  constructor
  · rintro ⟨h2, h3⟩; exact ⟨by omega, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨by omega, h3⟩

theorem negSum_count (hG : IsConway99 G) (hb : IsRoot G b) (x : V) :
    neighborSum G (negPart b) x = ∑ q, (if b q = -1 ∧ G.Adj x q then 1 else 0) := by
  unfold neighborSum
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [SimpleGraph.adjMatrix_apply]
  unfold negPart
  rcases hb.values hG q with h | h | h <;> rw [h] <;> by_cases hxq : G.Adj x q <;> simp [hxq]

theorem posPart_count (hG : IsConway99 G) (hb : IsRoot G b) :
    ∑ z, (if b z = 1 then (1 : ℤ) else 0) = 7 := by
  rw [← hb.sum_pos hG]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold posPart
  rcases hb.values hG z with h | h | h <;> rw [h] <;> simp

theorem count_row (hG : IsConway99 G) (hb : IsRoot G b) (hodd : ∀ v, b (σ v) = -b v) {x : V}
    (hx : b x = 1) : ∑ z, (if b z = 1 ∧ G.Adj x (σ z) then (1 : ℤ) else 0) = 4 := by
  rw [sum_sigma σ hodd (fun q => G.Adj x q), ← negSum_count hG hb x]
  exact (hb.negSum_values hG).1 x hx

theorem count_pair (hG : IsConway99 G) (hb : IsRoot G b) (hodd : ∀ v, b (σ v) = -b v)
    {x y : V} (hx : b x = 1) (hy : b y = 1) (hxy : x ≠ y) :
    ∑ z, (if b z = 1 ∧ (G.Adj x (σ z) ∧ G.Adj (σ z) y) then (1 : ℤ) else 0) = 2 := by
  rw [sum_sigma σ hodd (fun q => G.Adj x q ∧ G.Adj q y)]
  have hnb : IsRoot G (-b) := hb.neg
  have hx' : (-b) x = -1 := by simp [hx]
  have hy' : (-b) y = -1 := by simp [hy]
  have hnadj : ¬ G.Adj x y := hnb.not_adj hG hx' hy'
  have h1 : ∀ q, (if b q = -1 ∧ (G.Adj x q ∧ G.Adj q y) then (1 : ℤ) else 0) =
      G.adjMatrix ℤ x q * G.adjMatrix ℤ q y := by
    intro q
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    by_cases hxq : G.Adj x q
    · by_cases hqy : G.Adj q y
      · have h2 := hnb.common_neighbor hG hxy hx' hy' (G.adj_comm x q |>.mp hxq) hqy
        have h3 : b q = -1 := by
          have h4 : -b q = 1 := h2
          linarith
        simp [h3, hxq, hqy]
      · simp [hxq, hqy]
    · simp [hxq]
  rw [Finset.sum_congr rfl fun q _ => h1 q, adjMatrix_int_sq hG x y]
  simp [hxy, SimpleGraph.adjMatrix_apply, hnadj]

def oddM (σ : SimpleGraph.Aut G) (b : V → ℤ) : Matrix V V ℤ :=
  Matrix.of fun x y => if b x = 1 ∧ b y = 1 ∧ G.Adj x (σ y) then 1 else 0

def oddE (b : V → ℤ) : Matrix V V ℤ :=
  Matrix.of fun x y => if b x = 1 ∧ b y = 1 then 1 else 0

def oddD (b : V → ℤ) : Matrix V V ℤ :=
  Matrix.of fun x y => if b x = 1 ∧ x = y then 1 else 0

include hσ in
theorem oddM_MM (hG : IsConway99 G) (hb : IsRoot G b) (hodd : ∀ v, b (σ v) = -b v) :
    oddM σ b * oddM σ b = (2 : ℤ) • oddD b + (2 : ℤ) • oddE b := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [oddM, oddD, oddE, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : b x = 1
  · by_cases hy : b y = 1
    · have h1 : ∀ z, (if b x = 1 ∧ b z = 1 ∧ G.Adj x (σ z) then (1 : ℤ) else 0) *
          (if b z = 1 ∧ b y = 1 ∧ G.Adj z (σ y) then 1 else 0) =
          if b z = 1 ∧ (G.Adj x (σ z) ∧ G.Adj (σ z) y) then 1 else 0 := by
        intro z
        have h5 : G.Adj z (σ y) ↔ G.Adj (σ z) y := by
          rw [adj_swap σ hσ z y, G.adj_comm y (σ z)]
        by_cases h2 : b z = 1 <;> by_cases h3 : G.Adj x (σ z) <;> by_cases h4 : G.Adj (σ z) y <;>
          simp [h2, h3, h4, h5, hx, hy]
      rw [Finset.sum_congr rfl fun z _ => h1 z]
      by_cases hxy : x = y
      · subst hxy
        have h2 : ∀ z, (if b z = 1 ∧ (G.Adj x (σ z) ∧ G.Adj (σ z) x) then (1 : ℤ) else 0) =
            if b z = 1 ∧ G.Adj x (σ z) then 1 else 0 := by
          intro z
          have h5 : G.Adj (σ z) x ↔ G.Adj x (σ z) := G.adj_comm (σ z) x
          by_cases h2 : b z = 1 <;> by_cases h3 : G.Adj x (σ z) <;> simp [h2, h3, h5]
        rw [Finset.sum_congr rfl fun z _ => h2 z, count_row σ hG hb hodd hx]
        simp [hx]
      · rw [count_pair σ hG hb hodd hx hy hxy]
        simp [hx, hy]
        exact hxy
    · simp [hy]
      rintro h rfl
      exact hy h
  · simp [hx]

theorem oddM_ME (hG : IsConway99 G) (hb : IsRoot G b) (hodd : ∀ v, b (σ v) = -b v) :
    oddM σ b * oddE b = (4 : ℤ) • oddE b := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [oddM, oddE, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : b x = 1
  · by_cases hy : b y = 1
    · have h1 : ∀ z, (if b x = 1 ∧ b z = 1 ∧ G.Adj x (σ z) then (1 : ℤ) else 0) *
          (if b z = 1 ∧ b y = 1 then 1 else 0) = if b z = 1 ∧ G.Adj x (σ z) then 1 else 0 := by
        intro z
        by_cases h2 : b z = 1 <;> by_cases h3 : G.Adj x (σ z) <;> simp [h2, h3, hx, hy]
      rw [Finset.sum_congr rfl fun z _ => h1 z, count_row σ hG hb hodd hx]
      simp [hx, hy]
    · simp [hy]
  · simp [hx]

include hσ in
theorem oddM_EM (hG : IsConway99 G) (hb : IsRoot G b) (hodd : ∀ v, b (σ v) = -b v) :
    oddE b * oddM σ b = (4 : ℤ) • oddE b := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [oddM, oddE, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : b x = 1
  · by_cases hy : b y = 1
    · have h1 : ∀ z, (if b x = 1 ∧ b z = 1 then (1 : ℤ) else 0) *
          (if b z = 1 ∧ b y = 1 ∧ G.Adj z (σ y) then 1 else 0) =
          if b z = 1 ∧ G.Adj y (σ z) then 1 else 0 := by
        intro z
        have h5 := adj_swap σ hσ z y
        by_cases h2 : b z = 1 <;> by_cases h3 : G.Adj y (σ z) <;> simp [h2, h3, h5, hx, hy]
      rw [Finset.sum_congr rfl fun z _ => h1 z, count_row σ hG hb hodd hy]
      simp [hx, hy]
    · simp [hy]
  · simp [hx]

theorem oddM_EE (hG : IsConway99 G) (hb : IsRoot G b) :
    oddE b * oddE b = (7 : ℤ) • oddE b := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [oddE, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : b x = 1
  · by_cases hy : b y = 1
    · have h1 : ∀ z, (if b x = 1 ∧ b z = 1 then (1 : ℤ) else 0) * (if b z = 1 ∧ b y = 1 then 1 else 0)
          = if b z = 1 then 1 else 0 := by
        intro z
        by_cases h2 : b z = 1 <;> simp [h2, hx, hy]
      rw [Finset.sum_congr rfl fun z _ => h1 z, posPart_count hG hb]
      simp [hx, hy]
    · simp [hy]
  · simp [hx]

theorem oddM_DM : oddD b * oddM σ b = oddM σ b := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [oddM, oddD, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hx : b x = 1 <;> simp [hx]
  · intro z _ hzx
    simp [Ne.symm hzx]
  · simp

theorem oddM_DE : oddD b * oddE b = oddE b := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [oddE, oddD, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hx : b x = 1 <;> simp [hx]
  · intro z _ hzx
    simp [Ne.symm hzx]
  · simp

include hσ in
theorem oddY_cube (hG : IsConway99 G) (hb : IsRoot G b) (hodd : ∀ v, b (σ v) = -b v) :
    ((7 : ℤ) • oddM σ b - (4 : ℤ) • oddE b) * ((7 : ℤ) • oddM σ b - (4 : ℤ) • oddE b) *
      ((7 : ℤ) • oddM σ b - (4 : ℤ) • oddE b) =
      (98 : ℤ) • ((7 : ℤ) • oddM σ b - (4 : ℤ) • oddE b) := by
  have hMM := oddM_MM σ hσ hG hb hodd
  have hME := oddM_ME σ hG hb hodd
  have hEM := oddM_EM σ hσ hG hb hodd
  have hEE := oddM_EE hG hb
  have hDM := oddM_DM (σ := σ) (b := b)
  have hDE := oddM_DE (b := b)
  have hsq : ((7 : ℤ) • oddM σ b - (4 : ℤ) • oddE b) * ((7 : ℤ) • oddM σ b - (4 : ℤ) • oddE b) =
      (98 : ℤ) • oddD b - (14 : ℤ) • oddE b := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hMM, hME, hEM,
      hEE]
    module
  rw [hsq]
  simp only [Matrix.sub_mul, Matrix.smul_mul, hDM, hDE, hEM, hEE, Matrix.mul_sub, Matrix.mul_smul]
  module

end OddRoot

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem sigma_sq_of_order_two {σ : SimpleGraph.Aut G} (hord : orderOf σ = 2) (x : V) :
    σ (σ x) = x := by
  have h : σ ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  have h2 := congrArg (fun τ : SimpleGraph.Aut G => τ x) h
  simpa [pow_two] using h2

theorem odd_trace_le (hG : IsConway99 G) {σ : SimpleGraph.Aut G} (hord : orderOf σ = 2)
    {b : V → ℤ} (hb : IsRoot G b) (hodd : ∀ v, b (σ v) = -b v) :
    ∑ x, (if b x = 1 ∧ G.Adj x (σ x) then (1 : ℤ) else 0) ≤ 1 := by
  classical
  have hσ := sigma_sq_of_order_two hord
  obtain ⟨hfix, hmoved, hnb⟩ := involution_fixed_structure hG σ hord
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hfix
  have hpp : σ p = p := by
    have : p ∈ fixedFinset σ := by rw [hp]; exact Finset.mem_singleton_self p
    simpa [fixedFinset] using this
  have hsub : (Finset.univ.filter fun a => G.Adj p a) ⊆ movedToNeighborFinset σ := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [movedToNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hnb p a hpp ha
  have hcard : (Finset.univ.filter fun a => G.Adj p a).card = 14 := by
    have h1 := sum_adj hG p
    rw [Finset.card_filter]
    have h2 : ((∑ a, if G.Adj p a then 1 else 0 : ℕ) : ℤ) = ∑ a, G.adjMatrix ℤ p a := by
      push_cast
      exact Finset.sum_congr rfl fun a _ => by simp [SimpleGraph.adjMatrix_apply]
    rw [h1] at h2
    exact_mod_cast h2
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hmoved, hcard])
  have hbp : b p = 0 := by
    have := hodd p
    rw [hpp] at this
    linarith
  have h1 : ∀ x, (if b x = 1 ∧ G.Adj x (σ x) then (1 : ℤ) else 0) ≤
      if b x = 1 ∧ G.Adj p (σ x) then 1 else 0 := by
    intro x
    by_cases h2 : b x = 1 ∧ G.Adj x (σ x)
    · have h3 : σ x ∈ movedToNeighborFinset σ := by
        simp only [movedToNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hσ]
        exact (G.adj_comm x (σ x)).mp h2.2
      rw [← heq] at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      simp [h2.1, h2.2, h3]
    · simp only [h2, ite_false]
      split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [sum_sigma σ hodd (fun q => G.Adj p q), ← negSum_count hG hb p]
  rcases (hb.negSum_values hG).2.1 p (by rw [hbp]; norm_num) with h | h
  · rw [h]; norm_num
  · rw [h]

theorem odd_root_false (hG : IsConway99 G) {σ : SimpleGraph.Aut G} (hord : orderOf σ = 2)
    {b : V → ℤ} (hb : IsRoot G b) (hodd : ∀ v, b (σ v) = -b v) : False := by
  classical
  have hσ := sigma_sq_of_order_two hord
  set Yz := (7 : ℤ) • oddM σ b - (4 : ℤ) • oddE b with hYz
  have hcube := oddY_cube σ hσ hG hb hodd
  rw [← hYz] at hcube
  have hsymM : ∀ x y, oddM σ b x y = oddM σ b y x := by
    intro x y
    simp only [oddM, Matrix.of_apply]
    have h5 := adj_swap σ hσ x y
    by_cases hx : b x = 1 <;> by_cases hy : b y = 1 <;> by_cases h6 : G.Adj y (σ x) <;>
      simp [hx, hy, h5, h6]
  have hsymE : ∀ x y, oddE b x y = oddE b y x := by
    intro x y
    simp only [oddE, Matrix.of_apply]
    by_cases hx : b x = 1 <;> by_cases hy : b y = 1 <;> simp [hx, hy]
  set Y : Matrix V V ℝ := Yz.map (Int.castRingHom ℝ) with hY
  have hherm : Y.IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, hY, Matrix.map_apply, star_trivial, hYz,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hsymM x y, hsymE x y]
  have hcubeR : Y * Y * Y = (98 : ℝ) • Y := by
    rw [hY, ← Matrix.map_mul, ← Matrix.map_mul, hcube]
    ext x y
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast]
    push_cast
    rfl
  have htrace := trace_zero_of_cube hherm hcubeR ⟨Yz.trace, by simp [hY, Matrix.trace]⟩
  have htz : Yz.trace = 0 := by
    have : ((Yz.trace : ℤ) : ℝ) = 0 := by rw [← htrace]; simp [hY, Matrix.trace]
    exact_mod_cast this
  have htM : (oddM σ b).trace = ∑ x, (if b x = 1 ∧ G.Adj x (σ x) then (1 : ℤ) else 0) := by
    simp only [Matrix.trace, Matrix.diag, oddM, Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : b x = 1 <;> simp [hx]
  have htE : (oddE b).trace = 7 := by
    simp only [Matrix.trace, Matrix.diag, oddE, Matrix.of_apply, and_self]
    exact posPart_count hG hb
  rw [hYz, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, htM, htE] at htz
  have hle := odd_trace_le hG hord hb hodd
  simp only [smul_eq_mul] at htz
  omega

theorem odd_eigenvector_norm (hG : IsConway99 G) {σ : SimpleGraph.Aut G} (hord : orderOf σ = 2)
    {φ : V → ℤ} (hφ : IsEigenvector G φ) (hodd : ∀ v, φ (σ v) = -φ v) (h0 : φ ≠ 0) :
    16 ≤ ∑ v, φ v ^ 2 := by
  have h14 := hφ.fourteen_le hG h0
  have hsum := hφ.sum_eq_zero hG
  have heven : (2 : ℤ) ∣ ∑ v, φ v ^ 2 := by
    have h1 : ∑ v, φ v ^ 2 = ∑ v, φ v * (φ v - 1) + ∑ v, φ v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [h1, hsum, add_zero]
    exact Finset.dvd_sum fun v _ => by
      rcases Int.even_or_odd (φ v) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (φ v - 1), by rw [hk]; ring⟩
      · exact ⟨φ v * k, by rw [hk]; ring⟩
  by_contra hcon
  push Not at hcon
  have h15 : ∑ v, φ v ^ 2 = 14 := by
    obtain ⟨k, hk⟩ := heven
    omega
  exact odd_root_false hG hord ⟨hφ, h15⟩ hodd

end Conway99
