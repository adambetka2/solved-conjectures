module

public import Conway99.LatticeDescent
public import Conway99.CanonicalLattice
public import Conway99.SecondNeighborhood
public import Conway99.IntegerAdjacency

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem adjMatrix_rat_sq (hG : IsConway99 G) :
    G.adjMatrix ℚ * G.adjMatrix ℚ = (12 : ℚ) • 1 + (2 : ℚ) • allOnes V V - G.adjMatrix ℚ := by
  ext x y
  have h := adjMatrix_int_sq hG x y
  rw [Matrix.mul_apply]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, allOnes,
    Matrix.of_apply, smul_eq_mul]
  have h2 : ∑ w, G.adjMatrix ℚ x w * G.adjMatrix ℚ w y =
      ((∑ w, G.adjMatrix ℤ x w * G.adjMatrix ℤ w y : ℤ) : ℚ) := by
    push_cast
    exact Finset.sum_congr rfl fun w _ => by simp [SimpleGraph.adjMatrix_apply]
  rw [h2, h]
  simp only [SimpleGraph.adjMatrix_apply]
  push_cast
  split_ifs <;> ring

theorem adjMatrix_mul_ones (hG : IsConway99 G) :
    G.adjMatrix ℚ * allOnes V V = (14 : ℚ) • allOnes V V := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [allOnes, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
  have h := sum_adj hG x
  have h2 : ∑ w, G.adjMatrix ℚ x w = ((∑ w, G.adjMatrix ℤ x w : ℤ) : ℚ) := by
    push_cast
    exact Finset.sum_congr rfl fun w _ => by simp [SimpleGraph.adjMatrix_apply]
  rw [h2, h]
  norm_num

theorem ones_mul_adjMatrix (hG : IsConway99 G) :
    allOnes V V * G.adjMatrix ℚ = (14 : ℚ) • allOnes V V := by
  have h := congrArg Matrix.transpose (adjMatrix_mul_ones hG)
  rw [Matrix.transpose_mul, Matrix.transpose_smul] at h
  have h1 : (allOnes V V)ᵀ = allOnes V V := by ext; simp [allOnes]
  have h2 : (G.adjMatrix ℚ)ᵀ = G.adjMatrix ℚ := by ext a b; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  rw [h1, h2] at h
  exact h

theorem ones_mul_ones (hG : IsConway99 G) :
    allOnes V V * allOnes V V = (99 : ℚ) • allOnes V V := by
  ext x y
  rw [Matrix.mul_apply]
  simp [allOnes, hG.card_eq]

def adjEigenvalue : Fin 3 → ℚ := ![14, 3, -4]

def adjProjector (G : SimpleGraph V) [DecidableRel G.Adj] : Fin 3 → Matrix V V ℚ :=
  ![(1 / 99 : ℚ) • allOnes V V,
    (4 / 7 : ℚ) • 1 + (1 / 7 : ℚ) • G.adjMatrix ℚ - (2 / 77 : ℚ) • allOnes V V,
    (3 / 7 : ℚ) • 1 - (1 / 7 : ℚ) • G.adjMatrix ℚ + (1 / 63 : ℚ) • allOnes V V]

theorem finrank_adj_eigenspace (hG : IsConway99 G) :
    Module.finrank ℚ (Module.End.eigenspace (G.adjMatrix ℚ).mulVecLin (-4)) = 44 := by
  have hsq := adjMatrix_rat_sq hG
  have hAJ := adjMatrix_mul_ones hG
  have hJA := ones_mul_adjMatrix hG
  have h := finrank_eigenspace_of_projectors (G.adjMatrix ℚ) (adjProjector G) adjEigenvalue
    ?_ ?_ ?_ ?_ 2
  · have hA0 : (G.adjMatrix ℚ).trace = 0 := by
      simp [Matrix.trace, SimpleGraph.adjMatrix_apply]
      exact fun x => G.loopless x
    have htr : (adjProjector G 2).trace = 44 := by
      simp only [adjProjector, Matrix.cons_val, Matrix.trace_add, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_one, trace_allOnes, hA0,
        hG.card_eq, smul_eq_mul]
      norm_num
    rw [htr] at h
    simp only [adjEigenvalue, Matrix.cons_val] at h
    exact_mod_cast h
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [adjEigenvalue] at hab)
  · rw [Fin.sum_univ_three]
    simp only [adjProjector, Matrix.cons_val]
    module
  · intro j
    fin_cases j <;>
      simp only [adjProjector, adjEigenvalue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hsq,
        hAJ] <;>
      module
  · intro j
    fin_cases j <;>
      simp only [adjProjector, adjEigenvalue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hsq,
        hJA] <;>
      module

omit [DecidableEq V] in
theorem canonicalVector_add (c c' : V → ℤ) (k k' : ℤ) :
    canonicalVector G (c + c') (k + k') = canonicalVector G c k + canonicalVector G c' k' := by
  funext v
  simp only [canonicalVector, neighborSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

omit [DecidableEq V] in
theorem canonicalVector_smul (r : ℤ) (c : V → ℤ) (k : ℤ) :
    canonicalVector G (r • c) (r * k) = r • canonicalVector G c k := by
  funext v
  simp only [canonicalVector, neighborSum, Pi.smul_apply, smul_eq_mul]
  have h : ∑ i, G.adjMatrix ℤ v i * (r * c i) = r * ∑ i, G.adjMatrix ℤ v i * c i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  ring

def canonLat (G : SimpleGraph V) [DecidableRel G.Adj] : Submodule ℤ (V → ℤ) where
  carrier := {x | ∃ c k, ∑ v, c v = 3 * k ∧ x = canonicalVector G c k}
  add_mem' := by
    rintro _ _ ⟨c, k, hk, rfl⟩ ⟨c', k', hk', rfl⟩
    refine ⟨c + c', k + k', ?_, (canonicalVector_add c c' k k').symm⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, hk, hk']
    ring
  zero_mem' := ⟨0, 0, by simp, by funext v; simp [canonicalVector, neighborSum]⟩
  smul_mem' := by
    rintro r _ ⟨c, k, hk, rfl⟩
    refine ⟨r • c, r * k, ?_, (canonicalVector_smul r c k).symm⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hk]
    ring

omit [DecidableEq V] in
theorem exists_canonLat_basis (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ r, ∃ b : Fin r → V → ℤ, (∀ i, b i ∈ canonLat G) ∧ LinearIndependent ℤ b ∧
      ∀ x ∈ canonLat G, ∃ a : Fin r → ℤ, x = ∑ i, a i • b i := by
  obtain ⟨r, bL⟩ := Submodule.basisOfPid (Pi.basisFun ℤ V) (canonLat G)
  refine ⟨r, fun i => bL i, fun i => (bL i).2, ?_, ?_⟩
  · exact bL.linearIndependent.map' (canonLat G).subtype (Submodule.ker_subtype _)
  · intro x hx
    refine ⟨fun i => bL.repr ⟨x, hx⟩ i, ?_⟩
    have h := bL.sum_repr ⟨x, hx⟩
    have h2 := congrArg Subtype.val h
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2.symm

theorem det_ne_zero_of_pd {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hpd : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v)) : Q.det ≠ 0 := by
  intro hdet
  have h1 : (toRat Q).det = 0 := by
    rw [toRat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp [hdet]
  obtain ⟨v, hv, hQv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h1
  have h2 := pd_rat hpd v hv
  rw [hQv, dotProduct_zero] at h2
  exact lt_irrefl _ h2

omit [DecidableEq V] in
theorem eigen_rat {z : V → ℤ} (h : IsEigenvector G z) (v : V) :
    ∑ w, G.adjMatrix ℚ v w * (z w : ℚ) = -4 * (z v : ℚ) := by
  have h1 := h v
  unfold neighborSum at h1
  have h2 : ∑ w, G.adjMatrix ℚ v w * (z w : ℚ) = ((∑ w, G.adjMatrix ℤ v w * z w : ℤ) : ℚ) := by
    push_cast
    exact Finset.sum_congr rfl fun w _ => by simp [SimpleGraph.adjMatrix_apply]
  rw [h2, h1]
  push_cast
  ring

section Basis

variable (hG : IsConway99 G) {r : ℕ} (b : Fin r → V → ℤ) (hb : ∀ i, b i ∈ canonLat G)

def latGram (b : Fin r → V → ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => (∑ v, b i v * b j v) / 63

include hG hb in
theorem inner_dvd (i j : Fin r) : (63 : ℤ) ∣ ∑ v, b i v * b j v := by
  obtain ⟨c, k, hk, hc⟩ := hb i
  obtain ⟨c', k', hk', hc'⟩ := hb j
  rw [hc, hc', canonical_gram hG hk hk']
  exact Dvd.intro _ rfl

include hG hb in
theorem latGram_mul (i j : Fin r) : 63 * latGram b i j = ∑ v, b i v * b j v := by
  simp only [latGram, Matrix.of_apply]
  exact Int.mul_ediv_cancel' (inner_dvd hG b hb i j)

include hG hb in
theorem latGram_quad (w : Fin r → ℤ) :
    63 * (w ⬝ᵥ (latGram b *ᵥ w)) = ∑ v, (∑ i, w i * b i v) ^ 2 := by
  have h : ∀ i j, 63 * (w i * (latGram b i j * w j)) = ∑ v, w i * b i v * (w j * b j v) := by
    intro i j
    rw [show 63 * (w i * (latGram b i j * w j)) = w i * w j * (63 * latGram b i j) by ring,
      latGram_mul hG b hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h2 : 63 * (w ⬝ᵥ (latGram b *ᵥ w)) = ∑ i, ∑ j, ∑ v, w i * b i v * (w j * b j v) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h i j]
  have h3 : ∑ v, (∑ i, w i * b i v) ^ 2 = ∑ v, ∑ i, ∑ j, w i * b i v * (w j * b j v) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sq, Finset.sum_mul_sum]
  rw [h2, h3]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  exact Finset.sum_comm

include hG hb in
theorem latGram_pd (hli : LinearIndependent ℤ b) (w : Fin r → ℤ) (hw : w ≠ 0) :
    0 < w ⬝ᵥ (latGram b *ᵥ w) := by
  have h1 := latGram_quad hG b hb w
  have h2 : (fun v => ∑ i, w i * b i v) ≠ 0 := by
    intro h0
    apply hw
    have h3 : ∑ i, w i • b i = 0 := by
      funext v
      have := congrFun h0 v
      simpa [Finset.sum_apply] using this
    funext i
    exact Fintype.linearIndependent_iff.mp hli w h3 i
  obtain ⟨v, hv⟩ := Function.ne_iff.mp h2
  have h4 : 0 < ∑ v, (∑ i, w i * b i v) ^ 2 := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun v _ => sq_nonneg (∑ i, w i * b i v))
      (Finset.mem_univ v))
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hv))
  omega

include hG hb in
theorem latGram_even (hli : LinearIndependent ℤ b) : IsEvenForm (latGram b) := by
  refine ⟨?_, det_ne_zero_of_pd (latGram_pd hG b hb hli), fun i => ?_⟩
  · ext i j
    simp only [latGram, Matrix.transpose_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  · obtain ⟨c, k, hk, hc⟩ := hb i
    have h0 := canonical_even hG hk
    rw [← hc] at h0
    obtain ⟨t, ht⟩ := h0
    have h1 := latGram_mul hG b hb i i
    have h2 : ∑ v, b i v * b i v = ∑ v, b i v ^ 2 := Finset.sum_congr rfl fun v _ => (sq _).symm
    exact ⟨t, by omega⟩

include hG hb in
theorem basis_eigen (i : Fin r) : IsEigenvector G (b i) := by
  obtain ⟨c, k, hk, hc⟩ := hb i
  rw [hc]
  exact canonicalVector_eigen hG hk

include hG hb in
theorem exists_dual (hli : LinearIndependent ℤ b)
    (hspan : ∀ x ∈ canonLat G, ∃ a : Fin r → ℤ, x = ∑ i, a i • b i) :
    ∃ R : Matrix (Fin r) (Fin r) ℤ, SevenData (latGram b) R := by
  classical
  have hQ := latGram_even hG b hb hli
  set Q := latGram b with hQdef
  have hQr : IsUnit (toRat Q).det := isUnit_iff_ne_zero.mpr (toRat_det_ne hQ.2.1)
  let xd : Fin r → V → ℚ := fun j v => ∑ k, (toRat Q)⁻¹ k j * (b k v : ℚ)
  have hinner : ∀ i j, ∑ v, (b i v : ℚ) * xd j v = 63 * (1 : Matrix (Fin r) (Fin r) ℚ) i j := by
    intro i j
    have h1 : ∀ k, ∑ v, (b i v : ℚ) * (b k v : ℚ) = 63 * toRat Q i k := by
      intro k
      have := latGram_mul hG b hb i k
      simp only [toRat, Matrix.map_apply, eq_intCast]
      exact_mod_cast this.symm
    rw [← Matrix.mul_nonsing_inv _ hQr, Matrix.mul_apply, Finset.mul_sum]
    simp only [xd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show 63 * (toRat Q i k * (toRat Q)⁻¹ k j) = (toRat Q)⁻¹ k j * (63 * toRat Q i k) by ring,
      ← h1 k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hz : ∀ j, ∃ z : V → ℤ, IsCongruentEigen G z ∧ ∀ v, xd j v = z v := by
    intro j
    apply dual_congruent hG
    · intro v
      simp only [xd, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ k, ∑ w, G.adjMatrix ℚ v w * ((toRat Q)⁻¹ k j * (b k w : ℚ)) =
          (toRat Q)⁻¹ k j * (-4 * (b k v : ℚ)) := by
        intro k
        rw [← eigen_rat (basis_eigen hG b hb k) v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [Finset.sum_congr rfl fun k _ => this k]
      exact Finset.sum_congr rfl fun k _ => by ring
    · intro c k hk
      obtain ⟨a, ha⟩ := hspan _ ⟨c, k, hk, rfl⟩
      refine ⟨a j, ?_⟩
      have h2 : ∀ v, (canonicalVector G c k v : ℚ) = ∑ i, (a i : ℚ) * (b i v : ℚ) := by
        intro v
        rw [ha]
        simp [Finset.sum_apply]
      simp only [h2, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h3 : ∀ i, ∑ v, (a i : ℚ) * (b i v : ℚ) * xd j v =
          (a i : ℚ) * (63 * (1 : Matrix (Fin r) (Fin r) ℚ) i j) := by
        intro i
        rw [← hinner i j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [Finset.sum_congr rfl fun i _ => h3 i]
      simp [Matrix.one_apply]
      ring
  choose z hzc hzx using hz
  have hzi : ∀ i j, ∑ v, b i v * z j v = 63 * (1 : Matrix (Fin r) (Fin r) ℤ) i j := by
    intro i j
    have h1 := hinner i j
    simp only [hzx] at h1
    have h2 : (((∑ v, b i v * z j v) : ℤ) : ℚ) = ((63 * (1 : Matrix (Fin r) (Fin r) ℤ) i j : ℤ) : ℚ) := by
      push_cast
      rw [h1]
      simp [Matrix.one_apply]
    exact_mod_cast h2
  have hR : ∀ j, ∃ col : Fin r → ℤ, (7 : ℤ) • z j = ∑ k, col k • b k := by
    intro j
    obtain ⟨c, k, hk, hc⟩ := seven_mul_mem hG (hzc j)
    obtain ⟨a, ha⟩ := hspan _ ⟨c, k, hk, rfl⟩
    refine ⟨a, ?_⟩
    rw [← ha]
    funext v
    rw [hc v]
    simp
  choose col hcol using hR
  refine ⟨Matrix.of fun k j => col j k, hQ, latGram_pd hG b hb hli, ?_⟩
  ext i j
  have h1 : 63 * (Q * Matrix.of fun k j => col j k) i j = 63 * ((7 : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)) i j := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    have h2 : ∀ k, 63 * (Q i k * (Matrix.of fun k j => col j k) k j) =
        ∑ v, b i v * (col j k * b k v) := by
      intro k
      simp only [Matrix.of_apply]
      rw [show 63 * (Q i k * col j k) = col j k * (63 * Q i k) by ring, hQdef,
        latGram_mul hG b hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_comm]
    have h3 : ∀ v, ∑ k, b i v * (col j k * b k v) = b i v * (7 * z j v) := by
      intro v
      have := congrFun (hcol j) v
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
      rw [this, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun v _ => h3 v]
    have h4 := hzi i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show ∑ v, b i v * (7 * z j v) = 7 * ∑ v, b i v * z j v by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring, h4]
    ring
  omega

include hG hb in
theorem rank_eq (hli : LinearIndependent ℤ b)
    (hspan : ∀ x ∈ canonLat G, ∃ a : Fin r → ℤ, x = ∑ i, a i • b i) : r = 44 := by
  classical
  have hQ := latGram_even hG b hb hli
  let bq : Fin r → V → ℚ := fun k v => (b k v : ℚ)
  have hgram : ∀ i k, ∑ v, bq i v * bq k v = 63 * (latGram b i k : ℚ) := by
    intro i k
    have := latGram_mul hG b hb i k
    simp only [bq]
    exact_mod_cast this.symm
  have hliq : LinearIndependent ℚ bq := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : toRat (latGram b) *ᵥ g = 0 := by
      funext i
      have h2 : ∑ v, bq i v * (∑ k, g k • bq k) v = 0 := by rw [hg]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h2
      rw [Finset.sum_comm] at h2
      have h3 : ∀ k, ∑ v, bq i v * (g k * bq k v) = g k * (63 * (latGram b i k : ℚ)) := by
        intro k
        rw [← hgram, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [Finset.sum_congr rfl fun k _ => h3 k] at h2
      simp only [Matrix.mulVec, dotProduct, toRat, Matrix.map_apply, eq_intCast, Pi.zero_apply]
      have h4 : ∑ k, g k * (63 * (latGram b i k : ℚ)) = 63 * ∑ k, (latGram b i k : ℚ) * g k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h4] at h2
      linarith
    have h5 := congrArg (fun x => (toRat (latGram b))⁻¹ *ᵥ x) h1
    simp only [mulVec_mulVec, inv_mul_toRat hQ.2.1, one_mulVec, mulVec_zero] at h5
    intro k
    exact congrFun h5 k
  have hspanE : Submodule.span ℚ (Set.range bq) =
      Module.End.eigenspace (G.adjMatrix ℚ).mulVecLin (-4) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      funext v
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      exact eigen_rat (basis_eigen hG b hb k) v
    · intro e he
      rw [Module.End.mem_eigenspace_iff] at he
      set D : ℕ := ∏ v, (e v).den with hD
      have hDpos : 0 < D := Finset.prod_pos fun v _ => (e v).den_pos
      have hint : ∀ v, ∃ z : ℤ, (D : ℚ) * e v = z := by
        intro v
        obtain ⟨z, hz⟩ := exists_int_mul (e v)
        obtain ⟨t, ht⟩ : (e v).den ∣ D := Finset.dvd_prod_of_mem (fun v => (e v).den) (Finset.mem_univ v)
        refine ⟨t * z, ?_⟩
        rw [ht]
        push_cast
        rw [← hz]
        ring
      choose z hz using hint
      have hzeig : IsEigenvector G z := by
        intro v
        have h1 := congrFun he v
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
          smul_eq_mul] at h1
        have h2 : ((neighborSum G z v : ℤ) : ℚ) = ((-4 * z v : ℤ) : ℚ) := by
          unfold neighborSum
          push_cast
          simp only [← hz]
          rw [show (-4 : ℚ) * (↑D * e v) = ↑D * (-4 * e v) by ring, ← h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by simp [SimpleGraph.adjMatrix_apply]
        exact_mod_cast h2
      have hsum := hzeig.sum_eq_zero hG
      have hmem : canonicalVector G z 0 ∈ canonLat G := ⟨z, 0, by rw [hsum]; ring, rfl⟩
      obtain ⟨a, ha⟩ := hspan _ hmem
      have h21 : ∀ v, canonicalVector G z 0 v = 21 * z v := by
        intro v
        simp only [canonicalVector, hzeig v]
        ring
      have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
      have he2 : e = ∑ i, ((a i : ℚ) / (21 * D)) • bq i := by
        funext v
        have h1 := congrFun ha v
        rw [h21 v] at h1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        have h3 : (21 : ℚ) * (z v : ℚ) = ∑ i, (a i : ℚ) * (b i v : ℚ) := by exact_mod_cast h1
        rw [← hz v] at h3
        have h4 : e v = (∑ i, (a i : ℚ) * (b i v : ℚ)) / (21 * D) := by
          rw [← h3]; field_simp
        rw [h4, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by simp only [bq]; ring
      rw [he2]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 := finrank_span_eq_card hliq
  rw [hspanE, finrank_adj_eigenspace hG, Fintype.card_fin] at h1
  exact h1.symm

end Basis

omit [DecidableEq V] in
theorem gram_transform {r : ℕ} (u : Fin r → V → ℚ) (K : Matrix (Fin r) (Fin r) ℚ) (i j : Fin r) :
    ∑ v, (∑ k, K k i * u k v) * (∑ l, K l j * u l v) =
      (Kᵀ * (Matrix.of fun k l => ∑ v, u k v * u l v) * K) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun v _ => by ring

theorem rannou_det_49 (hG : IsConway99 G) :
    ∃ m : Fin 44 → V → ℚ,
      (∀ i v, ∑ w, G.adjMatrix ℚ v w * m i w = -4 * m i v) ∧
      (∀ (c : V → ℤ) (k : ℤ), ∑ v, c v = 3 * k →
        ∃ a : Fin 44 → ℤ, ∀ v, (canonicalVector G c k v : ℚ) = ∑ i, (a i : ℚ) * m i v) ∧
      (∀ i j, ∃ t : ℤ, ∑ v, m i v * m j v = 63 * t) ∧
      (∀ i, ∃ t : ℤ, ∑ v, m i v * m i v = 126 * t) ∧
      (Matrix.of fun i j => (∑ v, m i v * m j v) / 63).det = 49 := by
  classical
  obtain ⟨r, b, hb, hli, hspan⟩ := exists_canonLat_basis G
  have hr := rank_eq hG b hb hli hspan
  subst hr
  obtain ⟨R, hR⟩ := exists_dual hG b hb hli hspan
  obtain ⟨Q₁, R₁, K, Kinv, h₁, hQ₁, hK, hdet⟩ := exists_det_49 (by norm_num) hR
  let bq : Fin 44 → V → ℚ := fun k v => (b k v : ℚ)
  let m : Fin 44 → V → ℚ := fun i v => ∑ k, K k i * bq k v
  have hgram : (Matrix.of fun k l => ∑ v, bq k v * bq l v) = (63 : ℚ) • toRat (latGram b) := by
    ext k l
    have := latGram_mul hG b hb k l
    simp only [Matrix.of_apply, Matrix.smul_apply, toRat, Matrix.map_apply, eq_intCast,
      smul_eq_mul, bq]
    exact_mod_cast this.symm
  have hm : ∀ i j, ∑ v, m i v * m j v = 63 * (Q₁ i j : ℚ) := by
    intro i j
    rw [gram_transform bq K i j, hgram, Matrix.mul_smul, Matrix.smul_mul, ← hQ₁]
    simp [toRat]
  have hKK' : toRat Kinv * K = 1 := mul_eq_one_comm.mp hK
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
  · intro i v
    simp only [m, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ w, G.adjMatrix ℚ v w * (K k i * bq k w) = K k i * (-4 * bq k v) := by
      intro k
      rw [← eigen_rat (basis_eigen hG b hb k) v, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [Finset.sum_congr rfl fun k _ => this k]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro c k hk
    obtain ⟨a, ha⟩ := hspan _ ⟨c, k, hk, rfl⟩
    refine ⟨fun i => ∑ k, Kinv i k * a k, fun v => ?_⟩
    have h1 : (canonicalVector G c k v : ℚ) = ∑ l, (a l : ℚ) * bq l v := by
      rw [ha]
      simp [Finset.sum_apply]
      rfl
    rw [h1]
    have h2 : ∀ l, (a l : ℚ) * bq l v = ∑ k, ∑ i, (Kinv i l : ℚ) * (a l : ℚ) * (K k i * bq k v) := by
      intro l
      have h3 : ∀ k, ∑ i, (Kinv i l : ℚ) * (a l : ℚ) * (K k i * bq k v) =
          (a l : ℚ) * bq k v * (K * toRat Kinv) k l := by
        intro k
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [toRat]; ring
      rw [Finset.sum_congr rfl fun k _ => h3 k, hK]
      simp [Matrix.one_apply]
    rw [Finset.sum_congr rfl fun l _ => h2 l]
    simp only [m]
    push_cast
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    exact Finset.sum_comm
  · intro i j
    exact ⟨Q₁ i j, hm i j⟩
  · intro i
    obtain ⟨t, ht⟩ := h₁.even.2.2 i
    refine ⟨t, ?_⟩
    rw [hm, ht]
    push_cast
    ring
  · have h1 : (Matrix.of fun i j => (∑ v, m i v * m j v) / 63) = toRat Q₁ := by
      ext i j
      rw [Matrix.of_apply, hm]
      simp [toRat]
    rw [h1, toRat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet]
    norm_num

section Overlattice

variable {ι : Type*} [Fintype ι] (m : ι → V → ℚ)

omit [DecidableEq V] in
theorem comb_inner (a : ι → ℤ)
    (y : V → ℚ) (hy : ∀ j, ∃ t : ℤ, ∑ v, y v * m j v = 63 * t) :
    ∃ t : ℤ, ∑ v, (∑ i, (a i : ℚ) * m i v) * y v = 63 * t := by
  classical
  choose t ht using hy
  refine ⟨∑ i, a i * t i, ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ v, (a i : ℚ) * m i v * y v = (a i : ℚ) * ∑ v, y v * m i v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h1, ht i]
  ring

omit [DecidableEq V] in
theorem comb_mem_dual (hint : ∀ i j, ∃ t : ℤ, ∑ v, m i v * m j v = 63 * t) (a : ι → ℤ) (j : ι) :
    ∃ t : ℤ, ∑ v, (∑ i, (a i : ℚ) * m i v) * m j v = 63 * t :=
  comb_inner m a (m j) fun k => by
    obtain ⟨t, ht⟩ := hint k j
    exact ⟨t, by rw [← ht]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _⟩

theorem overlattice_dual (hG : IsConway99 G)
    (hN : ∀ (c : V → ℤ) (k : ℤ), ∑ v, c v = 3 * k →
      ∃ a : ι → ℤ, ∀ v, (canonicalVector G c k v : ℚ) = ∑ i, (a i : ℚ) * m i v)
    (x : V → ℚ) (hx : ∀ v, ∑ w, G.adjMatrix ℚ v w * x w = -4 * x v)
    (hxm : ∀ j, ∃ t : ℤ, ∑ v, x v * m j v = 63 * t) :
    ∃ z : V → ℤ, IsCongruentEigen G z ∧ ∀ v, x v = z v := by
  refine dual_congruent hG hx fun c k hk => ?_
  obtain ⟨a, ha⟩ := hN c k hk
  choose t ht using hxm
  refine ⟨∑ i, a i * t i, ?_⟩
  simp only [ha, Finset.sum_mul]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ v, (a i : ℚ) * m i v * x v = (a i : ℚ) * ∑ v, x v * m i v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h1, ht i]
  ring

end Overlattice

theorem rannou_det_49_dual (hG : IsConway99 G) :
    ∃ m : Fin 44 → V → ℚ,
      (∀ i v, ∑ w, G.adjMatrix ℚ v w * m i w = -4 * m i v) ∧
      (∀ (c : V → ℤ) (k : ℤ), ∑ v, c v = 3 * k →
        ∃ a : Fin 44 → ℤ, ∀ v, (canonicalVector G c k v : ℚ) = ∑ i, (a i : ℚ) * m i v) ∧
      (∀ i j, ∃ t : ℤ, ∑ v, m i v * m j v = 63 * t) ∧
      (∀ i, ∃ t : ℤ, ∑ v, m i v * m i v = 126 * t) ∧
      (Matrix.of fun i j => (∑ v, m i v * m j v) / 63).det = 49 ∧
      (∀ x : V → ℚ, (∀ v, ∑ w, G.adjMatrix ℚ v w * x w = -4 * x v) →
        (∀ j, ∃ t : ℤ, ∑ v, x v * m j v = 63 * t) → x ≠ 0 → 126 ≤ ∑ v, x v ^ 2) ∧
      (∀ a b : Fin 44 → ℤ, ∑ v, (∑ i, (a i : ℚ) * m i v) ^ 2 = 126 →
        ∑ v, (∑ i, (b i : ℚ) * m i v) ^ 2 = 126 →
        ∑ v, (∑ i, (a i : ℚ) * m i v) * (∑ i, (b i : ℚ) * m i v) = 0 ∨
        ((fun v => ∑ i, (a i : ℚ) * m i v) = fun v => ∑ i, (b i : ℚ) * m i v) ∨
        ((fun v => ∑ i, (a i : ℚ) * m i v) = fun v => -∑ i, (b i : ℚ) * m i v)) ∧
      (∀ a : Fin 4 → Fin 44 → ℤ,
        (∀ k, ∑ v, (∑ i, (a k i : ℚ) * m i v) ^ 2 = 126) →
        ∃ k l, k ≠ l ∧ (((fun v => ∑ i, (a k i : ℚ) * m i v) = fun v => ∑ i, (a l i : ℚ) * m i v) ∨
          ((fun v => ∑ i, (a k i : ℚ) * m i v) = fun v => -∑ i, (a l i : ℚ) * m i v))) := by
  obtain ⟨m, heig, hN, hint, heven, hdet⟩ := rannou_det_49 hG
  refine ⟨m, heig, hN, hint, heven, hdet, ?_, ?_, ?_⟩
  · intro x hx hxm hx0
    obtain ⟨z, hz, hzx⟩ := overlattice_dual m hG hN x hx hxm
    have hz0 : z ≠ 0 := by
      intro h0
      apply hx0
      funext v
      rw [hzx v, h0]
      simp
    have h1 := dual_minimum hG hz hz0
    have h2 : ∑ v, x v ^ 2 = ((∑ v, z v ^ 2 : ℤ) : ℚ) := by
      push_cast
      exact Finset.sum_congr rfl fun v _ => by rw [hzx v]
    rw [h2]
    exact_mod_cast h1
  · intro a b ha hb
    have hmem : ∀ c : Fin 44 → ℤ, ∃ z : V → ℤ, IsCongruentEigen G z ∧
        ∀ v, (∑ i, (c i : ℚ) * m i v) = z v := by
      intro c
      refine overlattice_dual m hG hN _ (fun v => ?_) fun j => comb_mem_dual m hint c j
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ i, ∑ w, G.adjMatrix ℚ v w * ((c i : ℚ) * m i w) = (c i : ℚ) * (-4 * m i v) := by
        intro i
        rw [← heig i v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [Finset.sum_congr rfl fun i _ => this i]
      exact Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨z, hz, hzx⟩ := hmem a
    obtain ⟨w, hw, hwx⟩ := hmem b
    have hzn : ∑ v, z v ^ 2 = 126 := by
      have h2 : ((∑ v, z v ^ 2 : ℤ) : ℚ) = 126 := by
        push_cast
        rw [← ha]
        exact Finset.sum_congr rfl fun v _ => by rw [hzx v]
      exact_mod_cast h2
    have hwn : ∑ v, w v ^ 2 = 126 := by
      have h2 : ((∑ v, w v ^ 2 : ℤ) : ℚ) = 126 := by
        push_cast
        rw [← hb]
        exact Finset.sum_congr rfl fun v _ => by rw [hwx v]
      exact_mod_cast h2
    have hzw : (63 : ℤ) ∣ ∑ v, z v * w v := by
      obtain ⟨t, ht⟩ := comb_inner m a (fun v => ∑ i, (b i : ℚ) * m i v)
        fun j => comb_mem_dual m hint b j
      refine ⟨t, ?_⟩
      have h2 : ((∑ v, z v * w v : ℤ) : ℚ) = ((63 * t : ℤ) : ℚ) := by
        push_cast
        rw [← ht]
        exact Finset.sum_congr rfl fun v _ => by rw [hzx v, hwx v]
      exact_mod_cast h2
    rcases lattice_roots_orthogonal hG hz.1 hw.1 hz.2 hw.2 hzn hwn hzw with h | h | h
    · left
      have h2 : ((∑ v, z v * w v : ℤ) : ℚ) = 0 := by rw [h]; simp
      push_cast at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun v _ => by rw [hzx v, hwx v]
    · right; left
      funext v
      rw [hzx v, hwx v, h]
    · right; right
      funext v
      rw [hzx v, hwx v, h, Pi.neg_apply, Int.cast_neg]
  · intro a hnorm
    by_contra hcon
    push Not at hcon
    let x : Fin 4 → V → ℚ := fun k v => ∑ i, (a k i : ℚ) * m i v
    have hxeig : ∀ k v, ∑ w, G.adjMatrix ℚ v w * x k w = -4 * x k v := by
      intro k v
      simp only [x, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ i, ∑ w, G.adjMatrix ℚ v w * ((a k i : ℚ) * m i w) = (a k i : ℚ) * (-4 * m i v) := by
        intro i
        rw [← heig i v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [Finset.sum_congr rfl fun i _ => this i]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hz : ∀ k, ∃ z : V → ℤ, IsCongruentEigen G z ∧ ∀ v, x k v = z v := fun k =>
      overlattice_dual m hG hN (x k) (hxeig k) fun j => by
        obtain ⟨t, ht⟩ := comb_mem_dual m hint (a k) j
        exact ⟨t, ht⟩
    choose z hzc hzx using hz
    apply no_four_lattice_roots hG z (fun k => (hzc k).1) (fun k => (hzc k).2)
    · intro k
      have h1 := hnorm k
      have h2 : ((∑ v, z k v ^ 2 : ℤ) : ℚ) = 126 := by
        push_cast
        rw [← h1]
        exact Finset.sum_congr rfl fun v _ => by rw [← hzx k v]
      exact_mod_cast h2
    · intro k l
      obtain ⟨t, ht⟩ := comb_inner m (a k) (x l) fun j => comb_mem_dual m hint (a l) j
      refine ⟨t, ?_⟩
      have h2 : ((∑ v, z k v * z l v : ℤ) : ℚ) = ((63 * t : ℤ) : ℚ) := by
        push_cast
        rw [← ht]
        exact Finset.sum_congr rfl fun v _ => by rw [← hzx k v, ← hzx l v]
      exact_mod_cast h2
    · intro k l hkl
      obtain ⟨h1, h2⟩ := hcon k l hkl
      constructor
      · intro h0
        apply h1
        funext v
        rw [show (∑ i, (a k i : ℚ) * m i v) = x k v from rfl, hzx k v, h0, ← hzx l v]
      · intro h0
        apply h2
        funext v
        rw [show (∑ i, (a k i : ℚ) * m i v) = x k v from rfl, hzx k v, h0, Pi.neg_apply,
          Int.cast_neg, ← hzx l v]

end Conway99
