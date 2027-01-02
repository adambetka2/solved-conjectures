module

public import Conway99.OddDescent
public import Conway99.SevenRank
public import Conway99.SignedSum
public import Conway99.SignedSpectrum
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix

def signedH (S : Fin 49 → Fin 49 → ℤ) : Matrix (Fin 49) (Fin 49) ℤ :=
  Matrix.of fun a b => (if a = b then 3 else 0) - S a b

noncomputable def signedSevenRank (S : Fin 49 → Fin 49 → ℤ) : ℕ :=
  ((signedH S).map (Int.castRingHom (ZMod 7))).rank

section Signed

variable {S : Fin 49 → Fin 49 → ℤ}

theorem SignedData.signedH_transpose (h : SignedData S) : (signedH S)ᵀ = signedH S := by
  ext a b
  simp only [signedH, transpose_apply, of_apply, h.symm b a]
  by_cases hab : a = b
  · subst hab; rfl
  · simp [hab, Ne.symm hab]

theorem SignedData.signedH_sq (h : SignedData S) : signedH S * signedH S = (7 : ℤ) • signedH S := by
  ext a b
  have h1 := h.quad a b
  simp only [signedH, Matrix.mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
  have h2 : ∀ c, ((if a = c then 3 else 0) - S a c) * ((if c = b then 3 else 0) - S c b) =
      (if a = c then 3 * ((if c = b then 3 else 0) - S c b) else 0) -
        (if c = b then 3 * S a c else 0) + S a c * S c b := by
    intro c
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte] at h1 ⊢
    linarith
  · simp only [hab, ↓reduceIte] at h1 ⊢
    linarith

theorem SignedData.col_parity (h : SignedData S) (b : Fin 49) :
    (2 : ℤ) ∣ ∑ a, S a b - S b b := by
  have h1 := h.sum_sq_row b
  have h2 : ∀ a, S a b = S b a := fun a => h.symm a b
  rw [Finset.sum_congr rfl fun a _ => h2 a]
  have h3 : ∀ a, (2 : ℤ) ∣ S b a - S b a ^ 2 := by
    intro a
    rcases h.entry b a with h4 | h4 | h4 <;> rw [h4] <;> norm_num
  have h4 := Finset.dvd_sum fun a (_ : a ∈ Finset.univ) => h3 a
  rw [Finset.sum_sub_distrib, h1] at h4
  obtain ⟨t, ht⟩ := h4
  exact ⟨t + 6 - S b b, by linarith⟩

theorem SignedData.quad_parity (h : SignedData S) (z : Fin 49 → ℤ) :
    (2 : ℤ) ∣ z ⬝ᵥ (signedH S *ᵥ z) - (fun _ => (1 : ℤ)) ⬝ᵥ (signedH S *ᵥ z) := by
  have hs := h.signedH_transpose
  have hHs : ∀ a b, signedH S a b = signedH S b a := fun a b => by
    have := congrFun (congrFun hs b) a
    simpa using this
  have h1 : (2 : ℤ) ∣ ∑ a, ∑ b, (if a = b then 0 else z a * signedH S a b * z b) := by
    refine two_dvd_sum_symm _ (fun a b => ?_) (fun a => by simp)
    by_cases hab : a = b
    · subst hab; rfl
    · simp only [hab, Ne.symm hab, ↓reduceIte, hHs a b]
      ring
  have h2 : z ⬝ᵥ (signedH S *ᵥ z) =
      ∑ a, ∑ b, (if a = b then 0 else z a * signedH S a b * z b) + ∑ a, signedH S a a * z a ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_eq_add_sum_compl a, Fintype.sum_eq_add_sum_compl a (f := fun b => if a = b then _ else _)]
    simp only [↓reduceIte, zero_add]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun b hb => ?_
      have : a ≠ b := fun e => by simp [e] at hb
      simp only [this, ↓reduceIte]
      ring
    · ring
  have h3 : (fun _ => (1 : ℤ)) ⬝ᵥ (signedH S *ᵥ z) = ∑ b, (∑ a, signedH S a b) * z b := by
    simp only [dotProduct, Matrix.mulVec, one_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h4 : ∀ b, (2 : ℤ) ∣ signedH S b b * z b ^ 2 - (∑ a, signedH S a b) * z b := by
    intro b
    obtain ⟨t, ht⟩ := h.col_parity b
    have h5 : ∑ a, signedH S a b = 3 - ∑ a, S a b := by
      simp [signedH, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    have h6 : signedH S b b = 3 - S b b := by simp [signedH]
    rw [h5, h6]
    obtain ⟨u, hu | hu⟩ := Int.even_or_odd' (z b)
    · rw [hu]
      exact ⟨(3 - S b b) * 2 * u ^ 2 - (3 - ∑ a, S a b) * u, by ring⟩
    · rw [hu]
      refine ⟨(3 - S b b) * (2 * u ^ 2 + u) + t * (2 * u + 1), ?_⟩
      rw [show ∑ a, S a b = 2 * t + S b b by linarith]
      ring
  rw [h2, h3, add_sub_assoc, ← Finset.sum_sub_distrib]
  exact dvd_add h1 (Finset.dvd_sum fun b _ => h4 b)

theorem ones_quad_signedH (S : Fin 49 → Fin 49 → ℤ) :
    (fun _ => (1 : ℤ)) ⬝ᵥ (signedH S *ᵥ fun _ => 1) = 147 - ∑ a, ∑ b, S a b := by
  simp [dotProduct, Matrix.mulVec, signedH, Finset.sum_sub_distrib, Finset.sum_ite_eq]

theorem mul_cancel_of_inj {r : ℕ} {B : Matrix (Fin 49) (Fin r) ℤ}
    (hinj : ∀ v, B *ᵥ v = 0 → v = 0) {M M' : Matrix (Fin r) (Fin r) ℤ} (h : B * M = B * M') :
    M = M' := by
  ext i j
  have h1 : B *ᵥ (fun k => M k j - M' k j) = 0 := by
    funext a
    have := congrFun (congrFun h a) j
    simp only [Matrix.mul_apply] at this
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
    rw [this, sub_self]
  have := congrFun (hinj _ h1) i
  simp only [Pi.zero_apply] at this
  linarith

theorem SignedData.oddSevenData (h : SignedData S) (hs : (∑ a, ∑ b, S a b) % 8 = 1) {r : ℕ}
    (B Xm : Matrix (Fin 49) (Fin r) ℤ) (Ym : Matrix (Fin r) (Fin 49) ℤ)
    (hB : B = signedH S * Xm) (hH : signedH S = B * Ym) (hinj : ∀ v, B *ᵥ v = 0 → v = 0) :
    OddSevenData (Xmᵀ * signedH S * Xm) (Ym * Ymᵀ) (Ym *ᵥ fun _ => 1) ∧
      Bᵀ * B = (7 : ℤ) • (Xmᵀ * signedH S * Xm) := by
  set H := signedH S with hHdef
  set Q := Xmᵀ * H * Xm with hQ
  have hT := h.signedH_transpose
  have hsq := h.signedH_sq
  have hsym : ∀ u v : Fin 49 → ℤ, u ⬝ᵥ (H *ᵥ v) = (H *ᵥ u) ⬝ᵥ v := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, hT]
  have hBB : Bᵀ * B = (7 : ℤ) • Q := by
    rw [hB, Matrix.transpose_mul, hT, hQ]
    calc Xmᵀ * H * (H * Xm) = Xmᵀ * (H * H) * Xm := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hsq, Matrix.mul_smul, Matrix.smul_mul]
  have hHB : H * B = (7 : ℤ) • B := by
    rw [hB, ← Matrix.mul_assoc, hsq, Matrix.smul_mul]
  have hYB : Ym * B = (7 : ℤ) • 1 := by
    apply mul_cancel_of_inj hinj
    rw [← Matrix.mul_assoc, ← hH, hHB, Matrix.mul_smul, Matrix.mul_one]
  have hQR : Q * (Ym * Ymᵀ) = (7 : ℤ) • 1 := by
    have h1 : (7 : ℤ) • (Q * (Ym * Ymᵀ)) = (7 : ℤ) • ((7 : ℤ) • 1) := by
      rw [← Matrix.smul_mul, ← hBB]
      calc Bᵀ * B * (Ym * Ymᵀ) = Bᵀ * (B * Ym) * Ymᵀ := by simp only [Matrix.mul_assoc]
        _ = (H * B)ᵀ * Ymᵀ := by rw [← hH, Matrix.transpose_mul, hT]
        _ = (7 : ℤ) • (Ym * B)ᵀ := by rw [hHB, Matrix.transpose_smul, Matrix.smul_mul,
              Matrix.transpose_mul]
        _ = _ := by rw [hYB, Matrix.transpose_smul, Matrix.transpose_one]
    exact smul_right_injective _ (by norm_num : (7 : ℤ) ≠ 0) h1
  have hQx : ∀ x y : Fin r → ℤ, x ⬝ᵥ (Q *ᵥ y) = (Xm *ᵥ x) ⬝ᵥ (H *ᵥ (Xm *ᵥ y)) := by
    intro x y
    rw [hQ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      Matrix.transpose_transpose]
  have hω : H *ᵥ (Xm *ᵥ (Ym *ᵥ fun _ => 1)) = H *ᵥ fun _ => 1 := by
    rw [mulVec_mulVec, ← hB, mulVec_mulVec, ← hH]
  refine ⟨⟨⟨?_, ?_, hQR⟩, fun x => ?_, ?_⟩, hBB⟩
  · rw [hQ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hT,
      Matrix.mul_assoc]
  · intro v hv
    have h1 : (7 : ℤ) * (v ⬝ᵥ (Q *ᵥ v)) = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← hBB, ← mulVec_mulVec,
        dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_transpose]
    have h2 : B *ᵥ v ≠ 0 := fun h0 => hv (hinj v h0)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h2
    have h3 : 0 < (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
      rw [dotProduct]
      have hi' : (B *ᵥ v) i ≠ 0 := by simpa using hi
      have h4 : 0 < (B *ᵥ v) i * (B *ᵥ v) i := mul_self_pos.mpr hi'
      exact lt_of_lt_of_le h4 (Finset.single_le_sum (fun j _ => mul_self_nonneg ((B *ᵥ v) j))
        (Finset.mem_univ i))
    linarith
  · have e : (Xm *ᵥ (Ym *ᵥ fun _ => 1)) ⬝ᵥ (H *ᵥ (Xm *ᵥ x)) =
        (fun _ => (1 : ℤ)) ⬝ᵥ (H *ᵥ (Xm *ᵥ x)) := by rw [hsym, hω, ← hsym]
    rw [hQx, hQx, e]
    exact h.quad_parity _
  · rw [hQx, hω, hsym, hω, ← hsym, ones_quad_signedH]
    omega

theorem exists_lattice_basis (H : Matrix (Fin 49) (Fin 49) ℤ) :
    ∃ (r : ℕ) (B Xm : Matrix (Fin 49) (Fin r) ℤ) (Ym : Matrix (Fin r) (Fin 49) ℤ),
      B = H * Xm ∧ H = B * Ym ∧ ∀ v, B *ᵥ v = 0 → v = 0 := by
  classical
  set L := LinearMap.range H.mulVecLin
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin 49)) L
  have hx : ∀ i, ∃ x : Fin 49 → ℤ, H *ᵥ x = (b i : Fin 49 → ℤ) := fun i => (b i).2
  choose x hx using hx
  have hmem : ∀ k : Fin 49, H *ᵥ Pi.single k 1 ∈ L := fun k => LinearMap.mem_range_self _ _
  refine ⟨r, Matrix.of fun k i => (b i : Fin 49 → ℤ) k, Matrix.of fun k i => x i k,
    Matrix.of fun i k => b.repr ⟨_, hmem k⟩ i, ?_, ?_, ?_⟩
  · ext k i
    have := congrFun (hx i) k
    rw [Matrix.of_apply, ← this]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · ext a k
    have h1 := congrArg (fun v : L => (v : Fin 49 → ℤ) a) (b.sum_repr ⟨_, hmem k⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    have h2 : H a k = (H *ᵥ Pi.single k 1) a := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h2, ← h1, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  · intro v hv
    have h1 : ∑ i, v i • b i = 0 := by
      ext a
      have := congrFun hv a
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    funext i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent v h1 i

theorem SignedData.rank_signedH (h : SignedData S) :
    ((signedH S).map (Int.castRingHom ℚ)).rank = 22 := by
  have hker : LinearMap.ker ((signedH S).map (Int.castRingHom ℚ)).mulVecLin =
      Module.End.eigenspace (signedRat S).mulVecLin 3 := by
    ext x
    rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply]
    have h1 : (signedH S).map (Int.castRingHom ℚ) *ᵥ x = (3 : ℚ) • x - signedRat S *ᵥ x := by
      funext a
      simp only [signedH, signedRat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp [sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq]
    rw [h1, sub_eq_zero, eq_comm]
  have h1 := LinearMap.finrank_range_add_finrank_ker ((signedH S).map (Int.castRingHom ℚ)).mulVecLin
  rw [hker, h.finrank_eigenspace.1, Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin] at h1
  omega

theorem rank_sandwich {F : Type*} [Field F] (f : ℤ →+* F) {r : ℕ}
    (H : Matrix (Fin 49) (Fin 49) ℤ) (Xm : Matrix (Fin 49) (Fin r) ℤ) (Ym : Matrix (Fin r) (Fin 49) ℤ)
    (hH : H = Ymᵀ * (Xmᵀ * H * Xm) * Ym) :
    ((Xmᵀ * H * Xm).map f).rank = (H.map f).rank := by
  apply le_antisymm
  · rw [Matrix.map_mul, Matrix.map_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [hH]
    rw [Matrix.map_mul, Matrix.map_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem SignedData.lattice (h : SignedData S) (hs : (∑ a, ∑ b, S a b) % 8 = 1) :
    ∃ (B : Matrix (Fin 49) (Fin 22) ℤ) (Q : Matrix (Fin 22) (Fin 22) ℤ),
      (∃ Xm, B = signedH S * Xm) ∧ (∃ Ym, signedH S = B * Ym) ∧ (∀ v, B *ᵥ v = 0 → v = 0) ∧
      Bᵀ * B = (7 : ℤ) • Q ∧ Q.det = 7 ^ (22 - signedSevenRank S) ∧
      Even (signedSevenRank S) ∧ signedSevenRank S ≤ 20 ∧
      (∀ (Q₁ : Matrix (Fin 22) (Fin 22) ℤ) (K : Matrix (Fin 22) (Fin 22) ℚ)
        (Kinv : Matrix (Fin 22) (Fin 22) ℤ), toRat Q₁ = Kᵀ * toRat Q * K →
          K * toRat Kinv = 1 → Q₁.det.natAbs ≠ 1) ∧
      ∃ (Q₁ R₁ : Matrix (Fin 22) (Fin 22) ℤ) (K : Matrix (Fin 22) (Fin 22) ℚ)
        (Kinv : Matrix (Fin 22) (Fin 22) ℤ), toRat Q₁ = Kᵀ * toRat Q * K ∧ K * toRat Kinv = 1 ∧
        Q₁ * R₁ = (7 : ℤ) • 1 ∧ Q₁.det = 49 ∧
        ∀ y, (7 : ℤ) ∣ y ⬝ᵥ (R₁ *ᵥ y) → ∀ j, (7 : ℤ) ∣ (R₁ *ᵥ y) j := by
  obtain ⟨r, B, Xm, Ym, hB, hH, hinj⟩ := exists_lattice_basis (signedH S)
  obtain ⟨hodd, hBB⟩ := h.oddSevenData hs B Xm Ym hB hH hinj
  have hT := h.signedH_transpose
  have hsand : signedH S = Ymᵀ * (Xmᵀ * signedH S * Xm) * Ym := by
    have h1 : signedH S = signedH S * Xm * Ym := by rw [← hB, ← hH]
    have h2 : signedH S = Ymᵀ * Xmᵀ * signedH S := by
      conv_lhs => rw [← hT, h1]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hT, Matrix.mul_assoc]
    calc signedH S = Ymᵀ * Xmᵀ * (signedH S * Xm * Ym) := by rw [← h1, ← h2]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hr : r = 22 := by
    have h1 := rank_sandwich (Int.castRingHom ℚ) _ Xm Ym hsand
    rw [h.rank_signedH] at h1
    have h2 : ((Xmᵀ * signedH S * Xm).map (Int.castRingHom ℚ)).rank = r := by
      rw [Matrix.rank_of_isUnit _ ?_, Fintype.card_fin]
      rw [Matrix.isUnit_iff_isUnit_det, map_det_int, isUnit_iff_ne_zero]
      exact_mod_cast hodd.form.det_ne
    omega
  subst hr
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hg := rank_sandwich (Int.castRingHom (ZMod 7)) _ Xm Ym hsand
  have hdet := hodd.form.natAbs_det
  rw [hg] at hdet
  have hpos := (hodd.det_cases (by norm_num)).1
  have hdet' : (Xmᵀ * signedH S * Xm).det = 7 ^ (22 - signedSevenRank S) := by
    have := Int.natAbs_of_nonneg hpos.le
    rw [← this, hdet]
    push_cast
    rfl
  obtain ⟨he, h2, Q₁, R₁, K, Kinv, ω₁, h₁, hQ₁, hK, h49⟩ := hodd.descent (by norm_num) _ hdet'
  have hle : signedSevenRank S ≤ 22 := by
    rw [signedSevenRank, ← hg]
    exact Matrix.rank_le_width _
  refine ⟨B, _, ⟨Xm, hB⟩, ⟨Ym, hH⟩, hinj, hBB, hdet', ?_, by omega,
    fun Q₂ K₂ Kinv₂ hQ₂ hK₂ => hodd.no_unimodular (by norm_num) Q₂ K₂ Kinv₂ hQ₂ hK₂,
    Q₁, R₁, K, Kinv, hQ₁, hK, h₁.form.mul, h49, h₁.anisotropic (by norm_num) h49⟩
  obtain ⟨t, ht⟩ := he
  exact ⟨11 - t, by omega⟩

end Signed

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem exists_signedData_mod_eight (hG : IsConway99 G) (σ : SimpleGraph.Aut G)
    (hord : orderOf σ = 2) :
    ∃ S : Fin 49 → Fin 49 → ℤ, SignedData S ∧ (∑ a, ∑ b, S a b) % 8 = 1 := by
  obtain ⟨P, X, r, h⟩ := exists_involutionData hG σ hord
  exact ⟨_, h.signedData, h.signed_sum_mod⟩

end Graph

end Conway99
