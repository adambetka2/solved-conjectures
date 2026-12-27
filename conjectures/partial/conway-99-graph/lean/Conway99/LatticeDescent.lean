module

public import Conway99.LatticeGauss
public import Conway99.SevenIsotropic
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix

variable {n : ℕ}

structure SevenData (Q R : Matrix (Fin n) (Fin n) ℤ) : Prop where
  even : IsEvenForm Q
  pd : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v)
  mul : Q * R = (7 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

theorem SevenData.symm_R {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenData Q R) : Rᵀ = R := by
  have h1 : (toRat Q)⁻¹ * toRat Q = 1 := inv_mul_toRat h.even.2.1
  have h2 : toRat Q * toRat R = (7 : ℚ) • 1 := by
    rw [← toRat_mul, h.mul]
    ext i j
    simp only [toRat, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, eq_intCast]
    split_ifs <;> norm_num
  have h3 : toRat R = (7 : ℚ) • (toRat Q)⁻¹ := by
    calc toRat R = (toRat Q)⁻¹ * (toRat Q * toRat R) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = _ := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
  have h4 : toRat Rᵀ = toRat R := by
    rw [toRat_transpose, h3, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, ← toRat_transpose,
      h.even.1]
  ext i j
  have := congrFun (congrFun h4 i) j
  simpa [toRat] using this

theorem SevenData.R_mul {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenData Q R) :
    R * Q = (7 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have h1 := congrArg Matrix.transpose h.mul
  rw [Matrix.transpose_mul, h.symm_R, h.even.1, Matrix.transpose_smul, Matrix.transpose_one] at h1
  exact h1

def extK (j : Fin n) (w : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun a b => if b = j then (w a : ℚ) / 7 else if a = b then 1 else 0

def extKinv (j : Fin n) (w : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun a b => if b = j then (if a = j then 7 else -w a) else if a = b then 1 else 0

theorem extK_mul_inv (j : Fin n) (w : Fin n → ℤ) (hw : w j = 1) :
    extK j w * toRat (extKinv j w) = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_eq_add_sum_compl j]
  simp only [extK, extKinv, toRat, Matrix.of_apply, Matrix.map_apply, eq_intCast]
  by_cases hb : b = j
  · subst hb
    simp only [↓reduceIte]
    have h1 : ∀ c ∈ ({b}ᶜ : Finset (Fin n)),
        ((if c = b then (w a : ℚ) / 7 else if a = c then 1 else 0) *
          ((if c = b then (7 : ℤ) else -w c : ℤ) : ℚ)) = if a = c then -(w c : ℚ) else 0 := by
      intro c hc
      have hcb : c ≠ b := by simpa using hc
      simp only [hcb, ↓reduceIte]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
    by_cases hab : a = b
    · subst hab
      simp [hw]
    · have : a ∈ ({b}ᶜ : Finset (Fin n)) := by simpa using hab
      simp only [this, ↓reduceIte, hab]
      push_cast
      field_simp
      ring
  · simp only [hb, ↓reduceIte]
    have h1 : ∀ c ∈ ({j}ᶜ : Finset (Fin n)),
        ((if c = j then (w a : ℚ) / 7 else if a = c then 1 else 0) *
          ((if c = b then 1 else 0 : ℤ) : ℚ)) = if a = c then (if c = b then 1 else 0) else 0 := by
      intro c hc
      have hcj : c ≠ j := by simpa using hc
      simp only [hcj, ↓reduceIte]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
    have hbj : (j : Fin n) ≠ b := Ne.symm hb
    simp only [hbj, ↓reduceIte, Int.cast_zero, mul_zero, zero_add]
    by_cases hab : a = b
    · subst hab
      have : a ∈ ({j}ᶜ : Finset (Fin n)) := by simpa using hb
      simp [this]
    · split_ifs <;> simp_all

theorem toRat_apply (M : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n) : toRat M a b = M a b := rfl

theorem det_one_updateCol (j : Fin n) (c : Fin n → ℚ) :
    ((1 : Matrix (Fin n) (Fin n) ℚ).updateCol j c).det = c j := by
  have h := Matrix.det_updateCol_sum (1 : Matrix (Fin n) (Fin n) ℚ) j c
  rw [Matrix.det_one, smul_eq_mul, mul_one] at h
  rw [← h]
  congr 1
  ext a b
  simp [Matrix.updateCol_apply, Matrix.one_apply]

theorem extK_eq (j : Fin n) (w : Fin n → ℤ) :
    extK j w = (1 : Matrix (Fin n) (Fin n) ℚ).updateCol j fun a => (w a : ℚ) / 7 := by
  ext a b
  simp only [extK, Matrix.of_apply, Matrix.updateCol_apply, Matrix.one_apply]

theorem det_extK (j : Fin n) (w : Fin n → ℤ) (hw : w j = 1) : (extK j w).det = 1 / 7 := by
  rw [extK_eq, det_one_updateCol, hw]
  norm_num

theorem pd_rat {Q : Matrix (Fin n) (Fin n) ℤ} (hpd : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v))
    (x : Fin n → ℚ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (toRat Q *ᵥ x) := by
  classical
  set D : ℕ := ∏ i, (x i).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (x i).den_pos
  have hint : ∀ i, ∃ z : ℤ, (D : ℚ) * x i = z := by
    intro i
    obtain ⟨z, hz⟩ := exists_int_mul (x i)
    obtain ⟨t, ht⟩ : (x i).den ∣ D := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    refine ⟨t * z, ?_⟩
    rw [ht]
    push_cast
    rw [← hz]
    ring
  choose v hv using hint
  have hv0 : v ≠ 0 := by
    intro h0
    apply hx
    funext i
    have := hv i
    rw [h0, Pi.zero_apply, Int.cast_zero] at this
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    simpa [hD0] using this
  have h1 := hpd v hv0
  have h2 : ((v ⬝ᵥ (Q *ᵥ v) : ℤ) : ℚ) = (D : ℚ) ^ 2 * (x ⬝ᵥ (toRat Q *ᵥ x)) := by
    have h3 : ratVec v = (D : ℚ) • x := by
      funext i
      simp [ratVec, ← hv i]
    have h4 : ((v ⬝ᵥ (Q *ᵥ v) : ℤ) : ℚ) = ratVec v ⬝ᵥ (toRat Q *ᵥ ratVec v) := by
      rw [← ratVec_mulVec]
      simp [ratVec, dotProduct]
    rw [h4, h3, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h5 : (0 : ℚ) < ((v ⬝ᵥ (Q *ᵥ v) : ℤ) : ℚ) := by exact_mod_cast h1
  rw [h2] at h5
  have h6 : (0 : ℚ) < (D : ℚ) ^ 2 := by positivity
  exact pos_of_mul_pos_right h5 h6.le

theorem exists_inverse_mod_seven {a : ℤ} (ha : ¬ (7 : ℤ) ∣ a) :
    ∃ u t : ℤ, u * a = 1 + 7 * t := by
  have h1 : (a : ZMod 7) ≠ 0 := by
    intro h
    exact ha (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp h)
  have h2 : (a : ZMod 7) ^ 6 = 1 :=
    (by decide : ∀ x : ZMod 7, x ≠ 0 → x ^ 6 = 1) _ h1
  have h3 : (7 : ℤ) ∣ a ^ 5 * a - 1 := by
    have h4 : ((a ^ 5 * a - 1 : ℤ) : ZMod 7) = 0 := by
      push_cast
      rw [← pow_succ, h2, sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h4
  refine ⟨a ^ 5, (a ^ 5 * a - 1) / 7, ?_⟩
  rw [Int.mul_ediv_cancel' h3]
  ring

structure SevenForm (Q R : Matrix (Fin n) (Fin n) ℤ) : Prop where
  symm : Qᵀ = Q
  pd : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v)
  mul : Q * R = (7 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

theorem SevenForm.det_mul {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenForm Q R) :
    Q.det * R.det = 7 ^ n := by
  rw [← Matrix.det_mul, h.mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

theorem SevenForm.det_ne {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenForm Q R) : Q.det ≠ 0 := by
  intro h0
  have := h.det_mul
  rw [h0, zero_mul] at this
  exact (pow_ne_zero n (by norm_num : (7 : ℤ) ≠ 0)) this.symm

theorem SevenData.sevenForm {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenData Q R) :
    SevenForm Q R :=
  ⟨h.even.1, h.pd, h.mul⟩

theorem SevenForm.symm_R {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenForm Q R) : Rᵀ = R := by
  have h1 : (toRat Q)⁻¹ * toRat Q = 1 := inv_mul_toRat h.det_ne
  have h2 : toRat Q * toRat R = (7 : ℚ) • 1 := by
    rw [← toRat_mul, h.mul]
    ext i j
    simp only [toRat, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, eq_intCast]
    split_ifs <;> norm_num
  have h3 : toRat R = (7 : ℚ) • (toRat Q)⁻¹ := by
    calc toRat R = (toRat Q)⁻¹ * (toRat Q * toRat R) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = _ := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
  have h4 : toRat Rᵀ = toRat R := by
    rw [toRat_transpose, h3, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, ← toRat_transpose,
      h.symm]
  ext i j
  have := congrFun (congrFun h4 i) j
  simpa [toRat] using this

theorem SevenForm.R_mul {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenForm Q R) :
    R * Q = (7 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have h1 := congrArg Matrix.transpose h.mul
  rw [Matrix.transpose_mul, h.symm_R, h.symm, Matrix.transpose_smul, Matrix.transpose_one] at h1
  exact h1

theorem form_descent_step {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenForm Q R) (y : Fin n → ℤ)
    (hy : (7 : ℤ) ∣ y ⬝ᵥ (R *ᵥ y)) (j : Fin n) (hj : ¬ (7 : ℤ) ∣ (R *ᵥ y) j) :
    ∃ (Q₁ R₁ : Matrix (Fin n) (Fin n) ℤ) (K : Matrix (Fin n) (Fin n) ℚ)
      (Kinv : Matrix (Fin n) (Fin n) ℤ), SevenForm Q₁ R₁ ∧
      toRat Q₁ = Kᵀ * toRat Q * K ∧ K * toRat Kinv = 1 ∧ Q.det = 49 * Q₁.det ∧
      ∃ K₇ : Matrix (Fin n) (Fin n) ℤ, toRat K₇ = (7 : ℚ) • K := by
  classical
  obtain ⟨u, t, hut⟩ := exists_inverse_mod_seven hj
  obtain ⟨s, hs⟩ := hy
  set w : Fin n → ℤ := u • (R *ᵥ y) - Pi.single j (7 * t) with hwdef
  have hw : w j = 1 := by
    simp only [hwdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    linarith
  set K := extK j w with hK
  set Kinv := extKinv j w with hKinv
  have hKK : K * toRat Kinv = 1 := extK_mul_inv j w hw
  have hKK' : toRat Kinv * K = 1 := mul_eq_one_comm.mp hKK
  have hQw : Q *ᵥ w = 7 • (u • y - t • (fun a => Q a j)) := by
    rw [hwdef, mulVec_sub, mulVec_smul, mulVec_mulVec, h.mul, smul_mulVec, one_mulVec]
    funext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hwQw : w ⬝ᵥ (Q *ᵥ w) = 49 * (u ^ 2 * s - 2 * t * u * y j + t ^ 2 * Q j j) := by
    rw [hQw]
    have hRsym := h.symm_R
    have h1 : (R *ᵥ y) ⬝ᵥ y = y ⬝ᵥ (R *ᵥ y) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hRsym]
    have h2 : (R *ᵥ y) ⬝ᵥ (fun a => Q a j) = 7 * y j := by
      have hc : (fun a => Q a j) = Q *ᵥ Pi.single j 1 := by
        funext a
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hc, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hRsym, mulVec_mulVec,
        h.R_mul, smul_mulVec, one_mulVec]
      simp [dotProduct, Pi.single_apply]
    rw [hwdef]
    simp only [dotProduct_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub, smul_eq_mul]
    rw [h1, hs, h2]
    simp only [dotProduct, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  set Q₁ : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b =>
    if a = j ∧ b = j then u ^ 2 * s - 2 * t * u * y j + t ^ 2 * Q j j
    else if b = j then u * y a - t * Q a j
    else if a = j then u * y b - t * Q j b
    else Q a b with hQ₁
  have hcol : ∀ b, (fun c => K c b) = if b = j then (fun c => (w c : ℚ) / 7) else ratVec (Pi.single b 1) := by
    intro b
    funext c
    simp only [hK, extK, Matrix.of_apply]
    split_ifs with h1 h2 <;> simp [ratVec, Pi.single_apply, *]
  have hentry : ∀ a b, (Kᵀ * toRat Q * K) a b = (fun c => K c a) ⬝ᵥ (toRat Q *ᵥ fun c => K c b) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have hQ₁eq : toRat Q₁ = Kᵀ * toRat Q * K := by
    ext a b
    rw [hentry]
    have hQs : ∀ c d, Q c d = Q d c := fun c d => by
      have := congrFun (congrFun h.symm d) c
      simpa [Matrix.transpose_apply] using this
    have hratw : (fun c => (w c : ℚ) / 7) = (1 / 7 : ℚ) • ratVec w := by
      funext c
      simp [ratVec]
      ring
    have hsingle : ∀ b, toRat Q *ᵥ ratVec (Pi.single b 1) = fun c => (Q c b : ℚ) := by
      intro b
      rw [← ratVec_mulVec]
      funext c
      simp [ratVec, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hQwr : toRat Q *ᵥ ratVec w = fun c => 7 * ((u : ℚ) * (y c : ℚ) - (t : ℚ) * (Q c j : ℚ)) := by
      rw [← ratVec_mulVec, hQw]
      funext c
      simp only [ratVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      norm_cast
    rw [toRat_apply]
    simp only [hQ₁, Matrix.of_apply]
    rw [hcol a, hcol b]
    by_cases ha : a = j <;> by_cases hb : b = j
    · rw [ha, hb]
      simp only [and_self, ↓reduceIte]
      rw [hratw, mulVec_smul, smul_dotProduct, dotProduct_smul, hQwr]
      have h1 : ratVec w ⬝ᵥ (fun c => 7 * ((u : ℚ) * (y c : ℚ) - (t : ℚ) * (Q c j : ℚ))) =
          (((w ⬝ᵥ (Q *ᵥ w)) : ℤ) : ℚ) := by
        rw [← hQwr, ← ratVec_mulVec]
        simp [ratVec, dotProduct]
      rw [h1, hwQw]
      simp only [smul_eq_mul]
      push_cast
      ring
    · rw [ha]
      simp only [hb, and_false, ↓reduceIte]
      rw [hsingle, hratw, smul_dotProduct]
      have h3 : ratVec w ⬝ᵥ (fun c => (Q c b : ℚ)) = (toRat Q *ᵥ ratVec w) b := by
        simp only [dotProduct, ratVec, Matrix.mulVec, toRat_apply]
        exact Finset.sum_congr rfl fun c _ => by rw [hQs c b]; ring
      rw [h3, hQwr, hQs j b]
      simp only [smul_eq_mul]
      push_cast
      ring
    · rw [hb]
      simp only [ha, ↓reduceIte, false_and]
      rw [hratw, mulVec_smul, dotProduct_smul, hQwr]
      simp only [dotProduct, ratVec, Pi.single_apply, smul_eq_mul]
      push_cast
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · simp only [ha, hb, and_false, ↓reduceIte]
      rw [hsingle]
      simp [ratVec, dotProduct, Pi.single_apply]
  have hdetK : K.det = 1 / 7 := det_extK j w hw
  have hdet : Q.det = 49 * Q₁.det := by
    have h1 : (toRat Q₁).det = (toRat Q).det / 49 := by
      rw [hQ₁eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetK]
      ring
    have h2 : ∀ M : Matrix (Fin n) (Fin n) ℤ, (toRat M).det = ((M.det : ℤ) : ℚ) := by
      intro M
      rw [toRat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [h2, h2] at h1
    have h3 : ((Q.det : ℤ) : ℚ) = 49 * ((Q₁.det : ℤ) : ℚ) := by rw [h1]; ring
    exact_mod_cast h3
  set R₁ := Kinv * R * Kinvᵀ with hR₁
  refine ⟨Q₁, R₁, K, Kinv, ⟨?_, ?_, ?_⟩, hQ₁eq, hKK, hdet, ?_⟩
  · ext a b
    simp only [hQ₁, Matrix.transpose_apply, Matrix.of_apply]
    have hQs : Q a b = Q b a := by
      have := congrFun (congrFun h.symm b) a
      simpa [Matrix.transpose_apply] using this
    have hQsym : ∀ c d, Q c d = Q d c := fun c d => by
      have := congrFun (congrFun h.symm d) c
      simpa [Matrix.transpose_apply] using this
    by_cases ha : a = j <;> by_cases hb : b = j <;> simp [ha, hb, hQs] <;>
      exact Or.inl (hQsym _ _)
  · intro v hv
    have hKv : K *ᵥ ratVec v ≠ 0 := by
      intro h0
      apply hv
      have h1 : toRat Kinv *ᵥ (K *ᵥ ratVec v) = ratVec v := by
        rw [mulVec_mulVec, hKK', one_mulVec]
      rw [h0, mulVec_zero] at h1
      funext i
      have := congrFun h1 i
      simp [ratVec] at this
      exact_mod_cast this.symm
    have h1 := pd_rat h.pd _ hKv
    have h2 : ((v ⬝ᵥ (Q₁ *ᵥ v) : ℤ) : ℚ) = (K *ᵥ ratVec v) ⬝ᵥ (toRat Q *ᵥ (K *ᵥ ratVec v)) := by
      have h3 : ((v ⬝ᵥ (Q₁ *ᵥ v) : ℤ) : ℚ) = ratVec v ⬝ᵥ (toRat Q₁ *ᵥ ratVec v) := by
        rw [← ratVec_mulVec]
        simp [ratVec, dotProduct]
      rw [h3, hQ₁eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        Matrix.transpose_transpose]
    have h4 : (0 : ℚ) < ((v ⬝ᵥ (Q₁ *ᵥ v) : ℤ) : ℚ) := by rw [h2]; exact h1
    exact_mod_cast h4
  · have h1 : toRat (Q₁ * R₁) = toRat ((7 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
      rw [toRat_mul, hQ₁eq, hR₁, toRat_mul, toRat_mul, toRat_transpose]
      have h2 : toRat Q * toRat R = (7 : ℚ) • 1 := by
        rw [← toRat_mul, h.mul]
        ext i j
        simp only [toRat, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, eq_intCast]
        split_ifs <;> norm_num
      have h3 : Kᵀ * (toRat Kinv)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hKK', Matrix.transpose_one]
      calc Kᵀ * toRat Q * K * (toRat Kinv * toRat R * (toRat Kinv)ᵀ)
          = Kᵀ * toRat Q * (K * toRat Kinv) * toRat R * (toRat Kinv)ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Kᵀ * (toRat Q * toRat R) * (toRat Kinv)ᵀ := by
            rw [hKK, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (7 : ℚ) • (Kᵀ * (toRat Kinv)ᵀ) := by
            rw [h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = toRat ((7 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
            rw [h3]
            ext i j
            simp only [toRat, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, eq_intCast]
            split_ifs <;> norm_num
    ext i j
    have := congrFun (congrFun h1 i) j
    simp only [toRat, Matrix.map_apply, eq_intCast] at this
    exact_mod_cast this
  · refine ⟨Matrix.of fun a b => if b = j then w a else if a = b then 7 else 0, ?_⟩
    ext a b
    simp only [toRat, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, hK, extK, smul_eq_mul]
    split_ifs <;> simp
    ring

theorem descent_step {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenData Q R) (y : Fin n → ℤ)
    (hy : (14 : ℤ) ∣ y ⬝ᵥ (R *ᵥ y)) (j : Fin n) (hj : ¬ (7 : ℤ) ∣ (R *ᵥ y) j) :
    ∃ (Q₁ R₁ : Matrix (Fin n) (Fin n) ℤ) (K : Matrix (Fin n) (Fin n) ℚ)
      (Kinv : Matrix (Fin n) (Fin n) ℤ), SevenData Q₁ R₁ ∧
      toRat Q₁ = Kᵀ * toRat Q * K ∧ K * toRat Kinv = 1 ∧ Q.det = 49 * Q₁.det := by
  obtain ⟨Q₁, R₁, K, Kinv, h₁, hQ₁, hK, hdet, K₇, hK₇⟩ :=
    form_descent_step h.sevenForm y (dvd_trans ⟨2, by norm_num⟩ hy) j hj
  have h49 : ∀ a b, 49 * Q₁ a b = (K₇ᵀ * Q * K₇) a b := by
    have h1 : toRat (K₇ᵀ * Q * K₇) = (49 : ℚ) • toRat Q₁ := by
      rw [toRat_mul, toRat_mul, toRat_transpose, hK₇, Matrix.transpose_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← hQ₁]
      norm_num
    intro a b
    have := congrFun (congrFun h1 a) b
    simp only [toRat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast] at this
    exact_mod_cast this.symm
  refine ⟨Q₁, R₁, K, Kinv, ⟨⟨h₁.symm, h₁.det_ne, fun i => ?_⟩, h₁.pd, h₁.mul⟩, hQ₁, hK, hdet⟩
  have h2 := even_quad h.even.1 h.even.2.2 (K₇ *ᵥ Pi.single i 1)
  have h3 : (K₇ *ᵥ Pi.single i 1) ⬝ᵥ (Q *ᵥ (K₇ *ᵥ Pi.single i 1)) = 49 * Q₁ i i := by
    rw [h49 i i]
    have e : (Pi.single i 1 : Fin n → ℤ) ⬝ᵥ ((K₇ᵀ * Q * K₇) *ᵥ Pi.single i 1) =
        (K₇ᵀ * Q * K₇) i i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (Pi.single i 1) K₇ᵀ,
      vecMul_transpose]
  rw [h3] at h2
  have h4 : IsCoprime (2 : ℤ) 49 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  exact h4.dvd_of_dvd_mul_left h2

theorem SevenData.two_dvd {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenData Q R) (y : Fin n → ℤ) :
    (2 : ℤ) ∣ y ⬝ᵥ (R *ᵥ y) := by
  have h1 := even_quad h.even.1 h.even.2.2 (R *ᵥ y)
  have h2 : (R *ᵥ y) ⬝ᵥ (Q *ᵥ (R *ᵥ y)) = 7 * (y ⬝ᵥ (R *ᵥ y)) := by
    rw [mulVec_mulVec, h.mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm]
  rw [h2] at h1
  have h3 : IsCoprime (2 : ℤ) 7 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  exact h3.dvd_of_dvd_mul_left h1

def castVec (y : Fin n → ℤ) : Fin n → ZMod 7 := fun i => (y i : ZMod 7)

theorem form_isotropic_vector {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenForm Q R)
    (hdet : 343 ≤ Q.det) : ∃ y : Fin n → ℤ, (7 : ℤ) ∣ y ⬝ᵥ (R *ᵥ y) ∧
      ∃ j, ¬ (7 : ℤ) ∣ (R *ᵥ y) j := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let φ : ZMod 7 →+* ZMod 7 := RingHom.id _
  let Rb : (Fin n → ZMod 7) →ₗ[ZMod 7] (Fin n → ZMod 7) := (R.map (Int.castRingHom (ZMod 7))).mulVecLin
  have hRb : ∀ y : Fin n → ℤ, Rb (castVec y) = castVec (R *ᵥ y) := by
    intro y
    funext i
    simp only [Rb, castVec, Matrix.mulVecLin_apply]
    rw [show ((R *ᵥ y) i : ZMod 7) = (Int.castRingHom (ZMod 7)) ((R *ᵥ y) i) from rfl,
      RingHom.map_mulVec]
    rfl
  let W := LinearMap.range Rb
  have hfin := finite_DQ h.det_ne
  let cv : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ZMod 7) :=
    ((Int.castAddHom (ZMod 7)).compLeft (Fin n)).toIntLinearMap
  have hcv : ∀ y, cv y = castVec y := fun y => rfl
  have hlift : lat Q ≤ LinearMap.ker ((Rb.restrictScalars ℤ).comp cv) := by
    rintro _ ⟨m, rfl⟩
    rw [LinearMap.mem_ker]
    change Rb (castVec (Q *ᵥ m)) = 0
    rw [hRb, mulVec_mulVec, h.R_mul, smul_mulVec, one_mulVec]
    funext i
    simp only [castVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    push_cast
    rw [show (7 : ZMod 7) = 0 from rfl, zero_mul]
  let ψ := (lat Q).liftQ _ hlift
  have hψ : ∀ y, ψ (Submodule.Quotient.mk y) = castVec (R *ᵥ y) := by
    intro y
    change Rb (castVec y) = _
    exact hRb y
  have hψinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, hψ] at hx
    have h7 : ∀ i, (7 : ℤ) ∣ (R *ᵥ y) i := by
      intro i
      have := congrFun hx i
      simp only [castVec, Pi.zero_apply] at this
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp this
    choose m hm using h7
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨m, ?_⟩
    change Q *ᵥ m = y
    have h8 : R *ᵥ y = (7 : ℤ) • m := by funext i; rw [hm i]; simp
    have h9 : Q *ᵥ (R *ᵥ y) = (7 : ℤ) • y := by
      rw [mulVec_mulVec, h.mul, smul_mulVec, one_mulVec]
    rw [h8, mulVec_smul] at h9
    funext i
    have := congrFun h9 i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hrange : ∀ x, ψ x ∈ W := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hψ, ← hRb]
    exact LinearMap.mem_range_self Rb _
  have hcard : Q.det.natAbs ≤ Nat.card W := by
    rw [← card_DQ h.det_ne]
    exact Nat.card_le_card_of_injective (fun x => (⟨ψ x, hrange x⟩ : W))
      fun a b hab => hψinj (congrArg Subtype.val hab)
  have hW := Module.natCard_eq_pow_finrank (K := ZMod 7) (V := W)
  rw [Nat.card_zmod] at hW
  have hr : 3 ≤ Module.finrank (ZMod 7) W := by
    by_contra hcon
    push Not at hcon
    have h1 : 7 ^ Module.finrank (ZMod 7) W ≤ 7 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (343 : ℕ) ≤ Q.det.natAbs := by omega
    omega
  let b := Module.finBasis (ZMod 7) W
  let e : Fin 3 → Fin (Module.finrank (ZMod 7) W) := fun k => ⟨k, by omega⟩
  have he : Function.Injective e := fun a a' h => Fin.ext (by simpa [e] using congrArg Fin.val h)
  have hind : LinearIndependent (ZMod 7) fun k => (b (e k) : Fin n → ZMod 7) :=
    (b.linearIndependent.comp e he).map' W.subtype (Submodule.ker_subtype W)
  have hz : ∀ k, ∃ z : Fin n → ZMod 7, Rb z = b (e k) := fun k => (b (e k)).2
  choose z hz using hz
  let yk : Fin 3 → Fin n → ℤ := fun k i => ((z k i).val : ℤ)
  have hyk : ∀ k, castVec (yk k) = z k := by
    intro k
    funext i
    simp [castVec, yk]
  have hRyk : ∀ k, castVec (R *ᵥ yk k) = b (e k) := by
    intro k
    rw [← hRb, hyk, hz]
  let B : Fin 3 → Fin 3 → ℤ := fun k l => yk k ⬝ᵥ (R *ᵥ yk l)
  obtain ⟨a, ha0, ha⟩ := exists_isotropic_three fun k l => (B k l : ZMod 7)
  let y : Fin n → ℤ := ∑ k, ((a k).val : ℤ) • yk k
  have hyRy : y ⬝ᵥ (R *ᵥ y) = ∑ k, ∑ l, ((a k).val : ℤ) * ((a l).val : ℤ) * B k l := by
    simp only [y, B, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    have hsymR : ∀ u v : Fin n → ℤ, u ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (R *ᵥ u) := by
      intro u v
      rw [dotProduct_mulVec, ← mulVec_transpose, h.symm_R, dotProduct_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsymR (yk l)]
    ring
  refine ⟨y, ?_, ?_⟩
  · have h7 : (7 : ℤ) ∣ y ⬝ᵥ (R *ᵥ y) := by
      rw [hyRy]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      push_cast
      rw [← ha]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
      ring
    exact h7
  · by_contra hcon
    push Not at hcon
    have h1 : castVec (R *ᵥ y) = 0 := by
      funext i
      simp only [castVec, Pi.zero_apply]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (by exact_mod_cast hcon i)
    have h2 : castVec (R *ᵥ y) = ∑ k, a k • (b (e k) : Fin n → ZMod 7) := by
      rw [← hRb]
      have h3 : castVec y = ∑ k, a k • z k := by
        funext i
        simp only [castVec, y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hyk k]
        simp [castVec]
      rw [h3, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hz]
    rw [h1] at h2
    have h3 := (Fintype.linearIndependent_iff.mp hind) a h2.symm
    exact ha0 (funext h3)

theorem exists_isotropic_vector {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenData Q R)
    (hdet : 343 ≤ Q.det) : ∃ y : Fin n → ℤ, (14 : ℤ) ∣ y ⬝ᵥ (R *ᵥ y) ∧
      ∃ j, ¬ (7 : ℤ) ∣ (R *ᵥ y) j := by
  obtain ⟨y, h7, hj⟩ := form_isotropic_vector h.sevenForm hdet
  have h3 : IsCoprime (2 : ℤ) 7 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  have := h3.mul_dvd (h.two_dvd y) h7
  norm_num at this
  exact ⟨y, this, hj⟩

open Complex in
noncomputable def sevenRoot (j : ℤ) : ℂ := cexp (2 * Real.pi * I * (j : ℂ) / 7)

open Complex in
theorem sevenRoot_add (j t : ℤ) : sevenRoot (j + 7 * t) = sevenRoot j := by
  unfold sevenRoot
  rw [show 2 * ↑Real.pi * I * ((j + 7 * t : ℤ) : ℂ) / 7 =
    2 * ↑Real.pi * I * (j : ℂ) / 7 + 2 * ↑Real.pi * I * (t : ℂ) by push_cast; ring,
    Complex.exp_add, exp_two_pi_I_int, mul_one]

theorem sevenRoot_emod (j : ℤ) : sevenRoot j = sevenRoot (j % 7) := by
  conv_lhs => rw [← Int.mul_ediv_add_emod j 7, add_comm]
  exact sevenRoot_add _ _

open Complex in
theorem conj_sevenRoot (j : ℤ) : (starRingEnd ℂ) (sevenRoot j) = sevenRoot (-j) := by
  unfold sevenRoot
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  push_cast
  ring

open Complex in
theorem sevenRoot_geom : sevenRoot 0 + sevenRoot 1 + sevenRoot 2 + sevenRoot 3 + sevenRoot 4 +
    sevenRoot 5 + sevenRoot 6 = 0 := by
  have hp := Complex.isPrimitiveRoot_exp 7 (by norm_num)
  have h1 := hp.geom_sum_eq_zero (by norm_num)
  have h2 : ∀ j : ℕ, sevenRoot j = cexp (2 * Real.pi * I / (7 : ℕ)) ^ j := by
    intro j
    rw [← Complex.exp_natCast_mul, sevenRoot]
    congr 1
    push_cast
    ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
  have h3 := h2 0
  have h4 := h2 1
  have h5 := h2 2
  have h6 := h2 3
  have h7 := h2 4
  have h8 := h2 5
  have h9 := h2 6
  push_cast at h3 h4 h5 h6 h7 h8 h9
  rw [h3, h4, h5, h6, h7, h8, h9]
  simpa using h1

theorem sevenSum_conj (b : ℤ) (hb0 : 0 ≤ b) (hb7 : b < 7) (hb : b ≠ 0) :
    (∑ k ∈ Finset.range 7, sevenRoot ((k * k * b : ℤ) % 7)) +
      (∑ k ∈ Finset.range 7, sevenRoot ((-((k * k * b : ℤ) % 7)) % 7)) = 0 := by
  have h := sevenRoot_geom
  interval_cases b
  · exact absurd rfl hb
  all_goals
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    linear_combination 2 * h

theorem SevenData.inv_eq {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenData Q R) :
    (toRat Q)⁻¹ = (7 : ℚ)⁻¹ • toRat R := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, ← toRat_mul, h.mul]
  ext i j
  simp only [toRat, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, eq_intCast]
  split_ifs <;> norm_num

theorem SevenData.bf_eq {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenData Q R) (x y : Fin n → ℤ) :
    bf Q x y = ((x ⬝ᵥ (R *ᵥ y) : ℤ) : ℚ) / 7 := by
  unfold bf
  rw [h.inv_eq, Matrix.smul_mulVec, dotProduct_smul, ← ratVec_mulVec, smul_eq_mul]
  simp only [dotProduct, ratVec]
  push_cast
  ring

theorem SevenData.phi_eq {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenData Q R) (y : Fin n → ℤ)
    (N : ℤ) (hN : y ⬝ᵥ (R *ᵥ y) = 2 * N) : phi Q y = sevenRoot N := by
  unfold phi sevenRoot
  rw [h.bf_eq, hN]
  congr 1
  push_cast
  ring

theorem gauss_of_det_one {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : IsEvenForm Q)
    (h1 : Q.det.natAbs = 1) : gauss Q = 1 := by
  classical
  have hc := card_DQ hQ.2.1
  rw [h1] at hc
  have : Finite (DQ Q) := finite_DQ hQ.2.1
  let _ : Fintype (DQ Q) := Fintype.ofFinite _
  have hsub : ∀ a b : DQ Q, a = b := by
    intro a b
    have := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Subsingleton.elim a b
  unfold gauss
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single 0 (fun b _ hb => absurd (hsub b 0) hb)
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [show (0 : DQ Q) = Submodule.Quotient.mk 0 from rfl, phiQ_mk hQ, phi]
  have h0 : ratVec (0 : Fin n → ℤ) = 0 := by funext i; simp [ratVec]
  simp [bf, h0]

theorem gauss_of_det_seven {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenData Q R)
    (h7 : Q.det.natAbs = 7) : gauss Q = 7 ∨ gauss Q + (starRingEnd ℂ) (gauss Q) = 0 := by
  classical
  have hc := card_DQ h.even.2.1
  rw [h7] at hc
  have : Finite (DQ Q) := finite_DQ h.even.2.1
  let _ : Fintype (DQ Q) := Fintype.ofFinite _
  have hcard : Fintype.card (DQ Q) = 7 := by rw [Fintype.card_eq_nat_card, hc]
  obtain ⟨g, hg⟩ : ∃ g : DQ Q, g ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Fintype.card (DQ Q) ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hcon a, hcon b]
    omega
  have hord : addOrderOf g = 7 := by
    have h1 : addOrderOf g ∣ 7 := hc ▸ addOrderOf_dvd_natCard g
    have h2 : addOrderOf g ≠ 1 := fun h => hg (AddMonoid.addOrderOf_eq_one_iff.mp h)
    rcases (Nat.dvd_prime Nat.prime_seven).mp h1 with h3 | h3
    · exact absurd h3 h2
    · exact h3
  have hbij : Function.Bijective fun k : Fin 7 => (k : ℕ) • g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => ?_, by rw [hcard, Fintype.card_fin]⟩
    have ha : (a : ℕ) ∈ Set.Iio (addOrderOf g) := by rw [hord]; exact a.2
    have hb : (b : ℕ) ∈ Set.Iio (addOrderOf g) := by rw [hord]; exact b.2
    exact Fin.ext (nsmul_injOn_Iio_addOrderOf ha hb hab)
  set r := rep g with hr
  obtain ⟨N, hN⟩ := h.two_dvd r
  have hterm : ∀ k : ℕ, phiQ Q (k • g) = sevenRoot ((k * k * (N % 7) : ℤ) % 7) := by
    intro k
    have h1 : k • g = Submodule.Quotient.mk (p := lat Q) (k • r) := by
      rw [Submodule.Quotient.mk_smul, hr, mk_rep]
    rw [h1, phiQ_mk h.even, h.phi_eq (k • r) (k * k * N)]
    · rw [sevenRoot_emod, Int.mul_emod]
      conv_rhs => rw [Int.mul_emod, Int.emod_emod]
    · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, hN]
      simp only [nsmul_eq_mul]
      ring
  have hsum : gauss Q = ∑ k ∈ Finset.range 7, sevenRoot ((k * k * (N % 7) : ℤ) % 7) := by
    unfold gauss
    rw [finsum_eq_sum_of_fintype, ← (Equiv.ofBijective _ hbij).sum_comp]
    simp only [Equiv.ofBijective_apply, hterm]
    exact Fin.sum_univ_eq_sum_range (fun k => sevenRoot ((k * k * (N % 7) : ℤ) % 7)) 7
  obtain ⟨b, hb0, hb7, hbN⟩ : ∃ b, 0 ≤ b ∧ b < 7 ∧ N % 7 = b :=
    ⟨N % 7, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), rfl⟩
  rw [hbN] at hsum
  by_cases hb : b = 0
  · left
    rw [hsum, hb]
    simp only [mul_zero, Int.zero_emod, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp [sevenRoot]
  · right
    rw [hsum, map_sum]
    simp only [conj_sevenRoot]
    have := sevenSum_conj b hb0 hb7 hb
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun k _ => sevenRoot_emod _

open Complex in
theorem exp_four_mod_eight (hn : n % 8 = 4) : cexp (Real.pi * I * n / 4) = -1 := by
  obtain ⟨t, ht⟩ : ∃ t, n = 8 * t + 4 := ⟨n / 8, by omega⟩
  rw [ht]
  push_cast
  rw [show ↑Real.pi * I * (8 * (t : ℂ) + 4) / 4 = ↑Real.pi * I + 2 * ↑Real.pi * I * ((t : ℤ) : ℂ) by
    push_cast; ring, Complex.exp_add, exp_two_pi_I_int, mul_one, Complex.exp_pi_mul_I]

theorem toRat_one : toRat (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  rw [toRat, Matrix.map_one _ (map_zero _) (map_one _)]

theorem exists_det_49 (hn : n % 8 = 4) {Q R : Matrix (Fin n) (Fin n) ℤ} (h : SevenData Q R) :
    ∃ (Q₁ R₁ : Matrix (Fin n) (Fin n) ℤ) (K : Matrix (Fin n) (Fin n) ℚ)
      (Kinv : Matrix (Fin n) (Fin n) ℤ), SevenData Q₁ R₁ ∧
      toRat Q₁ = Kᵀ * toRat Q * K ∧ K * toRat Kinv = 1 ∧ Q₁.det = 49 := by
  have hdvd : ∀ {Q R : Matrix (Fin n) (Fin n) ℤ}, SevenData Q R → ∃ k, Q.det.natAbs = 7 ^ k := by
    intro Q R h
    have h1 : Q.det * R.det = 7 ^ n := by
      rw [← Matrix.det_mul, h.mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have h2 : Q.det.natAbs ∣ 7 ^ n := by
      have := Int.natAbs_dvd_natAbs.mpr (Dvd.intro _ h1)
      simpa using this
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_seven).mp h2
    exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hdvd h
  induction k using Nat.strong_induction_on generalizing Q R with
  | _ k ih =>
  have hmil := milgram h.even h.pd
  rw [exp_four_mod_eight hn] at hmil
  have hpos := hmil.1
  have hdetQ : Q.det = 7 ^ k := by
    have := Int.natAbs_of_nonneg hpos.le
    rw [← this, hk]
    push_cast
    rfl
  match k, hk, hdetQ with
  | 0, hk, hdetQ =>
    exfalso
    have h1 := gauss_of_det_one h.even hk
    rw [hmil.2, hdetQ] at h1
    norm_num at h1
  | 1, hk, hdetQ =>
    exfalso
    have hs : Real.sqrt 7 ≠ 0 := by positivity
    rcases gauss_of_det_seven h (by rw [hk]; norm_num) with h1 | h1
    · rw [hmil.2, hdetQ] at h1
      have h2 := congrArg Complex.re h1
      simp at h2
      have : 0 < Real.sqrt 7 := by positivity
      linarith
    · rw [hmil.2, hdetQ] at h1
      have h2 := congrArg Complex.re h1
      simp at h2
  | 2, _, hdetQ =>
    exact ⟨Q, R, 1, 1, h, by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one],
      by rw [toRat_one, Matrix.one_mul], by rw [hdetQ]; norm_num⟩
  | k + 3, hk, hdetQ =>
    have h343 : 343 ≤ Q.det := by
      rw [hdetQ, pow_add]
      have : (1 : ℤ) ≤ 7 ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    obtain ⟨y, hy, j, hj⟩ := exists_isotropic_vector h h343
    obtain ⟨Q₁, R₁, K, Kinv, h₁, hQ₁, hK, hdet⟩ := descent_step h y hy j hj
    have hk₁ : Q₁.det.natAbs = 7 ^ (k + 1) := by
      have h2 : Q₁.det = 7 ^ (k + 1) := by
        have h3 : (49 : ℤ) * Q₁.det = 49 * 7 ^ (k + 1) := by
          rw [← hdet, hdetQ]
          ring
        linarith
      rw [h2]
      norm_num
    obtain ⟨Q₂, R₂, K₂, Kinv₂, h₂, hQ₂, hK₂, hdet₂⟩ := ih (k + 1) (by omega) h₁ hk₁
    refine ⟨Q₂, R₂, K * K₂, Kinv₂ * Kinv, h₂, ?_, ?_, hdet₂⟩
    · rw [hQ₂, hQ₁, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    · rw [toRat_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K₂, hK₂, Matrix.one_mul, hK]

end Conway99
