module

public import WeakMitter.Family

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


variable (s : Block n)

def blockDeg (α : Fin n → ℕ) : ℕ := ∑ i ∈ s, α i

theorem monom_scale (α : Fin n → ℕ) (p : Point n) (t : ℝ) :
    monomEval α (scale s t p) = t ^ blockDeg s α * monomEval α p := by
  have he : blockDeg s α = ∑ i, if i ∈ s then α i else 0 := by
    simp [blockDeg]
  rw [he, ← Finset.prod_pow_eq_pow_sum, monomEval, monomEval, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    by_cases hi : i ∈ s <;> simp [scale, hi, mul_pow]

theorem scaled_symbol {P : DiffOp n} {d : ℕ} (h : symbol P d ≠ 0) :
    ∃ (l : ℕ) (A : ℝ → Phase n), Family A ∧ A 0 ≠ 0 ∧
      ∀ t x p, symbol P d x (scale s t p) = t^l * A t x p := by
  let I := P.support.filter (fun α => multiDeg α = d)
  have hi : I.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    apply h
    funext x p
    change (∑ α ∈ I, (P α).1 x * monomEval α p) = 0
    rw [he, Finset.sum_empty]
  obtain ⟨β, hβ, hb⟩ := Finset.exists_min_image I (blockDeg s) hi
  let l := blockDeg s β
  let A : ℝ → Phase n := fun t x p =>
    ∑ α ∈ I, (t ^ (blockDeg s α - l) * (P α).val x) * monomEval α p
  refine ⟨l, A, ?_, ?_, ?_⟩
  · unfold Family A
    exact ContDiff.sum fun α _ => ((contDiff_fst.pow _).mul
      ((mem_smoothFn.mp (P α).2).comp contDiff_snd.fst)).mul
      ((contDiff_monomEval α).comp contDiff_snd.snd)
  · intro hz
    apply Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hβ).1
    ext x
    have hzero := mvPolynomial_sum_eq_zero I
      (fun α => (0 : ℝ) ^ (blockDeg s α - l) * (P α).val x)
      (fun p => congrFun (congrFun hz x) p) β hβ
    simpa [l] using hzero
  · intro t x p
    unfold A
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have he : t ^ blockDeg s α = t^l * t^(blockDeg s α - l) := by
      rw [← pow_add, Nat.add_sub_of_le (hb α hα)]
    rw [monom_scale, he]
    ring

theorem deriv_scale (t : ℝ) {g : Field n} (hg : Smooth g) (i : Fin n) (p : Point n) :
    partialDeriv i (fun q => g (scale s t q)) p =
      (if i ∈ s then t else 1) * partialDeriv i g (scale s t p) := by
  have hline (u : ℝ) : scale s t (p + u • unitVec i) =
      scale s t p + u • ((if i ∈ s then t else 1) • unitVec i) := by
    funext j
    by_cases h : j = i
    · subst j
      by_cases hi : i ∈ s <;> simp [scale, unitVec_same, hi]
      ring
    · by_cases hi : i ∈ s <;> simp [scale, unitVec_ne h, hi]
  have hl := hasDerivAt_line p (unitVec i) (hg.comp (scale_smooth s t)) 0
  have hr := hasDerivAt_line (scale s t p) ((if i ∈ s then t else 1) • unitVec i) hg 0
  simp only [Function.comp_def, hline, zero_smul, add_zero] at hl hr
  have h := hl.unique hr
  rw [dirDeriv_smul_vec] at h
  have hd (g : Field n) (x : Point n) : dirDeriv (unitVec i) g x = partialDeriv i g x := by
    simp [dirDeriv, unitVec, Pi.single_apply, ite_mul]
  simpa only [hd] using h

theorem deriv_const_mul (i : Fin n) (c : ℝ) {g : Field n} (hg : Smooth g) (x : Point n) :
    partialDeriv i (fun y => c * g y) x = c * partialDeriv i g x :=
  partialDeriv_smul i c hg x

variable {A B : Phase n} {t c : ℝ}

theorem scale_dx (hb : Regular B) (h : ∀ x p, A x (scale s t p) = c * B x p)
    (i : Fin n) (x p : Point n) : dx i A x (scale s t p) = c * dx i B x p := by
  unfold dx
  rw [show (fun y => A y (scale s t p)) = fun y => c * B y p from funext fun y => h y p,
    deriv_const_mul i c (hb.x p)]

theorem scale_dp (ha : Regular A) (hb : Regular B)
    (h : ∀ x p, A x (scale s t p) = c * B x p)
    (i : Fin n) (x p : Point n) :
    (if i ∈ s then t else 1) * dp i A x (scale s t p) = c * dp i B x p := by
  unfold dp
  rw [← deriv_scale s t (ha.p x), show (fun q => A x (scale s t q)) = fun q => c * B x q
      from funext (h x), deriv_const_mul i c (hb.p x)]

theorem scale_transport (hb : Regular B) (h : ∀ x p, A x (scale s t p) = c * B x p)
    (x p : Point n) : transport s A x (scale s t p) = (t*c) * transport s B x p := by
  unfold transport
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by
    rw [scale_dx s hb h, scale, ite_eq_left hi]
    ring

theorem scale_shear (ha : Regular A) (hb : Regular B)
    (h : ∀ x p, A x (scale s t p) = c * B x p)
    (x p : Point n) : t * shear s A x (scale s t p) = c * shear s B x p := by
  unfold shear
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hd := scale_dp s ha hb h i x p
  rw [ite_eq_left hi] at hd
  rw [mul_left_comm, hd, mul_left_comm]

theorem scale_bracket {D E : Phase n} {k : ℝ}
    (ha : Regular A) (hb : Regular B) (hd : Regular D) (he : Regular E)
    (h : ∀ x p, A x (scale s t p) = c * B x p)
    (h' : ∀ x p, D x (scale s t p) = k * E x p) (x p : Point n) :
    t * poisson A D x (scale s t p) =
      (c*k) * (bracketOn s B E x p + t * bracketOn sᶜ B E x p) := by
  rw [poisson_split s, Pi.add_apply, Pi.add_apply, mul_add, mul_add]
  have H (i : Fin n) :
      (if i ∈ s then t else 1) * (dp i A x (scale s t p) * dx i D x (scale s t p) -
        dx i A x (scale s t p) * dp i D x (scale s t p)) =
        c * k * (dp i B x p * dx i E x p - dx i B x p * dp i E x p) := by
    rw [mul_sub, ← mul_assoc, scale_dp s ha hb h, scale_dx s he h',
      mul_left_comm (if i ∈ s then t else 1), scale_dp s hd he h', scale_dx s hb h]
    ring
  congr 1
  · unfold bracketOn
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by simpa only [ite_eq_left hi] using H i
  · rw [mul_left_comm (c*k)]
    congr 1
    unfold bracketOn
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by
      simpa only [ite_eq_right (Finset.mem_compl.mp hi), one_mul] using H i

end WeakMitter
