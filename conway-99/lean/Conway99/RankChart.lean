module

public import Conway99.SectionHeight

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix MvPolynomial

variable {K : Type*} [Field K] {σ τ ι κ ν : Type}

abbrev RankParameters (ι κ ν : Type) := (κ × ι) ⊕ (ι × ν)

variable [Fintype ι] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

noncomputable def chartA (K : Type*) [Field K] (ν : Type) (s : Finset (κ × ι)) :
    Matrix κ ι (MvPolynomial (RankParameters ι κ ν) K) :=
  Matrix.of fun a b => if (a,b) ∈ s then 0 else X (Sum.inl (a,b))

noncomputable def chartB (K : Type*) [Field K] (κ : Type) (t : Finset (ι × ν)) :
    Matrix ι ν (MvPolynomial (RankParameters ι κ ν) K) :=
  Matrix.of fun a b => if (a,b) ∈ t then 0 else X (Sum.inr (a,b))

noncomputable def rankChart (K : Type*) [Field K] (s : Finset (κ × ι)) (t : Finset (ι × ν)) :
    Matrix (ι ⊕ κ) ν (MvPolynomial (RankParameters ι κ ν) K) :=
  Matrix.fromRows (chartB K κ t) (chartA K ν s * chartB K κ t)

noncomputable def chartHom (K : Type*) [Field K] (s : Finset (κ × ι)) (t : Finset (ι × ν)) :
    MvPolynomial ((ι ⊕ κ) × ν) K →ₐ[K] MvPolynomial (RankParameters ι κ ν) K :=
  aeval (fun q => rankChart K s t q.1 q.2)

noncomputable def chartIdeal (K : Type*) [Field K] (s : Finset (κ × ι)) (t : Finset (ι × ν)) :
    Ideal (MvPolynomial ((ι ⊕ κ) × ν) K) :=
  RingHom.ker (chartHom K s t).toRingHom

instance prime_chart (K : Type*) [Field K] (s : Finset (κ × ι)) (t : Finset (ι × ν)) :
    (chartIdeal K s t).IsPrime := RingHom.ker_isPrime _

lemma mem_chart {s : Finset (κ × ι)} {t : Finset (ι × ν)}
    {p : MvPolynomial ((ι ⊕ κ) × ν) K} : p ∈ chartIdeal K s t ↔ chartHom K s t p = 0 :=
  RingHom.mem_ker

lemma chart_x (K : Type*) [Field K] (s : Finset (κ × ι)) (t : Finset (ι × ν))
    (a : ι ⊕ κ) (b : ν) : chartHom K s t (X (a,b)) = rankChart K s t a b := by
  simp [chartHom]

lemma chart_mono (K : Type*) [Field K] {s s' : Finset (κ × ι)} {t t' : Finset (ι × ν)}
    (hs : s ⊆ s') (ht : t ⊆ t') : chartIdeal K s t ≤ chartIdeal K s' t' := by
  let f : RankParameters ι κ ν → MvPolynomial (RankParameters ι κ ν) K :=
    Sum.elim (fun q => chartA K ν s' q.1 q.2) (fun q => chartB K κ t' q.1 q.2)
  have a (i : κ) (j : ι) : aeval f (chartA K ν s i j) = chartA K ν s' i j := by
    by_cases h : (i,j) ∈ s
    · simp [chartA,h,hs h]
    simp [chartA,h,f]
  have b (i : ι) (j : ν) : aeval f (chartB K κ t i j) = chartB K κ t' i j := by
    by_cases h : (i,j) ∈ t
    · simp [chartB,h,ht h]
    simp [chartB,h,f]
  have m : (aeval f).comp (chartHom K s t) = chartHom K s' t' := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i|i,j⟩
    · simp only [AlgHom.comp_apply,chart_x,rankChart,fromRows_apply_inl,b]
    simp only [AlgHom.comp_apply,chart_x,rankChart,fromRows_apply_inr,Matrix.mul_apply,
      map_sum,map_mul,a,b]
  intro p h
  rw [mem_chart,← m,AlgHom.comp_apply,mem_chart.mp h,map_zero]

lemma chart_strict_right (K : Type*) [Field K] (s : Finset (κ × ι)) {t t' : Finset (ι × ν)}
    (h : t ⊂ t') : chartIdeal K s t < chartIdeal K s t' := by
  obtain ⟨⟨a,b⟩,ha,hb⟩ := Finset.exists_of_ssubset h
  refine lt_of_le_not_ge (chart_mono K (Finset.Subset.refl s) h.1) fun m => ?_
  have z : X (Sum.inl a,b) ∈ chartIdeal K s t' := by
    simp [mem_chart,chart_x,rankChart,chartB,ha]
  simpa [mem_chart,chart_x,rankChart,chartB,hb] using m z

lemma chart_pivot (K : Type*) [Field K] (κ : Type) (i : ι ↪ ν) :
    ((chartB K κ (∅ : Finset (ι × ν))).submatrix id i).det ≠ 0 := by
  let f : RankParameters ι κ ν → K :=
    Sum.elim (fun _ => 0) (fun q => if i q.1 = q.2 then 1 else 0)
  have w : (aeval f).mapMatrix ((chartB K κ ∅).submatrix id i) = 1 := by
    ext a b
    simp [AlgHom.mapMatrix_apply,chartB,f,Matrix.one_apply]
  intro z
  have b := congrArg (aeval f) z
  rw [AlgHom.map_det,w,Matrix.det_one,map_zero] at b
  exact one_ne_zero b

lemma chart_adjugate (K : Type*) [Field K] (s : Finset (κ × ι)) (t : Finset (ι × ν)) (i : ι ↪ ν) :
    let U := Matrix.mvPolynomialX (ι ⊕ κ) ν K
    ((U.submatrix Sum.inr i) * (U.submatrix Sum.inl i).adjugate).map (chartHom K s t) =
      ((chartB K κ t).submatrix id i).det • chartA K ν s := by
  intro U
  have a : (U.submatrix Sum.inr i).map (chartHom K s t) =
      chartA K ν s * (chartB K κ t).submatrix id i := by
    ext x y
    simp [U,chart_x,rankChart,Matrix.mul_apply]
  have b : (chartHom K s t).mapMatrix (U.submatrix Sum.inl i) =
      (chartB K κ t).submatrix id i := by
    ext x y
    simp [U,AlgHom.mapMatrix_apply,chart_x,rankChart]
  rw [Matrix.map_mul,a,← AlgHom.mapMatrix_apply,AlgHom.map_adjugate,b,Matrix.mul_assoc,
    Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]

lemma chart_strict_left (K : Type*) [Field K] (i : ι ↪ ν) {s s' : Finset (κ × ι)}
    (h : s ⊂ s') : chartIdeal K s (∅ : Finset (ι × ν)) < chartIdeal K s' (∅ : Finset (ι × ν)) := by
  obtain ⟨⟨a,b⟩,ha,hb⟩ := Finset.exists_of_ssubset h
  refine lt_of_le_not_ge (chart_mono K h.1 (Finset.Subset.refl _)) fun m => ?_
  let U := Matrix.mvPolynomialX (ι ⊕ κ) ν K
  let D := (U.submatrix Sum.inr i) * (U.submatrix Sum.inl i).adjugate
  have y (r : Finset (κ × ι)) : chartHom K r ∅ (D a b) =
      ((chartB K κ ∅).submatrix id i).det * chartA K ν r a b :=
    congrArg (fun M => M a b) (chart_adjugate K r ∅ i)
  have z : D a b ∈ chartIdeal K s' (∅ : Finset (ι × ν)) := by
    rw [mem_chart,y]
    simp [chartA,ha]
  have g := mem_chart.mp (m z)
  rw [y] at g
  simp [chartA,hb,chart_pivot] at g

end Conway99.Correspondence
