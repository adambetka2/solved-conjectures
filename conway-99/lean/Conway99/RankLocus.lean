module

public import Conway99.RankChart

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix MvPolynomial

variable {K : Type*} [Field K] {σ τ ι κ ν : Type}

noncomputable def originIdeal (K : Type*) [Field K] (σ : Type) :
    Ideal (MvPolynomial σ K) := RingHom.ker (aeval (0 : σ → K)).toRingHom

instance prime_origin (K : Type*) [Field K] (σ : Type) :
    (originIdeal K σ).IsPrime := RingHom.ker_isPrime _

lemma mem_origin {p : MvPolynomial σ K} : p ∈ originIdeal K σ ↔ (aeval (0 : σ → K)) p = 0 :=
  RingHom.mem_ker

lemma origin_equations [IsAlgClosed K] [Finite σ] [Fintype τ]
    (I : Ideal (MvPolynomial σ K)) (i : I ≤ originIdeal K σ) (f : τ → MvPolynomial σ K)
    (u : ∀ a, aeval (0 : σ → K) (f a) = 0)
    (e : ∀ x ∈ zeroLocus K I, (∀ a, aeval x (f a) = 0) → x = 0) :
    sectionHeight I (originIdeal K σ) ≤ Fintype.card τ := by
  refine section_upper i f (Ideal.span_le.mpr ?_) ?_
  · rintro p ⟨a,rfl⟩
    exact mem_origin.mpr (u a)
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K)]
  intro p h
  apply mem_vanishingIdeal_iff.mpr
  intro x r
  have g : x ∈ zeroLocus K I :=
    mem_zeroLocus_iff.mpr fun q hq => mem_zeroLocus_iff.mp r q (Ideal.mem_sup_left hq)
  rw [e x g fun a => mem_zeroLocus_iff.mp r _
    (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self a)))]
  exact mem_origin.mp h

variable [Fintype ι] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] [Fintype κ] [Fintype ν]

lemma chart_origin (K : Type*) [Field K] (ι κ ν : Type) [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] :
    chartIdeal K (univ : Finset (κ × ι)) (univ : Finset (ι × ν)) = originIdeal K ((ι ⊕ κ) × ν) := by
  have m : rankChart K (univ : Finset (κ × ι)) (univ : Finset (ι × ν)) = 0 := by
    ext (a|a) b <;> simp [rankChart,chartB,Matrix.mul_apply]
  ext p
  rw [mem_chart,mem_origin,chartHom,m]
  change aeval (0 : (ι ⊕ κ) × ν → MvPolynomial (RankParameters ι κ ν) K) p = 0 ↔
    aeval (0 : (ι ⊕ κ) × ν → K) p = 0
  simp [aeval_zero]

lemma chart_height (K : Type*) [Field K] (κ : Type) [DecidableEq κ] [Fintype κ] (i : ι ↪ ν) :
    ↑(Fintype.card (κ × ι)) + ↑(Fintype.card (ι × ν)) ≤
    sectionHeight (chartIdeal K (∅ : Finset (κ × ι)) (∅ : Finset (ι × ν)))
      (originIdeal K ((ι ⊕ κ) × ν)) := by
  let I := chartIdeal K (∅ : Finset (κ × ι)) (∅ : Finset (ι × ν))
  have a := section_chain (I := I) (fun s : Finset (κ × ι) => chartIdeal K s (∅ : Finset (ι × ν)))
    (fun s => prime_chart K _ _) le_rfl (fun _ _ h => chart_strict_left K i h)
  have b := section_chain (I := I) (fun t : Finset (ι × ν) => chartIdeal K (univ : Finset (κ × ι)) t)
    (fun s => prime_chart K _ _) (chart_mono K (empty_subset _) (empty_subset _))
    (fun _ _ h => chart_strict_right K _ h)
  rw [← chart_origin K ι κ ν]
  exact (add_le_add_left (le_trans (le_add_self) a) _).trans b

omit [Fintype κ] in
lemma chart_rank (K : Type*) [Field K] (s : Finset (κ × ι)) (t : Finset (ι × ν)) :
    (rankChart K s t).rank ≤ Fintype.card ι := by
  let U := (1 : Matrix ι ι (MvPolynomial (RankParameters ι κ ν) K)).fromRows (chartA K ν s)
  have e : rankChart K s t = U * chartB K κ t := by
    simp [U,rankChart,fromRows_mul]
  rw [e]
  exact (rank_mul_le_left U _).trans (rank_le_card_width U)

lemma locus_rank {M : Matrix (ι ⊕ κ) ν K}
    (h : (fun q : (ι ⊕ κ) × ν => M q.1 q.2) ∈ zeroLocus K
      (chartIdeal K (∅ : Finset (κ × ι)) (∅ : Finset (ι × ν)))) : M.rank ≤ Fintype.card ι := by
  by_contra! e
  obtain ⟨f,g,a⟩ := Transport.exists_square_det_ne_zero M
  apply a
  rw [← Matrix.aeval_mvPolynomialMinor K M f g]
  apply mem_zeroLocus_iff.mp h
  rw [mem_chart,chartHom,Matrix.aeval_mvPolynomialMinor]
  by_contra l
  have b := (rank_submatrix_le (rankChart K (∅ : Finset (κ × ι)) (∅ : Finset (ι × ν))) f g).trans
    (chart_rank K _ _)
  rw [rank_of_det_ne_zero l,Fintype.card_fin] at b
  exact e.not_ge b

end Conway99.Correspondence
