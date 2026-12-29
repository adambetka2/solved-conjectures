module

public import Conway99.RankLocus

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix MvPolynomial

variable {K : Type*} [Field K] {σ τ ι κ ν : Type}

open Module

variable [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]

noncomputable def matrixEquation (L : Matrix σ ν K →ₗ[K] K) :
    MvPolynomial (σ × ν) K :=
  ∑ i, ∑ j, X (i,j) * C (L (Matrix.single i j 1))

lemma eval_equation (L : Matrix σ ν K →ₗ[K] K) (M : Matrix σ ν K) :
    aeval (fun q : σ × ν => M q.1 q.2) (matrixEquation L) = L M := by
  conv => rhs; rw [Matrix.matrix_eq_sum_single M]
  simp only [matrixEquation,map_sum,map_mul,aeval_X,aeval_C]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : Matrix.single i j (M i j) = M i j • (Matrix.single i j 1 : Matrix σ ν K) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [h,map_smul,smul_eq_mul]
  rfl

lemma subspace_equations (S : Submodule K (Matrix σ ν K)) :
    ∃ f : Fin (finrank K (Matrix σ ν K ⧸ S)) → MvPolynomial (σ × ν) K,
      ∀ M : Matrix σ ν K, M ∈ S ↔ ∀ i, aeval (fun q : σ × ν => M q.1 q.2) (f i) = 0 := by
  let b := Module.finBasis K (Matrix σ ν K ⧸ S)
  refine ⟨fun i => matrixEquation ((b.coord i).comp S.mkQ),fun M => ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero S,b.ext_elem_iff]
  simp only [eval_equation,LinearMap.comp_apply,Submodule.mkQ_apply,Module.Basis.coord_apply,
    map_zero,zero_apply]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem rank_section_equations [IsAlgClosed K] [Fintype τ] (i : ι ↪ ν)
    (S : Submodule K (Matrix (ι ⊕ κ) ν K)) (g : τ → MvPolynomial ((ι ⊕ κ) × ν) K)
    (z : ∀ a, aeval (0 : (ι ⊕ κ) × ν → K) (g a) = 0)
    (h : ∀ M ∈ S, M.rank ≤ Fintype.card ι →
      (∀ a, aeval (fun q : (ι ⊕ κ) × ν => M q.1 q.2) (g a) = 0) → M = 0) :
    finrank K S + Fintype.card κ * Fintype.card ι ≤
      Fintype.card κ * Fintype.card ν + Fintype.card τ := by
  obtain ⟨f,w⟩ := subspace_equations S
  let I := chartIdeal K (∅ : Finset (κ × ι)) (∅ : Finset (ι × ν))
  have a : I ≤ originIdeal K ((ι ⊕ κ) × ν) := by
    rw [← chart_origin K ι κ ν]
    exact chart_mono K (empty_subset _) (empty_subset _)
  have b : sectionHeight I (originIdeal K ((ι ⊕ κ) × ν)) ≤
      ↑(Fintype.card (Fin (finrank K (Matrix (ι ⊕ κ) ν K ⧸ S)) ⊕ τ)) := by
    refine origin_equations I a (Sum.elim f g) ?_ ?_
    · rintro (j|j)
      · exact (w 0).mp S.zero_mem j
      exact z j
    intro x e u
    let M : Matrix (ι ⊕ κ) ν K := Matrix.of fun i j => x (i,j)
    have m : M ∈ S := (w M).mpr fun j => u (Sum.inl j)
    have c := h M m (locus_rank e) (fun j => u (Sum.inr j))
    funext q
    exact congrArg (fun N => N q.1 q.2) c
  have t := (chart_height K κ i).trans b
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_prod,
    ← Nat.cast_add, Nat.cast_le] at t
  have l := Submodule.finrank_quotient_add_finrank S
  rw [Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_sum,add_mul] at l
  omega

theorem rank_section [IsAlgClosed K] (i : ι ↪ ν)
    (S : Submodule K (Matrix (ι ⊕ κ) ν K))
    (h : ∀ M ∈ S, M ≠ 0 → Fintype.card ι < M.rank) :
    finrank K S + Fintype.card κ * Fintype.card ι ≤ Fintype.card κ * Fintype.card ν := by
  have b := rank_section_equations i S (fun _ : Empty => 0) (by simp)
    (fun M m l _ => by by_contra e; exact (h M m e).not_ge l)
  simpa using b

omit [DecidableEq σ] in
theorem rank_equations [IsAlgClosed K] [Fintype τ] (S : Submodule K (Matrix σ ν K))
    {r : ℕ} (a : r ≤ Fintype.card σ) (b : r ≤ Fintype.card ν)
    (g : τ → MvPolynomial (σ × ν) K) (z : ∀ l, aeval (0 : σ × ν → K) (g l) = 0)
    (h : ∀ M ∈ S, M.rank ≤ r →
      (∀ l, aeval (fun q : σ × ν => M q.1 q.2) (g l) = 0) → M = 0) :
    finrank K S ≤ (Fintype.card σ - r) * (Fintype.card ν - r) + Fintype.card τ := by
  let u := Fintype.card σ - r
  let d : σ ≃ Fin r ⊕ Fin u := Fintype.equivOfCardEq (by simp [u,Nat.add_sub_of_le a])
  let e := Matrix.reindexLinearEquiv K K d (Equiv.refl ν)
  let k := fun q : σ × ν => (d q.1,q.2)
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := ν) (by simpa)
  have w (l : τ) : aeval (0 : (Fin r ⊕ Fin u) × ν → K) (rename k (g l)) = 0 := by
    rw [aeval_rename]
    exact z l
  have t := rank_section_equations i (S.map e.toLinearMap) (fun l => rename k (g l)) w
  have y := t (by
    rintro _ ⟨M,m,rfl⟩ p s
    change (Matrix.reindex d (Equiv.refl ν) M).rank ≤ _ at p
    rw [Matrix.rank_reindex,Fintype.card_fin] at p
    have q : ∀ l, aeval (fun q : σ × ν => M q.1 q.2) (g l) = 0 := by
      intro l
      specialize s l
      rw [aeval_rename] at s
      simpa [e,k,Function.comp_def,Matrix.reindex_apply] using s
    rw [h M m p q,map_zero])
  rw [e.finrank_map_eq,Fintype.card_fin,Fintype.card_fin] at y
  rw [Nat.mul_sub]
  unfold u at y
  omega

omit [DecidableEq σ] in
theorem rank_avoidance [IsAlgClosed K] (S : Submodule K (Matrix σ ν K))
    {r : ℕ} (a : r ≤ Fintype.card σ) (b : r ≤ Fintype.card ν)
    (h : ∀ M ∈ S, M ≠ 0 → r < M.rank) :
    finrank K S ≤ (Fintype.card σ - r) * (Fintype.card ν - r) := by
  have t := rank_equations S a b (fun _ : Empty => 0) (by simp)
    (fun M m l _ => by by_contra e; exact (h M m e).not_ge l)
  simpa using t

omit [DecidableEq σ] in
theorem rank_forced [IsAlgClosed K] (S : Submodule K (Matrix σ ν K))
    {r : ℕ} (a : r ≤ Fintype.card σ) (b : r ≤ Fintype.card ν)
    (h : (Fintype.card σ - r) * (Fintype.card ν - r) < finrank K S) :
    ∃ M ∈ S, M ≠ 0 ∧ M.rank ≤ r := by
  by_contra! e
  exact h.not_ge (rank_avoidance S a b e)

end Conway99.Correspondence
