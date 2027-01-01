module

public import Conway99.ThinRank
public import Conway99.MathlibStatement
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
set_option autoImplicit false

namespace Conway99.Certificates

open MvPolynomial Finset

abbrev Pair := Fin 99 × Fin 99

noncomputable def booleanRelations : Set (MvPolynomial Pair ℚ) :=
  Set.range fun v : Pair => X v ^ 2 - X v

noncomputable def graphRelations : Set (MvPolynomial Pair ℚ) :=
  Set.range (fun i : Fin 99 => (X (i, i) : MvPolynomial Pair ℚ)) ∪
  Set.range (fun v : Pair => (X v - X (v.2, v.1) : MvPolynomial Pair ℚ)) ∪
  Set.range (fun i : Fin 99 => ∑ j, (X (i, j) : MvPolynomial Pair ℚ) - 14) ∪
  Set.range (fun v : {v : Pair // v.1 ≠ v.2} =>
    ∑ k, (X (v.1.1, k) * X (k, v.1.2) : MvPolynomial Pair ℚ) + X v.1 - 2)

noncomputable def conwayIdeal : Ideal (MvPolynomial Pair ℚ) :=
  Ideal.span (booleanRelations ∪ graphRelations)

theorem certificate_sound (c : (1 : MvPolynomial Pair ℚ) ∈ conwayIdeal)
    {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ¬ G.IsSRGWith 99 14 1 2 := by
  intro h
  let e : V ≃ Fin 99 := Fintype.equivFinOfCardEq h.card
  let A := G.adjMatrix ℚ
  let p : Pair → ℚ := fun v => A (e.symm v.1) (e.symm v.2)
  have q : A * A = (12 : ℚ) • (1 : Matrix V V ℚ) - A + (2 : ℚ) • TriangleForest.onesMatrix V :=
    TriangleForest.adjMatrix_sq_rat h
  have z : ∀ g ∈ booleanRelations ∪ graphRelations, eval p g = 0 := by
    rintro _ ((⟨v, rfl⟩) | (((⟨i, rfl⟩ | ⟨v, rfl⟩) | ⟨i, rfl⟩) | ⟨⟨v, n⟩, rfl⟩))
    · simp only [map_sub, map_pow, eval_X, p, A, _root_.SimpleGraph.adjMatrix_apply]
      split_ifs <;> norm_num
    · simp [p, A]
    · simp only [map_sub, eval_X, p, A, _root_.SimpleGraph.adjMatrix_apply, G.adj_comm]
      exact sub_self _
    · have s := e.symm.sum_comp (fun u => A (e.symm i) u)
      simp only [map_sub, map_sum, eval_X, p, map_ofNat]
      rw [s]
      simp only [A, _root_.SimpleGraph.adjMatrix_apply]
      rw [← natCast_card_filter, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree,
        h.regular.degree_eq]
      norm_num
    · have s := e.symm.sum_comp (fun u => A (e.symm v.1) u * A u (e.symm v.2))
      have t := congrArg (fun M : Matrix V V ℚ => M (e.symm v.1) (e.symm v.2)) q
      have d : e.symm v.1 ≠ e.symm v.2 := fun k => n (e.symm.injective k)
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_ne d, TriangleForest.onesMatrix, Matrix.of_apply, smul_eq_mul] at t
      simp only [map_sub, map_add, map_sum, map_mul, eval_X, p, map_ofNat]
      rw [s, t]
      ring
  have k : conwayIdeal ≤ RingHom.ker (eval p) :=
    Ideal.span_le.mpr fun g m => RingHom.mem_ker.mpr (z g m)
  have w := RingHom.mem_ker.mp (k c)
  rw [map_one] at w
  exact one_ne_zero w

noncomputable def point (a : Pair → Bool) : Pair → ℚ := fun v => if a v then 1 else 0

noncomputable def factor (a : Pair → Bool) (v : Pair) : MvPolynomial Pair ℚ :=
  if a v then X v else 1 - X v

noncomputable def corner (a : Pair → Bool) : MvPolynomial Pair ℚ := ∏ v, factor a v

lemma corner_sum : ∑ a : Pair → Bool, corner a = 1 := by
  have t := Fintype.prod_sum
    (fun (v : Pair) (b : Bool) => if b then (X v : MvPolynomial Pair ℚ) else 1 - X v)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_sub_cancel,
    prod_const_one] at t
  exact t.symm

lemma factor_reduce (a : Pair → Bool) (v : Pair) :
    X v * factor a v - C (point a v) * factor a v ∈ Ideal.span booleanRelations := by
  have g : (X v ^ 2 - X v : MvPolynomial Pair ℚ) ∈ Ideal.span booleanRelations :=
    Ideal.subset_span ⟨v, rfl⟩
  unfold factor point
  cases a v
  · simp only [Bool.false_eq_true, ite_false, map_zero, zero_mul, sub_zero]
    convert neg_mem g using 1
    ring
  · simp only [ite_true, map_one, one_mul]
    convert g using 1
    ring

lemma corner_reduce (a : Pair → Bool) (v : Pair) :
    X v * corner a - C (point a v) * corner a ∈ Ideal.span booleanRelations := by
  rw [corner, ← mul_prod_erase univ (factor a) (mem_univ v),
    show ∀ r s t : MvPolynomial Pair ℚ, r * (s * t) - C (point a v) * (s * t) =
      (r * s - C (point a v) * s) * t from fun r s t => by ring]
  exact Ideal.mul_mem_right _ _ (factor_reduce a v)

lemma poly_reduce (a : Pair → Bool) (q : MvPolynomial Pair ℚ) :
    q * corner a - C (eval (point a) q) * corner a ∈ Ideal.span booleanRelations := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [eval_C, sub_self]
    exact zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add, show ∀ r s t u : MvPolynomial Pair ℚ,
      (r + s) * t - (u + C (eval (point a) q)) * t = (r * t - u * t) + (s * t - C (eval (point a) q) * t)
      from fun r s t u => by ring]
    exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, eval_X, map_mul, show (p * X v) * corner a - (C (eval (point a) p) * C (point a v)) *
      corner a = p * (X v * corner a - C (point a v) * corner a) +
        C (point a v) * (p * corner a - C (eval (point a) p) * corner a) by ring]
    exact add_mem (Ideal.mul_mem_left _ _ (corner_reduce a v)) (Ideal.mul_mem_left _ _ hp)

lemma point_corner (a : Pair → Bool) {g : MvPolynomial Pair ℚ} (m : g ∈ conwayIdeal)
    (n : eval (point a) g ≠ 0) : corner a ∈ conwayIdeal := by
  have b : Ideal.span booleanRelations ≤ conwayIdeal := Ideal.span_mono Set.subset_union_left
  have e : corner a = C (eval (point a) g)⁻¹ * (g * corner a) -
      C (eval (point a) g)⁻¹ * (g * corner a - C (eval (point a) g) * corner a) := by
    rw [mul_sub, sub_sub_cancel, ← mul_assoc, ← map_mul, inv_mul_cancel₀ n, map_one, one_mul]
  rw [e]
  exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ m))
    (Ideal.mul_mem_left _ _ (b (poly_reduce a g)))

lemma point_value (a : Pair → Bool) (v : Pair) : point a v = 0 ∨ point a v = 1 := by
  unfold point
  cases a v <;> simp

lemma point_one (a : Pair → Bool) (v : Pair) : point a v = 1 ↔ a v = true := by
  unfold point
  cases a v <;> simp

def pointGraph (a : Pair → Bool) (z : ∀ g ∈ graphRelations, eval (point a) g = 0) :
    _root_.SimpleGraph (Fin 99) where
  Adj i j := a (i, j) = true
  symm := ⟨fun i j e => by
    have t := z _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨(i, j), rfl⟩)))
    simp only [map_sub, eval_X] at t
    rw [← point_one] at e ⊢
    linarith⟩
  loopless := ⟨fun i e => by
    have t := z _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩)))
    rw [eval_X, ← point_one a] at *
    rw [t] at e
    exact zero_ne_one e⟩

instance pointDecidable (a : Pair → Bool) (z : ∀ g ∈ graphRelations, eval (point a) g = 0) :
    DecidableRel (pointGraph a z).Adj :=
  fun i j => inferInstanceAs (Decidable (a (i, j) = true))

lemma point_adj (a : Pair → Bool) (z : ∀ g ∈ graphRelations, eval (point a) g = 0) (v : Pair) :
    point a v = if (pointGraph a z).Adj v.1 v.2 then 1 else 0 := rfl

lemma point_common (a : Pair → Bool) (z : ∀ g ∈ graphRelations, eval (point a) g = 0)
    (i j : Fin 99) : ((Diagonal.common (pointGraph a z) i j).card : ℚ) =
      ∑ k, point a (i, k) * point a (k, j) := by
  have f : Diagonal.common (pointGraph a z) i j =
      univ.filter (fun k => (pointGraph a z).Adj i k ∧ (pointGraph a z).Adj k j) := by
    ext k
    simp [Diagonal.common, (pointGraph a z).adj_comm j k]
  rw [f, natCast_card_filter]
  refine sum_congr rfl fun k _ => ?_
  rw [point_adj a z (i, k), point_adj a z (k, j)]
  split_ifs <;> simp_all

lemma point_srg (a : Pair → Bool) (z : ∀ g ∈ graphRelations, eval (point a) g = 0) :
    ∃ (H : _root_.SimpleGraph (Fin 99)) (_ : DecidableRel H.Adj), H.IsSRGWith 99 14 1 2 := by
  refine ⟨pointGraph a z, pointDecidable a z, ⟨Fintype.card_fin 99, fun i => ?_, fun i j e => ?_,
    fun i j n e => ?_⟩⟩
  · have t := z _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨i, rfl⟩))
    simp only [map_sub, map_sum, eval_X, map_ofNat] at t
    have s : ((pointGraph a z).degree i : ℚ) = ∑ j, point a (i, j) := by
      rw [← (pointGraph a z).card_neighborFinset_eq_degree, (pointGraph a z).neighborFinset_eq_filter,
        natCast_card_filter]
      exact sum_congr rfl fun j _ => (point_adj a z (i, j)).symm
    have r : ((pointGraph a z).degree i : ℚ) = 14 := by linarith
    exact_mod_cast r
  · have t := z _ (Set.mem_union_right _ ⟨⟨(i, j), (pointGraph a z).ne_of_adj e⟩, rfl⟩)
    simp only [map_sub, map_add, map_sum, map_mul, eval_X, map_ofNat] at t
    have o : point a (i, j) = 1 := (point_one a _).mpr e
    have c := point_common a z i j
    rw [← Diagonal.card_common]
    have r : ((Diagonal.common (pointGraph a z) i j).card : ℚ) = 1 := by linarith
    exact_mod_cast r
  · have t := z _ (Set.mem_union_right _ ⟨⟨(i, j), n⟩, rfl⟩)
    simp only [map_sub, map_add, map_sum, map_mul, eval_X, map_ofNat] at t
    have o : point a (i, j) = 0 := by
      rcases point_value a (i, j) with k | k
      · exact k
      exact absurd ((point_one a _).mp k) e
    have c := point_common a z i j
    rw [← Diagonal.card_common]
    have r : ((Diagonal.common (pointGraph a z) i j).card : ℚ) = 2 := by linarith
    exact_mod_cast r

theorem certificate_complete (n : ¬ Conway99Problem) :
    (1 : MvPolynomial Pair ℚ) ∈ conwayIdeal := by
  rw [← corner_sum]
  refine Ideal.sum_mem _ fun a _ => ?_
  by_cases z : ∀ g ∈ graphRelations, eval (point a) g = 0
  · exact absurd (conway99Problem_iff_exists_isSRGWith.mpr (point_srg a z)) n
  push Not at z
  obtain ⟨g, m, k⟩ := z
  exact point_corner a (Ideal.subset_span (Set.mem_union_right _ m)) k

theorem certificate_iff : (1 : MvPolynomial Pair ℚ) ∈ conwayIdeal ↔ ¬ Conway99Problem := by
  refine ⟨fun c p => ?_, certificate_complete⟩
  obtain ⟨H, d, h⟩ := conway99Problem_iff_exists_isSRGWith.mp p
  exact certificate_sound c H h

theorem certificate_reaches (c : ℕ) (hc : 791 ≤ c) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj],
      G.IsSRGWith 99 14 1 2 → c ≤ Module.finrank ℚ (Correspondence.squareSpace G)) ↔
    (1 : MvPolynomial Pair ℚ) ∈ conwayIdeal := by
  refine ⟨fun r => certificate_complete fun p => ?_, fun k V _ _ G _ h => absurd h (certificate_sound k G)⟩
  obtain ⟨H, d, h⟩ := conway99Problem_iff_exists_isSRGWith.mp p
  have a := r (Fin 99) H h
  have b := Correspondence.thin_upper h
  omega

theorem certificate_thousand :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj],
      G.IsSRGWith 99 14 1 2 → 1000 ≤ Module.finrank ℚ (Correspondence.squareSpace G)) ↔
    (1 : MvPolynomial Pair ℚ) ∈ conwayIdeal :=
  certificate_reaches 1000 (by norm_num)

end Conway99.Certificates
