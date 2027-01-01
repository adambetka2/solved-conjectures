module

public import Conway99.ProjectionBound

@[expose] public section
set_option autoImplicit false

namespace Conway99.Packing

open Matrix Finset

structure Family {V : Type*} (G : SimpleGraph V) (I : Type*) where
  site : I × Fin 3 ↪ V
  induced : ∀ i j a b, G.Adj (site (i, a)) (site (j, b)) ↔ i = j ∧ a ≠ b

namespace Family

variable {V I K : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype K]
  {G : SimpleGraph V} (s : Family G I) (t : Family G K)

def place : (I × Fin 3 → ℚ) →ₗ[ℚ] V → ℚ where
  toFun f x := ∑ i, if s.site i = x then f i else 0
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' c f := by
    funext x
    simp [mul_sum]

omit [Fintype V] in
lemma placed (f : I × Fin 3 → ℚ) (i : I × Fin 3) : s.place f (s.site i) = f i := by
  classical
  simp [place, s.site.injective.eq_iff]

omit [Fintype V] in
lemma outside (f : I × Fin 3 → ℚ) {x : V} (hx : x ∉ Set.range s.site) : s.place f x = 0 := by
  exact sum_eq_zero fun i _ => ite_eq_right (fun e => hx ⟨i, e⟩)

omit [Fintype V] in
lemma place_injective : Function.Injective s.place := by
  intro f g e
  funext i
  rw [← s.placed f i, ← s.placed g i, e]

lemma dot_place (v : V → ℚ) (f : I × Fin 3 → ℚ) :
    v ⬝ᵥ s.place f = ∑ i, v (s.site i) * f i := by
  symm
  apply Fintype.sum_of_injective s.site s.site.injective
  · intro x hx
    rw [s.outside f hx, mul_zero]
  · intro i
    rw [s.placed]

lemma disjoint_dot (hs : Disjoint (Set.range s.site) (Set.range t.site))
    (f : I × Fin 3 → ℚ) (g : K × Fin 3 → ℚ) : s.place f ⬝ᵥ t.place g = 0 := by
  rw [t.dot_place]
  apply sum_eq_zero
  intro j _
  rw [s.outside f, zero_mul]
  rintro ⟨i, e⟩
  exact Set.disjoint_range_iff.mp hs i j e

variable [DecidableRel G.Adj]

lemma score (f : I × Fin 3 → ℚ) (c : ℚ) (hc : ∀ i, ∑ a, f (i, a) = c) :
    7 * (s.place f ⬝ᵥ (projector G *ᵥ s.place f)) =
      4 * (s.place f ⬝ᵥ s.place f) + Fintype.card I * ((Fintype.card I : ℚ) - 9) * c ^ 2 / 9 := by
  classical
  have coord (i : I × Fin 3) (j : I × Fin 3) :
      projector G (s.site i) (s.site j) =
        (if i = j then 4 / 7 else 0) - (if i.1 = j.1 then 1 / 7 else 0) + 1 / 63 := by
    rcases i with ⟨i, a⟩
    rcases j with ⟨j, b⟩
    simp only [projector, TriangleForest.projF, TriangleForest.onesMatrix,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.of_apply, s.site.injective.eq_iff, Prod.mk.injEq,
      SimpleGraph.adjMatrix_apply, s.induced]
    by_cases h : i = j <;> by_cases k : a = b <;> norm_num [h, k]
  have entry (i : I × Fin 3) :
      (projector G *ᵥ s.place f) (s.site i) =
        4 / 7 * f i - 1 / 7 * c + 1 / 63 * (Fintype.card I * c) := by
    rw [Matrix.mulVec_apply, s.dot_place]
    simp only [Matrix.row_apply, coord, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
    simp only [← mul_sum, hc, sum_const, card_univ, nsmul_eq_mul,
      sum_ite_eq, mem_univ, ↓reduceIte]
  have total : ∑ i, f i = Fintype.card I * c := by simp [Fintype.sum_prod_type, hc]
  rw [dotProduct_comm, s.dot_place, s.dot_place]
  simp only [entry, s.placed, add_mul, sub_mul, mul_assoc, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, total]
  ring

abbrev Data (I : Type*) := (I → ℚ) × (I → ℚ)

def values (I : Type*) : (ℚ × Data I) →ₗ[ℚ] I × Fin 3 → ℚ where
  toFun p i := ![p.2.1 i.1, p.2.2 i.1, p.1 - p.2.1 i.1 - p.2.2 i.1] i.2
  map_add' p q := by
    funext ⟨i, a⟩
    fin_cases a <;> simp
    ring
  map_smul' r p := by
    funext ⟨i, a⟩
    fin_cases a <;> simp
    ring

def centered (I : Type*) : Data I →ₗ[ℚ] I × Fin 3 → ℚ :=
  (values I).comp (LinearMap.inr ℚ ℚ (Data I))

omit [Fintype I] in
lemma value_sum (p : ℚ × Data I) (i : I) : ∑ a, values I p (i, a) = p.1 := by
  simp [Fin.sum_univ_three, values]

omit [Fintype I] in
lemma recover {p q : ℚ × Data I} (e : values I p = values I q) : p.2 = q.2 :=
  Prod.ext (funext fun i => congrFun e (i, 0)) (funext fun i => congrFun e (i, 1))

omit [Fintype I] in
lemma centered_injective : Function.Injective (centered I) := by
  intro p q e
  exact recover (p := (0, p)) (q := (0, q)) e

omit [Fintype I] in
lemma values_injective [Nonempty I] : Function.Injective (values I) := by
  intro p q e
  obtain ⟨i⟩ := ‹Nonempty I›
  exact Prod.ext (by rw [← value_sum p i, ← value_sum q i, e]) (recover e)

theorem bound_of_nine (h : G.IsSRGWith 99 14 1 2)
    (hs : Disjoint (Set.range s.site) (Set.range t.site)) (hi : 9 ≤ Fintype.card I) :
    Fintype.card I + Fintype.card K ≤ 21 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have a := projection_bound h (s.place.comp (values I)) (t.place.comp (centered K))
    (s.place_injective.comp values_injective) (t.place_injective.comp centered_injective)
    (fun p => ?_) (fun q => ?_) (fun _ _ => s.disjoint_dot t hs _ _)
  · simp only [Data, Module.finrank_prod, Module.finrank_pi, Module.finrank_self] at a
    omega
  · simp only [LinearMap.comp_apply, s.score _ p.1 (value_sum p)]
    have hi' : (9 : ℚ) ≤ Fintype.card I := by exact_mod_cast hi
    have pos := sub_nonneg.mpr hi'
    exact le_add_of_nonneg_right (by positivity)
  · have c (i : K) : ∑ a, centered K q (i, a) = 0 := value_sum (0, q) i
    simp only [LinearMap.comp_apply]
    rw [t.score (centered K q) 0 c]
    simp

theorem bound (h : G.IsSRGWith 99 14 1 2)
    (hs : Disjoint (Set.range s.site) (Set.range t.site)) :
    Fintype.card I + Fintype.card K ≤ 21 := by
  by_cases a : 9 ≤ Fintype.card I
  · exact s.bound_of_nine t h hs a
  by_cases b : 9 ≤ Fintype.card K
  · simpa [add_comm] using t.bound_of_nine s h hs.symm b
  omega

end Family

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem triangle_packing (h : G.IsSRGWith 99 14 1 2) {I K : Type*} [Fintype I] [Fintype K]
    (s : I × Fin 3 ↪ V) (t : K × Fin 3 ↪ V)
    (hs : ∀ i j a b, G.Adj (s (i, a)) (s (j, b)) ↔ i = j ∧ a ≠ b)
    (ht : ∀ i j a b, G.Adj (t (i, a)) (t (j, b)) ↔ i = j ∧ a ≠ b)
    (hd : ∀ i j, s i ≠ t j) :
    Fintype.card I + Fintype.card K ≤ 21 :=
  Family.bound (G := G) ⟨s, hs⟩ ⟨t, ht⟩ h (Set.disjoint_range_iff.mpr hd)

end Conway99.Packing
