module

public import Conway99.TriangleForest

@[expose] public section
set_option autoImplicit false

namespace Conway99.TriangleForest

open Finset Matrix SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def compSize {G : SimpleGraph V} (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i : Fin 45) : ℕ :=
  T.componentSize (e i)

noncomputable def crossEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : TriangleSelection G) (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i j : Fin 45) : ℕ :=
  ((T.componentFinset (e i) ×ˢ T.componentFinset (e j)).filter fun p => G.Adj p.1 p.2).card

noncomputable def componentCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : TriangleSelection G) (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i : Fin 45) : ℕ :=
  ∑ j ∈ Finset.univ.erase i, crossEdges G T e i j

noncomputable def componentLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : TriangleSelection G) (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    Matrix (Fin 45) (Fin 45) ℤ :=
  Matrix.of fun i j =>
    if i = j then (componentCut G T e i : ℤ) else -(crossEdges G T e i j : ℤ)

noncomputable def componentQuotient (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : TriangleSelection G) (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    Matrix (Fin 45) (Fin 45) ℤ :=
  Matrix.diagonal (fun i => (11 : ℤ) * (compSize T e i : ℤ)) - componentLaplacian G T e

def edgeGramInt (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : TriangleSelection G) : Matrix (Fin 54) (Fin 54) ℤ :=
  T.diffMatrixIntᵀ * (G.adjMatrix ℤ + (4 : ℤ) • (1 : Matrix V V ℤ)) * T.diffMatrixInt

section Identities

variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma sum_compSize (hG : G.IsSRGWith 99 14 1 2) (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    ∑ i : Fin 45, compSize T e i = 99 := by
  classical
  have hpart : ∑ i : Fin 45, (T.componentFinset (e i)).card = (Finset.univ : Finset V).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, T.mem_componentFinset, iff_true]
      exact ⟨e.symm (T.edgeGraph.connectedComponentMk v), (Equiv.apply_symm_apply _ _).symm⟩
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hvi hvj
      rw [T.mem_componentFinset] at hvi hvj
      exact hij (e.injective (hvi.symm.trans hvj))
  simpa [compSize, TriangleSelection.componentSize, hG.card] using hpart

omit [Fintype V] [DecidableRel G.Adj] in
lemma sum_trianglesInComponent (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    ∑ i : Fin 45, (T.trianglesInComponent (e i)).card = 27 := by
  classical
  have hpart : ∑ i : Fin 45, (T.trianglesInComponent (e i)).card =
      (Finset.univ : Finset (Fin 27)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
        TriangleSelection.trianglesInComponent, Finset.mem_filter, iff_true]
      exact ⟨e.symm (T.edgeGraph.connectedComponentMk (T.z t)), (Equiv.apply_symm_apply _ _).symm⟩
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t hti htj
      simp only [TriangleSelection.trianglesInComponent, Finset.mem_filter, Finset.mem_univ,
        true_and] at hti htj
      exact hij (e.injective (hti.symm.trans htj))
  simpa using hpart

lemma isolated_count_ge_eighteen (hG : G.IsSRGWith 99 14 1 2) (T : TriangleSelection G)
    (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    18 ≤ (Finset.univ.filter fun i : Fin 45 => compSize T e i = 1).card := by
  let S := Finset.univ.filter fun i : Fin 45 => compSize T e i = 1
  let R := Finset.univ.filter fun i : Fin 45 => ¬ compSize T e i = 1
  have hsplit : ∑ i ∈ S, compSize T e i + ∑ i ∈ R, compSize T e i = 99 := by
    simpa [S, R, sum_compSize hG T e] using Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin 45 => compSize T e i = 1) (fun i => compSize T e i)
  have hS : ∑ i ∈ S, compSize T e i = S.card := by
    calc ∑ i ∈ S, compSize T e i = ∑ _i ∈ S, 1 :=
          Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      _ = S.card := by simp
  have hR : 3 * R.card ≤ ∑ i ∈ R, compSize T e i := by
    calc 3 * R.card = ∑ _i ∈ R, 3 := by simp [mul_comm]
      _ ≤ ∑ i ∈ R, compSize T e i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hne : compSize T e i ≠ 1 := (Finset.mem_filter.mp hi).2
          have hodd := T.componentSize_odd hrank (e i)
          rcases hodd with ⟨m, hm⟩
          change compSize T e i = 2 * m + 1 at hm
          omega
  have hcard : S.card + R.card = 45 := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 45))
      (fun i => compSize T e i = 1) (fun _ => (1 : ℕ))
    simpa [S, R] using h1
  change 18 ≤ S.card
  omega

lemma compSize_bounds (T : TriangleSelection G) (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i : Fin 45) :
    1 ≤ compSize T e i ∧ compSize T e i ≤ 55 := by
  have heq := T.componentSize_eq_two_mul_triangles_add_one hrank (e i)
  have hle : (T.trianglesInComponent (e i)).card ≤ 27 := by
    calc (T.trianglesInComponent (e i)).card ≤ (Finset.univ : Finset (Fin 27)).card :=
          Finset.card_le_univ _
      _ = 27 := by simp
  change 1 ≤ T.componentSize (e i) ∧ T.componentSize (e i) ≤ 55
  omega

lemma prod_compSize_odd (T : TriangleSelection G) (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    Odd (∏ i : Fin 45, compSize T e i) := by
  have h := Finset.prod_induction (fun n : ℕ => Odd n) (fun _ _ ha hb => ha.mul hb) odd_one
    (s := (Finset.univ : Finset (Fin 45))) (f := fun i => compSize T e i)
  exact h fun i _ => T.componentSize_odd hrank (e i)

lemma crossEdges_symm (T : TriangleSelection G) (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent)
    (i j : Fin 45) :
    crossEdges G T e i j = crossEdges G T e j i := by
  unfold crossEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p _ q _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩

lemma sum_crossEdges_row (hG : G.IsSRGWith 99 14 1 2) (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i : Fin 45) :
    ∑ j : Fin 45, crossEdges G T e i j = 14 * compSize T e i := by
  classical
  have h1 : ∀ j : Fin 45, crossEdges G T e i j =
      ∑ u ∈ T.componentFinset (e i), ∑ v ∈ T.componentFinset (e j),
        if G.Adj u v then 1 else 0 := by
    intro j
    unfold crossEdges
    rw [Finset.card_filter, Finset.sum_product]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ u ∈ T.componentFinset (e i),
      ∑ j : Fin 45, ∑ v ∈ T.componentFinset (e j), (if G.Adj u v then (1 : ℕ) else 0) = 14 := by
    intro u _
    rw [← Finset.sum_biUnion]
    · have huniv : Finset.univ.biUnion (fun j : Fin 45 => T.componentFinset (e j)) = Finset.univ := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, T.mem_componentFinset, iff_true]
        exact ⟨e.symm (T.edgeGraph.connectedComponentMk v), (Equiv.apply_symm_apply _ _).symm⟩
      rw [huniv, ← Finset.card_filter,
        show Finset.univ.filter (G.Adj u) = G.neighborFinset u by ext; simp,
        SimpleGraph.card_neighborFinset_eq_degree, hG.regular u]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hva hvb
      rw [T.mem_componentFinset] at hva hvb
      exact hab (e.injective (hva.symm.trans hvb))
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

lemma internal_add_cut (hG : G.IsSRGWith 99 14 1 2) (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i : Fin 45) :
    crossEdges G T e i i + componentCut G T e i = 14 * compSize T e i := by
  unfold componentCut
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact sum_crossEdges_row hG T e i

lemma componentMatrix_transpose_adj_mul (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i j : Fin 45) :
    ((T.componentMatrix e)ᵀ * G.adjMatrix ℚ * T.componentMatrix e) i j =
      (crossEdges G T e i j : ℚ) := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, TriangleSelection.componentMatrix,
    Matrix.of_apply, SimpleGraph.adjMatrix_apply]
  unfold crossEdges
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  have h1 : ∀ u : V,
      (∑ x : V, (if T.edgeGraph.connectedComponentMk x = e i then (1 : ℚ) else 0) *
        (if G.Adj x u then 1 else 0)) *
        (if T.edgeGraph.connectedComponentMk u = e j then 1 else 0) =
      ∑ x : V, (if T.edgeGraph.connectedComponentMk x = e i then (1 : ℚ) else 0) *
        (if T.edgeGraph.connectedComponentMk u = e j then 1 else 0) *
        (if G.Adj x u then 1 else 0) := by
    intro u
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : V => T.edgeGraph.connectedComponentMk u = e i)]
  have hzero1 : ∑ u ∈ Finset.univ.filter (fun u : V => ¬ T.edgeGraph.connectedComponentMk u = e i),
      ∑ v : V, (if T.edgeGraph.connectedComponentMk u = e i then (1 : ℚ) else 0) *
        (if T.edgeGraph.connectedComponentMk v = e j then 1 else 0) *
        (if G.Adj u v then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    simp [(Finset.mem_filter.mp hu).2]
  rw [hzero1, add_zero]
  change ∑ u ∈ T.componentFinset (e i), _ = _
  refine Finset.sum_congr rfl fun u hu => ?_
  have hui : T.edgeGraph.connectedComponentMk u = e i := (T.mem_componentFinset (e i) u).mp hu
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : V => T.edgeGraph.connectedComponentMk v = e j)]
  have hzero2 : ∑ v ∈ Finset.univ.filter (fun v : V => ¬ T.edgeGraph.connectedComponentMk v = e j),
      (if T.edgeGraph.connectedComponentMk u = e i then (1 : ℚ) else 0) *
        (if T.edgeGraph.connectedComponentMk v = e j then 1 else 0) *
        (if G.Adj u v then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    simp [(Finset.mem_filter.mp hv).2]
  rw [hzero2, add_zero]
  change ∑ v ∈ T.componentFinset (e j), _ = _
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvj : T.edgeGraph.connectedComponentMk v = e j := (T.mem_componentFinset (e j) v).mp hv
  simp [hui, hvj]

omit [DecidableRel G.Adj] in
lemma componentMatrix_transpose_ones_mul (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i j : Fin 45) :
    ((T.componentMatrix e)ᵀ * onesMatrix V * T.componentMatrix e) i j =
      (compSize T e i : ℚ) * (compSize T e j : ℚ) := by
  classical
  have hcol : ∀ a : Fin 45, ∑ u : V, T.componentMatrix e u a = (compSize T e a : ℚ) := by
    intro a
    simp only [TriangleSelection.componentMatrix, Matrix.of_apply, Finset.sum_boole]
    rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, onesMatrix, Matrix.of_apply, mul_one]
  rw [← Finset.mul_sum, hcol i, hcol j]

omit [DecidableRel G.Adj] in
lemma componentMatrix_transpose_mul_self (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i j : Fin 45) :
    ((T.componentMatrix e)ᵀ * T.componentMatrix e) i j =
      if i = j then (compSize T e i : ℚ) else 0 := by
  have h := congrFun (congrFun (T.componentMatrixInt_transpose_mul_self e) i) j
  rw [T.componentMatrix_eq_map]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply,
    eq_intCast] at h ⊢
  have hcast : ∑ v, ((T.componentMatrixInt e v i : ℤ) : ℚ) * ((T.componentMatrixInt e v j : ℤ) : ℚ) =
      ((∑ v, T.componentMatrixInt e v i * T.componentMatrixInt e v j : ℤ) : ℚ) := by
    push_cast
    rfl
  rw [hcast, h]
  split_ifs <;> simp [compSize]

theorem complementary_gram_entry (hG : G.IsSRGWith 99 14 1 2) (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i j : Fin 45) :
    ((T.componentMatrix e)ᵀ * ((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e) i j =
      (1 / 7 : ℚ) * ((componentLaplacian G T e i j : ℚ) -
        (if i = j then 11 * (compSize T e i : ℚ) else 0) +
        (2 / 11 : ℚ) * (compSize T e i : ℚ) * (compSize T e j : ℚ)) := by
  have hexp :
      (T.componentMatrix e)ᵀ * ((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e =
        (1 / 7 : ℚ) • ((3 : ℚ) • ((T.componentMatrix e)ᵀ * T.componentMatrix e) -
          (T.componentMatrix e)ᵀ * G.adjMatrix ℚ * T.componentMatrix e +
          (2 / 11 : ℚ) • ((T.componentMatrix e)ᵀ * onesMatrix V * T.componentMatrix e)) := by
    rw [one_sub_projE_formula]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.add_mul, Matrix.sub_mul, Matrix.mul_one]
  rw [hexp]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
    componentMatrix_transpose_mul_self, componentMatrix_transpose_adj_mul,
    componentMatrix_transpose_ones_mul, componentLaplacian, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hcut := internal_add_cut hG T e i
    have hcutQ : (crossEdges G T e i i : ℚ) + (componentCut G T e i : ℚ) =
        14 * (compSize T e i : ℚ) := by exact_mod_cast hcut
    simp only [↓reduceIte, Int.cast_natCast]
    linarith
  · simp only [hij, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
    ring

lemma componentQuotient_map_eq (hG : G.IsSRGWith 99 14 1 2) (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    (componentQuotient G T e).map (Int.castRingHom ℚ) =
      (T.componentMatrix e)ᵀ * (G.adjMatrix ℚ - (3 : ℚ) • (1 : Matrix V V ℚ)) *
        T.componentMatrix e := by
  ext i j
  have hexp :
      (T.componentMatrix e)ᵀ * (G.adjMatrix ℚ - (3 : ℚ) • (1 : Matrix V V ℚ)) *
          T.componentMatrix e =
        (T.componentMatrix e)ᵀ * G.adjMatrix ℚ * T.componentMatrix e -
          (3 : ℚ) • ((T.componentMatrix e)ᵀ * T.componentMatrix e) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hexp]
  simp only [Matrix.map_apply, componentQuotient, componentLaplacian, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    componentMatrix_transpose_adj_mul, componentMatrix_transpose_mul_self, eq_intCast]
  by_cases hij : i = j
  · subst hij
    have hcut := internal_add_cut hG T e i
    have hcutQ : (crossEdges G T e i i : ℚ) + (componentCut G T e i : ℚ) =
        14 * (compSize T e i : ℚ) := by exact_mod_cast hcut
    simp only [↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    linarith
  · simp only [hij, ↓reduceIte, Int.cast_sub, Int.cast_zero, Int.cast_neg, Int.cast_natCast]
    ring

lemma componentQuotient_symm (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    (componentQuotient G T e)ᵀ = componentQuotient G T e := by
  ext i j
  simp only [Matrix.transpose_apply, componentQuotient, componentLaplacian, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, crossEdges_symm T e j i]

lemma componentQuotient_row_sum (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i : Fin 45) :
    ∑ j : Fin 45, componentQuotient G T e i j = 11 * (compSize T e i : ℤ) := by
  simp only [componentQuotient, componentLaplacian, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin 45, (if i = j then (11 : ℤ) * (compSize T e i : ℤ) else 0) =
      11 * (compSize T e i : ℤ) := by
    simp
  have h2 : ∑ j : Fin 45, (if i = j then (componentCut G T e i : ℤ) else -(crossEdges G T e i j : ℤ)) =
      0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        (if i = j then (componentCut G T e i : ℤ) else -(crossEdges G T e i j : ℤ)) =
        -(componentCut G T e i : ℤ) := by
      have hcongr : ∑ j ∈ Finset.univ.erase i,
          (if i = j then (componentCut G T e i : ℤ) else -(crossEdges G T e i j : ℤ)) =
          ∑ j ∈ Finset.univ.erase i, -(crossEdges G T e i j : ℤ) :=
        Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1.symm]
      rw [hcongr, Finset.sum_neg_distrib]
      unfold componentCut
      push_cast
      rfl
    rw [hrest, add_neg_cancel]
  rw [h1, h2, sub_zero]

theorem det_complementary_eq_componentQuotient (hG : G.IsSRGWith 99 14 1 2)
    (T : TriangleSelection G) (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    (T.diffMatrixᵀ * projE G * T.diffMatrix).det =
      ((componentQuotient G T e).det : ℚ) / (11 * 7 ^ 44) ∧
    ((T.componentMatrix e)ᵀ * ((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e).det =
      ((componentQuotient G T e).det : ℚ) / (11 * 7 ^ 44) := by
  let Z := T.componentMatrix e
  let N : Matrix (Fin 45) (Fin 45) ℚ := (7 : ℚ) • (Zᵀ * ((1 : Matrix V V ℚ) - projE G) * Z)
  let Q : Matrix (Fin 45) (Fin 45) ℚ := (componentQuotient G T e).map (Int.castRingHom ℚ)
  let sVec : Fin 45 → ℚ := fun i => (compSize T e i : ℚ)
  let ones45 : Fin 45 → ℚ := fun _ => 1
  have hQ_eq : -Q = N - (2 / 11 : ℚ) • Matrix.vecMulVec sVec sVec := by
    ext i j
    simp only [Q, N, Z, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, sVec]
    rw [complementary_gram_entry hG T e i j]
    simp only [componentQuotient, componentLaplacian, Matrix.map_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply, eq_intCast]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      ring
    · simp only [hij, ↓reduceIte, Int.cast_sub, Int.cast_zero, Int.cast_neg, Int.cast_natCast]
      ring
  have hN_ones : N *ᵥ ones45 = (7 : ℚ) • sVec := by
    funext i
    have hZ_ones : Z *ᵥ ones45 = onesVec V := by
      classical
      funext v
      simp only [Matrix.mulVec, dotProduct, Z, TriangleSelection.componentMatrix, Matrix.of_apply,
        ones45, onesVec, mul_one]
      rw [Finset.sum_eq_single (e.symm (T.edgeGraph.connectedComponentMk v))]
      · simp
      · intro j _ hj
        have hne : T.edgeGraph.connectedComponentMk v ≠ e j :=
          fun h => hj (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hPE_ones : projE G *ᵥ onesVec V = 0 := by
      have h := congrFun (congrArg (fun M : Matrix V V ℚ => M *ᵥ onesVec V)
        (projE_mul_projOne hG))
      have h1 : projOne V *ᵥ onesVec V = onesVec V := by
        funext u
        simp [Matrix.mulVec, dotProduct, projOne, onesMatrix, onesVec, hG.card]
      have h2 : projE G *ᵥ (projOne V *ᵥ onesVec V) = 0 := by
        rw [Matrix.mulVec_mulVec, projE_mul_projOne hG, Matrix.zero_mulVec]
      rwa [h1] at h2
    have hD_ones : ((1 : Matrix V V ℚ) - projE G) *ᵥ onesVec V = onesVec V := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPE_ones, sub_zero]
    have hZt_ones : Zᵀ *ᵥ onesVec V = sVec := by
      classical
      funext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Z,
        TriangleSelection.componentMatrix, Matrix.of_apply, onesVec, mul_one, Finset.sum_boole]
      rfl
    have hfull : N *ᵥ ones45 = (7 : ℚ) • sVec := by
      dsimp only [N]
      rw [Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hZ_ones, hD_ones, hZt_ones]
    exact congrFun hfull i
  have hfactor : -Q = N * ((1 : Matrix (Fin 45) (Fin 45) ℚ) +
      Matrix.replicateCol Unit (-(2 / 77 : ℚ) • ones45) * Matrix.replicateRow Unit sVec) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
    have hrank1 : N * Matrix.replicateCol Unit (-(2 / 77 : ℚ) • ones45) *
        Matrix.replicateRow Unit sVec = -((2 / 11 : ℚ) • Matrix.vecMulVec sVec sVec) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
        Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul, Pi.smul_apply,
        smul_eq_mul, Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
      have hi : ∑ k : Fin 45, N i k * (-(2 / 77 : ℚ) * ones45 k) =
          -(2 / 77 : ℚ) * (N *ᵥ ones45) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hi, hN_ones]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hrank1, ← sub_eq_add_neg, hQ_eq]
  have hdet_factor : (-Q).det = N.det * (-11 / 7 : ℚ) := by
    rw [hfactor, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]
    congr 1
    have hdot : sVec ⬝ᵥ (-(2 / 77 : ℚ) • ones45) = -(18 / 7 : ℚ) := by
      rw [dotProduct_smul, smul_eq_mul]
      have hsum : sVec ⬝ᵥ ones45 = 99 := by
        simp only [dotProduct, sVec, ones45, mul_one]
        exact_mod_cast sum_compSize hG T e
      rw [hsum]
      norm_num
    rw [hdot]
    norm_num
  have hQdet_neg : (-Q).det = -Q.det := by
    rw [Matrix.det_neg, Fintype.card_fin]
    norm_num
  have hQdet_int : Q.det = ((componentQuotient G T e).det : ℚ) :=
    ((Int.castRingHom ℚ).map_det (componentQuotient G T e)).symm
  have hNdet : N.det = 7 ^ 45 * (Zᵀ * ((1 : Matrix V V ℚ) - projE G) * Z).det := by
    dsimp only [N]
    rw [Matrix.det_smul, Fintype.card_fin]
  have hZeq : (Zᵀ * ((1 : Matrix V V ℚ) - projE G) * Z).det =
      ((componentQuotient G T e).det : ℚ) / (11 * 7 ^ 44) := by
    rw [hQdet_neg, hQdet_int, hNdet] at hdet_factor
    have h1 : ((componentQuotient G T e).det : ℚ) =
        (11 * 7 ^ 44 : ℚ) * (Zᵀ * ((1 : Matrix V V ℚ) - projE G) * Z).det := by
      linarith
    rw [h1]
    field_simp
  exact ⟨(T.det_complementary_eq hG hrank e).trans hZeq, hZeq⟩

omit [DecidableRel G.Adj] in
lemma onesMatrix_mul_diffMatrix (T : TriangleSelection G) :
    onesMatrix V * T.diffMatrix = 0 := by
  ext u k
  simp [Matrix.mul_apply, onesMatrix, TriangleSelection.diffMatrix, Finset.sum_sub_distrib]

lemma diffMatrix_transpose_projE_mul (T : TriangleSelection G) :
    T.diffMatrixᵀ * projE G * T.diffMatrix =
      (1 / 7 : ℚ) • ((edgeGramInt G T).map (Int.castRingHom ℚ)) := by
  have hPB : projE G * T.diffMatrix =
      (1 / 7 : ℚ) • ((G.adjMatrix ℚ + (4 : ℚ) • (1 : Matrix V V ℚ)) * T.diffMatrix) := by
    unfold projE
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, onesMatrix_mul_diffMatrix T, smul_zero,
      sub_zero]
  rw [Matrix.mul_assoc, hPB, Matrix.mul_smul, ← Matrix.mul_assoc]
  congr 1
  ext i j
  rw [T.diffMatrix_eq_map]
  simp only [edgeGramInt, Matrix.map_apply, eq_intCast, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1

theorem det_edgeGramInt_rel (hG : G.IsSRGWith 99 14 1 2) (T : TriangleSelection G)
    (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    11 * (edgeGramInt G T).det = 7 ^ 10 * (componentQuotient G T e).det := by
  have h1 : (T.diffMatrixᵀ * projE G * T.diffMatrix).det =
      ((edgeGramInt G T).det : ℚ) / 7 ^ 54 := by
    rw [diffMatrix_transpose_projE_mul T, Matrix.det_smul, Fintype.card_fin]
    have hmap : ((edgeGramInt G T).map (Int.castRingHom ℚ)).det = ((edgeGramInt G T).det : ℚ) :=
      ((Int.castRingHom ℚ).map_det (edgeGramInt G T)).symm
    rw [hmap]
    ring
  have h2 := (det_complementary_eq_componentQuotient hG T hrank e).1
  rw [h1] at h2
  have h3 : (11 * ((edgeGramInt G T).det : ℚ)) = (7 ^ 10 : ℚ) * ((componentQuotient G T e).det : ℚ) := by
    have h4 : ((edgeGramInt G T).det : ℚ) * (11 * 7 ^ 44) =
        ((componentQuotient G T e).det : ℚ) * 7 ^ 54 := by
      have h2' := congrArg (fun x : ℚ => x * (11 * 7 ^ 44 * 7 ^ 54)) h2
      field_simp at h2'
      linarith
    have h5 : (7 ^ 44 : ℚ) * (11 * ((edgeGramInt G T).det : ℚ)) =
        (7 ^ 44 : ℚ) * ((7 ^ 10 : ℚ) * ((componentQuotient G T e).det : ℚ)) := by
      linarith [show (7 ^ 54 : ℚ) = 7 ^ 44 * 7 ^ 10 by norm_num]
    exact mul_left_cancel₀ (by norm_num) h5
  exact_mod_cast h3

lemma edgeGramInt_symm (T : TriangleSelection G) : (edgeGramInt G T)ᵀ = edgeGramInt G T := by
  have hA : (G.adjMatrix ℤ)ᵀ = G.adjMatrix ℤ := by
    ext u v
    simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  unfold edgeGramInt
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, hA, Matrix.mul_assoc]

lemma edgeGramInt_diag (T : TriangleSelection G) (k : Fin 54) :
    edgeGramInt G T k k = 6 := by
  set u := (T.edgeEndpoints k).1 with hu_def
  set v := (T.edgeEndpoints k).2 with hv_def
  have huv : G.Adj u v := T.edgeEndpoints_adj k
  have hne : u ≠ v := huv.ne
  unfold edgeGramInt
  simp only [Matrix.mul_apply, Matrix.transpose_apply, TriangleSelection.diffMatrixInt,
    Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, smul_eq_mul, ← hu_def, ← hv_def]
  have hinner : ∀ w : V,
      ∑ x : V, ((if x = u then (1 : ℤ) else 0) - (if x = v then 1 else 0)) *
        ((if G.Adj x w then 1 else 0) + 4 * (if x = w then 1 else 0)) =
      ((if G.Adj u w then (1 : ℤ) else 0) + 4 * (if u = w then 1 else 0)) -
        ((if G.Adj v w then 1 else 0) + 4 * (if v = w then 1 else 0)) := by
    intro w
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, huv, huv.symm, hne, hne.symm,
    G.loopless.irrefl u, G.loopless.irrefl v]
  norm_num

lemma one_sub_projE_mul_diffMatrix_ne_zero (hG : G.IsSRGWith 99 14 1 2)
    (T : TriangleSelection G) :
    ((1 : Matrix V V ℚ) - projE G) * T.diffMatrix ≠ 0 := by
  intro h0
  let k0 : Fin 54 := 0
  set u := (T.edgeEndpoints k0).1 with hu_def
  set v := (T.edgeEndpoints k0).2 with hv_def
  have huv : G.Adj u v := T.edgeEndpoints_adj k0
  have hne : u ≠ v := huv.ne
  have hcol : projE G *ᵥ T.diffMatrix.col k0 = T.diffMatrix.col k0 := by
    have h1 : (((1 : Matrix V V ℚ) - projE G) * T.diffMatrix).col k0 = 0 := by
      rw [h0]; rfl
    have h2 : ((1 : Matrix V V ℚ) - projE G) *ᵥ T.diffMatrix.col k0 = 0 := by
      funext w
      have := congrFun h1 w
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using this
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h2
    exact h2.symm
  have hmem : T.diffMatrix.col k0 ∈ eigenspaceE G := by
    rw [← range_projE_eq_eigenspaceE hG]
    exact ⟨T.diffMatrix.col k0, hcol⟩
  have heig := (mem_eigenspaceE_iff (T.diffMatrix.col k0)).mp hmem
  have hu := congrFun heig u
  simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, TriangleSelection.diffMatrix,
    Matrix.of_apply, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
    mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← hu_def, ← hv_def,
    G.loopless.irrefl u, huv, hne] at hu
  norm_num at hu

theorem crossEdges_diag_ge (hG : G.IsSRGWith 99 14 1 2) (T : TriangleSelection G)
    (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i : Fin 45) :
    3 * (compSize T e i - 1) ≤ crossEdges G T e i i ∧
      componentCut G T e i ≤ 11 * compSize T e i + 3 := by
  let S := T.trianglesInComponent (e i)
  let E := (T.componentFinset (e i) ×ˢ T.componentFinset (e i)).filter fun p => G.Adj p.1 p.2
  let f : Fin 27 × Fin 6 → V × V := fun p =>
    match p.2.val with
    | 0 => (T.x p.1, T.y p.1)
    | 1 => (T.y p.1, T.x p.1)
    | 2 => (T.x p.1, T.z p.1)
    | 3 => (T.z p.1, T.x p.1)
    | 4 => (T.y p.1, T.z p.1)
    | _ => (T.z p.1, T.y p.1)
  have hmem_xyz : ∀ t ∈ S, T.x t ∈ T.componentFinset (e i) ∧
      T.y t ∈ T.componentFinset (e i) ∧ T.z t ∈ T.componentFinset (e i) := by
    intro t ht
    have hz : T.edgeGraph.connectedComponentMk (T.z t) = e i := by
      simpa [S, TriangleSelection.trianglesInComponent] using ht
    have hx : T.edgeGraph.connectedComponentMk (T.x t) = e i :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj (T.edgeGraph_adj_xz t)).trans hz
    have hy : T.edgeGraph.connectedComponentMk (T.y t) = e i :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj (T.edgeGraph_adj_yz t)).trans hz
    exact ⟨(T.mem_componentFinset (e i) _).mpr hx,
      (T.mem_componentFinset (e i) _).mpr hy,
      (T.mem_componentFinset (e i) _).mpr hz⟩
  have hmaps : ∀ p ∈ S ×ˢ (Finset.univ : Finset (Fin 6)), f p ∈ E := by
    rintro ⟨t, r⟩ hp
    have ht : t ∈ S := (Finset.mem_product.mp hp).1
    obtain ⟨hx, hy, hz⟩ := hmem_xyz t ht
    fin_cases r <;>
      simp [f, E, hx, hy, hz, T.adj_xy t, (T.adj_xy t).symm, T.adj_xz t, (T.adj_xz t).symm,
        T.adj_yz t, (T.adj_yz t).symm]
  have hcommon_uniq : ∀ {u v a b : V}, G.Adj u v →
      G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → a = b := by
    intro u v a b huv hua hva hub hvb
    have hc : Fintype.card (G.commonNeighbors u v) = 1 := hG.of_adj u v huv
    have hle : (G.commonNeighbors u v).toFinset.card ≤ 1 := by
      rw [Set.toFinset_card, hc]
    exact Finset.card_le_one.mp hle a (by simp [SimpleGraph.mem_commonNeighbors, hua, hva])
      b (by simp [SimpleGraph.mem_commonNeighbors, hub, hvb])
  have htri_eq : ∀ {t₁ t₂ : Fin 27} {u v : V},
      u ≠ v → u ∈ ({T.x t₁, T.y t₁, T.z t₁} : Finset V) →
      v ∈ ({T.x t₁, T.y t₁, T.z t₁} : Finset V) →
      u ∈ ({T.x t₂, T.y t₂, T.z t₂} : Finset V) →
      v ∈ ({T.x t₂, T.y t₂, T.z t₂} : Finset V) → t₁ = t₂ := by
    intro t₁ t₂ u v huv hu1 hv1 hu2 hv2
    have hclique : ∀ (t : Fin 27) (a b : V),
        a ∈ ({T.x t, T.y t, T.z t} : Finset V) →
        b ∈ ({T.x t, T.y t, T.z t} : Finset V) → a ≠ b → G.Adj a b := by
      intro t a b ha hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact T.adj_xy t
      · exact T.adj_xz t
      · exact (T.adj_xy t).symm
      · exact (hab rfl).elim
      · exact T.adj_yz t
      · exact (T.adj_xz t).symm
      · exact (T.adj_yz t).symm
      · exact (hab rfl).elim
    have hcard3 : ∀ t : Fin 27, ({T.x t, T.y t, T.z t} : Finset V).card = 3 := by
      intro t
      rw [Finset.card_insert_of_notMem, Finset.card_pair (T.adj_yz t).ne]
      simp [(T.adj_xy t).ne, (T.adj_xz t).ne]
    apply T.distinct
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard3, hcard3])
    intro w hw
    by_cases hwu : w = u
    · rwa [hwu]
    by_cases hwv : w = v
    · rwa [hwv]
    have hpos : 0 < (({T.x t₂, T.y t₂, T.z t₂} : Finset V) \ {u, v}).card := by
      rw [Finset.card_sdiff_of_subset, hcard3, Finset.card_pair huv]
      · omega
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp hpos
    obtain ⟨hw'1, hw'2⟩ := Finset.mem_sdiff.mp hw'
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'2
    have heq : w = w' := hcommon_uniq (hclique t₁ u v hu1 hv1 huv)
      (hclique t₁ u w hu1 hw (Ne.symm hwu)) (hclique t₁ v w hv1 hw (Ne.symm hwv))
      (hclique t₂ u w' hu2 hw'1 (Ne.symm hw'2.1)) (hclique t₂ v w' hv2 hw'1 (Ne.symm hw'2.2))
    rwa [heq]
  have hf_mem : ∀ (t : Fin 27) (r : Fin 6),
      (f (t, r)).1 ∈ ({T.x t, T.y t, T.z t} : Finset V) ∧
      (f (t, r)).2 ∈ ({T.x t, T.y t, T.z t} : Finset V) ∧
      (f (t, r)).1 ≠ (f (t, r)).2 := by
    intro t r
    fin_cases r <;>
      simp [f, (T.adj_xy t).ne, (T.adj_xy t).ne.symm, (T.adj_xz t).ne, (T.adj_xz t).ne.symm,
        (T.adj_yz t).ne, (T.adj_yz t).ne.symm]
  let P : Finset (Fin 27 × Fin 6) := S ×ˢ (Finset.univ : Finset (Fin 6))
  have hinj : Set.InjOn f (P : Set (Fin 27 × Fin 6)) := by
    rintro ⟨t₁, r₁⟩ _ ⟨t₂, r₂⟩ _ hfeq
    obtain ⟨h11, h12, hne1⟩ := hf_mem t₁ r₁
    obtain ⟨h21, h22, _⟩ := hf_mem t₂ r₂
    have ht : t₁ = t₂ := htri_eq hne1 h11 h12 (hfeq ▸ h21) (hfeq ▸ h22)
    subst ht
    have hr : r₁ = r₂ := by
      have hxy := (T.adj_xy t₁).ne
      have hxz := (T.adj_xz t₁).ne
      have hyz := (T.adj_yz t₁).ne
      fin_cases r₁ <;> fin_cases r₂ <;>
        simp [f, hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm] at hfeq ⊢
    exact Prod.ext rfl hr
  have hcard_le : P.card ≤ E.card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  simp only [P, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard_le
  have hE_eq : E.card = crossEdges G T e i i := rfl
  rw [hE_eq] at hcard_le
  have hsize : compSize T e i = 2 * S.card + 1 :=
    T.componentSize_eq_two_mul_triangles_add_one hrank (e i)
  have hcut := internal_add_cut hG T e i
  omega

theorem component_spectral_bounds (hG : G.IsSRGWith 99 14 1 2) (T : TriangleSelection G)
    (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i : Fin 45) :
    11 * crossEdges G T e i i < 33 * compSize T e i + 2 * compSize T e i ^ 2 ∧
    121 * compSize T e i < 11 * componentCut G T e i + 2 * compSize T e i ^ 2 ∧
    2 * compSize T e i ^ 2 ≤ 11 * crossEdges G T e i i + 44 * compSize T e i ∧
    11 * componentCut G T e i + 2 * compSize T e i ^ 2 ≤ 198 * compSize T e i := by
  let Z := T.componentMatrix e
  have hDpos : 0 < (Zᵀ * ((1 : Matrix V V ℚ) - projE G) * Z) i i := by
    let v : V → ℚ := ((1 : Matrix V V ℚ) - projE G) *ᵥ Z.col i
    have hv_ne : v ≠ 0 := by
      intro h0
      let δ : Fin 45 → ℚ := fun j => if j = i then 1 else 0
      have hδ_ne : δ ≠ 0 := by
        intro h
        have := congrFun h i
        simp [δ] at this
      have hmv : (((1 : Matrix V V ℚ) - projE G) * Z) *ᵥ δ = 0 := by
        rw [← h0]
        funext u
        simp [v, δ, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply]
      exact hδ_ne (T.one_sub_projE_mul_componentMatrix_injective hG hrank e
        (by rw [Matrix.mulVecLin_apply, hmv, map_zero]))
    have hdiag : (Zᵀ * ((1 : Matrix V V ℚ) - projE G) * Z) i i = v ⬝ᵥ v := by
      have h1 : (Zᵀ * ((1 : Matrix V V ℚ) - projE G) * Z) =
          (((1 : Matrix V V ℚ) - projE G) * Z)ᵀ * (((1 : Matrix V V ℚ) - projE G) * Z) := by
        calc Zᵀ * ((1 : Matrix V V ℚ) - projE G) * Z
            = Zᵀ * (((1 : Matrix V V ℚ) - projE G) * ((1 : Matrix V V ℚ) - projE G)) * Z := by
                rw [one_sub_projE_mul_self hG]
          _ = (((1 : Matrix V V ℚ) - projE G) * Z)ᵀ * (((1 : Matrix V V ℚ) - projE G) * Z) := by
                rw [Matrix.transpose_mul, one_sub_projE_transpose]
                simp only [Matrix.mul_assoc]
      rw [h1]
      simp only [v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Matrix.col_apply]
    rw [hdiag]
    exact dotProduct_self_pos hv_ne
  have hEnn : 0 ≤ (Zᵀ * projE G * Z) i i := by
    let w : V → ℚ := projE G *ᵥ Z.col i
    have hdiag : (Zᵀ * projE G * Z) i i = w ⬝ᵥ w := by
      have h1 : (Zᵀ * projE G * Z) = (projE G * Z)ᵀ * (projE G * Z) := by
        calc Zᵀ * projE G * Z
            = Zᵀ * (projE G * projE G) * Z := by rw [projE_mul_self hG]
          _ = (projE G * Z)ᵀ * (projE G * Z) := by
                rw [Matrix.transpose_mul, projE_transpose]
                simp only [Matrix.mul_assoc]
      rw [h1]
      simp only [w, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Matrix.col_apply]
    rw [hdiag]
    exact dotProduct_self_nonneg w
  have hDentry := complementary_gram_entry hG T e i i
  rw [hDentry] at hDpos
  simp only [↓reduceIte, componentLaplacian, Matrix.of_apply, Int.cast_natCast] at hDpos
  have hEentry : (Zᵀ * projE G * Z) i i =
      (1 / 7 : ℚ) * ((crossEdges G T e i i : ℚ) + 4 * (compSize T e i : ℚ) -
        (2 / 11 : ℚ) * (compSize T e i : ℚ) * (compSize T e i : ℚ)) := by
    have hexp : Zᵀ * projE G * Z =
        (1 / 7 : ℚ) • (Zᵀ * G.adjMatrix ℚ * Z + (4 : ℚ) • (Zᵀ * Z) -
          (2 / 11 : ℚ) • (Zᵀ * onesMatrix V * Z)) := by
      unfold projE
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_add,
        Matrix.sub_mul, Matrix.add_mul, Matrix.mul_one]
    rw [hexp]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, Z,
      componentMatrix_transpose_adj_mul, componentMatrix_transpose_mul_self,
      componentMatrix_transpose_ones_mul, ↓reduceIte]
    ring
  rw [hEentry] at hEnn
  have hcut := internal_add_cut hG T e i
  have hcutQ : (crossEdges G T e i i : ℚ) + (componentCut G T e i : ℚ) =
      14 * (compSize T e i : ℚ) := by exact_mod_cast hcut
  have h1Q : (11 : ℚ) * (crossEdges G T e i i : ℚ) <
      33 * (compSize T e i : ℚ) + 2 * (compSize T e i : ℚ) ^ 2 := by nlinarith
  have h2Q : (121 : ℚ) * (compSize T e i : ℚ) <
      11 * (componentCut G T e i : ℚ) + 2 * (compSize T e i : ℚ) ^ 2 := by nlinarith
  have h3Q : (2 : ℚ) * (compSize T e i : ℚ) ^ 2 ≤
      11 * (crossEdges G T e i i : ℚ) + 44 * (compSize T e i : ℚ) := by nlinarith
  have h4Q : (11 : ℚ) * (componentCut G T e i : ℚ) + 2 * (compSize T e i : ℚ) ^ 2 ≤
      198 * (compSize T e i : ℚ) := by nlinarith
  exact ⟨by exact_mod_cast h1Q, by exact_mod_cast h2Q,
    by exact_mod_cast h3Q, by exact_mod_cast h4Q⟩

theorem component_partition_arithmetic (hG : G.IsSRGWith 99 14 1 2) (T : TriangleSelection G)
    (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    let s : Fin 45 → ℕ := compSize T e
    let M : Matrix (Fin 45) (Fin 45) ℤ := componentQuotient G T e
    let k : ℤ := (borderedQuotient M (fun i => (s i : ℤ))).det
    (∑ i : Fin 45, s i = 99) ∧
    (∀ i : Fin 45, Odd (s i)) ∧
    (18 ≤ (Finset.univ.filter fun i : Fin 45 => s i = 1).card) ∧
    0 < k ∧
    M.det = 121 * k ∧
    (edgeGramInt G T).det = 11 * 7 ^ 10 * k ∧
    (T.diffMatrixᵀ * projE G * T.diffMatrix).det = (11 * k : ℚ) / 7 ^ 44 ∧
    ((T.componentMatrix e)ᵀ * ((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e).det =
      (11 * k : ℚ) / 7 ^ 44 ∧
    M.det < 11 * 7 ^ 44 * ∏ i : Fin 45, (s i : ℤ) ∧
    (k % 4 = 0 ∨ k % 4 = 1) ∧
    (M.det % 4 = 0 ∨ M.det % 4 = 1) := by
  intro s M k
  have hdet_pos_lt := det_gram_lt_of_proj T.diffMatrix (projE G)
    projE_transpose (projE_mul_self hG)
    (T.projE_mul_diffMatrix_mulVecLin_injective hrank)
    (one_sub_projE_mul_diffMatrix_ne_zero hG T)
  obtain ⟨hdetB_eq, hdetZ_eq⟩ := det_complementary_eq_componentQuotient hG T hrank e
  have hM_eq : M.det = 121 * k := by
    refine det_eq_121_mul_borderedQuotient M (fun i => (s i : ℤ))
      (componentQuotient_symm T e)
      (componentQuotient_row_sum T e) ?_
    exact_mod_cast sum_compSize hG T e
  have hden : (0 : ℚ) < 11 * (7 : ℚ) ^ 44 :=
    mul_pos (by norm_num) (pow_pos (by norm_num) 44)
  have hM_pos_Q : (0 : ℚ) < (M.det : ℚ) := by
    have h1 := hdet_pos_lt.1
    rw [hdetB_eq] at h1
    have h2 := mul_pos h1 hden
    rwa [div_mul_cancel₀ _ hden.ne'] at h2
  have hM_pos : 0 < M.det := Int.cast_pos.mp hM_pos_Q
  have hk_pos : 0 < k := by omega
  have hrel := det_edgeGramInt_rel hG T hrank e
  have hG_eq : (edgeGramInt G T).det = 11 * 7 ^ 10 * k := by
    have h1 : 11 * (edgeGramInt G T).det = 11 * (11 * 7 ^ 10 * k) := by
      rw [hrel, hM_eq]
      ring
    exact mul_left_cancel₀ (by decide) h1
  have hB_k : (T.diffMatrixᵀ * projE G * T.diffMatrix).det = (11 * k : ℚ) / 7 ^ 44 := by
    rw [hdetB_eq, hM_eq]
    have h11 : (11 : ℚ) ≠ 0 := by norm_num
    have hnum : ((121 * k : ℤ) : ℚ) = 11 * (11 * (k : ℚ)) := by push_cast; ring
    rw [hnum, mul_div_mul_left _ _ h11]
  have hZ_k : ((T.componentMatrix e)ᵀ * ((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e).det =
      (11 * k : ℚ) / 7 ^ 44 := by
    rw [hdetZ_eq, hM_eq]
    have h11 : (11 : ℚ) ≠ 0 := by norm_num
    have hnum : ((121 * k : ℤ) : ℚ) = 11 * (11 * (k : ℚ)) := by push_cast; ring
    rw [hnum, mul_div_mul_left _ _ h11]
  have hM_lt : M.det < 11 * 7 ^ 44 * ∏ i : Fin 45, (s i : ℤ) := by
    have hlt := hdet_pos_lt.2
    rw [hdetB_eq, (T.det_gram_eq_prod_componentSize hG e).2] at hlt
    have hQ := (div_lt_iff₀ hden).mp hlt
    rw [mul_comm] at hQ
    have hcast : (((11 * 7 ^ 44 * ∏ i : Fin 45, (s i : ℤ) : ℤ) : ℚ)) =
        (11 * (7 : ℚ) ^ 44) * ∏ i : Fin 45, (s i : ℚ) := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_prod]
      simp [Int.cast_ofNat]
    change (M.det : ℚ) < (11 * (7 : ℚ) ^ 44) * ∏ i : Fin 45, (s i : ℚ) at hQ
    rw [← hcast] at hQ
    exact Int.cast_lt.mp hQ
  have hG_mod4 : (edgeGramInt G T).det % 4 = 0 ∨ (edgeGramInt G T).det % 4 = 3 := by
    have h := det_mod_four_of_symm_even_diag (m := 27) (edgeGramInt G T)
      (edgeGramInt_symm T) (fun j => by rw [edgeGramInt_diag T j]; exact ⟨3, rfl⟩)
    simpa using h
  have hk_mod4 : k % 4 = 0 ∨ k % 4 = 1 := by
    have hc : (11 * 7 ^ 10 : ℤ) % 4 = 3 := by norm_num
    have h1 : (edgeGramInt G T).det % 4 = (3 * (k % 4)) % 4 := by
      rw [hG_eq, Int.mul_emod, hc]
    have haux : ∀ a b : ℤ, b % 4 = (3 * (a % 4)) % 4 →
        (b % 4 = 0 ∨ b % 4 = 3) → (a % 4 = 0 ∨ a % 4 = 1) := by
      intro a b hab hb
      rcases hb with h0 | h3 <;> omega
    exact haux k (edgeGramInt G T).det h1 hG_mod4
  have hM_mod4 : M.det % 4 = 0 ∨ M.det % 4 = 1 := by
    rw [hM_eq]
    have haux : ∀ a : ℤ, (a % 4 = 0 ∨ a % 4 = 1) →
        (121 * a) % 4 = 0 ∨ (121 * a) % 4 = 1 := by
      intro a ha
      rcases ha with h0 | h1 <;> omega
    exact haux k hk_mod4
  exact ⟨sum_compSize hG T e, fun i => T.componentSize_odd hrank (e i),
    isolated_count_ge_eighteen hG T hrank e, hk_pos, hM_eq, hG_eq, hB_k, hZ_k,
    hM_lt, hk_mod4, hM_mod4⟩

end Identities

end Conway99.TriangleForest
