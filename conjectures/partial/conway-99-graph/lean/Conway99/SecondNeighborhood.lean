module

public import Conway99.TriangleGram
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset Matrix

section Projectors

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem finrank_eigenspace_of_projectors (C : Matrix ι ι ℚ) (E : κ → Matrix ι ι ℚ) (θ : κ → ℚ)
    (hθ : Function.Injective θ) (hsum : ∑ i, E i = 1) (hl : ∀ i, C * E i = θ i • E i)
    (hr : ∀ i, E i * C = θ i • E i) (i : κ) :
    (Module.finrank ℚ (Module.End.eigenspace C.mulVecLin (θ i)) : ℚ) = (E i).trace := by
  have horth : ∀ i j, i ≠ j → E i * E j = 0 := by
    intro i j hij
    have h1 : θ i • (E i * E j) = θ j • (E i * E j) := by
      rw [← Matrix.smul_mul, ← hr, Matrix.mul_assoc, hl, Matrix.mul_smul]
    rw [← sub_eq_zero, ← sub_smul] at h1
    exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (hθ.ne hij))
  have hidem : E i * E i = E i := by
    have h1 : E i * ∑ j, E j = E i := by rw [hsum, Matrix.mul_one]
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => horth i j hj.symm)
      (fun h => absurd (Finset.mem_univ i) h)] at h1
    exact h1
  have hrange : Module.End.eigenspace C.mulVecLin (θ i) = LinearMap.range (E i).mulVecLin := by
    ext x
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_range]
    constructor
    · intro hx
      have h0 : ∀ j, j ≠ i → E j *ᵥ x = 0 := by
        intro j hj
        have h1 : θ i • (E j *ᵥ x) = θ j • (E j *ᵥ x) := by
          rw [← Matrix.mulVec_smul, ← hx, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hr,
            Matrix.smul_mulVec]
        rw [← sub_eq_zero, ← sub_smul] at h1
        exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (hθ.ne hj.symm))
      refine ⟨x, ?_⟩
      have h2 : (∑ j, E j) *ᵥ x = x := by rw [hsum, Matrix.one_mulVec]
      rw [Matrix.sum_mulVec, Finset.sum_eq_single i (fun j _ hj => h0 j hj)
        (fun h => absurd (Finset.mem_univ i) h)] at h2
      exact h2
    · rintro ⟨y, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hl,
        Matrix.smul_mulVec]
  have hf : IsIdempotentElem (E i).mulVecLin := by
    change (E i).mulVecLin * (E i).mulVecLin = (E i).mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hidem]
  have htr := (LinearMap.IsIdempotentElem.isProj_range (E i).mulVecLin hf).trace
  rw [Matrix.trace_mulVecLin_eq] at htr
  rw [hrange, htr]

end Projectors

section SecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev FirstNeighbor (G : SimpleGraph V) (u : V) : Type _ := {v // G.Adj u v}

abbrev NonNeighbor (G : SimpleGraph V) (u : V) : Type _ := {v // v ≠ u ∧ ¬ G.Adj u v}

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def nonNeighborMatrix (u : V) : Matrix (NonNeighbor G u) (NonNeighbor G u) ℚ :=
  Matrix.of fun s t => if G.Adj s.1 t.1 then 1 else 0

def linkMatrix (u : V) : Matrix (FirstNeighbor G u) (NonNeighbor G u) ℚ :=
  Matrix.of fun a s => if G.Adj a.1 s.1 then 1 else 0

def matchMatrix (u : V) : Matrix (FirstNeighbor G u) (FirstNeighbor G u) ℚ :=
  Matrix.of fun a b => if G.Adj a.1 b.1 then 1 else 0

def allOnes (m n : Type*) : Matrix m n ℚ := Matrix.of fun _ _ => 1

variable {G}

theorem sum_split (u : V) (f : V → ℚ) :
    ∑ v, f v = f u + ∑ a : FirstNeighbor G u, f a.1 + ∑ s : NonNeighbor G u, f s.1 := by
  have h1 : ∑ a : FirstNeighbor G u, f a.1 = ∑ v ∈ univ.filter (fun v => G.Adj u v), f v :=
    (Finset.sum_subtype _ (fun x => by simp) f).symm
  have h2 : ∑ s : NonNeighbor G u, f s.1 =
      ∑ v ∈ univ.filter (fun v => v ≠ u ∧ ¬ G.Adj u v), f v :=
    (Finset.sum_subtype _ (fun x => by simp) f).symm
  have h3 : (univ.filter fun v => ¬ G.Adj u v) =
      insert u (univ.filter fun v => v ≠ u ∧ ¬ G.Adj u v) := by
    ext v
    by_cases hv : v = u
    · subst hv
      simp [G.not_adj_self]
    · simp [hv]
  rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not univ (fun v => G.Adj u v) f, h3,
    Finset.sum_insert (by simp)]
  ring

theorem adj_paths (hG : IsConway99 G) (x y : V) :
    ∑ v, (if G.Adj x v then (1 : ℚ) else 0) * (if G.Adj v y then 1 else 0) =
      12 * (if x = y then 1 else 0) + 2 - if G.Adj x y then 1 else 0 := by
  have h := adjMatrix_int_sq hG x y
  simp only [SimpleGraph.adjMatrix_apply] at h
  exact_mod_cast h

theorem adj_paths_split (hG : IsConway99 G) (u x y : V) :
    (if G.Adj x u then (1 : ℚ) else 0) * (if G.Adj u y then 1 else 0) +
      ∑ a : FirstNeighbor G u, (if G.Adj x a.1 then (1 : ℚ) else 0) *
        (if G.Adj a.1 y then 1 else 0) +
      ∑ s : NonNeighbor G u, (if G.Adj x s.1 then (1 : ℚ) else 0) *
        (if G.Adj s.1 y then 1 else 0) =
      12 * (if x = y then 1 else 0) + 2 - if G.Adj x y then 1 else 0 := by
  rw [← adj_paths hG, sum_split (G := G) u]

theorem nonNeighbor_sq (hG : IsConway99 G) (u : V) :
    nonNeighborMatrix G u * nonNeighborMatrix G u =
      (12 : ℚ) • 1 + (2 : ℚ) • allOnes _ _ - (linkMatrix G u)ᵀ * linkMatrix G u -
        nonNeighborMatrix G u := by
  ext s t
  have h := adj_paths_split hG u s.1 t.1
  simp only [t.2.2, ↓reduceIte, mul_zero, zero_add] at h
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, nonNeighborMatrix, linkMatrix, allOnes, Matrix.of_apply, smul_eq_mul,
    Matrix.one_apply, Subtype.ext_iff, G.adj_comm _ s.1, mul_one] at h ⊢
  linarith

theorem link_mul_nonNeighbor (hG : IsConway99 G) (u : V) :
    linkMatrix G u * nonNeighborMatrix G u =
      (2 : ℚ) • allOnes _ _ - linkMatrix G u - matchMatrix G u * linkMatrix G u := by
  ext a t
  have h := adj_paths_split hG u a.1 t.1
  have hne : a.1 ≠ t.1 := by
    intro e
    exact t.2.2 (e ▸ a.2)
  simp only [t.2.2, hne, ↓reduceIte, mul_zero, zero_add] at h
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, nonNeighborMatrix, linkMatrix,
    matchMatrix, allOnes, Matrix.of_apply, smul_eq_mul, mul_one]
  linarith

theorem sum_match (hG : IsConway99 G) (u : V) (b : FirstNeighbor G u) :
    ∑ a, matchMatrix G u a b = 1 := by
  have h := adj_paths_split hG u u b.1
  have h1 : ∀ s : NonNeighbor G u, (if G.Adj u s.1 then (1 : ℚ) else 0) = 0 := fun s => by
    simp [s.2.2]
  have h2 : ∀ a : FirstNeighbor G u, (if G.Adj u a.1 then (1 : ℚ) else 0) = 1 := fun a => by
    simp [a.2]
  simp only [h1, h2, G.not_adj_self, b.2, G.ne_of_adj b.2, ↓reduceIte, one_mul, zero_mul,
    Finset.sum_const_zero] at h
  simp only [matchMatrix, Matrix.of_apply]
  linarith

theorem sum_link (hG : IsConway99 G) (u : V) (t : NonNeighbor G u) :
    ∑ a, linkMatrix G u a t = 2 := by
  have h := adj_paths_split hG u u t.1
  have h1 : ∀ s : NonNeighbor G u, (if G.Adj u s.1 then (1 : ℚ) else 0) = 0 := fun s => by
    simp [s.2.2]
  have h2 : ∀ a : FirstNeighbor G u, (if G.Adj u a.1 then (1 : ℚ) else 0) = 1 := fun a => by
    simp [a.2]
  simp only [h1, h2, G.not_adj_self, t.2.2, t.2.1.symm, ↓reduceIte, one_mul, zero_mul,
    Finset.sum_const_zero] at h
  simp only [linkMatrix, Matrix.of_apply]
  linarith

omit [Fintype V] [DecidableEq V] in
theorem match_symm (u : V) : (matchMatrix G u)ᵀ = matchMatrix G u := by
  ext a b
  simp only [Matrix.transpose_apply, matchMatrix, Matrix.of_apply, G.adj_comm b.1 a.1]

omit [Fintype V] [DecidableEq V] in
theorem nonNeighbor_symm (u : V) : (nonNeighborMatrix G u)ᵀ = nonNeighborMatrix G u := by
  ext a b
  simp only [Matrix.transpose_apply, nonNeighborMatrix, Matrix.of_apply, G.adj_comm b.1 a.1]

theorem match_sq (hG : IsConway99 G) (u : V) : matchMatrix G u * matchMatrix G u = 1 := by
  have h01 : ∀ a b, 0 ≤ matchMatrix G u a b := fun a b => by
    simp only [matchMatrix, Matrix.of_apply]
    split_ifs <;> norm_num
  have hs : ∀ a b, matchMatrix G u a b = matchMatrix G u b a := fun a b =>
    congrFun (congrFun (match_symm (G := G) u) b) a
  ext a b
  rw [Matrix.mul_apply]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.one_apply_eq, ← sum_match hG u a]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hs a m]
    simp only [matchMatrix, Matrix.of_apply]
    split_ifs <;> norm_num
  · rw [Matrix.one_apply_ne hab]
    refine Finset.sum_eq_zero fun m _ => ?_
    have h1 := sum_match hG u m
    have h2 : matchMatrix G u a m + matchMatrix G u b m ≤ ∑ x, matchMatrix G u x m := by
      rw [← Finset.sum_pair (f := fun x => matchMatrix G u x m) hab]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => h01 x m
    rw [h1, hs b m] at h2
    simp only [matchMatrix, Matrix.of_apply] at h2 ⊢
    split_ifs at h2 ⊢ <;> first | (norm_num; done) | (norm_num at h2)

theorem link_gram (hG : IsConway99 G) (u : V) :
    linkMatrix G u * (linkMatrix G u)ᵀ =
      (11 : ℚ) • 1 + allOnes _ _ - matchMatrix G u := by
  ext a b
  have h := adj_paths_split hG u a.1 b.1
  have h1 := congrFun (congrFun (match_sq hG u) a) b
  rw [Matrix.mul_apply] at h1
  simp only [matchMatrix, Matrix.of_apply] at h1
  simp only [h1, G.symm a.2, b.2, ↓reduceIte, mul_one, ← Subtype.ext_iff] at h
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, linkMatrix, matchMatrix, allOnes, Matrix.of_apply, smul_eq_mul]
  simp only [G.adj_comm b.1]
  rw [Matrix.one_apply] at h ⊢
  linarith

theorem card_firstNeighbor (hG : IsConway99 G) (u : V) :
    Fintype.card (FirstNeighbor G u) = 14 := by
  rw [Fintype.card_subtype, ← hG.degree_eq u]
  rfl

theorem card_nonNeighbor (hG : IsConway99 G) (u : V) :
    (Fintype.card (NonNeighbor G u) : ℚ) = 84 := by
  have h := sum_split (G := G) u fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, hG.card_eq, card_firstNeighbor hG u,
    nsmul_eq_mul, mul_one] at h
  push_cast at h
  linarith

theorem nonNeighbor_mul_ones (hG : IsConway99 G) (u : V) :
    nonNeighborMatrix G u * allOnes _ (NonNeighbor G u) = (12 : ℚ) • allOnes _ _ := by
  ext s t
  have h1 : ∑ v, (if G.Adj s.1 v then (1 : ℚ) else 0) = 14 := by
    have h := sum_adj hG s.1
    simp only [SimpleGraph.adjMatrix_apply] at h
    exact_mod_cast h
  rw [sum_split (G := G) u] at h1
  have h2 := sum_link hG u s
  simp only [linkMatrix, Matrix.of_apply] at h2
  have h3 : ¬ G.Adj s.1 u := fun h => s.2.2 (G.symm h)
  simp only [h3, ↓reduceIte, G.adj_comm s.1 (Subtype.val _ : V)] at h1
  simp only [Matrix.mul_apply, nonNeighborMatrix, allOnes, Matrix.of_apply, mul_one,
    Matrix.smul_apply, smul_eq_mul, G.adj_comm s.1]
  linarith

theorem ones_mul_nonNeighbor (hG : IsConway99 G) (u : V) :
    allOnes (NonNeighbor G u) _ * nonNeighborMatrix G u = (12 : ℚ) • allOnes _ _ := by
  have h := congrArg Matrix.transpose (nonNeighbor_mul_ones hG u)
  rw [Matrix.transpose_mul, nonNeighbor_symm] at h
  exact h

theorem link_transpose_mul_ones (hG : IsConway99 G) (u : V) (κ : Type*) :
    (linkMatrix G u)ᵀ * allOnes _ κ = (2 : ℚ) • allOnes _ κ := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.transpose_apply, allOnes, Matrix.of_apply, mul_one,
    Matrix.smul_apply, smul_eq_mul]
  exact sum_link hG u s

theorem match_mul_ones (hG : IsConway99 G) (u : V) (κ : Type*) :
    matchMatrix G u * allOnes _ κ = allOnes _ κ := by
  ext a t
  have h := sum_match hG u a
  simp only [Matrix.mul_apply, allOnes, Matrix.of_apply, mul_one]
  rw [← h]
  exact Finset.sum_congr rfl fun b _ => congrFun (congrFun (match_symm (G := G) u) b) a

def linkGram (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Matrix (NonNeighbor G u) (NonNeighbor G u) ℚ := (linkMatrix G u)ᵀ * linkMatrix G u

def twistedGram (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Matrix (NonNeighbor G u) (NonNeighbor G u) ℚ :=
  (linkMatrix G u)ᵀ * (matchMatrix G u * linkMatrix G u)

theorem linkGram_mul (hG : IsConway99 G) (u : V) : linkGram G u * nonNeighborMatrix G u =
    (4 : ℚ) • allOnes _ _ - linkGram G u - twistedGram G u := by
  rw [linkGram, Matrix.mul_assoc, link_mul_nonNeighbor hG, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_smul, link_transpose_mul_ones hG, twistedGram]
  module

theorem twistedGram_mul (hG : IsConway99 G) (u : V) : twistedGram G u * nonNeighborMatrix G u =
    (4 : ℚ) • allOnes _ _ - linkGram G u - twistedGram G u := by
  rw [twistedGram, Matrix.mul_assoc, Matrix.mul_assoc, link_mul_nonNeighbor hG]
  simp only [Matrix.mul_sub, Matrix.mul_smul, match_mul_ones hG, link_transpose_mul_ones hG]
  rw [← Matrix.mul_assoc (matchMatrix G u), match_sq hG, Matrix.one_mul, linkGram]
  module

omit [DecidableEq V] in
theorem linkGram_symm (u : V) : (linkGram G u)ᵀ = linkGram G u := by
  rw [linkGram, Matrix.transpose_mul, Matrix.transpose_transpose]

omit [DecidableEq V] in
theorem twistedGram_symm (u : V) : (twistedGram G u)ᵀ = twistedGram G u := by
  rw [twistedGram, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    match_symm, Matrix.mul_assoc]

theorem mul_linkGram (hG : IsConway99 G) (u : V) : nonNeighborMatrix G u * linkGram G u =
    (4 : ℚ) • allOnes _ _ - linkGram G u - twistedGram G u := by
  have h := congrArg Matrix.transpose (linkGram_mul hG u)
  rw [Matrix.transpose_mul, linkGram_symm, nonNeighbor_symm, Matrix.transpose_sub,
    Matrix.transpose_sub, linkGram_symm, twistedGram_symm] at h
  exact h

theorem mul_twistedGram (hG : IsConway99 G) (u : V) : nonNeighborMatrix G u * twistedGram G u =
    (4 : ℚ) • allOnes _ _ - linkGram G u - twistedGram G u := by
  have h := congrArg Matrix.transpose (twistedGram_mul hG u)
  rw [Matrix.transpose_mul, twistedGram_symm, nonNeighbor_symm, Matrix.transpose_sub,
    Matrix.transpose_sub, linkGram_symm, twistedGram_symm] at h
  exact h

theorem trace_allOnes (ι : Type*) [Fintype ι] : (allOnes ι ι).trace = Fintype.card ι := by
  simp [Matrix.trace, allOnes]

omit [DecidableEq V] in
theorem trace_match (u : V) : (matchMatrix G u).trace = 0 := by
  simp [Matrix.trace, matchMatrix, G.not_adj_self]

theorem trace_nonNeighbor (u : V) : (nonNeighborMatrix G u).trace = 0 := by
  simp [Matrix.trace, nonNeighborMatrix, G.not_adj_self]

theorem trace_linkGram (hG : IsConway99 G) (u : V) : (linkGram G u).trace = 168 := by
  rw [linkGram, Matrix.trace_mul_comm, link_gram hG, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_one, trace_allOnes, trace_match, card_firstNeighbor hG]
  norm_num

theorem trace_twistedGram (hG : IsConway99 G) (u : V) : (twistedGram G u).trace = 0 := by
  rw [twistedGram, Matrix.trace_mul_comm, Matrix.mul_assoc, link_gram hG, Matrix.mul_sub,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, match_sq hG, match_mul_ones hG,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, trace_allOnes,
    trace_match, card_firstNeighbor hG]
  norm_num

def nonNeighborEigenvalue : Fin 5 → ℚ := ![12, 3, 0, -2, -4]

def nonNeighborMultiplicity : Fin 5 → ℕ := ![1, 40, 7, 6, 30]

def nonNeighborProjector (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Fin 5 → Matrix (NonNeighbor G u) (NonNeighbor G u) ℚ :=
  ![(1 / 84 : ℚ) • allOnes _ _,
    (4 / 7 : ℚ) • 1 + (1 / 7 : ℚ) • nonNeighborMatrix G u - (2 / 105 : ℚ) • allOnes _ _ -
      (4 / 105 : ℚ) • linkGram G u + (1 / 105 : ℚ) • twistedGram G u,
    (1 / 24 : ℚ) • linkGram G u - (1 / 24 : ℚ) • twistedGram G u,
    (1 / 20 : ℚ) • linkGram G u + (1 / 20 : ℚ) • twistedGram G u - (1 / 35 : ℚ) • allOnes _ _,
    (3 / 7 : ℚ) • 1 - (1 / 7 : ℚ) • nonNeighborMatrix G u + (1 / 28 : ℚ) • allOnes _ _ -
      (3 / 56 : ℚ) • linkGram G u - (1 / 56 : ℚ) • twistedGram G u]

theorem finrank_nonNeighbor_eigenspace (hG : IsConway99 G) (u : V) (i : Fin 5) :
    Module.finrank ℚ (Module.End.eigenspace (nonNeighborMatrix G u).mulVecLin
      (nonNeighborEigenvalue i)) = nonNeighborMultiplicity i := by
  have hsq : nonNeighborMatrix G u * nonNeighborMatrix G u =
      (12 : ℚ) • 1 + (2 : ℚ) • allOnes _ _ - linkGram G u - nonNeighborMatrix G u :=
    nonNeighbor_sq hG u
  have h := finrank_eigenspace_of_projectors (nonNeighborMatrix G u) (nonNeighborProjector G u)
    nonNeighborEigenvalue ?_ ?_ ?_ ?_ i
  · have htr : (nonNeighborProjector G u i).trace = nonNeighborMultiplicity i := by
      fin_cases i <;>
        simp only [nonNeighborProjector, nonNeighborMultiplicity, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Matrix.cons_val, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_one, trace_allOnes, trace_nonNeighbor, trace_linkGram hG,
          trace_twistedGram hG, card_nonNeighbor hG, smul_eq_mul] <;>
        norm_num
    rw [htr] at h
    exact_mod_cast h
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [nonNeighborEigenvalue] at hab)
  · rw [Fin.sum_univ_five]
    simp only [nonNeighborProjector, Matrix.cons_val]
    module
  · intro j
    fin_cases j <;>
      simp only [nonNeighborProjector, nonNeighborEigenvalue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_one, hsq, nonNeighbor_mul_ones hG, mul_linkGram hG, mul_twistedGram hG] <;>
      module
  · intro j
    fin_cases j <;>
      simp only [nonNeighborProjector, nonNeighborEigenvalue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.one_mul, hsq, ones_mul_nonNeighbor hG, linkGram_mul hG, twistedGram_mul hG] <;>
      module

theorem trace_nonNeighbor_cube (hG : IsConway99 G) (u : V) :
    (nonNeighborMatrix G u * nonNeighborMatrix G u * nonNeighborMatrix G u).trace = 840 := by
  have hsq : nonNeighborMatrix G u * nonNeighborMatrix G u =
      (12 : ℚ) • 1 + (2 : ℚ) • allOnes _ _ - linkGram G u - nonNeighborMatrix G u :=
    nonNeighbor_sq hG u
  rw [hsq, Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, hsq, ones_mul_nonNeighbor hG, linkGram_mul hG]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    trace_allOnes, trace_nonNeighbor, trace_linkGram hG, trace_twistedGram hG,
    card_nonNeighbor hG, smul_eq_mul]
  norm_num

end SecondNeighborhood

end Conway99
