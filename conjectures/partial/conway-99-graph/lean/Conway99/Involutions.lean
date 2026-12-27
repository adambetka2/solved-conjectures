module

public import Conway99.Automorphisms
public import Conway99.Hanging
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset Matrix

section TraceCongruence

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma exists_nat_trace_of_idempotent (Q : Matrix V V ℝ) (hQ : Q * Q = Q) :
    ∃ n : ℕ, Q.trace = n := by
  have hf : IsIdempotentElem Q.mulVecLin := by
    change Q.mulVecLin * Q.mulVecLin = Q.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hQ]
  have htr := (LinearMap.IsIdempotentElem.isProj_range Q.mulVecLin hf).trace
  rw [Matrix.trace_mulVecLin_eq] at htr
  exact ⟨_, htr⟩

def autMatrix {G : SimpleGraph V} (σ : SimpleGraph.Aut G) : Matrix V V ℝ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

def onesMatrix (V : Type*) : Matrix V V ℝ :=
  Matrix.of fun _ _ => 1

def movedToNeighborFinset {G : SimpleGraph V} [DecidableRel G.Adj] (σ : SimpleGraph.Aut G) :
    Finset V :=
  Finset.univ.filter (fun v => G.Adj v (σ v))

lemma autMatrix_mul_apply {G : SimpleGraph V} (σ : SimpleGraph.Aut G) (M : Matrix V V ℝ)
    (i j : V) : (autMatrix σ * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply]
  simp [autMatrix]

lemma mul_autMatrix_apply {G : SimpleGraph V} (σ : SimpleGraph.Aut G)
    (hσ : ∀ x, σ (σ x) = x) (M : Matrix V V ℝ) (i j : V) :
    (M * autMatrix σ) i j = M i (σ j) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : V, M i k * autMatrix σ k j = if k = σ j then M i k else 0 := by
    intro k
    by_cases hk : k = σ j
    · subst hk
      simp [autMatrix, hσ]
    · have hne : σ k ≠ j := by
        intro h
        apply hk
        rw [← h, hσ]
      simp [autMatrix, hk, hne]
  simp_rw [hterm]
  simp

lemma autMatrix_mul_self {G : SimpleGraph V} (σ : SimpleGraph.Aut G) (hσ : ∀ x, σ (σ x) = x) :
    autMatrix σ * autMatrix σ = 1 := by
  ext i j
  rw [autMatrix_mul_apply]
  by_cases hij : i = j
  · subst hij
    simp [autMatrix, hσ]
  · simp [autMatrix, hσ, hij]

lemma autMatrix_mul_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj] (σ : SimpleGraph.Aut G)
    (hσ : ∀ x, σ (σ x) = x) :
    autMatrix σ * G.adjMatrix ℝ = G.adjMatrix ℝ * autMatrix σ := by
  ext i j
  rw [autMatrix_mul_apply, mul_autMatrix_apply σ hσ]
  have h : G.Adj (σ i) j ↔ G.Adj i (σ j) := by
    have := σ.map_rel_iff (a := i) (b := σ j)
    rw [hσ] at this
    exact this
  simp [SimpleGraph.adjMatrix_apply, h]

lemma autMatrix_mul_onesMatrix {G : SimpleGraph V} (σ : SimpleGraph.Aut G) :
    autMatrix σ * onesMatrix V = onesMatrix V := by
  ext i j
  rw [autMatrix_mul_apply]
  simp [onesMatrix]

lemma onesMatrix_mul_autMatrix {G : SimpleGraph V} (σ : SimpleGraph.Aut G)
    (hσ : ∀ x, σ (σ x) = x) :
    onesMatrix V * autMatrix σ = onesMatrix V := by
  ext i j
  rw [mul_autMatrix_apply σ hσ]
  simp [onesMatrix]

lemma trace_autMatrix {G : SimpleGraph V} (σ : SimpleGraph.Aut G) :
    (autMatrix σ).trace = ((fixedFinset σ).card : ℝ) := by
  simp [Matrix.trace, autMatrix, fixedFinset, Finset.sum_boole]

lemma trace_autMatrix_mul_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : SimpleGraph.Aut G) :
    (autMatrix σ * G.adjMatrix ℝ).trace = ((movedToNeighborFinset σ).card : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, autMatrix_mul_apply, SimpleGraph.adjMatrix_apply,
    Finset.sum_boole, movedToNeighborFinset]
  congr 2
  ext v
  simp [G.adj_comm (σ v) v]

omit [DecidableEq V] in
lemma trace_onesMatrix : (onesMatrix V).trace = (Fintype.card V : ℝ) := by
  simp [Matrix.trace, onesMatrix]

lemma srg_adj_mul_onesMatrix {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) :
    G.adjMatrix ℝ * onesMatrix V = (k : ℝ) • onesMatrix V := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [onesMatrix, Matrix.of_apply, mul_one, SimpleGraph.adjMatrix_apply, Finset.sum_boole,
    Matrix.smul_apply, smul_eq_mul]
  change ((G.neighborFinset i).card : ℝ) = (k : ℝ)
  rw [← SimpleGraph.degree, hG.degree_eq i]

lemma srg_onesMatrix_mul_adj {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) :
    onesMatrix V * G.adjMatrix ℝ = (k : ℝ) • onesMatrix V := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [onesMatrix, Matrix.of_apply, one_mul, SimpleGraph.adjMatrix_apply, Finset.sum_boole,
    Matrix.smul_apply, smul_eq_mul, mul_one]
  have hset : Finset.univ.filter (fun x : V => G.Adj x j) = G.neighborFinset j := by
    ext x
    simp [G.adj_comm x j]
  rw [hset]
  change ((G.neighborFinset j).card : ℝ) = (k : ℝ)
  rw [← SimpleGraph.degree, hG.degree_eq j]

omit [DecidableEq V] in
lemma onesMatrix_mul_self : onesMatrix V * onesMatrix V = (Fintype.card V : ℝ) • onesMatrix V := by
  ext i j
  rw [Matrix.mul_apply]
  simp [onesMatrix]

theorem involution_trace_congruence {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : ∀ x, σ (σ x) = x) :
    14 ∣ (movedToNeighborFinset σ).card + 4 * (fixedFinset σ).card + 360 := by
  set A := G.adjMatrix ℝ with hA
  set J := onesMatrix V with hJ
  set P := autMatrix σ with hP
  have hcard : (Fintype.card V : ℝ) = 99 := by
    have := hG.card_eq
    exact_mod_cast this
  have hAA : A * A = (2 : ℝ) • J + (12 : ℝ) • (1 : Matrix V V ℝ) - A := by
    have h := srg_adj_sq hG
    dsimp only at h
    have h' : A * A + (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) • A +
        (((2 : ℕ) : ℝ) - ((14 : ℕ) : ℝ)) • (1 : Matrix V V ℝ) = ((2 : ℕ) : ℝ) • J := h
    push_cast at h'
    have h'' : A * A = (2 : ℝ) • J - ((2 : ℝ) - 1) • A - ((2 : ℝ) - 14) • (1 : Matrix V V ℝ) := by
      rw [← h']
      abel
    rw [h'']
    module
  have hAJ : A * J = (14 : ℝ) • J := by
    have h := srg_adj_mul_onesMatrix hG
    simpa using h
  have hJA : J * A = (14 : ℝ) • J := by
    have h := srg_onesMatrix_mul_adj hG
    simpa using h
  have hJJ : J * J = (99 : ℝ) • J := by
    rw [hJ, onesMatrix_mul_self, hcard]
  have hPP : P * P = 1 := autMatrix_mul_self σ hσ
  have hPA : P * A = A * P := autMatrix_mul_adjMatrix σ hσ
  have hPJ : P * J = J := autMatrix_mul_onesMatrix σ
  have hJP : J * P = J := onesMatrix_mul_autMatrix σ hσ
  set E : Matrix V V ℝ := (1 / 7 : ℝ) • (A + (4 : ℝ) • (1 : Matrix V V ℝ)) - (2 / 77 : ℝ) • J
    with hE
  have hEE : E * E = E := by
    simp only [hE, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hAA, hAJ, hJA, hJJ,
      smul_smul, smul_add, smul_sub]
    module
  have hPE : P * E = E * P := by
    simp only [hE, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hPA, hPJ, hJP]
  have h1 : E * (P * E) = P * E := by
    rw [← Matrix.mul_assoc, ← hPE, Matrix.mul_assoc, hEE]
  have h2 : P * E * E = P * E := by
    rw [Matrix.mul_assoc, hEE]
  have h3 : P * E * (P * E) = E := by
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
  set Q : Matrix V V ℝ := (1 / 2 : ℝ) • (E + P * E) with hQ
  have hQQ : Q * Q = Q := by
    simp only [hQ, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hEE, h1, h2,
      h3, smul_smul, smul_add]
    module
  obtain ⟨n, hn⟩ := exists_nat_trace_of_idempotent Q hQQ
  have htrA : A.trace = 0 := by
    simp [Matrix.trace, hA, G.not_adj_self]
  have htrJ : J.trace = 99 := by
    rw [hJ, trace_onesMatrix, hcard]
  have htr1 : (1 : Matrix V V ℝ).trace = 99 := by
    rw [Matrix.trace_one, hcard]
  have htrP : P.trace = ((fixedFinset σ).card : ℝ) := trace_autMatrix σ
  have htrPA : (P * A).trace = ((movedToNeighborFinset σ).card : ℝ) :=
    trace_autMatrix_mul_adjMatrix σ
  have htrQ : Q.trace = (((movedToNeighborFinset σ).card : ℝ) +
      4 * ((fixedFinset σ).card : ℝ) + 360) / 14 := by
    simp only [hQ, hE, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.mul_sub,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hPJ, htrA, htrJ, htr1, htrP, htrPA,
      smul_eq_mul]
    ring
  rw [htrQ] at hn
  have hnat : (movedToNeighborFinset σ).card + 4 * (fixedFinset σ).card + 360 = 14 * n := by
    have h : (((movedToNeighborFinset σ).card + 4 * (fixedFinset σ).card + 360 : ℕ) : ℝ) =
        ((14 * n : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  exact ⟨n, hnat⟩

end TraceCongruence

section InvolutionCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

def fixedNeighbors {G : SimpleGraph V} [DecidableRel G.Adj] (σ : SimpleGraph.Aut G) (f : V) :
    Finset V :=
  (G.neighborFinset f).filter (fun a => σ a = a)

def flippedNeighbors {G : SimpleGraph V} [DecidableRel G.Adj] (σ : SimpleGraph.Aut G) (f : V) :
    Finset V :=
  (G.neighborFinset f).filter (fun a => G.Adj a (σ a))

def swappedNeighbors {G : SimpleGraph V} [DecidableRel G.Adj] (σ : SimpleGraph.Aut G) (f : V) :
    Finset V :=
  (G.neighborFinset f).filter (fun a => σ a ≠ a ∧ ¬ G.Adj a (σ a))

def fixedNonNeighbors {G : SimpleGraph V} [DecidableRel G.Adj] (σ : SimpleGraph.Aut G) (f : V) :
    Finset V :=
  (nonNeighborFinset G f).filter (fun w => σ w = w)

lemma card_neighbors_split {G : SimpleGraph V} [DecidableRel G.Adj] (σ : SimpleGraph.Aut G)
    (f : V) :
    (G.neighborFinset f).card =
      (fixedNeighbors σ f).card + (flippedNeighbors σ f).card + (swappedNeighbors σ f).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := G.neighborFinset f)
    (fun a => σ a = a)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (G.neighborFinset f).filter (fun a => ¬ σ a = a)) (fun a => G.Adj a (σ a))
  have h3 : ((G.neighborFinset f).filter (fun a => ¬ σ a = a)).filter (fun a => G.Adj a (σ a)) =
      flippedNeighbors σ f := by
    ext a
    simp only [flippedNeighbors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨ha, _⟩, hadj⟩
      exact ⟨ha, hadj⟩
    · rintro ⟨ha, hadj⟩
      exact ⟨⟨ha, fun h => G.ne_of_adj hadj h.symm⟩, hadj⟩
  have h4 : ((G.neighborFinset f).filter (fun a => ¬ σ a = a)).filter
      (fun a => ¬ G.Adj a (σ a)) = swappedNeighbors σ f := by
    ext a
    simp only [swappedNeighbors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨ha, hne⟩, hadj⟩
      exact ⟨ha, hne, hadj⟩
    · rintro ⟨ha, hne, hadj⟩
      exact ⟨⟨ha, hne⟩, hadj⟩
  rw [h3, h4] at h2
  unfold fixedNeighbors
  omega

lemma card_fixedFinset_split {G : SimpleGraph V} [DecidableRel G.Adj] (σ : SimpleGraph.Aut G)
    {f : V} (hf : σ f = f) :
    (fixedFinset σ).card = 1 + (fixedNeighbors σ f).card + (fixedNonNeighbors σ f).card := by
  have hpart : fixedFinset σ = insert f (fixedNeighbors σ f ∪ fixedNonNeighbors σ f) := by
    ext x
    simp only [fixedFinset, fixedNeighbors, fixedNonNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union,
      SimpleGraph.mem_neighborFinset, mem_nonNeighborFinset]
    constructor
    · intro hx
      by_cases hxf : x = f
      · exact Or.inl hxf
      · by_cases hadj : G.Adj f x
        · exact Or.inr (Or.inl ⟨hadj, hx⟩)
        · exact Or.inr (Or.inr ⟨⟨hxf, hadj⟩, hx⟩)
    · rintro (rfl | ⟨_, hx⟩ | ⟨_, hx⟩)
      · exact hf
      · exact hx
      · exact hx
  have hnot : f ∉ fixedNeighbors σ f ∪ fixedNonNeighbors σ f := by
    simp [fixedNeighbors, fixedNonNeighbors, G.not_adj_self]
  have hdisj : Disjoint (fixedNeighbors σ f) (fixedNonNeighbors σ f) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [fixedNeighbors, fixedNonNeighbors, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset, mem_nonNeighborFinset] at hx1 hx2
    exact hx2.1.2 hx1.1
  rw [hpart, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj]
  omega

omit [Fintype V] [DecidableEq V] in
lemma adj_fixed_iff {G : SimpleGraph V} (σ : SimpleGraph.Aut G) {f : V} (hf : σ f = f) (a : V) :
    G.Adj f (σ a) ↔ G.Adj f a := by
  have h := σ.map_rel_iff (a := f) (b := a)
  rwa [hf] at h

theorem card_moved_eq_sum_flipped {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : ∀ x, σ (σ x) = x) :
    (movedToNeighborFinset σ).card = ∑ f ∈ fixedFinset σ, (flippedNeighbors σ f).card := by
  have hfiber : ∀ v ∈ movedToNeighborFinset σ,
      ((fixedFinset σ).filter (fun f => G.Adj f v)).card = 1 := by
    intro v hv
    simp only [movedToNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hG.card_commonNeighborFinset_adj hv)
    have hcmem : c ∈ G.commonNeighborFinset v (σ v) := by rw [hc]; simp
    have hcadj := (SimpleGraph.mem_commonNeighborFinset G).mp hcmem
    rw [Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_singleton, fixedFinset, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hf, hfv⟩
      have hfσ : G.Adj f (σ v) := (adj_fixed_iff σ hf v).mpr hfv
      have hmem : f ∈ G.commonNeighborFinset v (σ v) := by
        rw [SimpleGraph.mem_commonNeighborFinset]
        exact ⟨G.symm hfv, G.symm hfσ⟩
      rw [hc, Finset.mem_singleton] at hmem
      exact hmem
    · rintro rfl
      refine ⟨?_, G.symm hcadj.1⟩
      have h1 : G.Adj v (σ f) := by
        have h := σ.map_rel_iff (a := σ v) (b := f)
        rw [hσ] at h
        exact h.mpr hcadj.2
      have h2 : G.Adj (σ v) (σ f) := σ.map_rel_iff.mpr hcadj.1
      have hmem : σ f ∈ G.commonNeighborFinset v (σ v) := by
        rw [SimpleGraph.mem_commonNeighborFinset]
        exact ⟨h1, h2⟩
      rw [hc, Finset.mem_singleton] at hmem
      exact hmem
  have hdouble :
      ∑ v ∈ movedToNeighborFinset σ, ((fixedFinset σ).filter (fun f => G.Adj f v)).card =
      ∑ f ∈ fixedFinset σ, ((movedToNeighborFinset σ).filter (fun v => G.Adj f v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hflip : ∀ f : V,
      (movedToNeighborFinset σ).filter (fun v => G.Adj f v) = flippedNeighbors σ f := by
    intro f
    ext v
    simp only [movedToNeighborFinset, flippedNeighbors, Finset.mem_filter, Finset.mem_univ,
      true_and, SimpleGraph.mem_neighborFinset]
    exact and_comm
  calc (movedToNeighborFinset σ).card
      = ∑ _v ∈ movedToNeighborFinset σ, 1 := by simp
    _ = ∑ v ∈ movedToNeighborFinset σ, ((fixedFinset σ).filter (fun f => G.Adj f v)).card :=
        Finset.sum_congr rfl (fun v hv => (hfiber v hv).symm)
    _ = ∑ f ∈ fixedFinset σ, ((movedToNeighborFinset σ).filter (fun v => G.Adj f v)).card :=
        hdouble
    _ = ∑ f ∈ fixedFinset σ, (flippedNeighbors σ f).card := by simp_rw [hflip]

lemma card_fixedNonNeighbors_adj_flipped {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) {f : V} (hf : σ f = f) {a : V}
    (ha : a ∈ flippedNeighbors σ f) :
    ((fixedNonNeighbors σ f).filter (G.Adj a)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw haw
  simp only [flippedNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ha
  simp only [fixedNonNeighbors, Finset.mem_filter] at hw
  obtain ⟨_, _, hloc⟩ := conway99_local_structure hG
  obtain ⟨_, _, _, _, _, hMnonadj, _⟩ := hloc f
  have hσa : G.Adj f (σ a) := (adj_fixed_iff σ hf a).mpr ha.1
  have hwσa : G.Adj w (σ a) := by
    have h := σ.map_rel_iff (a := w) (b := a)
    rw [hw.2] at h
    exact h.mpr (G.symm haw)
  exact hMnonadj w hw.1 a (G.mem_neighborFinset.mpr ha.1) (σ a) (G.mem_neighborFinset.mpr hσa)
    (G.symm haw) hwσa (G.ne_of_adj ha.2) ha.2

lemma card_fixedNonNeighbors_adj_swapped {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : ∀ x, σ (σ x) = x) {f : V}
    (hf : σ f = f) {a : V} (ha : a ∈ swappedNeighbors σ f) :
    ((fixedNonNeighbors σ f).filter (G.Adj a)).card = 1 := by
  simp only [swappedNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ha
  obtain ⟨hfa, hne, hnadj⟩ := ha
  have hσa : G.Adj f (σ a) := (adj_fixed_iff σ hf a).mpr hfa
  have hcard := hG.card_commonNeighborFinset_not_adj (Ne.symm hne) hnadj
  have hfmem : f ∈ G.commonNeighborFinset a (σ a) := by
    rw [SimpleGraph.mem_commonNeighborFinset]
    exact ⟨G.symm hfa, G.symm hσa⟩
  have hcard1 : ((G.commonNeighborFinset a (σ a)).erase f).card = 1 := by
    rw [Finset.card_erase_of_mem hfmem, hcard]
  obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hcard1
  have hw0mem : w0 ∈ (G.commonNeighborFinset a (σ a)).erase f := by rw [hw0]; simp
  rw [Finset.mem_erase, SimpleGraph.mem_commonNeighborFinset] at hw0mem
  obtain ⟨hw0f, haw0, hσaw0⟩ := hw0mem
  have hw0M : w0 ∈ nonNeighborFinset G f :=
    mem_nonNeighbor_of_two_neighbors hG hfa hσa (Ne.symm hne) (G.symm haw0) (G.symm hσaw0) hw0f
  have hσw0 : σ w0 = w0 := by
    have h1 : G.Adj a (σ w0) := by
      have h := σ.map_rel_iff (a := σ a) (b := w0)
      rw [hσ] at h
      exact h.mpr hσaw0
    have h2 : G.Adj (σ a) (σ w0) := σ.map_rel_iff.mpr haw0
    have hne' : σ w0 ≠ f := by
      intro h
      apply hw0f
      apply σ.injective
      rw [h, hf]
    have hmem : σ w0 ∈ (G.commonNeighborFinset a (σ a)).erase f := by
      rw [Finset.mem_erase, SimpleGraph.mem_commonNeighborFinset]
      exact ⟨hne', h1, h2⟩
    rw [hw0, Finset.mem_singleton] at hmem
    exact hmem
  rw [Finset.card_eq_one]
  refine ⟨w0, ?_⟩
  ext w
  simp only [fixedNonNeighbors, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hwM, hσw⟩, haw⟩
    have hσaw : G.Adj (σ a) w := by
      have h := σ.map_rel_iff (a := a) (b := w)
      rw [hσw] at h
      exact h.mpr haw
    have hwf : w ≠ f := ((mem_nonNeighborFinset G).mp hwM).1
    have hmem : w ∈ (G.commonNeighborFinset a (σ a)).erase f := by
      rw [Finset.mem_erase, SimpleGraph.mem_commonNeighborFinset]
      exact ⟨hwf, haw, hσaw⟩
    rw [hw0, Finset.mem_singleton] at hmem
    exact hmem
  · rintro rfl
    exact ⟨⟨hw0M, hσw0⟩, haw0⟩

lemma card_fixedNonNeighbors_adj_fixed {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) {f : V} (hf : σ f = f) {a : V}
    (ha : a ∈ fixedNeighbors σ f) :
    ((fixedNonNeighbors σ f).filter (G.Adj a)).card + 2 = (fixedNeighbors σ f).card := by
  simp only [fixedNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ha
  obtain ⟨hfa, hσa⟩ := ha
  obtain ⟨_, _, hloc⟩ := conway99_local_structure hG
  obtain ⟨_, hNdeg1, _, _, hMtoN, hMnonadj, _⟩ := hloc f
  have haN : a ∈ G.neighborFinset f := G.mem_neighborFinset.mpr hfa
  set N := G.neighborFinset f with hN
  set FMa := (fixedNonNeighbors σ f).filter (G.Adj a) with hFMa
  have hLHS : ∀ w ∈ FMa, ((N.erase a).filter (G.Adj w)).card = 1 := by
    intro w hw
    simp only [hFMa, fixedNonNeighbors, Finset.mem_filter] at hw
    obtain ⟨⟨hwM, _⟩, haw⟩ := hw
    have h2 := hMtoN w hwM
    have hamem : a ∈ N.filter (G.Adj w) := Finset.mem_filter.mpr ⟨haN, G.symm haw⟩
    rw [Finset.filter_erase, Finset.card_erase_of_mem hamem, h2]
  have hRHS : ∀ b ∈ N.erase a,
      (FMa.filter (fun w => G.Adj w b)).card = if (¬ G.Adj a b ∧ σ b = b) then 1 else 0 := by
    intro b hb
    rw [Finset.mem_erase] at hb
    obtain ⟨hba, hbN⟩ := hb
    have hfb : G.Adj f b := G.mem_neighborFinset.mp hbN
    by_cases hab : G.Adj a b
    · have hempty : FMa.filter (fun w => G.Adj w b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hw hwb
        simp only [hFMa, fixedNonNeighbors, Finset.mem_filter] at hw
        obtain ⟨⟨hwM, _⟩, haw⟩ := hw
        exact hMnonadj w hwM a haN b hbN (G.symm haw) hwb (Ne.symm hba) hab
      rw [hempty]
      simp [hab]
    · have hcard := hG.card_commonNeighborFinset_not_adj (Ne.symm hba) hab
      have hfmem : f ∈ G.commonNeighborFinset a b := by
        rw [SimpleGraph.mem_commonNeighborFinset]
        exact ⟨G.symm hfa, G.symm hfb⟩
      have hcard1 : ((G.commonNeighborFinset a b).erase f).card = 1 := by
        rw [Finset.card_erase_of_mem hfmem, hcard]
      obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hcard1
      have hw0mem : w0 ∈ (G.commonNeighborFinset a b).erase f := by rw [hw0]; simp
      rw [Finset.mem_erase, SimpleGraph.mem_commonNeighborFinset] at hw0mem
      obtain ⟨hw0f, haw0, hbw0⟩ := hw0mem
      have hw0M : w0 ∈ nonNeighborFinset G f :=
        mem_nonNeighbor_of_two_neighbors hG hfa hfb (Ne.symm hba) (G.symm haw0) (G.symm hbw0) hw0f
      by_cases hσb : σ b = b
      · have hσw0 : σ w0 = w0 := by
          have h1 : G.Adj a (σ w0) := by
            have h := σ.map_rel_iff (a := a) (b := w0)
            rw [hσa] at h
            exact h.mpr haw0
          have h2 : G.Adj b (σ w0) := by
            have h := σ.map_rel_iff (a := b) (b := w0)
            rw [hσb] at h
            exact h.mpr hbw0
          have hne' : σ w0 ≠ f := by
            intro h
            apply hw0f
            apply σ.injective
            rw [h, hf]
          have hmem : σ w0 ∈ (G.commonNeighborFinset a b).erase f := by
            rw [Finset.mem_erase, SimpleGraph.mem_commonNeighborFinset]
            exact ⟨hne', h1, h2⟩
          rw [hw0, Finset.mem_singleton] at hmem
          exact hmem
        have hsingle : FMa.filter (fun w => G.Adj w b) = {w0} := by
          ext w
          simp only [hFMa, fixedNonNeighbors, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨⟨hwM, _⟩, haw⟩, hwb⟩
            have hwf : w ≠ f := ((mem_nonNeighborFinset G).mp hwM).1
            have hmem : w ∈ (G.commonNeighborFinset a b).erase f := by
              rw [Finset.mem_erase, SimpleGraph.mem_commonNeighborFinset]
              exact ⟨hwf, haw, G.symm hwb⟩
            rw [hw0, Finset.mem_singleton] at hmem
            exact hmem
          · rintro rfl
            exact ⟨⟨⟨hw0M, hσw0⟩, haw0⟩, G.symm hbw0⟩
        rw [hsingle]
        simp [hab, hσb]
      · have hempty : FMa.filter (fun w => G.Adj w b) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w hw hwb
          simp only [hFMa, fixedNonNeighbors, Finset.mem_filter] at hw
          obtain ⟨⟨hwM, hσw⟩, haw⟩ := hw
          have hwσb : G.Adj w (σ b) := by
            have h := σ.map_rel_iff (a := w) (b := b)
            rw [hσw] at h
            exact h.mpr hwb
          have hσbN : σ b ∈ N := G.mem_neighborFinset.mpr ((adj_fixed_iff σ hf b).mpr hfb)
          have h2 := hMtoN w hwM
          have hne1 : a ≠ σ b := by
            intro h
            apply hba
            apply σ.injective
            rw [← h, hσa]
          have h3 : 2 < (N.filter (G.Adj w)).card := by
            rw [Finset.two_lt_card_iff]
            exact ⟨a, b, σ b, Finset.mem_filter.mpr ⟨haN, G.symm haw⟩,
              Finset.mem_filter.mpr ⟨hbN, hwb⟩, Finset.mem_filter.mpr ⟨hσbN, hwσb⟩,
              Ne.symm hba, hne1, Ne.symm hσb⟩
          omega
        rw [hempty]
        simp [hσb]
  have hdouble : ∑ w ∈ FMa, ((N.erase a).filter (G.Adj w)).card =
      ∑ b ∈ N.erase a, (FMa.filter (fun w => G.Adj w b)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hcount : FMa.card = ((N.erase a).filter (fun b => ¬ G.Adj a b ∧ σ b = b)).card := by
    calc FMa.card = ∑ _w ∈ FMa, 1 := by simp
      _ = ∑ w ∈ FMa, ((N.erase a).filter (G.Adj w)).card :=
          Finset.sum_congr rfl (fun w hw => (hLHS w hw).symm)
      _ = ∑ b ∈ N.erase a, (FMa.filter (fun w => G.Adj w b)).card := hdouble
      _ = ∑ b ∈ N.erase a, (if (¬ G.Adj a b ∧ σ b = b) then 1 else 0) :=
          Finset.sum_congr rfl hRHS
      _ = ((N.erase a).filter (fun b => ¬ G.Adj a b ∧ σ b = b)).card := by
          rw [Finset.card_filter]
  obtain ⟨a', ha'⟩ := Finset.card_eq_one.mp (hNdeg1 a haN)
  have ha'mem : a' ∈ N.filter (G.Adj a) := by rw [ha']; simp
  rw [Finset.mem_filter] at ha'mem
  obtain ⟨ha'N, haa'⟩ := ha'mem
  have hσa' : σ a' = a' := by
    have h1 : G.Adj f (σ a') := (adj_fixed_iff σ hf a').mpr (G.mem_neighborFinset.mp ha'N)
    have h2 : G.Adj a (σ a') := by
      have h := σ.map_rel_iff (a := a) (b := a')
      rw [hσa] at h
      exact h.mpr haa'
    have hmem : σ a' ∈ N.filter (G.Adj a) :=
      Finset.mem_filter.mpr ⟨G.mem_neighborFinset.mpr h1, h2⟩
    rw [ha', Finset.mem_singleton] at hmem
    exact hmem
  set B := (N.erase a).filter (fun b => ¬ G.Adj a b ∧ σ b = b) with hB
  have hpart : fixedNeighbors σ f = insert a (insert a' B) := by
    ext x
    simp only [fixedNeighbors, hB, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hxN, hσx⟩
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hax : G.Adj a x
        · have hmem : x ∈ N.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hxN, hax⟩
          rw [ha', Finset.mem_singleton] at hmem
          exact Or.inr (Or.inl hmem)
        · exact Or.inr (Or.inr ⟨⟨hxa, hxN⟩, hax, hσx⟩)
    · rintro (rfl | rfl | ⟨⟨_, hxN⟩, _, hσx⟩)
      · exact ⟨haN, hσa⟩
      · exact ⟨ha'N, hσa'⟩
      · exact ⟨hxN, hσx⟩
  have hnot1 : a' ∉ B := by
    simp only [hB, Finset.mem_filter, not_and]
    intro _ h
    exact (h haa').elim
  have hnot2 : a ∉ insert a' B := by
    simp only [hB, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, not_or]
    refine ⟨G.ne_of_adj haa', ?_⟩
    rintro ⟨⟨h, _⟩, _⟩
    exact h rfl
  rw [hpart, Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1, hcount]

theorem fixed_vertex_identity {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : ∀ x, σ (σ x) = x) {f : V}
    (hf : σ f = f) :
    2 * (fixedFinset σ).card + (fixedNeighbors σ f).card + (flippedNeighbors σ f).card =
      16 + (fixedNeighbors σ f).card * (fixedNeighbors σ f).card := by
  obtain ⟨_, _, hloc⟩ := conway99_local_structure hG
  obtain ⟨hNu, _, _, _, hMtoN, _, _⟩ := hloc f
  have hsplit := card_neighbors_split σ f
  have ha0 := card_fixedFinset_split σ hf
  set N := G.neighborFinset f with hN
  set FM := fixedNonNeighbors σ f with hFM
  set d := (fixedNeighbors σ f).card with hd
  have hdc : ∑ w ∈ FM, (N.filter (G.Adj w)).card = ∑ a ∈ N, (FM.filter (G.Adj a)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [G.adj_comm w a]
  have hL : ∑ w ∈ FM, (N.filter (G.Adj w)).card = 2 * FM.card := by
    have hconst : ∀ w ∈ FM, (N.filter (G.Adj w)).card = 2 := by
      intro w hw
      simp only [hFM, fixedNonNeighbors, Finset.mem_filter] at hw
      exact hMtoN w hw.1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hfix : ∑ a ∈ N.filter (fun a => σ a = a), (FM.filter (G.Adj a)).card + 2 * d = d * d := by
    have hconst : ∀ a ∈ N.filter (fun a => σ a = a), (FM.filter (G.Adj a)).card + 2 = d :=
      fun a ha => card_fixedNonNeighbors_adj_fixed hG σ hf ha
    have hsum : ∑ a ∈ N.filter (fun a => σ a = a), ((FM.filter (G.Adj a)).card + 2) =
        ∑ _a ∈ N.filter (fun a => σ a = a), d := Finset.sum_congr rfl hconst
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      at hsum
    have hcardFn : (N.filter (fun a => σ a = a)).card = d := rfl
    rw [hcardFn] at hsum
    linarith
  have hmoved : ∑ a ∈ N.filter (fun a => ¬ σ a = a), (FM.filter (G.Adj a)).card =
      (swappedNeighbors σ f).card := by
    rw [← Finset.sum_filter_add_sum_filter_not (N.filter (fun a => ¬ σ a = a))
      (fun a => G.Adj a (σ a))]
    have hflip : ∀ a ∈ (N.filter (fun a => ¬ σ a = a)).filter (fun a => G.Adj a (σ a)),
        (FM.filter (G.Adj a)).card = 0 := by
      intro a ha
      apply card_fixedNonNeighbors_adj_flipped hG σ hf
      simp only [Finset.mem_filter] at ha
      exact Finset.mem_filter.mpr ⟨ha.1.1, ha.2⟩
    have hswap : ∀ a ∈ (N.filter (fun a => ¬ σ a = a)).filter (fun a => ¬ G.Adj a (σ a)),
        (FM.filter (G.Adj a)).card = 1 := by
      intro a ha
      apply card_fixedNonNeighbors_adj_swapped hG σ hσ hf
      simp only [Finset.mem_filter] at ha
      exact Finset.mem_filter.mpr ⟨ha.1.1, ha.1.2, ha.2⟩
    have hset : (N.filter (fun a => ¬ σ a = a)).filter (fun a => ¬ G.Adj a (σ a)) =
        swappedNeighbors σ f := by
      ext a
      simp only [swappedNeighbors, Finset.mem_filter]
      constructor
      · rintro ⟨⟨ha, hne⟩, hadj⟩
        exact ⟨ha, hne, hadj⟩
      · rintro ⟨ha, hne, hadj⟩
        exact ⟨⟨ha, hne⟩, hadj⟩
    rw [Finset.sum_congr rfl hflip, Finset.sum_congr rfl hswap, hset]
    simp
  have hR : ∑ a ∈ N, (FM.filter (G.Adj a)).card + 2 * d = d * d + (swappedNeighbors σ f).card := by
    rw [← Finset.sum_filter_add_sum_filter_not N (fun a => σ a = a), hmoved]
    linarith
  rw [hdc] at hL
  have h14 : d + (flippedNeighbors σ f).card + (swappedNeighbors σ f).card = 14 := by
    rw [← hsplit, hNu]
  have hmain : 2 * FM.card + 2 * d = d * d + (swappedNeighbors σ f).card := by
    linarith
  linarith

lemma fixedSubgraph_degree_eq {G : SimpleGraph V} [DecidableRel G.Adj] (σ : SimpleGraph.Aut G)
    (x : {v : V // σ v = v}) :
    (fixedSubgraph σ).degree x = (fixedNeighbors σ x.1).card := by
  unfold SimpleGraph.degree
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    simp only [fixedNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨hy, y.2⟩
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro z hz
    simp only [fixedNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz
    exact ⟨⟨z, hz.2⟩, (SimpleGraph.mem_neighborFinset (fixedSubgraph σ)).mpr hz.1, rfl⟩

lemma even_card_fixedNeighbors {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (σ : SimpleGraph.Aut G) {f : V} (hf : σ f = f) : Even (fixedNeighbors σ f).card := by
  obtain ⟨_, heven, _⟩ := fixed_subgraph_conway99 hG σ
  have h := heven ⟨f, hf⟩
  rwa [fixedSubgraph_degree_eq] at h

lemma six_dvd_sum_card_fixedNeighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) :
    6 ∣ ∑ f ∈ fixedFinset σ, (fixedNeighbors σ f).card := by
  obtain ⟨hlam1, _, _⟩ := fixed_subgraph_conway99 hG σ
  have h1 := sum_degree_eq_two_mul_card_edgeFinset (fixedSubgraph σ)
  have h2 := three_mul_card_triangleFinset_eq_card_edgeFinset (fixedSubgraph σ) hlam1
  have h3 : ∑ f ∈ fixedFinset σ, (fixedNeighbors σ f).card =
      ∑ x : {v : V // σ v = v}, (fixedSubgraph σ).degree x := by
    rw [Finset.sum_subtype (fixedFinset σ) (p := fun v => σ v = v) (by simp [fixedFinset])]
    exact Finset.sum_congr rfl fun x _ => (fixedSubgraph_degree_eq σ x).symm
  rw [h3, h1, ← h2]
  exact ⟨(fixedSubgraph σ).triangleFinset.card, by ring⟩

theorem card_fixed_mem_of_no_swapped {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G)
    (hno : ∀ f : V, σ f = f → swappedNeighbors σ f = ∅) :
    (fixedFinset σ).card ∈ ({0, 1, 3, 9, 99} : Finset ℕ) := by
  obtain ⟨hlam1, _, hmu02⟩ := fixed_subgraph_conway99 hG σ
  obtain ⟨_, _, hloc⟩ := conway99_local_structure hG
  have hmu2 : ∀ u w : {v : V // σ v = v}, u ≠ w → ¬ (fixedSubgraph σ).Adj u w →
      ((fixedSubgraph σ).commonNeighborFinset u w).card = 2 := by
    intro u w hne hnot
    rcases hmu02 u w hne hnot with h0 | h2
    · exfalso
      have hne1 : u.1 ≠ w.1 := fun h => hne (Subtype.ext h)
      obtain ⟨a, b, hab, hpair⟩ :=
        Finset.card_eq_two.mp (hG.card_commonNeighborFinset_not_adj hne1 hnot)
      have ha_mem : a ∈ G.commonNeighborFinset u.1 w.1 := by rw [hpair]; simp
      have hb_mem : b ∈ G.commonNeighborFinset u.1 w.1 := by rw [hpair]; simp
      have ha_adj := (SimpleGraph.mem_commonNeighborFinset G).mp ha_mem
      have hb_adj := (SimpleGraph.mem_commonNeighborFinset G).mp hb_mem
      have ha_not_fix : σ a ≠ a := by
        intro hfix
        have hmemH : (⟨a, hfix⟩ : {v : V // σ v = v}) ∈
            (fixedSubgraph σ).commonNeighborFinset u w := by
          rw [SimpleGraph.mem_commonNeighborFinset]
          exact ha_adj
        have hpos : 0 < ((fixedSubgraph σ).commonNeighborFinset u w).card :=
          Finset.card_pos.mpr ⟨_, hmemH⟩
        omega
      have hσa_mem : σ a ∈ G.commonNeighborFinset u.1 w.1 := by
        rw [SimpleGraph.mem_commonNeighborFinset]
        exact ⟨(adj_fixed_iff σ u.2 a).mpr ha_adj.1, (adj_fixed_iff σ w.2 a).mpr ha_adj.2⟩
      have hσa : σ a = b := by
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hσa_mem
        exact hσa_mem.resolve_left ha_not_fix
      obtain ⟨_, _, _, _, _, hMnonadj, _⟩ := hloc u.1
      have hwM : w.1 ∈ nonNeighborFinset G u.1 :=
        (mem_nonNeighborFinset G).mpr ⟨Ne.symm hne1, hnot⟩
      have hnab : ¬ G.Adj a b :=
        hMnonadj w.1 hwM a (G.mem_neighborFinset.mpr ha_adj.1) b
          (G.mem_neighborFinset.mpr hb_adj.1) ha_adj.2 hb_adj.2 hab
      have hswap : a ∈ swappedNeighbors σ u.1 := by
        simp only [swappedNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        refine ⟨ha_adj.1, ha_not_fix, ?_⟩
        rw [hσa]
        exact hnab
      rw [hno u.1 u.2] at hswap
      simp at hswap
    · exact h2
  have hle99 : Fintype.card {v : V // σ v = v} ≤ 99 := by
    rw [card_fixedSubgraph_eq, ← hG.card_eq]
    exact Finset.card_le_univ _
  have hmem := card_of_lam1_mu2_le_99 (fixedSubgraph σ) hle99 hlam1 hmu2
  rwa [card_fixedSubgraph_eq] at hmem

lemma involution_vertex_cases {a d t s : ℕ} (h1 : 2 * a + d + t = 16 + d * d)
    (h2 : d + t + s = 14) (he : Even d) :
    (d = 0 ∧ t + 2 * a = 16) ∨ (d = 2 ∧ t + 2 * a = 18) ∨ (d = 4 ∧ t + 2 * a = 28) ∨
      (d = 6 ∧ t + 2 * a = 46) ∨ (d = 8 ∧ t + 2 * a = 72) ∨ (d = 10 ∧ t + 2 * a = 106) ∨
      (d = 12 ∧ t + 2 * a = 148) ∨ (d = 14 ∧ t + 2 * a = 198) := by
  obtain ⟨e, he⟩ := he
  have hle : e ≤ 7 := by omega
  subst he
  interval_cases e
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; left; omega
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; omega

lemma involution_card_candidates {a d t s : ℕ} (hodd : 2 ∣ 99 - a) (hne : a ≠ 99)
    (hv : (d = 0 ∧ t + 2 * a = 16) ∨ (d = 2 ∧ t + 2 * a = 18) ∨ (d = 4 ∧ t + 2 * a = 28) ∨
      (d = 6 ∧ t + 2 * a = 46) ∨ (d = 8 ∧ t + 2 * a = 72) ∨ (d = 10 ∧ t + 2 * a = 106) ∨
      (d = 12 ∧ t + 2 * a = 148) ∨ (d = 14 ∧ t + 2 * a = 198))
    (hs : d + t + s = 14) :
    a ∈ ({1, 3, 5, 7, 9, 11, 13, 19, 21, 23, 33, 35, 51, 53, 73} : Finset ℕ) := by
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hhi : a ≤ 8 := by omega
    interval_cases a <;> first | decide | omega
  · have hlo : 3 ≤ a := by omega
    have hhi : a ≤ 9 := by omega
    interval_cases a <;> first | decide | omega
  · have hlo : 9 ≤ a := by omega
    have hhi : a ≤ 14 := by omega
    interval_cases a <;> first | decide | omega
  · have hlo : 19 ≤ a := by omega
    have hhi : a ≤ 23 := by omega
    interval_cases a <;> first | decide | omega
  · have hlo : 33 ≤ a := by omega
    have hhi : a ≤ 36 := by omega
    interval_cases a <;> first | decide | omega
  · have hlo : 51 ≤ a := by omega
    have hhi : a ≤ 53 := by omega
    interval_cases a <;> first | decide | omega
  · have hlo : 73 ≤ a := by omega
    have hhi : a ≤ 74 := by omega
    interval_cases a <;> first | decide | omega
  · omega

lemma sum_linear_relation {ι : Type*} {F : Finset ι} {t d : ι → ℕ} {c α β lo hi : ℕ}
    (h : ∀ f ∈ F, t f + c = α + β * d f ∧ lo ≤ d f ∧ d f ≤ hi) :
    (∑ f ∈ F, t f) + c * F.card = α * F.card + β * ∑ f ∈ F, d f ∧
      lo * F.card ≤ ∑ f ∈ F, d f ∧ ∑ f ∈ F, d f ≤ hi * F.card := by
  refine ⟨?_, ?_, ?_⟩
  · have hsum : ∑ f ∈ F, (t f + c) = ∑ f ∈ F, (α + β * d f) :=
      Finset.sum_congr rfl fun f hf => (h f hf).1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, ← Finset.mul_sum] at hsum
    linarith
  · have := Finset.card_nsmul_le_sum F d lo (fun f hf => (h f hf).2.1)
    rw [smul_eq_mul] at this
    linarith
  · have := Finset.sum_le_card_nsmul F d hi (fun f hf => (h f hf).2.2)
    rw [smul_eq_mul] at this
    linarith

theorem involution_fixed_structure {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2) :
    (fixedFinset σ).card = 1 ∧ (movedToNeighborFinset σ).card = 14 ∧
      ∀ f a : V, σ f = f → G.Adj f a → G.Adj a (σ a) := by
  have hσ : ∀ x, σ (σ x) = x := by
    intro x
    have h : σ ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
    have h2 := congrArg (fun τ : SimpleGraph.Aut G => τ x) h
    simpa [pow_two] using h2
  have hdvd := prime_order_dvd_card_sub_fixed Nat.prime_two σ hord
  rw [hG.card_eq] at hdvd
  have hle : (fixedFinset σ).card ≤ 99 := by
    rw [← hG.card_eq]
    exact Finset.card_le_univ _
  have hne99 : (fixedFinset σ).card ≠ 99 := by
    intro h99
    have hfull : fixedFinset σ = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [h99, hG.card_eq])
    have hσ1 : σ = 1 := SimpleGraph.Iso.ext fun v => by
      have hv : v ∈ fixedFinset σ := by rw [hfull]; exact Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    rw [hσ1, orderOf_one] at hord
    omega
  have h14 := involution_trace_congruence hG σ hσ
  have ha1 := card_moved_eq_sum_flipped hG σ hσ
  have h6 := six_dvd_sum_card_fixedNeighbors hG σ
  have hs : ∀ f ∈ fixedFinset σ, (fixedNeighbors σ f).card + (flippedNeighbors σ f).card +
      (swappedNeighbors σ f).card = 14 := by
    intro f _
    rw [← card_neighbors_split σ f]
    exact hG.degree_eq f
  have hvc : ∀ f ∈ fixedFinset σ,
      ((fixedNeighbors σ f).card = 0 ∧
        (flippedNeighbors σ f).card + 2 * (fixedFinset σ).card = 16) ∨
      ((fixedNeighbors σ f).card = 2 ∧
        (flippedNeighbors σ f).card + 2 * (fixedFinset σ).card = 18) ∨
      ((fixedNeighbors σ f).card = 4 ∧
        (flippedNeighbors σ f).card + 2 * (fixedFinset σ).card = 28) ∨
      ((fixedNeighbors σ f).card = 6 ∧
        (flippedNeighbors σ f).card + 2 * (fixedFinset σ).card = 46) ∨
      ((fixedNeighbors σ f).card = 8 ∧
        (flippedNeighbors σ f).card + 2 * (fixedFinset σ).card = 72) ∨
      ((fixedNeighbors σ f).card = 10 ∧
        (flippedNeighbors σ f).card + 2 * (fixedFinset σ).card = 106) ∨
      ((fixedNeighbors σ f).card = 12 ∧
        (flippedNeighbors σ f).card + 2 * (fixedFinset σ).card = 148) ∨
      ((fixedNeighbors σ f).card = 14 ∧
        (flippedNeighbors σ f).card + 2 * (fixedFinset σ).card = 198) := by
    intro f hf
    have hff : σ f = f := (Finset.mem_filter.mp hf).2
    exact involution_vertex_cases (fixed_vertex_identity hG σ hσ hff) (hs f hf)
      (even_card_fixedNeighbors hG σ hff)
  have hpos : 0 < (fixedFinset σ).card := by omega
  obtain ⟨f0, hf0⟩ := Finset.card_pos.mp hpos
  have hcand : (fixedFinset σ).card ∈
      ({1, 3, 5, 7, 9, 11, 13, 19, 21, 23, 33, 35, 51, 53, 73} : Finset ℕ) := by
    exact involution_card_candidates hdvd hne99 (hvc f0 hf0) (hs f0 hf0)
  rw [ha1] at h14 ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcand
  rcases hcand with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 0 =
        14 + 0 * (fixedNeighbors σ f).card ∧ 0 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 0 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3
    refine ⟨h, by omega, ?_⟩
    intro f a hff hfa
    have hf : f ∈ fixedFinset σ := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hff⟩
    have hτ : (flippedNeighbors σ f).card = 14 := by
      have := (hrel f hf).1
      omega
    have hN : (G.neighborFinset f).card = 14 := hG.degree_eq f
    have hall := Finset.filter_card_eq (s := G.neighborFinset f)
      (p := fun a => G.Adj a (σ a)) (by rw [hN]; exact hτ)
    exact hall a (G.mem_neighborFinset.mpr hfa)
  · exfalso
    have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 6 =
        16 + 1 * (fixedNeighbors σ f).card ∧ 0 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 2 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3 h14
    omega
  · exfalso
    have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 10 =
        16 + 1 * (fixedNeighbors σ f).card ∧ 0 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 2 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3 h14
    omega
  · exfalso
    have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 14 =
        16 + 1 * (fixedNeighbors σ f).card ∧ 0 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 2 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3 h14
    omega
  · exfalso
    have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 10 =
        0 + 5 * (fixedNeighbors σ f).card ∧ 2 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 4 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3 h14
    omega
  · exfalso
    have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 0 =
        6 + 0 * (fixedNeighbors σ f).card ∧ 4 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 4 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3 h14
    omega
  · exfalso
    have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 0 =
        2 + 0 * (fixedNeighbors σ f).card ∧ 4 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 4 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3 h14
    omega
  · exfalso
    have hno : ∀ f : V, σ f = f → swappedNeighbors σ f = ∅ := by
      intro f hff
      have hf : f ∈ fixedFinset σ := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hff⟩
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rw [← Finset.card_eq_zero]
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hmem := card_fixed_mem_of_no_swapped hG σ hno
    rw [h] at hmem
    simp at hmem
  · exfalso
    have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 0 =
        4 + 0 * (fixedNeighbors σ f).card ∧ 6 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 6 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3 h14
    omega
  · exfalso
    have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 0 =
        0 + 0 * (fixedNeighbors σ f).card ∧ 6 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 6 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3 h14
    omega
  · exfalso
    have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 0 =
        6 + 0 * (fixedNeighbors σ f).card ∧ 8 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 8 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3 h14
    omega
  · exfalso
    have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 0 =
        2 + 0 * (fixedNeighbors σ f).card ∧ 8 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 8 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3 h14
    omega
  · exfalso
    have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 0 =
        4 + 0 * (fixedNeighbors σ f).card ∧ 10 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 10 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3 h14
    omega
  · exfalso
    have hrel : ∀ f ∈ fixedFinset σ, (flippedNeighbors σ f).card + 0 =
        0 + 0 * (fixedNeighbors σ f).card ∧ 10 ≤ (fixedNeighbors σ f).card ∧
        (fixedNeighbors σ f).card ≤ 10 := by
      intro f hf
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨hD1, hD2, hD3⟩ := sum_linear_relation hrel
    rw [h] at hD1 hD2 hD3 h14
    omega
  · exfalso
    have hno : ∀ f : V, σ f = f → swappedNeighbors σ f = ∅ := by
      intro f hff
      have hf : f ∈ fixedFinset σ := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hff⟩
      have hv := hvc f hf
      have hs' := hs f hf
      rw [h] at hv
      rw [← Finset.card_eq_zero]
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hmem := card_fixed_mem_of_no_swapped hG σ hno
    rw [h] at hmem
    simp at hmem

theorem involution_antipodal_quadrangles {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2) {u w : V}
    (hu : σ u = u) (hwu : w ≠ u) (hnw : ¬ G.Adj u w) :
    σ w ≠ w ∧ ¬ G.Adj w (σ w) ∧
      ∀ c ∈ G.commonNeighborFinset w (σ w),
        σ c ∈ G.commonNeighborFinset w (σ w) ∧ σ c ≠ c ∧ c ≠ u ∧ ¬ G.Adj u c := by
  obtain ⟨hfix1, hmoved, hflip⟩ := involution_fixed_structure hG σ hord
  have hσ : ∀ x, σ (σ x) = x := by
    intro x
    have h : σ ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
    have h2 := congrArg (fun τ : SimpleGraph.Aut G => τ x) h
    simpa [pow_two] using h2
  have hfixed_eq : ∀ x, σ x = x → x = u := by
    intro x hx
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hfix1
    have hxm : x ∈ fixedFinset σ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hum : u ∈ fixedFinset σ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    rw [hy, Finset.mem_singleton] at hxm hum
    rw [hxm, hum]
  have hσw : σ w ≠ w := fun h => hwu (hfixed_eq w h)
  have hsub : G.neighborFinset u ⊆ movedToNeighborFinset σ := by
    intro a ha
    simp only [movedToNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hflip u a hu (G.mem_neighborFinset.mp ha)
  have heq : G.neighborFinset u = movedToNeighborFinset σ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hmoved]; exact (hG.degree_eq u).ge)
  have hnadj : ¬ G.Adj w (σ w) := by
    intro h
    have hm : w ∈ movedToNeighborFinset σ := by
      simp only [movedToNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
    rw [← heq] at hm
    exact hnw (G.mem_neighborFinset.mp hm)
  refine ⟨hσw, hnadj, ?_⟩
  intro c hc
  rw [SimpleGraph.mem_commonNeighborFinset] at hc
  have hσc : σ c ∈ G.commonNeighborFinset w (σ w) := by
    rw [SimpleGraph.mem_commonNeighborFinset]
    refine ⟨?_, σ.map_rel_iff.mpr hc.1⟩
    have h := σ.map_rel_iff (a := σ w) (b := c)
    rw [hσ] at h
    exact h.mpr hc.2
  have hcu : c ≠ u := by
    rintro rfl
    exact hnw (G.symm hc.1)
  have hσc_ne : σ c ≠ c := fun h => hcu (hfixed_eq c h)
  refine ⟨hσc, hσc_ne, hcu, ?_⟩
  intro huc
  have hcc : G.Adj c (σ c) := hflip u c hu huc
  rw [SimpleGraph.mem_commonNeighborFinset] at hσc
  have h1 := hG.card_commonNeighborFinset_adj hcc
  have hwm : w ∈ G.commonNeighborFinset c (σ c) := by
    rw [SimpleGraph.mem_commonNeighborFinset]
    exact ⟨G.symm hc.1, G.symm hσc.1⟩
  have hσwm : σ w ∈ G.commonNeighborFinset c (σ c) := by
    rw [SimpleGraph.mem_commonNeighborFinset]
    exact ⟨G.symm hc.2, G.symm hσc.2⟩
  have h2 : 1 < (G.commonNeighborFinset c (σ c)).card :=
    Finset.one_lt_card.mpr ⟨w, hwm, σ w, hσwm, Ne.symm hσw⟩
  omega

end InvolutionCounting

end Conway99
