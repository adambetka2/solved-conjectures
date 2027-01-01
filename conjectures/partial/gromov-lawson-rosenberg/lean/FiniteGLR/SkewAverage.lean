module

public import FiniteGLR.CliffordWords
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

set_option autoImplicit false
noncomputable section

open Module

namespace FiniteGLR

private theorem sum_pos_at {ι : Type} {s : Multiset ι} {i : ι} (hi : i ∈ s)
    (f : ι → ℝ) (hf : ∀ j, 0 ≤ f j) (hp : 0 < f i) : 0 < (s.map f).sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [Multiset.map_cons, Multiset.sum_cons]
  exact add_pos_of_pos_of_nonneg hp (Multiset.sum_nonneg
    (Multiset.forall_mem_map_iff.mpr fun j _ => hf j))

section Metric

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def orbitForm (s : Multiset (End ℝ V)) (x y : V) : ℝ :=
  (s.map (fun a => ∑ i, (finBasis ℝ V).coord i (a x) * (finBasis ℝ V).coord i (a y))).sum

@[instance_reducible] def orbitMetric {s : Multiset (End ℝ V)} (hu : 1 ∈ s) : InnerProductSpace.Core ℝ V where
  inner := orbitForm s
  conj_inner_symm x y := by
    rw [RCLike.conj_to_real]
    simp only [orbitForm, mul_comm]
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    exact Multiset.sum_nonneg (Multiset.forall_mem_map_iff.mpr fun a _ =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  add_left x y z := by
    simp [orbitForm, add_mul, Finset.sum_add_distrib, Multiset.sum_map_add]
  smul_left x y r := by
    simp [orbitForm, mul_assoc, ← Finset.mul_sum, Multiset.sum_map_mul_left]
  definite x hx := by
    by_contra hn
    have hex : ∃ i, (finBasis ℝ V).coord i x ≠ 0 := by
      by_contra! h
      apply hn
      have hh := (finBasis ℝ V).sum_repr x
      simp only [← Basis.coord_apply, h, zero_smul, Finset.sum_const_zero] at hh
      exact hh.symm
    obtain ⟨i,hi⟩ := hex
    refine ne_of_gt (sum_pos_at hu _ (fun j => Finset.sum_nonneg fun i _ =>
      mul_self_nonneg _) ?_) hx
    simp only [one_apply_eq_self]
    exact Finset.sum_pos' (fun a _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

theorem orbitForm_invariant {s : Multiset (End ℝ V)} {a : End ℝ V} (ha : BiInvariant s a)
    (x y : V) : orbitForm s (a x) (a y) = orbitForm s x y := by
  calc
    _ = orbitForm (s.map (· * a)) x y := by
      simp [orbitForm, Multiset.map_map]
    _ = _ := by rw [ha.2]

end Metric

section Average

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

def skewAverage (s : Multiset (End ℝ E)) (x y : E) : End ℝ E where
  toFun z := (s.map (fun a => ⟪z, a x⟫ • a y - ⟪z, a y⟫ • a x)).sum
  map_add' v w := by
    simp only [inner_add_left, add_smul, add_sub_add_comm, Multiset.sum_map_add]
  map_smul' r v := by
    simp only [real_inner_smul_left, mul_smul, ← smul_sub, RingHom.id_apply,
      Multiset.smul_sum, Multiset.map_map, Function.comp_apply]

theorem skewAverage_apply (s : Multiset (End ℝ E)) (x y z : E) :
    skewAverage s x y z = (s.map (fun a => ⟪z, a x⟫ • a y - ⟪z, a y⟫ • a x)).sum := rfl

theorem skewAverage_pair (s : Multiset (End ℝ E)) (x y z w : E) :
    ⟪w, skewAverage s x y z⟫ =
      (s.map fun a => ⟪z, a x⟫ * ⟪w, a y⟫ - ⟪z, a y⟫ * ⟪w, a x⟫).sum := by
  rw [skewAverage_apply, ← innerₛₗ_apply_apply, map_multiset_sum, Multiset.map_map]
  simp [inner_sub_right, real_inner_smul_right]

theorem skewAverage_skew (s : Multiset (End ℝ E)) (x y z w : E) :
    ⟪skewAverage s x y w, z⟫ = -⟪w, skewAverage s x y z⟫ := by
  rw [real_inner_comm, skewAverage_pair, skewAverage_pair, ← Multiset.sum_map_neg]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => by ring)

theorem skewAverage_commute {s : Multiset (End ℝ E)} {b : End ℝ E}
    (hb : BiInvariant s b) (hi : ∀ v w, ⟪b v, b w⟫ = ⟪v, w⟫) (x y z : E) :
    skewAverage s x y (b z) = b (skewAverage s x y z) := by
  calc
    _ = skewAverage (s.map (b * ·)) x y (b z) := by rw [hb.1]
    _ = _ := by
      simp [skewAverage_apply, Multiset.map_map, map_multiset_sum, hi]

theorem skewAverage_trace {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (s : Multiset (End ℝ E)) :
    ∑ i, ∑ j, ⟪e j, skewAverage s (e i) (e j) (e i)⟫ =
      (s.map (fun a => (LinearMap.trace ℝ E a) ^ 2)).sum - SquareTrace s := by
  classical
  have coeff (a : End ℝ E) (i j : ι) :
      LinearMap.toMatrix e.toBasis e.toBasis a i j = ⟪e i, a (e j)⟫ := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    change e.toBasis.equivFun (a (e j)) i = _
    rw [e.coe_toBasis_repr]
    exact e.repr_apply_apply _ _
  simp_rw [skewAverage_pair, ← Multiset.sum_map_sum]
  unfold SquareTrace
  rw [← Multiset.sum_map_sub]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a _
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis a,
    LinearMap.trace_eq_matrix_trace ℝ e.toBasis (a * a), LinearMap.toMatrix_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, coeff, pow_two,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem exists_skewAverage [FiniteDimensional ℝ E] [Nontrivial E] {s : Multiset (End ℝ E)}
    (hu : 1 ∈ s) (h : SquareTrace s ≤ 0) : ∃ x y, skewAverage s x y ≠ 0 := by
  have pos : 0 < (s.map (fun a => (LinearMap.trace ℝ E a) ^ 2)).sum := by
    refine sum_pos_at hu _ (fun a => sq_nonneg _) ?_
    rw [LinearMap.trace_one]
    have := finrank_pos (R := ℝ) (M := E)
    positivity
  have he := skewAverage_trace (stdOrthonormalBasis ℝ E) s
  by_contra! hn
  simp only [hn, LinearMap.zero_apply, inner_zero_right, Finset.sum_const_zero] at he
  exact (sub_pos.mpr (lt_of_le_of_lt h pos)).ne he

end Average

end FiniteGLR
end
