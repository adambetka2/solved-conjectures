module

public import FiniteGLR.CliffordStructure

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Module

namespace FiniteGLR

variable {G : Type} [Group G]

namespace SpinModule

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def volume (A : SpinModule G 5 V) : End ℝ V :=
  A.grading * A.c 0 * A.c 1 * A.c 2 * A.c 3 * A.c 4

theorem volume_odd (A : SpinModule G 5 V) (x : V) :
    A.volume (A.grading x) = -A.grading (A.volume x) := by
  simp only [volume, mul_apply_eq_comp, A.odd, A.grade_sq, map_neg, neg_neg]

theorem volume_cliff (A : SpinModule G 5 V) (i : Fin 5) (x : V) :
    A.volume (A.c i x) = -A.c i (A.volume x) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
    simp only [volume, mul_apply_eq_comp, A.odd, A.neg_sq, map_neg, neg_neg,
      A.skew 1 0 (by decide), A.skew 2 0 (by decide), A.skew 2 1 (by decide),
      A.skew 3 0 (by decide), A.skew 3 1 (by decide), A.skew 3 2 (by decide),
      A.skew 4 0 (by decide), A.skew 4 1 (by decide), A.skew 4 2 (by decide),
      A.skew 4 3 (by decide)]

theorem volume_sq (A : SpinModule G 5 V) (x : V) :
    A.volume (A.volume x) = x := by
  simp only [volume, mul_apply_eq_comp, A.odd, A.grade_sq, A.neg_sq, map_neg, neg_neg,
    A.skew 1 0 (by decide), A.skew 2 0 (by decide), A.skew 2 1 (by decide),
    A.skew 3 0 (by decide), A.skew 3 1 (by decide), A.skew 3 2 (by decide),
    A.skew 4 0 (by decide), A.skew 4 1 (by decide), A.skew 4 2 (by decide),
    A.skew 4 3 (by decide)]

theorem of_complex {A : SpinModule G 5 V} (h : A.HasComplexStructure) : A.Extends := by
  obtain ⟨J,hc,hJ⟩ := h
  have hc' (v : V) : J (A.volume v) = A.volume (J v) := by
    simp only [volume, mul_apply_eq_comp, hc.grading, hc.c]
  have ha (g : G) (v : V) : A.act g (A.volume v) = A.volume (A.act g v) := by
    simp only [volume, mul_apply_eq_comp, A.act_grade, A.act_cliff]
  refine ⟨A.volume * J, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hc', hJ, A.volume_sq]
  · intro v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hc.grading, A.volume_odd]
  · intro i v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hc.c, A.volume_cliff]
  · intro g v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hc.act, ha]

variable {n : ℕ}

def empty (G : Type) [Group G] (n : ℕ) : SpinModule G n (R 0) where
  act := Representation.trivial ℝ G _
  grading := 0
  c := fun _ => 0
  grade_sq := fun _ => Subsingleton.elim _ _
  neg_sq := fun _ _ => Subsingleton.elim _ _
  skew := fun _ _ _ _ => Subsingleton.elim _ _
  odd := fun _ _ => Subsingleton.elim _ _
  act_grade := fun _ _ => Subsingleton.elim _ _
  act_cliff := fun _ _ _ => Subsingleton.elim _ _

theorem indexZero_of_extends {A : SpinModule G n V} (h : A.Extends) : A.IndexZero := by
  obtain ⟨J, hJ, hε, hc, hρ⟩ := h
  refine ⟨0, empty G n, ⟨0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩,
    J.prodMap 0, ?_, ?_, ?_, ?_⟩
  · exact fun v => Prod.ext (hJ v.1) (Subsingleton.elim _ _)
  · exact fun v => Prod.ext (hε v.1) (Subsingleton.elim _ _)
  · exact fun i v => Prod.ext (hc i v.1) (Subsingleton.elim _ _)
  · exact fun g v => Prod.ext (hρ g v.1) (Subsingleton.elim _ _)

theorem five_extends [Finite G] [FiniteDimensional ℝ V] (A : SpinModule G 5 V)
    (hg : Odd (Nat.card G)) : A.Extends :=
  of_complex (A.five_complex hg)

theorem five_indexZero [Finite G] [FiniteDimensional ℝ V] (A : SpinModule G 5 V)
    (hg : Odd (Nat.card G)) : A.IndexZero :=
  indexZero_of_extends (A.five_extends hg)

end SpinModule

section Kernel

variable [Finite G] {M : Type} [TopologicalSpace M] [ChartedSpace (R 5) M]
    [IsManifold 𝓘(ℝ,R 5) ∞ M] {g : Metric 5 M} (S : SpinAtlas g)
    {X : Type} [TopologicalSpace X] (proj : X → M) (e : G ≃* deck proj)

theorem SpinAtlas.five_zero_iff (hg : Odd (Nat.card G)) :
    S.RosenbergZero proj e ↔
      ∃ (k : ℕ) (A : SpinModule G 5 (R k)) (Φ : R k →ₗ[ℝ] (S.Patch → X → Cl 5)),
        S.KernelModel proj e A Φ := by
  constructor
  · rintro ⟨k,A,Φ,h,_⟩
    exact ⟨k,A,Φ,h⟩
  · rintro ⟨k,A,Φ,h⟩
    exact ⟨k,A,Φ,h,A.five_indexZero hg⟩

end Kernel

end FiniteGLR
end
