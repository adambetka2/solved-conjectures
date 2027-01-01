module

public import FiniteGLR.DiracKernel
public import FiniteGLR.CliffordIndex

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Module CliffordAlgebra

namespace FiniteGLR

variable {n : ℕ} {G : Type} [Group G]

section Transport

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def SpinModule.transport (A : SpinModule G n V) (E : V ≃ₗ[ℝ] W) : SpinModule G n W where
  act := E.conjRingEquiv.toMonoidHom.comp A.act
  grading := E.conj A.grading
  c := fun i => E.conj (A.c i)
  grade_sq := fun v => by
    simp only [LinearEquiv.conj_apply_apply, E.symm_apply_apply, A.grade_sq, E.apply_symm_apply]
  neg_sq := fun i v => by
    simp only [LinearEquiv.conj_apply_apply, E.symm_apply_apply, A.neg_sq, map_neg, E.apply_symm_apply]
  skew := fun i j hij v => by
    simp only [LinearEquiv.conj_apply_apply, E.symm_apply_apply, A.skew i j hij, map_neg]
  odd := fun i v => by
    simp only [LinearEquiv.conj_apply_apply, E.symm_apply_apply, A.odd, map_neg]
  act_grade := fun g v => by
    change E.conj (A.act g) _ = E.conj _ (E.conj (A.act g) v)
    simp only [LinearEquiv.conj_apply_apply, E.symm_apply_apply, A.act_grade]
  act_cliff := fun g i v => by
    change E.conj (A.act g) _ = E.conj _ (E.conj (A.act g) v)
    simp only [LinearEquiv.conj_apply_apply, E.symm_apply_apply, A.act_cliff]

end Transport

namespace SpinAtlas

variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] {g : Metric n M} (S : SpinAtlas g)
    {X : Type} [TopologicalSpace X] (proj : X → M) (e : G ≃* deck proj)

def kernelRep : Representation ℝ G (S.diracKernel proj) where
  toFun a :=
    { toFun := fun s => ⟨_, Harmonic.pull (show S.Harmonic proj s from s.property) (e a)⁻¹⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext j z
    change (s : S.Patch → X → Cl n) j ((e 1)⁻¹ • z) = s.val j z
    rw [map_one, inv_one, one_smul]
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext j z
    change s.val j ((e (a * b))⁻¹ • z) = s.val j ((e b)⁻¹ • ((e a)⁻¹ • z))
    rw [map_mul, mul_inv_rev, mul_smul]

def kernelGrade : End ℝ (S.diracKernel proj) where
  toFun s := ⟨_, Harmonic.grade (show S.Harmonic proj s from s.property)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_add _ _ _)
  map_smul' r s := Subtype.ext (funext fun j => funext fun z => map_smul involute r (s.val j z))

def kernelCliff (a : Fin n) : End ℝ (S.diracKernel proj) where
  toFun s := ⟨_, Harmonic.mul (show S.Harmonic proj s from s.property) (generator a)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => add_mul _ _ _)
  map_smul' r s := Subtype.ext (funext fun j => funext fun z =>
    smul_mul_assoc r (s.val j z) (generator a))

def kernelModule : SpinModule G n (S.diracKernel proj) where
  act := S.kernelRep proj e
  grading := S.kernelGrade proj
  c := S.kernelCliff proj
  grade_sq := fun s => Subtype.ext (funext fun j => funext fun z => involute_involute (s.val j z))
  neg_sq := fun i s => by
    apply Subtype.ext
    funext j z
    change s.val j z * generator i * generator i = -s.val j z
    rw [mul_assoc, generator_square, mul_neg_one]
  skew := fun i k hik s => by
    apply Subtype.ext
    funext j z
    change s.val j z * generator k * generator i = -(s.val j z * generator i * generator k)
    rw [mul_assoc, mul_assoc, generator_skew (Ne.symm hik), mul_neg]
  odd := fun i s => by
    apply Subtype.ext
    funext j z
    change involute (s.val j z * generator i) = -(involute (s.val j z) * generator i)
    rw [map_mul, involute_generator, mul_neg]
  act_grade := fun _ _ => rfl
  act_cliff := fun _ _ _ => rfl

theorem kernelModel_iff :
    (∃ (k : ℕ) (A : SpinModule G n (R k)) (Φ : R k →ₗ[ℝ] (S.Patch → X → Cl n)),
      S.KernelModel proj e A Φ) ↔ FiniteDimensional ℝ (S.diracKernel proj) := by
  constructor
  · rintro ⟨k,A,Φ,_,he,_⟩
    have hh : S.diracKernel proj = Φ.range := Submodule.ext he
    rw [hh]
    exact Φ.finiteDimensional_range
  · intro hd
    let d := finrank ℝ (S.diracKernel proj)
    let E : S.diracKernel proj ≃ₗ[ℝ] R d := (finBasis ℝ _).equivFun
    let Φ := (S.diracKernel proj).subtype.comp E.symm.toLinearMap
    refine ⟨d,(S.kernelModule proj e).transport E,Φ,
      Subtype.val_injective.comp E.symm.injective, ?_, ?_, ?_, ?_⟩
    · intro u
      rw [show Φ = _ from rfl, LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr E.symm.surjective), Submodule.range_subtype]
      rfl
    · intro a v j z
      change (E.symm (E ((S.kernelRep proj e a) (E.symm v)))).val j z = _
      rw [E.symm_apply_apply]
      rfl
    · intro v j z
      change (E.symm (E ((S.kernelGrade proj) (E.symm v)))).val j z = _
      rw [E.symm_apply_apply]
      rfl
    · intro a v j z
      change (E.symm (E ((S.kernelCliff proj a) (E.symm v)))).val j z = _
      rw [E.symm_apply_apply]
      rfl

end SpinAtlas

theorem SpinAtlas.five_zero_iff_finite [Finite G] {M : Type} [TopologicalSpace M]
    [ChartedSpace (R 5) M] [IsManifold 𝓘(ℝ,R 5) ∞ M] {g : Metric 5 M} (S : SpinAtlas g)
    {X : Type} [TopologicalSpace X] (proj : X → M) (e : G ≃* deck proj)
    (hg : Odd (Nat.card G)) :
    S.RosenbergZero proj e ↔ FiniteDimensional ℝ (S.diracKernel proj) :=
  (S.five_zero_iff proj e hg).trans (S.kernelModel_iff proj e)

end FiniteGLR
end
