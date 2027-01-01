module

public import Conway99.SquareSyzygyReducedFlat

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module

variable {P W S : Type*} [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup S] [Module ℚ S]

lemma squareSyzygy_pencil_injection (f g : P →ₗ[ℚ] W) :
    ∃ (c : ℚ) (u : LinearMap.range f →ₗ[ℚ] P),
      Function.Injective ((g - c • f).comp u) := by
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨v,hv⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let a := v.comp (g.comp u)
  obtain ⟨c,hc⟩ := (Module.End.finite_hasEigenvalue a).exists_notMem
  have ha : Function.Injective (a - c • (1 : Module.End ℚ f.range)) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra he
    exact hc (Module.End.hasEigenvalue_iff.mpr (by rw [Module.End.eigenspace_def]; exact he))
  have hs : v.comp ((g - c • f).comp u) = a - c • (1 : Module.End ℚ f.range) := by
    apply LinearMap.ext
    intro x
    have fu : f (u x) = x.val :=
      congrArg Subtype.val (LinearMap.congr_fun hu x)
    have vx : v x.val = x := LinearMap.congr_fun hv x
    simp [a,fu,vx]
  rw [← hs] at ha
  exact ⟨c,u,fun _ _ p => ha (congrArg v p)⟩

theorem squareSyzygy_pencil_rank (f g : P →ₗ[ℚ] W) :
    ∃ c : ℚ, finrank ℚ f.range ≤ finrank ℚ (g - c • f).range := by
  obtain ⟨c,u,hu⟩ := squareSyzygy_pencil_injection f g
  refine ⟨c,?_⟩
  have a := Submodule.finrank_mono (LinearMap.range_comp_le_range u (g - c • f))
  rw [LinearMap.finrank_range_of_inj hu] at a
  exact a

theorem squareSyzygy_pencil_kernel (f g : P →ₗ[ℚ] W)
    (a : ∀ c : ℚ, finrank ℚ (g - c • f).range ≤ finrank ℚ f.range)
    {x : P} (d : f x = 0) : g x ∈ f.range := by
  by_contra n
  let L := Submodule.span ℚ ({g x} : Set W)
  let q := L.mkQ
  have dj : Disjoint f.range L := Submodule.disjoint_span_singleton.mpr fun m => (n m).elim
  have ka : (q.comp f).ker = f.ker := by
    ext z
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker]
    refine ⟨fun hz => ?_,fun hz => by rw [hz,map_zero]⟩
    rw [← LinearMap.mem_ker,show q.ker = L from L.ker_mkQ] at hz
    exact (Submodule.disjoint_def.mp dj) (f z) ⟨z,rfl⟩ hz
  obtain ⟨c,hc⟩ := squareSyzygy_pencil_rank (q.comp f) (q.comp g)
  let b := g - c • f
  have z : q.comp g - c • q.comp f = q.comp b := by ext; simp [b]
  rw [z] at hc
  have kb : b.ker < (q.comp b).ker := by
    refine lt_of_le_not_ge (fun z hz => ?_) (fun he => ?_)
    · rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero]
    · have h : b x = g x := by simp [b,d]
      have r : x ∈ (q.comp b).ker := by
        rw [LinearMap.mem_ker,LinearMap.comp_apply,h,← LinearMap.mem_ker,
          show q.ker = L from L.ker_mkQ]
        exact Submodule.subset_span (by simp)
      apply n
      rw [← h,LinearMap.mem_ker.mp (he r)]
      exact f.range.zero_mem
  have k := Submodule.finrank_lt_finrank_of_lt kb
  have p := (q.comp f).finrank_range_add_finrank_ker
  rw [ka] at p
  have u := f.finrank_range_add_finrank_ker
  have v := b.finrank_range_add_finrank_ker
  have w := (q.comp b).finrank_range_add_finrank_ker
  have t : finrank ℚ b.range ≤ finrank ℚ f.range := a c
  omega

def SquareSyzygyRegular (B : S →ₗ[ℚ] P →ₗ[ℚ] W) (u : S) : Prop :=
  ∀ v, finrank ℚ (B v).range ≤ finrank ℚ (B u).range

theorem squareSyzygy_exists_regular (B : S →ₗ[ℚ] P →ₗ[ℚ] W) :
    ∃ u, SquareSyzygyRegular B u := by
  let d : S → ℕ := fun v => finrank ℚ (B v).range
  have b : BddAbove (Set.range d) := by
    refine ⟨finrank ℚ P,?_⟩
    rintro _ ⟨v,rfl⟩
    exact (B v).finrank_range_le
  obtain ⟨u,hu⟩ := Nat.sSup_mem (Set.range_nonempty d) b
  refine ⟨u,fun v => ?_⟩
  change d v ≤ d u
  rw [hu]
  exact le_csSup b (Set.mem_range_self v)

theorem SquareSyzygyRegular.image {B : S →ₗ[ℚ] P →ₗ[ℚ] W} {u : S}
    (p : SquareSyzygyRegular B u) {x : P} (d : B u x = 0) (v : S) :
    B v x ∈ (B u).range := by
  refine squareSyzygy_pencil_kernel (B u) (B v) (fun c => ?_) d
  have e := p (v - c • u)
  rw [map_sub,map_smul] at e
  exact e

end Conway99.Correspondence
