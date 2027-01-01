module

public import Conway99.TernaryRank
public import Mathlib.Algebra.Module.LinearMap.DivisionRing

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary.Plane

open Finset
open scoped Classical

variable {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W]

abbrev Form (W : Type*) [AddCommGroup W] [Module (ZMod 3) W] := Module.Dual (ZMod 3) W

@[instance_reducible] noncomputable def dualType (W : Type*) [AddCommGroup W] [Module (ZMod 3) W] [Fintype W] :
    Fintype (Form W) :=
  Fintype.ofInjective (fun f => (f : W → ZMod 3)) DFunLike.coe_injective

attribute [local instance] dualType

noncomputable def points (W : Type*) [AddCommGroup W] [Fintype W] := (univ : Finset W).erase 0

omit [Module (ZMod 3) W] in
lemma mem_points {t : W} : t ∈ points W ↔ t ≠ 0 := by simp [points]

lemma count (d : Module.finrank (ZMod 3) W = 3) : (points W).card = 26 := by
  rw [points, card_erase_of_mem (mem_univ _), card_univ,
    Module.card_eq_pow_finrank (K := ZMod 3), d, ZMod.card]
  decide

lemma dual_count (d : Module.finrank (ZMod 3) W = 3) : (points (Form W)).card = 26 :=
  count (Subspace.dual_finrank_eq.trans d)

lemma kernel_count {l : Form W} (m : l ≠ 0) :
    ((points W).filter fun t => l t = 0).card = 3 ^ (Module.finrank (ZMod 3) W - 1) - 1 := by
  have b := l.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ((LinearMap.surjective_iff_ne_zero (f := l)).mpr m),
    finrank_top, Module.finrank_self] at b
  have e : Module.finrank (ZMod 3) (LinearMap.ker l) = Module.finrank (ZMod 3) W - 1 := by
    omega
  have g := Module.card_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker l)
  rw [ZMod.card, e] at g
  rw [← g]
  rw [Fintype.card_subtype (fun t => t ∈ LinearMap.ker l)]
  rw [← card_erase_of_mem (show (0 : W) ∈ univ.filter (fun t => t ∈ LinearMap.ker l) by simp)]
  congr 1
  ext t
  simp [mem_points]

omit [Fintype W] in
lemma independent {l q : Form W} (m : l ≠ 0) (n : q ≠ 0) (e : q ≠ l) (f : q ≠ -l) :
    q.comp (LinearMap.ker l).subtype ≠ 0 := by
  intro b
  obtain ⟨u,hu⟩ := (LinearMap.surjective_iff_ne_zero (f := l)).mpr m 1
  have h : q = q u • l := by
    ext v
    have a : v - l v • u ∈ LinearMap.ker l := by simp [hu]
    have z : q (v - l v • u) = 0 := DFunLike.congr_fun b ⟨_,a⟩
    rw [map_sub,map_smul,sub_eq_zero] at z
    simpa [mul_comm] using z
  have r : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = -1 := by decide
  rcases r (q u) with a|a|a
  · exact n (by simpa [a] using h)
  · exact e (by simpa [a] using h)
  · apply f
    ext v
    simpa [a] using DFunLike.congr_fun h v

lemma meet (d : Module.finrank (ZMod 3) W = 3) {l q : Form W}
    (m : l ≠ 0) (n : q ≠ 0) (e : q ≠ l) (f : q ≠ -l) :
    (((points W).filter fun t => l t = 0).filter fun t => q t = 0).card = 2 := by
  have b := l.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ((LinearMap.surjective_iff_ne_zero (f := l)).mpr m),
    finrank_top, Module.finrank_self, d] at b
  have r : Module.finrank (ZMod 3) (LinearMap.ker l) = 2 := by omega
  have h := kernel_count (independent m n e f)
  rw [r] at h
  refine Eq.trans ?_ h
  symm
  refine card_bij (fun t _ => t.val) ?_ (fun _ _ _ _ z => Subtype.ext z) ?_
  · intro t ht
    obtain ⟨a,c⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_points.mpr
      fun z => mem_points.mp a (Subtype.ext z), t.property⟩, c⟩
  · intro t ht
    obtain ⟨a,c⟩ := mem_filter.mp ht
    obtain ⟨k,g⟩ := mem_filter.mp a
    exact ⟨⟨t,g⟩, mem_filter.mpr ⟨mem_points.mpr fun z => mem_points.mp k
      (congrArg Subtype.val z), c⟩, rfl⟩

lemma through (d : Module.finrank (ZMod 3) W = 3) {l : Form W} (m : l ≠ 0) :
    ((points W).filter fun t => l t = 0).card = 8 := by
  rw [kernel_count m, d]
  decide

lemma dual_through (d : Module.finrank (ZMod 3) W = 3) {t : W} (m : t ≠ 0) :
    ((points (Form W)).filter fun l => l t = 0).card = 8 :=
  through (Subspace.dual_finrank_eq.trans d)
    ((map_ne_zero_iff (Module.evalEquiv (ZMod 3) W) (Module.evalEquiv (ZMod 3) W).injective).mpr m)

lemma dual_meet (d : Module.finrank (ZMod 3) W = 3) {t s : W} (m : t ≠ 0)
    (n : s ≠ 0) (e : s ≠ t) (f : s ≠ -t) :
    (((points (Form W)).filter fun l => l t = 0).filter fun l => l s = 0).card = 2 := by
  let E := Module.evalEquiv (ZMod 3) W
  exact meet (Subspace.dual_finrank_eq.trans d)
    ((map_ne_zero_iff E E.injective).mpr m) ((map_ne_zero_iff E E.injective).mpr n)
    (E.injective.ne e) (by rw [← map_neg]; exact E.injective.ne f)

end Conway99.Ternary.Plane
