module

public import WeakMitter.MixedTerms
public import WeakMitter.Transverse

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


open LieAlgebra

theorem affine_dilation (s : Block n) {g : Field n} (hg : IsAffine g) :
    radialDeriv s (radialDeriv s g) = radialDeriv s g := by
  obtain ⟨a, b, he⟩ := hg
  have H : radialDeriv s g = dot s a := by
    funext x
    rw [funext he, dot_flip s a x]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : partialDeriv i (fun y => (∑ j, a j * y j) + b) x = a i := by
      change partialDeriv i (fun y => dot Finset.univ a y + b) x = _
      rw [deriv_sum _ (dot_smooth _ _) contDiff_const, deriv_dot, partialDeriv_const,
        add_zero, part_mem _ (Finset.mem_univ _)]
    rw [h]
  rw [H, dot_weight]

namespace Dilation

variable {S : Model n m} {s : Block n} (R : Dilation S s)

theorem transverse_centralizer (hS : S.finite) (hmax : S.MaxProjection s)
    {X : S.algebra} (hd : S.degree X ≤ 0) (hx : Highest R.H R.e 0 X) :
    X ∈ relativeCentralizer (radical ℝ S.algebra) R.Core := by
  let I := radical ℝ S.algebra
  rintro P (rfl | hp | hp)
  · rw [← lie_skew, hx.commute_lower R.triple, neg_zero]
    exact I.zero_mem
  · rw [S.commute_zero hd (R.highest_two hS hp)]
    exact I.zero_mem
  · have hb := hx.bracket hp.1
    rw [zero_add] at hb
    exact R.one_radical hS hmax hb (S.degree_bracket hd hp.2)

theorem affine_centralizer (hS : S.finite) (hmax : S.MaxProjection s) {X : S.algebra}
    {g : Field n} {hg : Smooth g} (hx : X.val = mulOp g hg) (ha : IsAffine g) :
    X ∈ relativeCentralizer (radical ℝ S.algebra) R.Core := by
  let I := radical ℝ S.algebra
  let Y := ⁅R.H, X⁆
  have hy : Highest R.H R.e 1 Y :=
    R.highest_of_weight (R.radial_action hx) (by rw [one_smul, affine_dilation s ha])
  have hd := (S.degree_mul (R.radial_action hx)).le
  have hI : Y ∈ I := R.one_radical hS hmax hy hd
  have hd' : S.degree (X - Y) ≤ 0 :=
    (S.filtration 0).sub_mem (S.degree_mul hx).le hd
  have ht : Highest R.H R.e 0 (X - Y) := by
    refine ⟨S.commute_zero R.order_e hd', ?_⟩
    rw [lie_sub, hy.2, one_smul, zero_smul]
    exact sub_self _
  have h := R.transverse_centralizer hS hmax hd' ht
  have h' : Y ∈ relativeCentralizer I R.Core := by
    intro P _
    rw [← lie_skew]
    exact I.neg_mem (I.lie_mem hI)
  simpa only [sub_add_cancel] using (relativeCentralizer I R.Core).add_mem h h'

include R in
theorem excludes_affine_generators (hS : S.finite) (hmax : S.MaxProjection s)
    (ho : ∀ j, IsAffine (S.h j)) : False := by
  obtain ⟨T⟩ := R.splitting hS
  exact R.not_generated hS T (R.preserved hS T)
    (fun j => R.affine_centralizer hS hmax (hg := S.hh j) rfl (ho j))

end Dilation

theorem Model.affine_of_observations (S : Model n m) (hS : S.finite)
    (ho : ∀ j, IsAffine (S.h j)) {g : Field n} (hg : S.Contains g) : IsAffine g := by
  by_contra hn
  obtain ⟨U, s, v, hs, hq⟩ := S.radial_of_nonaffine hS S.closed hg hg hn
  let T := S.transform U v
  obtain ⟨B, u, hb, ho', hmax, ⟨R⟩⟩ :=
    T.maximum_projection (S.transform_finite U v hS) (S.transform_affine U v ho)
      hs (S.transform_radial U v hq)
  exact R.excludes_affine_generators hb hmax ho'

theorem weak_implies_strong (H : WeakMitterConjectureStatement) : MitterConjecture := by
  intro n m f hf h hh hfin g hg hm
  let S : Model n m := ⟨f, hf, h, hh⟩
  exact S.affine_of_observations hfin (H n m f hf h hh hfin) ⟨hg, hm⟩

theorem mitter_equivalence : MitterConjecture ↔ WeakMitterConjectureStatement :=
  ⟨strong_implies_weak, weak_implies_strong⟩

end WeakMitter
