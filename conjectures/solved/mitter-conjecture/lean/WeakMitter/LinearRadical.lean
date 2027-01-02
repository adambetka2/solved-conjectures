module

public import WeakMitter.Detection

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


theorem Model.Contains.realize {S : Model n m} {g : Field n} (h : S.Contains g)
    (hg : Smooth g) : ∃ P : S.algebra, P.val = mulOp g hg := by
  obtain ⟨_, hm⟩ := h
  exact ⟨⟨_, hm⟩, rfl⟩

theorem Model.contains (S : Model n m) {P : S.algebra} {g : Field n} {hg : Smooth g}
    (h : P.val = mulOp g hg) : S.Contains g := ⟨hg, h ▸ P.2⟩

theorem mulOp_sub {a b : Field n} (ha : Smooth a) (hb : Smooth b) :
    mulOp (fun y => a y - b y) (ha.sub hb) = mulOp a ha - mulOp b hb := by
  ext φ x
  exact sub_mul _ _ _

theorem mulOp_zero_of_zero {g : Field n} {hg : Smooth g} (h : g = 0) : mulOp g hg = 0 := by
  ext φ x
  change g x * φ.val x = 0
  rw [h, Pi.zero_apply, zero_mul]

theorem dot_weight (s : Block n) (a : Point n) : radialDeriv s (dot s a) = dot s a := by
  funext x
  rw [dot_flip s a x]
  exact Finset.sum_congr rfl fun i hi => by rw [deriv_dot, part_mem s hi]

namespace Dilation

variable {S : Model n m} {s : Block n} (R : Dilation S s)

theorem highest_of_weight {P : S.algebra} {g : Field n} {hg : Smooth g} {k : ℝ}
    (hp : P.val = mulOp g hg) (h : radialDeriv s g = k • g) : Highest R.H R.e k P := by
  refine ⟨S.commute_zero R.order_e (S.degree_mul hp).le, ?_⟩
  apply Subtype.ext
  change ⁅R.H, P⁆.val = k • P.val
  rw [R.radial_action hp, hp, ← mulOp_smul]
  congr 1

theorem commute_two (hS : S.finite) {P V : S.algebra}
    (hp : Highest R.H R.e 1 P) (hv : Highest R.H R.e 2 V) : ⁅P, V⁆ = 0 := by
  apply R.bound hS 3 _ (by decide)
  have he := hp.bracket hv
  norm_num at he ⊢
  exact he

theorem detect_commutator (hS : S.finite) {X P : S.algebra} {a : Point n}
    (ha : part s a = a) (hx : X.val = mulOp (dot s a) (dot_smooth s a))
    (hp : Highest R.H R.e 1 P) {g : Field n} {hg : Smooth g}
    (hr : ⁅X, P⁆.val = mulOp g hg)
    (U : Axes n) (u : Block n) (hu : S.Contains (U.radial u 0))
    (hs : ∀ y, part s (U.project u y) = U.project u y)
    (t : ℝ) (x : Point n) (hc : part s x + t • U.project u x = a) : g x = 0 := by
  obtain ⟨V, hv⟩ := hu.realize (U.radial_smooth u 0)
  have hv' := R.highest_of_weight hv (U.project_weight hs)
  have hPV := R.commute_two hS hp hv'
  let k := fun y => (quad s y + t * U.radial u 0 y) - dot s a y
  let T := R.e + t • V - X
  have hk : Smooth k := ((quad_smooth s).add
    (contDiff_const.mul (U.radial_smooth u 0))).sub (dot_smooth s a)
  have hT : T.val = mulOp k hk := by
    change R.e.val + t • V.val - X.val = _
    rw [R.radial, hv, hx, ← mulOp_smul, ← mulOp_add, ← mulOp_sub]
    rfl
  have he : ⁅P, T⁆ = ⁅X, P⁆ := by
    have H : ⁅P, R.e⁆ = 0 := by rw [← lie_skew, hp.1, neg_zero]
    unfold T
    rw [lie_sub, lie_add, lie_smul, H, hPV, smul_zero, zero_add, zero_sub, lie_skew]
  refine S.critical_value hS (hr := hg) (hT ▸ T.property : mulOp k hk ∈ S.algebra) P ?_ x ?_
  · rw [← hT]
    exact (congrArg Subtype.val he).trans hr
  · intro j
    unfold k
    rw [partialDeriv_sub j ((quad_smooth s).add
      (contDiff_const.mul (U.radial_smooth u 0))) (dot_smooth s a),
      deriv_sum j (quad_smooth s) (contDiff_const.mul (U.radial_smooth u 0)),
      deriv_const_mul j _ (U.radial_smooth u 0), deriv_quad, U.project_deriv, deriv_dot, ha]
    exact sub_eq_zero.mpr (congrFun hc j)

theorem linear_commute (hS : S.finite) {X : S.algebra} {a : Point n}
    (ha : part s a = a) (hx : X.val = mulOp (dot s a) (dot_smooth s a))
    (P : S.algebra) (hp : Highest R.H R.e 1 P) : ⁅X, P⁆ = 0 := by
  have hw := R.highest_of_weight hx (k := 1) (by rw [dot_weight, one_smul])
  have hw' : Highest R.H R.e 2 ⁅X, P⁆ := by
    have H := hw.bracket hp
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at H
    exact H
  obtain ⟨g, hg, hr⟩ := S.multiplier (R.highest_two hS hw')
  have hm := S.contains hr
  obtain ⟨hs, hh⟩ := S.weight_two_support hS hm (R.multiplier_weight hr hw'.2)
  obtain ⟨U, d, b, c, hd⟩ := S.diagonalize hS hm
  have hd' : g = U.diag d 0 0 := hd.trans (U.homogeneous_diag d b c (hd ▸ hh))
  have hz : U.diag d 0 0 = 0 := by
    apply U.detect d (hd' ▸ hs) ha
    intro z hne u hu hs'
    have hmem : S.Contains (U.radial u 0) := by
      subst u
      have H := U.radial_mem S.closed (hd' ▸ hm) hne
      simp only [Pi.zero_apply, zero_div] at H
      exact H
    rw [← hd']
    exact R.detect_commutator hS ha hx hp hr U u hmem hs'
  apply Subtype.ext
  exact hr.trans (mulOp_zero_of_zero (hd'.trans hz))

include R in
theorem linear_radical (hS : S.finite) {X : S.algebra} {a : Point n}
    (ha : part s a = a) (hx : X.val = mulOp (dot s a) (dot_smooth s a)) :
    X ∈ LieAlgebra.radical ℝ S.algebra := by
  have hw := R.highest_of_weight hx (k := 1) (by rw [dot_weight, one_smul])
  exact Highest.linear_radical R.triple (R.bound hS) (S.nilpotent_mul R.order_e)
    hw (R.linear_commute hS ha hx)

end Dilation

end WeakMitter
