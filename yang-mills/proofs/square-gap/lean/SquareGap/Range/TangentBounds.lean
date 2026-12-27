module

public import SquareGap.Range.Curvature

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.NonabelianRigidity
open Results.YMLiteral4DSU2

namespace Results.YMSquareBound.Range

lemma linear_acceleration {f v : ℝ → ℝ} {a b : ℝ}
    (c : ContinuousOn f (Icc 0 1)) (h : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt f (v u) u ∧
      ∃ d : ℝ, HasDerivAt v d u ∧ d ≤ (1 - u) * a + u * b) :
    f 1 - f 0 - v 0 ≤ (2 * a + b) / 6 := by
  let V := fun x => v x - (a * x + (b - a) / 2 * x ^ 2)
  have aux : ∀ x ∈ Ico (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt V d x ∧ d ≤ 0 := by
    intro x hx
    obtain ⟨d, hv, bound⟩ := (h x hx).2
    have e := hasDerivAt_id' x
    exact ⟨_, hv.sub ((e.const_mul a).add ((e.pow 2).const_mul ((b - a) / 2))), by norm_num; linarith⟩
  have anti : AntitoneOn V (Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico _ _) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨_, hv, _⟩ := aux x hx
      exact hv.continuousAt.continuousWithinAt
    · obtain ⟨_, hv, _⟩ := aux x (interior_subset hx)
      exact hv.differentiableAt.differentiableWithinAt
    · obtain ⟨_, hv, hd⟩ := aux x (interior_subset hx)
      rwa [hv.deriv]
  let F := fun x => f x - (v 0 * x + a / 2 * x ^ 2 + (b - a) / 6 * x ^ 3)
  have v0 : V 0 = v 0 := by simp [V]
  have sub : interior (Icc (0 : ℝ) 1) ⊆ Ico 0 1 := by rw [interior_Icc]; exact Ioo_subset_Ico_self
  have H : ∀ x ∈ interior (Icc (0 : ℝ) 1), HasDerivAt F (V x - v 0) x := by
    intro x hx
    have e := hasDerivAt_id' x
    have j := ((e.const_mul (v 0)).add ((e.pow 2).const_mul (a / 2))).add ((e.pow 3).const_mul ((b - a) / 6))
    exact ((h x (sub hx)).1.sub j).congr_deriv (by dsimp [V]; ring)
  have down : AntitoneOn F (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (c.sub (by fun_prop))
      (fun x hx => (H x hx).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(H x hx).deriv, sub_nonpos, ← v0]
    exact anti (left_mem_Ico.mpr zero_lt_one) (sub hx) (sub hx).1
  have done := down (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  norm_num [F] at done
  linarith

def averageCurve (s t : ℝ) : ℝ := (2 * upperCurve s + upperCurve t) / 3

lemma support_curve {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 64) :
    ∃ a : ℝ, a ≤ 0 ∧ ∀ y : ℝ, 0 ≤ y → lowerCurve x + a * (y - x) ≤ lowerCurve y := by
  let a := (x ^ 4 - 208 * x ^ 3 - 11520 * x ^ 2 - 460800 * x - 18432000) /
    (4 * (x ^ 2 + 144 * x + 1920) ^ 3)
  refine ⟨a, div_nonpos_of_nonpos_of_nonneg ?_ (by positivity), fun y hy => ?_⟩
  · linarith [pow_nonneg hx 3, sq_nonneg x, mul_le_mul_of_nonneg_right h (pow_nonneg hx 3)]
  have e : lowerCurve y - (lowerCurve x + a * (y - x)) =
      (y - x)^2 * ((x^3 * (208 - x) + 11520*x^2 + 460800*x + 18432000)*y^3 +
       (32*x^4 + 66816*x^3 + 3363840*x^2 + 136396800*x + 5160960000)*y^2 +
       (1920*x^4 + 2088960*x^3 + 154828800*x^2 + 10498867200*x + 403439616000)*y +
       76800*x^4 + 40550400*x^3 + 4866048000*x^2 + 297271296000*x + 6794772480000) /
        (4 * (x^2 + 144*x + 1920)^3 * (y^2 + 144*y + 1920)^2) := by
    unfold lowerCurve a
    field_simp
    ring
  have p : 0 ≤ 208 - x := by linarith
  rw [← sub_nonneg,e]
  positivity

theorem tangent_bounds {s t lo hi : ℝ} (hs : 0 < s) (hlo : 0 ≤ lo) (ht : lo ≤ t) (ht' : t ≤ hi)
    (hs' : s ≤ hi) (hhi : hi ≤ 64) :
    lowerCurve ((2 * s + hi) / 3) / 2 * (t - s) ^ 2 ≤ psiSU2 s + psiSU2' s * (t - s) - psiSU2 t ∧
    psiSU2 s + psiSU2' s * (t - s) - psiSU2 t ≤ averageCurve s lo / 2 * (t - s) ^ 2 := by
  let m := (2 * s + hi) / 3
  obtain ⟨a,ha,pa⟩ := support_curve (x := m) (by unfold m; linarith) (by unfold m; linarith)
  let P := fun t => lowerCurve m + a * (t - m)
  let x := fun u => s + u * (t - s)
  let F := fun u => psiSU2 (x u)
  let V := fun u => psiSU2' (x u) * (t - s)
  have c : Continuous F := continuous_psi.comp (by unfold x; fun_prop)
  have h : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt F (V u) u ∧
      ∃ d : ℝ, HasDerivAt V d u ∧ d ≤ -(((1 - u) * P s + u * P hi) * (t - s) ^ 2) ∧
      -d ≤ ((1 - u) * upperCurve s + u * upperCurve lo) * (t - s) ^ 2 := by
    intro u hu
    have u0 := hu.1
    have u1 : 0 < 1 - u := sub_pos.mpr hu.2
    have xx : x u = (1 - u) * s + u * t := by unfold x; ring
    have xp : 0 < x u := by
      rw [xx]
      exact add_pos_of_pos_of_nonneg (mul_pos u1 hs) (mul_nonneg u0 (hlo.trans ht))
    have dx : HasDerivAt x (t - s) u := by
      simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (t - s)).const_add s
    obtain ⟨d, hd, low, high⟩ := curvature_bounds xp
    refine ⟨(deriv_psi xp).comp u dx, _, (hd.comp u dx).mul_const (t - s), ?_, ?_⟩
    · have aux : (1 - u) * P s + u * P hi ≤ lowerCurve (x u) := by
        apply le_trans _ (pa _ xp.le)
        rw [xx]
        dsimp only [P]
        linarith only [mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left ht' u0) ha]
      have h1 : d ≤ -((1 - u) * P s + u * P hi) := by linarith only [high,aux]
      linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (t - s))]
    · have t0 := hlo.trans ht
      have cc := upperCurve_convex.2 (show s ∈ Icc (0 : ℝ) 64 from ⟨hs.le, hs'.trans hhi⟩)
        (show t ∈ Icc (0 : ℝ) 64 from ⟨t0, ht'.trans hhi⟩) u1.le u0 (by ring)
      simp only [smul_eq_mul, ← xx] at cc
      have hc := upperCurve_anti ⟨hlo, ht.trans (ht'.trans hhi)⟩ ⟨t0, ht'.trans hhi⟩ ht
      have inc := mul_le_mul_of_nonneg_left hc u0
      have h3 : -d ≤ (1 - u) * upperCurve s + u * upperCurve lo := by linarith
      linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg (t - s))]
  have e0 : x 0 = s := by simp [x]
  have e1 : x 1 = t := by simp [x]
  constructor
  · have g := linear_acceleration (f := F) (v := V) (a := -(P s * (t - s) ^ 2))
      (b := -(P hi * (t - s) ^ 2)) c.continuousOn (by
        intro u hu
        obtain ⟨d1, d, d2, e, _⟩ := h u hu
        exact ⟨d1, d, d2, e.trans_eq (by ring)⟩)
    simp only [F, V, e0, e1] at g
    have q : 2 * P s + P hi = 3 * lowerCurve m := by unfold P m; ring
    change lowerCurve m / 2 * _ ≤ _
    linarith only [g,congrArg (fun z => z * (t - s) ^ 2) q]
  · have g := linear_acceleration (f := fun u => -F u) (v := fun u => -V u)
      (a := upperCurve s * (t - s) ^ 2) (b := upperCurve lo * (t - s) ^ 2)
      c.neg.continuousOn (by
        intro u hu
        obtain ⟨d1, d, d2, _, e⟩ := h u hu
        exact ⟨d1.neg, -d, d2.neg, e.trans_eq (by ring)⟩)
    simp only [F, V, e0, e1] at g
    unfold averageCurve
    linarith

end Results.YMSquareBound.Range
