import Taper
import Stripes
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset Filter Topology
namespace QRF.Bridge
open Baths Stripes

structure Slice (d : ℝ) where
  I : Type
  H : Type
  [links : Fintype I]
  [group : NormedAddCommGroup H]
  [realHilbert : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  bath : Baths I H
  centered : bath.Centered
  c : I → I → ℝ
  mixing : bath.Mix c
  nonneg : ∀ i j, 0 ≤ c i j
  unit : ∀ i j, c i j ≤ 1
  symmetric : ∀ i j, c i j = c j i
  row : ∀ i, ∑ j, c i j ≤ d
  x : H
  y : H
  separate : ∀ i, bath.Q i x = 0 ∨ bath.Q i y = 0

attribute [instance] Slice.links Slice.group Slice.realHilbert Slice.complete

variable {d q γ : ℝ}

structure Patch (S : Slice d) (g0 : ℝ) where
  B : Type
  [patches : Fintype B]
  F : Taper S.I B
  g : ℝ
  D : ℝ
  pos : 0 ≤ g
  localBound : S.bath.PatchGap F.mask g
  damage : ∀ i, ∑ j, S.c i j*F.loss i j ≤ D
  test : F.L*(F.V*g0 + D) ≤ g*F.M^2

attribute [instance] Patch.patches

theorem to_gap (S : Slice d) (p : Patch S γ) (hg : 0 < γ) :
    S.bath.Gap γ :=
  S.bath.taper_gap p.F S.centered S.mixing S.nonneg S.unit
    S.symmetric p.pos hg p.damage p.localBound p.test

theorem cylinder (S : Slice d) (hd : 0 ≤ d) (hg : 0 < γ) (gap : S.bath.Gap γ) :
    (γ+d^2)*⟪S.x,S.y⟫^2 ≤ d^2*‖S.x‖^2*‖S.y‖^2 := by
  have col (j : S.I) : ∑ i, S.c i j ≤ d := by
    simp_rw [S.symmetric _ j]
    exact S.row j
  rw [sq d]
  exact S.bath.angle hd hd hg gap S.nonneg
    (S.bath.mixed_influence S.mixing S.nonneg) S.row col S.x S.y S.separate

def Moments (T : ℕ → ℕ → Slice d) (q : ℝ) := ∀ n,
    Tendsto (fun t => ‖(T n t).x‖^2) atTop (𝓝 (gramSum (diag q) n)) ∧
    Tendsto (fun t => ‖(T n t).y‖^2) atTop (𝓝 (gramSum (diag q) n)) ∧
    Tendsto (fun t => ⟪(T n t).x,(T n t).y⟫) atTop (𝓝 (gramSum (cross q) n))

theorem compare (T : ℕ → ℕ → Slice d) (m : Moments T q)
    (hd : 0 ≤ d) (hg : 0 < γ) (h : ∀ n, ∀ᶠ t in atTop, (T n t).bath.Gap γ) :
    Comparison q γ (d^2) := by
  intro n
  obtain ⟨ha,hb,hc⟩ := m n
  exact Stripes.close n _ _ _ ha hb hc ((h n).mono fun t ht => cylinder (T n t) hd hg ht)

theorem local_to_transfer (T : ℕ → ℕ → Slice d) (m : Moments T q)
    (hd : 0 ≤ d) (hq : 0 ≤ q) (hg : 0 < γ)
    (patch : ∀ n, ∀ᶠ t in atTop, Nonempty (Patch (T n t) γ)) :
    4*γ*q^2 ≤ d^2*(1-q^2)^2 := by
  refine Stripes.transfer hq hg (sq_nonneg d) (compare T m hd hg ?_)
  intro n
  exact (patch n).mono fun t ⟨p⟩ => to_gap (T n t) p hg

theorem small (T : ℕ → ℕ → Slice d) (m : Moments T q)
    (hd : 0 ≤ d) (hu : d < 1) (hq : 0 ≤ q) :
    4*(1-d)*q^2 ≤ d^2*(1-q^2)^2 := by
  have h := sub_pos.mpr hu
  refine transfer hq h (sq_nonneg d) (compare T m hd h ?_)
  intro n
  exact Eventually.of_forall fun t => (T n t).bath.weak_interaction
    (T n t).centered (T n t).mixing (T n t).nonneg (T n t).unit (T n t).symmetric
    hu (T n t).row

theorem physical (T : ℕ → ℕ → Slice d) (m : Moments T q)
    (hd : 0 < d) (hq : 0 < q) (hu : q ≤ 1) (hg : 0 < γ)
    (patch : ∀ n, ∀ᶠ t in atTop, Nonempty (Patch (T n t) γ))
    {a R b : ℝ} (ha : 0 < a) (hr : 0 < R) (hb : 0 < b)
    (budget : (b*d)^2 ≤ γ*R^2) :
    b/(a*(R+b)) ≤ -Real.log q/a := by
  have h : Comparison q γ (d^2) := by
    refine compare T m hd.le hg fun n => ?_
    exact (patch n).mono fun t ⟨p⟩ => to_gap (T n t) p hg
  have hh := rate hq.le hu hg (sq_nonneg d) h
  have ht : (b*q)^2 ≤ (R*(1-q))^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linarith only [mul_le_mul_of_nonneg_right budget (sq_nonneg q),
      mul_le_mul_of_nonneg_right hh (sq_nonneg R)]
  have he : b*q ≤ R*(1-q) := by
    nlinarith only [ht,mul_nonneg hr.le (sub_nonneg.mpr hu)]
  rw [mul_comm a, ← div_div]
  refine div_le_div_of_nonneg_right ?_ ha.le
  rw [div_le_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hq)
    (show 0 ≤ R+b by positivity)]

end QRF.Bridge

#print axioms QRF.Bridge.to_gap
#print axioms QRF.Bridge.cylinder
#print axioms QRF.Bridge.compare
#print axioms QRF.Bridge.local_to_transfer
#print axioms QRF.Bridge.small
#print axioms QRF.Bridge.physical
