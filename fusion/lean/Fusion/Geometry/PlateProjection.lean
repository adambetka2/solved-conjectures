module

public import Fusion.Geometry.PlateOffset

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Survey

open Set Real

variable {D : Hardware} {S : Section} {K V σ : ℝ} {T : Survey}

theorem surveys (h : D.legFits S K V) (hp : D.planeError S K V < D.planeDistance S)
    (ht : T.valid S K) (hs : |σ| = 1) :
    (D.receives K V T.actual σ ∧ D.registered S K V T.actual σ) ∧
    (D.receives K V T.model σ ∧ D.registered S K V T.model σ) ∧
    |T.actual.translation| ≤ S.dipoleCap ∧ |T.model.translation| ≤ S.dipoleCap := by
  obtain ⟨hk,hk',hm,hm',ht,hu,ht',hu',_⟩ := ht
  have ha := physical_arrival D S K V h T.actual.k hk _ _ _ σ ht hu hs
  have hb := physical_arrival D S K V h T.model.k (hk' ▸ hk) _ _ _ σ ht' hu' hs
  have he : Magnet.mk T.actual.k S.M T.actual.A T.actual.Z T.actual.u = T.actual := by
    rw [←hm]
  have he' : Magnet.mk T.model.k S.M T.model.A T.model.Z T.model.u = T.model := by
    rw [←hm']
  have hu₁ := dipole_bound T.actual.k ht hu
  have hu₂ := dipole_bound T.model.k ht' hu'
  rw [he] at ha hu₁
  rw [he'] at hb hu₂
  exact ⟨⟨ha.1,ha.2 hp⟩,⟨hb.1,hb.2 hp⟩,hu₁,hu₂⟩

theorem on_slab {B : Magnet} {y : ℝ} (hy : |y-B.center D.C.D σ| ≤ D.stripHeight K V) :
    y ∈ D.slab K V B σ := by
  rw [Hardware.slab,mem_Icc]
  constructor <;> linarith [(abs_le.mp hy).1,(abs_le.mp hy).2]

theorem adjusts (T : Survey) (h : D.legFits S K V) (σ y : ℝ) :
    T.adjusted D K V σ y ∈ D.slab K V T.model σ := by
  have hh : 0 ≤ D.stripHeight K V := by
    have := D.depth
    have := D.P.span
    have := D.C.growing
    have hv : 0 < V := zero_lt_one.trans h.2.1
    unfold Hardware.stripHeight Hardware.legError Hardware.legRange
    positivity
  apply on_slab
  rw [adjusted,add_sub_cancel_left,abs_le]
  exact ⟨le_max_left _ _,max_le (neg_le_self hh) (min_le_left _ _)⟩

theorem adjust_error (T : Survey) (σ : ℝ) {y v : ℝ} (hv : v ∈ D.slab K V T.model σ) :
    |T.adjusted D K V σ y - v| ≤ |y-v| := by
  have hz := abs_le.mp (Hardware.slab_offset hv)
  unfold adjusted
  simp only [abs_le]
  rcases le_total (D.stripHeight K V) (y - T.model.center D.C.D σ) with ht|ht
  · rw [min_eq_left ht,max_eq_right (by linarith)]
    constructor <;> linarith [le_abs_self (y-v),neg_le_abs (y-v)]
  rw [min_eq_right ht]
  rcases le_total (-(D.stripHeight K V)) (y - T.model.center D.C.D σ) with hu|hu
  · rw [max_eq_right hu]
    constructor <;> linarith [le_abs_self (y-v),neg_le_abs (y-v)]
  rw [max_eq_left hu]
  constructor <;> linarith [le_abs_self (y-v),neg_le_abs (y-v)]

theorem order (h : D.legFits S K V) (ht : T.valid S K)
    (hr : D.registered S K V T.model σ) :
    Continuous (T.reading D K V σ) ∧ Monotone (fun y => σ * T.reading D K V σ y) := by
  have hk : 0 < T.model.k := by rw [ht.2.1]; exact ht.1.1
  have hc : Continuous (T.model.register D.C.D D.P.R σ) :=
    continuous_iff_continuousAt.mpr fun y => (T.model.register_rate y hk _ _ _).continuousAt
  have ha : Continuous (T.adjusted D K V σ) := by unfold adjusted; fun_prop
  refine ⟨continuous_const.mul (hc.comp ha),?_⟩
  intro x y hxy
  have hp : T.adjusted D K V σ x ≤ T.adjusted D K V σ y := by simp only [adjusted]; gcongr
  have hb := (Hardware.registration_order hr).monotoneOn (T.adjusts h σ x) (T.adjusts h σ y) hp
  simp only [reading,←mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg (mul_self_nonneg _) D.P.span.le)

end Fusion.Geometry.Survey
