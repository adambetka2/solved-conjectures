module

public import Fusion.Geometry.Layout
public import Fusion.Geometry.Steering
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

theorem silent_reading (m A : ℝ) : silent.reports .tangent m A (fun _ => 0) :=
  ⟨0, by simp [silent], fun i => Fin.elim0 i⟩

namespace Access

variable {B : Access} {S : Section} {n : ℕ} {m k : ℝ} {W : ℝ → ℝ} {x y : Fin n → ℝ}

theorem no_array_escape (hc : B.total ≤ S.F)
    (hl : ∀ i, |x i| ≤ B.J ∧ y i ∈ Icc 0 B.H)
    (hk : -S.M ≤ k) (hkm : k ≤ m) (hm : m ≤ S.M)
    (hp : B.along m k + 2 * B.across m k ≤ 4 * B.N) :
    S.paired (B.sensors x y) silent m k
      (2 * B.total - B.along m k - B.across m k + S.L * (m-k) + S.T * (|m| + |k|)) := by
  let a := B.total - (B.along m k + B.across m k) / 2
  have hs := sub_nonneg.mpr (Section.ordered_weak hk hkm hm)
  have hal : 0 ≤ B.along m k := mul_nonneg B.height hs
  have hac : 0 ≤ B.across m k := mul_nonneg B.width (abs_nonneg _)
  have ha : |a| ≤ S.F := by
    apply le_trans _ hc
    unfold a total
    exact abs_le.mpr ⟨by linarith [B.shared],by linarith⟩
  have hrep : ∃ v, (B.sensors x y).reports .normal m a v ∧
      (B.sensors x y).reports .normal k (-a) v := by
    rw [Bank.common_reading]
    refine ⟨2 * B.N - B.along m k - B.across m k,?_,fun i => ?_⟩
    · change |_ - (a - -a)| ≤ 2 * B.C
      unfold a total
      exact abs_le.mpr ⟨by linarith, by linarith [B.shared]⟩
    · obtain ⟨hxi,hyi,hyu⟩ := hl i
      have hgap : (B.sensors x y).gap .normal m k i =
          x i * (axial m - axial k) + y i * (shear m - shear k) := by
        simp only [Bank.gap,Bank.trace,Axis.response,normalField,sensors]
        ring
      rw [hgap]
      have hxx : |x i * (axial m - axial k)| ≤ B.across m k := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hxi (abs_nonneg _)
      have hyy : y i * (shear m - shear k) ≤ B.along m k := mul_le_mul_of_nonneg_right hyu hs
      have hyz := mul_nonneg hyi hs
      rw [abs_le] at hxx ⊢
      change -(2 * B.N) ≤ _ ∧ _ ≤ 2 * B.N
      constructor <;> linarith
  obtain ⟨v,hv,hv'⟩ := hrep
  have sign (z : ℝ) : ∃ Z : ℝ, |Z| ≤ S.T ∧ Z * z = S.T * |z| := by
    rcases le_total 0 z with h | h
    · exact ⟨S.T,(abs_of_nonneg S.tangent).le,by rw [abs_of_nonneg h]⟩
    · exact ⟨-S.T,by simp [abs_of_nonneg S.tangent],by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨Z,hZ,hz⟩ := sign m
  obtain ⟨Z',hZ',hz'⟩ := sign k
  refine ⟨(v,fun _ => 0),a,Z,-a,-Z',
    ⟨⟨abs_le.mpr ⟨hk.trans hkm,hm⟩,ha,hZ⟩,hv,silent_reading _ _⟩,
    ⟨⟨abs_le.mpr ⟨hk,hkm.trans hm⟩,by simpa using ha,by simpa using hZ'⟩,hv',silent_reading _ _⟩,?_⟩
  unfold Section.demand a
  linarith

theorem necessary (hc : B.total ≤ S.F) (h : B.covers S W) : B.cornerTest S W := by
  obtain ⟨_,x,y,hl,π,hπ⟩ := h
  exact ⟨Section.current_necessary hπ,fun _ _ hk hkm hm hp =>
    Section.reading_necessary hπ (no_array_escape hc hl hk hkm hm hp)⟩

theorem diagonal (ht : B.cornerTest S W) (hm : |m| ≤ S.M) :
    B.total + S.T * |m| ≤ W |m| := by
  have hh := ht.2 m m (abs_le.mp hm).1 le_rfl (abs_le.mp hm).2 (by
    simp only [along,across,sub_self,abs_zero,mul_zero,add_zero]
    linarith [B.localNoise])
  simp only [along,across,sub_self,abs_zero,mul_zero,sub_zero,add_zero] at hh
  linarith

theorem sufficient (ht : B.cornerTest S W) (x y : Fin n → ℝ)
    (h : ∀ a ∈ ({-B.J,B.J} : Set ℝ), ∀ b ∈ ({0,B.H} : Set ℝ), ∃ i, x i = a ∧ y i = b) :
    S.controls (B.sensors x y) silent W (S.steering (B.sensors x y) silent W) := by
  apply Section.steering_safe ht.1
  intro m k z hp
  obtain ⟨v,A,Z,A',Z',⟨⟨hm,_,hZ⟩,hx,_⟩,⟨⟨hk,_,hZ'⟩,hx',_⟩,hle⟩ := hp
  obtain ⟨s,hs,hh⟩ := ((B.sensors x y).common_reading (m := m) (k := k)
    (A := A) (A' := A') .normal).mp ⟨_,hx,hx'⟩
  have hb : |s - (A - A')| ≤ 2 * B.C := hs
  rw [abs_le] at hb
  have bound (a : ℝ) (ha : a ∈ ({-B.J,B.J} : Set ℝ)) (b : ℝ) (hb : b ∈ ({0,B.H} : Set ℝ)) :
      -(2 * B.N) ≤ s + a * (axial m - axial k) + b * (shear m - shear k) ∧
      s + a * (axial m - axial k) + b * (shear m - shear k) ≤ 2 * B.N := by
    obtain ⟨i,hi,hi'⟩ := h a ha b hb
    have hu := abs_le.mp (hh i)
    simp only [Bank.gap,Bank.trace,Axis.response,normalField,sensors,hi,hi'] at hu
    constructor <;> linarith
  have htop (b : ℝ) (hbr : b ∈ ({0,B.H} : Set ℝ)) :
      s + B.across m k + b * (shear m - shear k) ≤ 2 * B.N := by
    unfold across
    rcases le_total 0 (axial m - axial k) with hc | hc
    · rw [abs_of_nonneg hc]
      exact (bound _ (by simp : B.J ∈ ({-B.J,B.J} : Set ℝ)) _ hbr).2
    · rw [abs_of_nonpos hc,← neg_mul_eq_mul_neg]
      simpa only [neg_mul] using (bound (-B.J) (by simp) _ hbr).2
  have hlow : -(2 * B.N) ≤ s - B.across m k := by
    unfold across
    rcases le_total 0 (axial m - axial k) with hc | hc
    · rw [abs_of_nonneg hc]
      linarith [(bound (-B.J) (by simp) 0 (by simp)).1]
    · rw [abs_of_nonpos hc]
      linarith [(bound B.J (by simp) 0 (by simp)).1]
  have hz : Z * m ≤ S.T * |m| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hZ (abs_nonneg _)))
  have hz' : -(Z' * k) ≤ S.T * |k| :=
    (neg_le_abs _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hZ' (abs_nonneg _)))
  unfold Section.demand at hle
  rcases le_total k m with hkm | hkm
  · have hh' := htop B.H (by simp)
    have hspan : B.along m k + 2 * B.across m k ≤ 4 * B.N := by
      unfold along
      linarith
    have ht' := ht.2 m k (abs_le.mp hk).1 hkm (abs_le.mp hm).2 hspan
    unfold along total at ht'
    linarith
  · have h₁ := diagonal ht hm
    have h₂ := diagonal ht hk
    have hac : 0 ≤ B.across m k := mul_nonneg B.width (abs_nonneg _)
    have hh' := htop 0 (by simp)
    unfold total at h₁ h₂
    linarith [mul_le_mul_of_nonneg_left hkm S.lever.le]

theorem corners_safe (ht : B.cornerTest S W) :
    S.controls B.corners silent W (S.steering B.corners silent W) := by
  apply sufficient ht
  rintro a (rfl | ha) b (rfl | hb)
  · exact ⟨0,rfl,rfl⟩
  · rw [mem_singleton_iff.mp hb]
    exact ⟨2,rfl,rfl⟩
  · rw [mem_singleton_iff.mp ha]
    exact ⟨1,rfl,rfl⟩
  · rw [mem_singleton_iff.mp ha,mem_singleton_iff.mp hb]
    exact ⟨3,rfl,rfl⟩

theorem endpoints_safe (hj : B.J = 0) (ht : B.cornerTest S W) :
    S.controls B.endpoints silent W (S.steering B.endpoints silent W) := by
  apply sufficient ht
  intro a ha b hb
  simp [hj] at ha
  subst a
  rcases hb with rfl | hb
  · exact ⟨0,rfl,rfl⟩
  · rw [mem_singleton_iff.mp hb]
    exact ⟨1,rfl,rfl⟩

theorem covered (ht : B.cornerTest S W) : B.covers S W := by
  refine ⟨4,![-B.J,B.J,-B.J,B.J],![0,0,B.H,B.H],?_,_,corners_safe ht⟩
  intro i
  fin_cases i <;> simp [abs_of_nonneg B.width,B.height]

end Access

theorem rectangle_design : LayoutTarget :=
  fun _ _ hc _ => ⟨⟨Access.necessary hc, Access.covered⟩, Access.corners_safe, Access.endpoints_safe⟩

end Fusion.Geometry
