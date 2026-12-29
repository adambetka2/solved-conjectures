module

public import Fusion.Geometry.CoolStrip
public import Fusion.Geometry.PeakPanel

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ξ u a ρ s v : ℝ} {c : Cell}

theorem outlet_spot {δ : ℝ} (hm : 0 < S.M) (hρ : ρ ∈ Ioc 0 (D.P.R*D.C.Q))
    (hs : s ∈ Ioc 0 (1/4)) (hd : δ ∈ Ioc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Cell) (F : Flux c) (k : ℝ), c.R = D.P.R → c.Q = D.C.Q →
      c.m = S.M → c.p = D.P.p → c.b ≤ c.w → Island.admissible c k (D.coefficient S) →
      F.curvedSteady k (D.coefficient S) →
      ∀ H, 0 < H → H ≤ D.C.Q → C * c.a ≤ H → √(D.P.R * H) ≤ δ * c.w →
        ∀ z, |z-c.d| ≤ c.w+c.b-(if D.P.p = 0 then 0 else δ*c.w) →
          Island.nearFocus c k (D.coefficient S) 1 ρ s z (√(D.P.R * H)) →
          let y := 1 * Island.sampleLabel c k z / D.P.R
          (if D.P.p = 0 then s / 32 else s * (δ / (64 * (D.P.p + 1 : ℝ)))) *
            (√(D.P.R * H) / c.w) ≤ F.openBand 1 (y-H) (y+H) := by
  let q := 1 / S.M
  let θ := D.coefficient S
  have hq : 1 ≤ q := (one_le_div hm).mpr S.small.le
  have hj : 1 ≤ S.M * q^2 := by
    rw [show S.M*q^2 = q by unfold q; field_simp]
    exact hq
  have hθ : 0 ≤ θ := (D.coefficient_pos S).le
  have hs' : s ≤ 1 := by linarith [hs.2]
  by_cases hp : D.P.p = 0
  · obtain ⟨C,hC,hh⟩ := constant_strip D.P.R D.C.Q θ ρ s q D.P.span D.depth hθ
      hρ.1 hρ.2 hs.1 hs' hq
    refine ⟨C,hC,?_⟩
    intro c F k hr hQ he ht hb ha hf H hH hH' hac hw z hz hn
    rw [ite_eq_left hp,sub_zero] at hz
    rw [ite_eq_left hp]
    exact hh c F k θ hr hQ (ht.trans hp) ha le_rfl hf (he.symm ▸ hm) (he.symm ▸ S.small.le)
      (by rw [he]; exact hj) hb 1 (Or.inl rfl) H hH hH' hac
      (hw.trans (mul_le_of_le_one_left (c.width.le.trans hb) hd.2)) z hz hn
  obtain ⟨C,hC,hh⟩ := interior_strip D.P.R D.C.Q θ ρ s q δ D.P.p D.P.span D.depth hθ
    hρ.1 hρ.2 hs.1 hs' hq hd.1 hd.2
  refine ⟨C,hC,?_⟩
  intro c F k hr hQ he ht hb ha hf H hH hH' hac hw z hz hn
  rw [ite_eq_right hp] at hz ⊢
  exact hh c F k θ hr hQ ht ha le_rfl hf (he.symm ▸ hm) (he.symm ▸ S.small.le)
    (by rw [he]; exact hj) hb 1 (Or.inl rfl) H hH hH' hac hw z hz hn

theorem focus_sample (hr : D.peakRange S X K V)
    (hp : D.peakInput S X K ρ s) (hρ : 0 < ρ) (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U)
    (hu : |u| ≤ S.I) {ha : 0 < a} {F : Flux c} (hf : D.sourceFlow S X k ξ u a ha c F)
    (hv : 0 ≤ v) (hd : |u - ξ - X.offset S D.P k| ≤ X.radius S D.P k - v)
    {δ : ℝ} (hd' : (if D.P.p = 0 then 0 else δ*c.w) ≤ (1+S.M)*v/2) (H : ℝ) :
    ∃ z, |z-c.d| ≤ c.w+c.b-(if D.P.p = 0 then 0 else δ*c.w) ∧
      Island.nearFocus c k (D.coefficient S) 1 ρ s z (√(D.P.R*H)) ∧
      |1 * Island.sampleLabel c k z / D.P.R| ≤ D.C.Q := by
  obtain ⟨z,hz,hz'⟩ := (fold_clearance hr hk hξ hu hf.1).1 v hv hd
  have hh : |z-c.d| ≤ c.w+c.b := hz.trans (sub_le_self _ (by have := S.nonneg; positivity))
  have ht := hp k hk ξ u hξ hu a ha c hf.1
  refine ⟨z,hz.trans (sub_le_sub_left hd' _),⟨?_,?_⟩,?_⟩
  · rw [hz',abs_zero]
    positivity
  · intro x hx _
    obtain ⟨h₁,h₂,h₃,_⟩ := ht x hx
    exact ⟨h₁,h₂,h₃⟩
  · obtain ⟨_,_,hR,hQ,_⟩ := flow_admissible hr hk hξ hu hf.1
    have hu' := (ht z hh).2.1
    rw [hR,hQ] at hu'
    rw [one_mul,abs_div,abs_of_pos D.P.span,div_le_iff₀ D.P.span]
    linarith

end Fusion.Geometry.Hardware
