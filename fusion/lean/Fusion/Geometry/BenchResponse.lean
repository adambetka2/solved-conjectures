module

public import Fusion.Geometry.BenchField

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

namespace Drive

variable {H : Bench} {D : Drive} {c : Cell}

theorem quiet (hh : H.ready) (hb : H.setting D.B) (hl : D.ℓ = H.ℓ)
    (hc : H.matched D.B c) : D.reference H c := by
  have hd := matched_chart hh hb hc
  have h₀ (e : ℝ) : limited (D.flow c e (axialField 0)) (1/4000) := by
    refine ⟨by norm_num,?_⟩
    intro z
    simp only [(axial_point 0 hd e z).1,mul_zero,zero_mul,zero_div,zero_pow (by decide : 2 ≠ 0),
      add_zero]
    positivity
  refine ⟨fun _ he => axial_outcome hh hb hl hc he 0,?_,?_⟩
  · intro F G q r hf hg
    have hu := (Bench.decide_pair hh hb hc hf hg).1 (h₀ 1) (h₀ (-1))
    exact ⟨hu,hu.trans (by nlinarith [sq_pos_of_pos H.span])⟩
  intro Φ hΦ F G q r hf hg
  have ht (e : ℝ) (he : |e| = 1) : Island.transverse (D.flow c e (D.planar 0 Φ)) 0 := by
    have hw := (planar_class 0 hd he hΦ).1
    have hz : crossed c D.B.k D.θ 0 = 0 := by ext <;> simp [crossed]
    simpa only [mul_zero,hz,sub_zero] using hw
  exact (Bench.decide_pair hh hb hc hf hg).2.2.1 0 (ht 1 abs_one) (ht (-1) (by norm_num))
    (by rw [zero_mul]; positivity)

theorem powered (hh : H.ready) (hb : H.setting D.B) (hl : D.ℓ = H.ℓ)
    (hc : H.matched D.B c) {g : ℝ} (hg : 1/10 ≤ D.scale*g/D.ℓ) : D.live H c g := by
  unfold live
  intro ω
  have ho : 0 ≤ ω := le_trans (by norm_num) hg
  refine ⟨fun _ he => axial_outcome hh hb hl hc he g,?_,?_⟩
  · intro e he E hE
    exact Bench.continuous_outcome hh hb hc (perturbed_limit hh hb hl hc he ho hE).2
  intro E E' hE hE' F G q r hf hw
  obtain ⟨hv,ha⟩ := perturbed_limit hh hb hl hc abs_one ho hE
  obtain ⟨hx,hb'⟩ := perturbed_limit hh hb hl hc (by norm_num : |(-1:ℝ)| = 1) ho hE'
  rw [one_mul] at hv
  rw [neg_one_mul] at hx
  have hd := Bench.decide_pair hh hb hc hf hw
  exact ⟨hd.2.1 ω hg hv hx,fun hs => hd.2.2.2 ω hs ha hb'
    ⟨hv.1,flow_cross hv⟩ ⟨hx.1,flow_cross hx⟩⟩

end Drive

theorem bench_drive : BenchDriveTarget := by
  intro H D c hh hb hl hc
  exact ⟨Drive.quiet hh hb hl hc,fun _ => Drive.powered hh hb hl hc⟩

end Fusion.Geometry
