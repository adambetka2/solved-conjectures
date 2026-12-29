module

public import Fusion.Transport.PlateRate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K l x y R Q a r q t B A : ℝ}

theorem gate_range (b c l q x y : ℝ) :
    plateGate b l x + -1*sideGate c q y ≤ 1 :=
  (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (show 0 ≤ sideGate c q y from (exp_pos _).le))).trans (plate_le _ _ _)

theorem gate_far {b c : ℝ} (hb : 0 ≤ b) (hx : x ≤ l/2) (q y : ℝ) :
    plateGate b l x + -1*sideGate c q y ≤ 0 := by
  rw [plate_zero hb hx,zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (exp_pos _).le

theorem gate_end (b c l x : ℝ) (hy : y = q ∨ y = -q) :
    plateGate b l x + -1*sideGate c q y ≤ 0 := by
  have he : sideGate c q y = 1 := by
    rcases hy with rfl | rfl
    · simp [sideGate]
    rw [sideGate,show (-q)^4=q^4 by ring,sub_self,mul_zero,exp_zero]
  rw [he]
  linarith only [plate_le b l x]

theorem pilot_output (ht : 0 ≤ t) (hb : 0 < B) (hl : 0 < l) (e : ℝ) (F : Flux S) :
    F.output (pilot e t B (sideWidth S e) l) ≤ F.leader e := by
  let u := pilot e t B (sideWidth S e) l
  have hp := pilot_smooth e t B (sideWidth S e) l
  have hx (x : ℝ) : Continuous fun y => u (x,y) :=
    hp.continuous.comp (continuous_const.prodMk continuous_id)
  have hy (y : ℝ) : Continuous fun x => u (x,y) :=
    hp.continuous.comp (continuous_id.prodMk continuous_const)
  have hq : 0 ≤ plateSlope t B l := by unfold plateSlope; positivity
  have hr : -S.R ≤ l/2 := by linarith only [S.span,hl]
  have hw : -S.Q ≤ l/2 := by linarith only [S.depth,hl]
  by_cases he : e = 1
  · have h₁ (y : ℝ) (_ : |y| ≤ S.Q) : u (S.R,y) ≤ 1 := by
      simp only [u,pilot,axial,ite_eq_left he]
      exact gate_range _ _ _ _ _ _
    have h₂ (y : ℝ) (_ : |y| ≤ S.Q) : u (-S.R,y) ≤ 0 := by
      simp only [u,pilot,axial,ite_eq_left he]
      exact gate_far hq hr _ _
    have h₃ (x : ℝ) (_ : |x| ≤ S.R) : u (x,S.Q) ≤ 0 := by
      simp only [u,pilot,axial,sideWidth,ite_eq_left he]
      exact gate_end _ _ _ _ (Or.inl rfl)
    have h₄ (x : ℝ) (_ : |x| ≤ S.R) : u (x,-S.Q) ≤ 0 := by
      simp only [u,pilot,axial,sideWidth,ite_eq_left he]
      exact gate_end _ _ _ _ (Or.inr rfl)
    have hh := add_le_add (add_le_add (add_le_add
      (trace_mono F.plus (hx _) continuous_const h₁) (trace_mono F.minus (hx _) continuous_const h₂))
      (trace_mono F.high (hy _) continuous_const h₃)) (trace_mono F.low (hy _) continuous_const h₄)
    simp only [trace_const,mul_one,mul_zero,add_zero] at hh
    rw [Flux.leader,ite_eq_left he]
    exact hh
  have h₁ (y : ℝ) (_ : |y| ≤ S.Q) : u (S.R,y) ≤ 0 := by
    simp only [u,pilot,axial,sideWidth,ite_eq_right he]
    exact gate_end _ _ _ _ (Or.inl rfl)
  have h₂ (y : ℝ) (_ : |y| ≤ S.Q) : u (-S.R,y) ≤ 0 := by
    simp only [u,pilot,axial,sideWidth,ite_eq_right he]
    exact gate_end _ _ _ _ (Or.inr rfl)
  have h₃ (x : ℝ) (_ : |x| ≤ S.R) : u (x,S.Q) ≤ 1 := by
    simp only [u,pilot,axial,ite_eq_right he]
    exact gate_range _ _ _ _ _ _
  have h₄ (x : ℝ) (_ : |x| ≤ S.R) : u (x,-S.Q) ≤ 0 := by
    simp only [u,pilot,axial,ite_eq_right he]
    exact gate_far hq hw _ _
  have hh := add_le_add (add_le_add (add_le_add
    (trace_mono F.plus (hx _) continuous_const h₁) (trace_mono F.minus (hx _) continuous_const h₂))
    (trace_mono F.high (hy _) continuous_const h₃)) (trace_mono F.low (hy _) continuous_const h₄)
  simp only [trace_const,mul_one,mul_zero,add_zero,zero_add] at hh
  rw [Flux.leader,ite_eq_right he]
  exact hh

theorem pilot_run (ha : admissible S k θ) (ht : θ ≤ Θ) (hk : S.a ≤ K)
    (hf : F.turns k θ e β ω Ω) (hl : 0 < l) (hp : S.insidePad k l)
    (hc : 8*plateCost S.R S.Q Ω K ≤ β*gainFloor S.R S.Q Θ*l^2)
    (z : Rect S) :
    let t := β*gainFloor S.R S.Q Θ
    let B := diffusionCap S.R S.Q K
    let A := plateCost S.R S.Q Ω K
    let q := sideWidth S e
    (-(4*sideSlope t B q*clearance t B l*A))*(z.1.val^2+z.2.val^2) ≤
      moving k θ (swirl S k θ e β ω) (pilot e t B q l) z := by
  intro t B A q
  let f := plateGate (plateSlope t B l) l
  let g := fun z => -1*sideGate (sideSlope t B q) q z
  have h₁ : ContDiff ℝ 2 f := plate_smooth _ _
  have h₂ : ContDiff ℝ 2 g := contDiff_const.mul (side_smooth _ _)
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have h := pad_width hp e
  have he := hf.1
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with he | he
  · have hh : pilot e t B q l = fun w => f w.1+g w.2 := by
      simp only [pilot,axial,ite_eq_left he]; rfl
    have hu : |z.2.val| ≤ q := by simpa only [q,sideWidth,ite_eq_left he] using hy
    rw [hh,coordinate_run k θ _ _ _ h₁ h₂,show e*β = β by rw [he,one_mul]]
    exact pilot_rate ha ht hk hf hl hc h (Or.inl ⟨hx,hy⟩) hu
  · have hi : e ≠ 1 := by linarith only [he]
    have hh : pilot e t B q l = fun w => g w.1+f w.2 := by
      simp only [pilot,axial,ite_eq_right hi]
      exact funext fun _ => add_comm _ _
    have hu : |z.1.val| ≤ q := by simpa only [q,sideWidth,ite_eq_right hi] using hx
    rw [hh,coordinate_run k θ _ _ _ h₂ h₁,show e*β = -β by rw [he,neg_one_mul],neg_neg,
      add_comm (axisRate _ _ _ _ _ _ g _ _),add_comm (z.1.val^2)]
    exact pilot_rate ha ht hk hf hl hc h (Or.inr ⟨hy,hx⟩) hu

end Island

end Fusion.Transport
