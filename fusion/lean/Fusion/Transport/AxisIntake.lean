module

public import Fusion.Transport.AxisThreshold
public import Fusion.Transport.AxisWall

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Axis

open Gate CellTest

variable {S : Cell} {K : Coefficients S} {F : Flux S} {ρ θ Θ σ x y : ℝ}

theorem extended_flag (θ : ℝ) (S : Cell) (hθ : 0 ≤ θ) (σ : ℝ)
    (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    extendedShare θ S.R S.Q σ x y ≤ flag σ x := by
  by_cases hh : σ = 0 ∨ 0 < σ*x
  · rw [flag,ite_eq_left hh]
    exact (extended_range (S := S) hθ σ hx hy).2
  · simp [flag,extendedShare,share,hh]

theorem extended_cut (S : Cell) (θ σ x y : ℝ) (hρ : 0 < ρ) :
    Gate.cutoff (S.R*S.Q) ρ (x*y) * share θ S.R S.Q σ x y =
      Gate.cutoff (S.R*S.Q) ρ (x*y) * extendedShare θ S.R S.Q σ x y := by
  unfold extendedShare
  split
  · next h =>
      have ht : |pinch (S.R*S.Q) (x*y)| < ρ/4 := by
        rw [h.1,pinch,mul_zero,zero_mul,abs_zero]
        positivity
      rw [(cutoff_quiet hρ ht).eq_of_nhds, zero_mul, zero_mul]
  · rfl

theorem hybrid_gap (S : Cell) (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hn : 2 ≤ S.N) (hρ : 0 < ρ)
    (hcut : ρ = S.a*S.Q*S.N/4) (hb : branch σ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    |hybrid S θ ρ σ (x,y) - extendedShare θ S.R S.Q σ x y| ≤
      3 * loss S x + (4+Θ*S.diameterSq)/S.N + lowLabel (4*ρ) (S.R*S.Q - |x*y|) := by
  have hh := hθ.trans ht
  have hm := S.N_pos
  have hd : 0 ≤ (4+Θ*S.diameterSq)/S.N := by unfold Cell.diameterSq; positivity
  have he := label_span hx hy
  have hr := loss_nonneg hx
  have hf := (flag_range σ x).2
  have hg := (extended_range (S := S) hθ σ hx hy).1
  have hb' := abs_le.mp (blend_bound hb hx)
  let c := Gate.cutoff (S.R*S.Q) ρ (x*y)
  let d := flag σ x - extendedShare θ S.R S.Q σ x y
  let k := S.R*S.Q - |x*y|
  have hc : 0 ≤ 1 - c := sub_nonneg.mpr (cutoff_range _ _ _).2
  have hc' : 1 - c ≤ 1 := sub_le_self _ (cutoff_range _ _ _).1
  have hu : 0 ≤ d := sub_nonneg.mpr (extended_flag θ S hθ σ hx hy)
  have hl := (lowLabel_range (4*ρ) k).1
  have hj : (1-c)*d ≤ 2*loss S x + (4+Θ*S.diameterSq)/S.N + lowLabel (4*ρ) k := by
    rcases le_total |x*y| (2*ρ) with ha | ha
    · exact (mul_le_of_le_one_left hu hc').trans
        ((quiet_shortfall S hθ ht hn hcut hx hy ha σ).trans (le_add_of_nonneg_right hl))
    have hu' : d ≤ 1 := by unfold d; linarith only [hf,hg]
    have hk : 1-c ≤ lowLabel (4*ρ) k := by
      have h := cutoff_charge (mul_pos S.span S.depth) hρ he
      rw [lowLabel_zero hρ ha,zero_add] at h
      rcases le_total |k| (4*ρ) with h' | h'
      · rw [lowLabel_full (by positivity) h']
        exact hc'
      · rw [lowLabel_zero hρ (by change 2*ρ ≤ |k|; linarith)] at h
        exact h.trans hl
    exact (mul_le_of_le_one_right hc hu').trans (hk.trans
      (le_add_of_nonneg_left (add_nonneg (by positivity) hd)))
  have hp := mul_nonneg hc hu
  simp only [hybrid,filled,Pi.add_apply,Pi.sub_apply,carried_value S hθ hρ hb hx hy,
    extended_cut S θ σ x y hρ,flag_value S hρ hb hx hy]
  unfold c d at hj hp
  unfold k at hj hl
  rw [abs_le]
  constructor <;> linarith only [hr,hl,hd,hj,hp,hb'.1,hb'.2]

theorem hybrid_input (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hn : 2 ≤ S.N) (hs : F.steady K)
    (hρ : 0 < ρ) (hcut : ρ = S.a*S.Q*S.N/4) (hb : branch σ) :
    |input S (hybrid S θ ρ σ) - S.extended θ σ| ≤
      3 * S.incident (loss S) + (4+Θ*S.diameterSq)/S.N + S.cornerMass (4*ρ) := by
  let u := fun x => hybrid S θ ρ σ (x,S.sourceY x)
  let c := fun x => lowLabel (4*ρ) (S.R*S.Q - |x*S.sourceY x|)
  let b := (4+Θ*S.diameterSq)/S.N
  let e := fun x => 3 * loss S x + b + c x
  have ht' := S.source_continuous
  have hu : Continuous u := (hybrid_cont hs hθ hρ σ).comp (continuous_id.prodMk ht')
  have hc : Continuous c :=
    (lowLabel_cont _).comp (continuous_const.sub (continuous_id.mul ht').abs)
  have hf : Continuous (fun x => 3 * loss S x) := continuous_const.mul (loss_continuous S)
  have hg : Continuous (fun x => 3 * loss S x + b) := hf.add continuous_const
  have he : Continuous e := hg.add hc
  have hp := S.extended_compare hθ σ (show Continuous (fun x => u x - e x) from hu.sub he)
    (show Continuous (fun x => u x + e x) from hu.add he) (fun x hx => by
      have hh : |u x - extendedShare θ S.R S.Q σ x (S.sourceY x)| ≤ e x :=
        hybrid_gap S hθ ht hn hρ hcut hb (S.in_cell hx).1 (S.in_cell hx).2
      rw [abs_le] at hh
      constructor <;> linarith)
  rw [S.incident_sub hu he,S.incident_add hu he] at hp
  have hi : S.incident e = 3*S.incident (loss S) + b + S.cornerMass (4*ρ) := by
    unfold e
    rw [S.incident_add hg hc,S.incident_add hf continuous_const,S.incident_const,S.incident_scale]
    rfl
  rw [hi] at hp
  change |S.incident u - S.extended θ σ| ≤ 3 * S.incident (loss S) + b + S.cornerMass (4*ρ)
  rw [abs_le]
  constructor <;> linarith

end Axis

end Fusion.Transport
