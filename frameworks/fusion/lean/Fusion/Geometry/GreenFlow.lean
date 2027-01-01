module

public import Fusion.Geometry.GreenProfile
public import Fusion.Transport.StreamScale

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open MeasureTheory CellTest

variable {c : Cell} {T : Rig} {F : Flux T.c} {μ : Landing T.c} {r : ℝ → ℝ}
    {β ω ρ t δ : ℝ}

variable {k θ : ℝ} {v : Flow c}

def advective (c : Cell) (k ω : ℝ) : ℝ :=
  (|ω|+4*k^2*c.a^2)/(2*(c.R*c.Q))

theorem green_flow (ha : Island.admissible c k θ) (hv : Island.transverse v |ω|)
    (ht : t ∈ Icc (0:ℝ) 1) (hd : 0 < δ) (z : Rect c) :
    let s := z.1.val^2+z.2.val^2
    let L := moving k θ v (carried (profile (c.R*c.Q) t δ)) z
    (-(price c k ω δ))*s ≤ L ∧ L ≤ advective c k ω*s := by
  let A := c.R*c.Q
  let s := z.1.val^2+z.2.val^2
  let n := Geometry.normSq k z.1 z.2
  let f := profile A t δ
  let x := z.1.val*z.2.val
  have hp := mul_pos c.span c.depth
  have hn : 0 ≤ n := norm_nonnegative (metric_range ha.1.le ha.2.1 ha.2.2.1
    (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)).1
  obtain ⟨hb,hl,hu⟩ := profile_rate hp ht hd x
  have ho : |current k v z * deriv f x| ≤ advective c k ω*s := by
    rw [abs_mul]
    exact (mul_le_mul (current_abs k hv z) hb (abs_nonneg _) (by positivity)).trans_eq (by
      unfold advective s
      ring)
  have he : c.a^2*n * deriv (deriv f) x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hu
  have hg : |c.a^2*n * deriv (deriv f) x| ≤ c.a^2/(8*A^2*δ)*s := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ c.a^2*n)]
    have hh := mul_le_mul_of_nonneg_left (norm_range k z.1 z.2).2 (sq_nonneg c.a)
    exact (mul_le_mul hh (abs_le.mpr ⟨hl,hu.trans (by positivity)⟩) (abs_nonneg _)
      (by positivity)).trans_eq (by unfold s A; ring)
  dsimp only
  rw [carried_run _ _ _ (profile_smooth hd _ _)]
  change -(advective c k ω + c.a^2/(8*A^2*δ))*s ≤
    current k v z * deriv f x + c.a^2*n * deriv (deriv f) x ∧
    current k v z * deriv f x + c.a^2*n * deriv (deriv f) x ≤ advective c k ω*s
  exact ⟨by linarith only [(abs_le.mp ho).1,(abs_le.mp hg).1],
    by linarith only [(abs_le.mp ho).2,he]⟩

theorem rounded_flow {F : Flux c} (ha : Island.admissible c k θ) (hv : Island.transverse v |ω|)
    (hf : F.movingSteady k θ v) (ht : t ∈ Icc (0:ℝ) 1) (hd : 0 < δ) :
    let g := profile (c.R*c.Q) t δ
    let D := F.output (carried g) - bentInput c k (fun x y => g (x*y))
    (-(price c k ω δ))*F.weighted ≤ D ∧ D ≤ advective c k ω*F.weighted := by
  intro g D
  obtain ⟨hi,he⟩ := hf (carried g) (carried_smooth (profile_smooth hd _ _))
  have hl := integral_mono (F.weighted_integrable.const_mul (-(price c k ω δ))) hi
    (fun z => (green_flow ha hv ht hd z).1)
  have hu := integral_mono hi (F.weighted_integrable.const_mul (advective c k ω))
    (fun z => (green_flow ha hv ht hd z).2)
  rw [integral_const_mul] at hl hu
  unfold D
  rw [he]
  change _ ≤ bentInput c k (fun x y => g (x*y)) + _ - _ ∧
    bentInput c k (fun x y => g (x*y)) + _ - _ ≤ _
  rw [add_sub_cancel_left]
  exact ⟨hl,hu⟩

end Fusion.Geometry.Strip
