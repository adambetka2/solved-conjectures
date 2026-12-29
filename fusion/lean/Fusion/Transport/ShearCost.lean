module

public import Fusion.Transport.ProfileCost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Gate Set

def jetCost (u : Test) (z : Parameters) : ℝ :=
  |perpendicular z.1.1 u z.2.1 z.2.2| + |slopeCost z.1.1 u z.2.1 z.2.2| * (4/(1*1)) +
    |Geometry.normSq z.1.1 z.2.1 z.2.2*u z.2| * (38/(1*1)^2) + |u z.2|

def jetPeak (R Q Θ : ℝ) (u : Test) : ℝ :=
  max 1 (sSup (jetCost u '' domain R Q Θ))

def shearNorm (n : ℕ) (R Q Θ ρ : ℝ) : ℝ :=
  max (max (jetPeak R Q Θ (roof n R Q)) (jetPeak R Q Θ (fun _ => 1)))
    (max (jetPeak R Q Θ (rightWeight n R Q ρ)) (jetPeak R Q Θ (wallWeight n R Q)))

structure JetBound (u : Test) (k x y B : ℝ) : Prop where
  normal : |perpendicular k u x y| ≤ B
  slope : |slopeCost k u x y| ≤ B
  curve : |Geometry.normSq k x y*u (x,y)| ≤ B
  value : |u (x,y)| ≤ B

variable {S : Cell} {u : Test} {n : ℕ} {R Q Θ ρ k θ B : ℝ}

theorem jet_continuous (hu : ContDiff ℝ 2 u) : Continuous (jetCost u) :=
  (regular_cost 1 1 (fun _ => u) (hu.comp contDiff_snd)).add
    (hu.continuous.comp continuous_snd).abs

theorem jet_bound (hu : ContDiff ℝ 2 u) (ha : admissible S k θ) (ht : θ ≤ Θ)
    (hb : jetPeak S.R S.Q Θ u ≤ B) (z : Rect S) : JetBound u k z.1 z.2 B := by
  have hc : IsCompact (domain S.R S.Q Θ) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have he : ((k,θ),(z.1.val,z.2.val)) ∈ domain S.R S.Q Θ :=
    ⟨⟨⟨ha.1.le,(le_div_iff₀ (add_pos S.span S.depth)).mpr ha.2.1⟩,ha.2.2.1,ht⟩,
      z.1.property,z.2.property⟩
  have hv := (le_csSup (hc.bddAbove_image (jet_continuous hu).continuousOn)
    (mem_image_of_mem _ he)).trans ((le_max_right _ _).trans hb)
  simp only [jetCost,mul_one,one_pow,div_one] at hv
  constructor <;> linarith only [hv,abs_nonneg (perpendicular k u z.1 z.2),
    abs_nonneg (slopeCost k u z.1 z.2),abs_nonneg (u (z.1,z.2)),
    abs_nonneg (Geometry.normSq k z.1 z.2*u (z.1,z.2))]

theorem norm_pos (n : ℕ) (R Q Θ ρ : ℝ) : 0 < shearNorm n R Q Θ ρ :=
  zero_lt_one.trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))

def markFactor (R Q : ℝ) : ℝ := (2*Q)^2+2*Q+1+(R^2+Q^2)/R

def shearCost (n : ℕ) (R Q Θ ρ : ℝ) : ℝ :=
  shearNorm n R Q Θ ρ * profileCost R Q ρ * markFactor R Q / ρ^(n+1)

def shearScale (S : Cell) (ζ H : ℝ) : ℝ := (S.a/H)^2+S.R*ζ/H

theorem cost_pos (n : ℕ) (Θ : ℝ) (hr : 0 < R) (hq : 0 < Q) (hρ : 0 < ρ) :
    0 < shearCost n R Q Θ ρ :=
  div_pos (mul_pos (mul_pos (norm_pos _ _ _ _ _) (profile_cost_pos hr hq hρ))
    (by unfold markFactor; positivity)) (by positivity)

theorem scale_nonneg (S : Cell) {ζ H : ℝ} (hz : 0 ≤ ζ) (hp : 0 < H) : 0 ≤ shearScale S ζ H :=
  add_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg S.span.le hz) hp.le)

theorem scale_small {S : Cell} {ζ H C : ℝ} (hz : 0 ≤ ζ) (hp : 0 < H) (hc : 1 ≤ C)
    (hh : C*(S.a+S.R*ζ) ≤ H) : C*shearScale S ζ H ≤ 2 := by
  have hc' := zero_lt_one.trans_le hc
  have h₀ := mul_nonneg S.span.le hz
  have hx := S.layer
  have he := (le_mul_of_one_le_left (add_nonneg hx.le h₀) hc).trans hh
  have hu : S.a/H ≤ 1 := (div_le_one hp).mpr (by linarith only [he,h₀])
  have hg : (S.a/H)^2 ≤ S.a/H := by
    rw [sq]
    exact mul_le_of_le_one_left (div_nonneg hx.le hp.le) hu
  have hv : C*(S.a/H+S.R*ζ/H) ≤ 1 := by rw [← add_div,← mul_div_assoc]; exact (div_le_one hp).mpr hh
  unfold shearScale
  linarith only [hv,mul_le_mul_of_nonneg_left hg hc'.le]

end Island

end Fusion.Transport
