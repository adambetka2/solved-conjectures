module

public import Fusion.Transport.RootDrift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K l x y R Q a ν ρ B M δ : ℝ} {u : Test} {v : Flow S}

def withinHeat (S : Cell) (k θ : ℝ) (v : Flow S) (ρ δ B M : ℝ) : Prop :=
  ∃ u : Test, ContDiff ℝ 2 u ∧
    (∀ x y, |x| ≤ S.R → |y| ≤ S.Q → |u (x,y)| ≤ B) ∧
    (∀ z : Rect S, -M ≤ moving k θ v u z) ∧
    (∀ z : Rect S, z.1.val^2+z.2.val^2 ≤ ρ →
      δ*(z.1.val^2+z.2.val^2) ≤ moving k θ v u z)

def heatWitness (n : ℕ) (R Q ρ δ B M : ℝ) : ℝ :=
  (2*B+(δ*(R^2+Q^2)+M)/(ρ/2)^(n+1)*moment n (R,Q))/δ

theorem moment_radius (n : ℕ) (hp : 0 < ρ) (hr : ρ ≤ x^2+y^2) :
    (ρ/2)^(n+1) ≤ moment n (x,y) := by
  rcases le_total (x^2) (y^2) with h | h
  · have hh : ρ/2 ≤ y^2 := by linarith only [hr,h]
    exact le_add_of_nonneg_of_le (power_nonneg n _) (pow_le_pow_left₀ (by positivity) hh _)
  have hh : ρ/2 ≤ x^2 := by linarith only [hr,h]
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) hh _) (power_nonneg n _)

theorem test_upper (ha : admissible S k θ) (hs : F.movingSteady k θ v)
    (hu : ContDiff ℝ 2 u) (hh : ∀ x y, |x| ≤ S.R → |y| ≤ S.Q → |u (x,y)| ≤ B) :
    (∫ z, moving k θ v u z ∂(F.heat : Measure (Rect S))) ≤ 2*B := by
  have he := F.output_compare hu.continuous (continuous_const (y := B))
    (fun x y hx hy => (abs_le.mp (hh x y hx hy)).2)
  rw [(hs u hu).2,F.moving_const hs] at he
  have hi : -B ≤ bentInput S k (fun x y => u (x,y)) := by
    refine (S.incident_const (-B)).symm.le.trans (S.incident_compare continuous_const
      (hu.continuous.comp (S.bent_continuous k)) ?_)
    intro x hx
    obtain ⟨hl,hr⟩ := ha.2.2.2 x hx
    exact (abs_le.mp (hh _ _ hl hr)).1
  linarith only [he,hi]

theorem witness_bound {n : ℕ} (ha : admissible S k θ) (ht : θ ≤ Θ)
    (hs : F.movingSteady k θ v) (hv : limited v ν) (hn : dominates n S.R S.Q Θ ν ρ)
    (hp : 0 < ρ) (hd : 0 < δ) (hm : 0 ≤ M) (h : withinHeat S k θ v ρ δ B M) :
    F.weighted ≤ heatWitness n S.R S.Q ρ δ B M := by
  let C := (δ*S.diameterSq+M)/(ρ/2)^(n+1)
  have hc : 0 ≤ C := by have hi := size_pos S; unfold C; positivity
  obtain ⟨u,hu,hh,hg,hr⟩ := h
  have hh' (z : Rect S) : δ*(z.1.val^2+z.2.val^2) ≤
      moving k θ v u z+C*moving k θ v (moment n) z := by
    have hu' := moment_dominates ha ht hv hn z
    rcases le_total (z.1.val^2+z.2.val^2) ρ with hl|hl
    · exact (hr z hl).trans (le_add_of_nonneg_right
        (mul_nonneg hc ((moment_nonneg _ _).trans hu')))
    have hh'' := mul_le_mul_of_nonneg_left ((moment_radius n hp hl).trans hu') hc
    rw [show C*(ρ/2)^(n+1) = δ*S.diameterSq+M by
      exact div_mul_cancel₀ _ (by positivity)] at hh''
    have h₁ : z.1.val^2+z.2.val^2 ≤ S.diameterSq :=
      radius_span (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
    linarith only [hh'',hg z,mul_le_mul_of_nonneg_left h₁ hd.le]
  have hi := (hs u hu).1
  have hi' := (hs (moment n) (moment_smooth n)).1
  have he := integral_mono (F.weighted_integrable.const_mul _) (hi.add (hi'.const_mul C)) hh'
  simp only [Pi.add_apply,integral_const_mul,integral_add hi (hi'.const_mul C)] at he
  have h₁ := F.output_compare (moment_smooth n).continuous
    (continuous_const (y := moment n (S.R,S.Q))) fun _ _ hx hy => moment_cap n hx hy
  rw [(hs _ (moment_smooth n)).2,F.moving_const hs] at h₁
  have h₂ : 0 ≤ bentInput S k (fun x y => moment n (x,y)) :=
    S.incident_nonneg (fun _ => moment_nonneg _ _)
  have h₃ : (∫ z, moving k θ v (moment n) z ∂(F.heat : Measure (Rect S))) ≤
      moment n (S.R,S.Q) := by linarith only [h₁,h₂]
  rw [heatWitness,le_div_iff₀ hd,mul_comm]
  exact he.trans (add_le_add (test_upper ha hs hu hh) (mul_le_mul_of_nonneg_left h₃ hc))

end Island

end Fusion.Transport
