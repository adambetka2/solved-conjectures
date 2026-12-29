module

public import Fusion.Transport.DirectionalHeat

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K l x y R Q a ν ρ B M δ : ℝ} {v : Flow S}

theorem cross_heat (ha : admissible S k θ) (ht : θ ≤ Θ)
    (hf : F.turns k θ e β ω Ω) (ho : 1/100 ≤ |ω|)
    (hc : 4*k^2*S.a^2 ≤ gainFloor S.R S.Q Θ/500) :
    F.weighted ≤ 2*(S.R*S.Q)/(gainFloor S.R S.Q Θ/200) := by
  obtain ⟨j,hj,hg⟩ : ∃ j : ℝ, |j| = 1 ∧ j*(e*ω) = |ω| := by
    have hh : |e*ω| = |ω| := by rw [abs_mul,hf.1,one_mul]
    rcases le_total 0 (e*ω) with h | h
    · exact ⟨1,abs_one,by rwa [one_mul,← abs_of_nonneg h]⟩
    exact ⟨-1,by norm_num,by rwa [neg_one_mul,← abs_of_nonpos h]⟩
  let u : Test := fun p => p.1*p.2
  have hu : ContDiff ℝ 2 u := contDiff_fst.mul contDiff_snd
  have hp := gain_floor_pos S.R S.Q (ha.2.2.1.trans ht)
  have he (z : Rect S) : gainFloor S.R S.Q Θ/200*(z.1.val^2+z.2.val^2) ≤
      moving k θ (swirl S k θ e β ω) (j • u) z := by
    have hh := mul_le_mul ho (gain_floor ha ht z) hp.le (abs_nonneg _)
    have h₀ : (z.1.val+z.2.val)^2 ≤ 2*(z.1.val^2+z.2.val^2) :=
      by linarith only [sq_nonneg (z.1.val-z.2.val)]
    have h₁ : j*(2*k^2*S.a^2*(z.1.val+z.2.val)^2) ≤
        gainFloor S.R S.Q Θ/500*(z.1.val^2+z.2.val^2) := by
      have h₂ := mul_le_of_le_one_left (by positivity : 0 ≤ 2*k^2*S.a^2*(z.1.val+z.2.val)^2)
        ((le_abs_self _).trans hj.le)
      linarith only [h₂,mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ k^2*S.a^2),
        mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ z.1.val^2+z.2.val^2)]
    rw [moving_scale k θ _ hu]
    unfold u
    rw [moving_label]
    change _ ≤ j*(across _ z-_)
    rw [swirl_across,mul_sub,← mul_assoc,← mul_assoc,hg]
    linarith only [h₁,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ z.1.val^2+z.2.val^2),
      mul_nonneg hp.le (by positivity : 0 ≤ z.1.val^2+z.2.val^2)]
  have hs := hf.2.2.2
  have hi := (hs _ (cmp_scale hu j)).1
  have hb (x y : ℝ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) : |(j • u) (x,y)| ≤ S.R*S.Q := by
    change |j*(x*y)| ≤ _
    rw [abs_mul,hj,one_mul]
    exact label_span hx hy
  have hh := (integral_mono (F.weighted_integrable.const_mul _) hi he).trans
    (test_upper ha hs (cmp_scale hu j) hb)
  rw [integral_const_mul] at hh
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hh

theorem bounded_weight (R Q Θ Ω K A : ℝ) (hr : 0 < R) (hq : 0 < Q) (ht : 0 ≤ Θ)
    (ho : 0 ≤ Ω) (hb : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Cell) (F : Flux S) (k θ e β ω : ℝ),
      S.R = R → S.Q = Q → S.a ≤ K → admissible S k θ → θ ≤ Θ →
      F.turns k θ e β ω Ω → β ≤ A → F.weighted ≤ C := by
  let c := gainFloor R Q Θ
  let ν := A+Ω
  let S₀ := R^2+Q^2
  let ρ := min (centralSize R Q Θ) (c*S₀/500/(12+2*ν))
  let δ := 1/(10*(1+R+Q))
  let B := max S₀ (11*(K+R+Q))
  let M := max ((10+2*ν)*S₀) (11*(K+(A*(R+Q)+velocityCap R Q Ω K)))
  have hp : 0 < c := gain_floor_pos R Q ht
  have hp' : c ≤ 1 := by
    have hs : 1 ≤ 2*(1+Θ*(R^2+Q^2)) := by
      linarith only [mul_nonneg ht (by positivity : 0 ≤ R^2+Q^2)]
    exact (div_le_one (zero_lt_one.trans_le hs)).mpr hs
  have hn : 0 ≤ ν := add_nonneg hb ho
  have hs : 0 < S₀ := by unfold S₀; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := by
    unfold δ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hr,hq]
  have hρ : 0 < ρ := lt_min (central_pos _ hr ht) (by positivity)
  have hm : 0 ≤ M := le_max_of_le_left (by positivity)
  obtain ⟨n,hg⟩ := dominates_exists R Q ν ρ ht
  refine ⟨max (2*(R*Q)/(c/200)) (heatWitness n R Q ρ δ B M),
    lt_max_of_lt_left (by positivity),?_⟩
  rintro S F k θ e β ω rfl rfl ha hv hc hf hβ
  have hw : limited (swirl S k θ e β ω) ν :=
    (swirl_limited hv hf.1 hf.2.1 ω).increase (add_le_add hβ hf.2.2.1)
  have h₀ (h : withinHeat S k θ (swirl S k θ e β ω) ρ δ B M) :
      F.weighted ≤ heatWitness n S.R S.Q ρ δ B M :=
    witness_bound hv hc hf.2.2.2 hw hg hρ hd hm h
  have h₁ (h : (12+2*ν)*ρ ≤ 3*S.a^2 ∨ limited (swirl S k θ e β ω) (151/100)) :
      F.weighted ≤ heatWitness n S.R S.Q ρ δ B M :=
    h₀ (core_heat hv hc hw (le_max_left _ _) (le_max_left _ _) hd' (min_le_left _ _) h)
  rcases le_or_gt ((12+2*ν)*ρ) (3*S.a^2) with h | h
  · exact le_max_of_le_right (h₁ (Or.inl h))
  have hj : 4*k^2*S.a^2 ≤ c/500 := by
    have hh : (12+2*ν)*ρ ≤ c*S₀/500 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    have hz : 4*k^2*S₀ ≤ 1 := by
      change 4*k^2*S.diameterSq ≤ 1
      linarith only [size_small hv]
    apply le_of_mul_le_mul_right _ hs
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg S.a),hh,h,sq_nonneg S.a]
  rcases le_or_gt (1/100) |ω| with hω | hω
  · exact le_max_of_le_left (cross_heat hv hc hf hω hj)
  rcases le_or_gt β (3/2) with hβ' | hβ'
  · refine le_max_of_le_right (h₁ (Or.inr ((swirl_limited hv hf.1 hf.2.1 ω).increase ?_)))
    linarith only [hβ',hω]
  exact le_max_of_le_right (h₀ (stretch_heat hv hc ha hf hβ hω.le
    (by linarith only [hj,hp']) hβ'.le (le_max_right _ _) (le_max_right _ _) (min_le_left _ _)))

end Island

end Fusion.Transport
