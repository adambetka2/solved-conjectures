module

public import Fusion.Geometry.ChannelPower
public import Fusion.Geometry.LabelReading

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set MeasureTheory Transport

namespace ProbeClass

variable {A : ℝ} {g : ℝ → ℝ}

theorem continuous (hg : ProbeClass A g) : ContinuousOn g (Icc (-A) A) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε he
  refine ⟨ε,he,?_⟩
  intro y hy h
  rw [Real.dist_eq] at h ⊢
  exact lt_of_le_of_lt (hg.2 y x (abs_le.mpr hy) (abs_le.mpr hx)) h

theorem limit (hg : ProbeClass A g) {x : ℝ} (hx : |x| ≤ A) : |g x| ≤ |x| := by
  have hh := hg.2 x 0 hx (by rw [abs_zero]; exact (abs_nonneg _).trans hx)
  simpa only [hg.1,sub_zero] using hh

theorem quadratic (A : ℝ) (ha : 0 < A) : ProbeClass A (fun x => x^2/(2*A)) := by
  refine ⟨by simp,?_⟩
  intro x y hx hy
  rw [← sub_div,sq_sub_sq,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*A)]
  apply (div_le_iff₀ (by positivity : 0 < 2*A)).mpr
  rw [mul_comm |x+y|]
  exact mul_le_mul_of_nonneg_left ((abs_add_le x y).trans (by linarith)) (abs_nonneg _)

end ProbeClass

namespace Detector

variable (J : Detector)

theorem weight_size (i : J.Channel) : |J.weight i| ≤ J.A := by
  have hb : 0 ≤ J.bias := J.bias_eq.symm ▸ add_nonneg J.error.1 J.radius_nonneg
  exact (J.weight_bound i).trans (sub_nonneg.mp hb)

theorem transform_noise (q p : J.Counts) {g : ℝ → ℝ} (hg : ProbeClass J.A g) :
    |J.transform g q - J.transform g p| ≤ J.span * J.distance q p := by
  rw [transform,transform,← Finset.sum_sub_distrib,distance,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hg.limit (J.weight_size i)).trans (J.weight_bound i))
    (abs_nonneg _)

structure Encloses (p : J.Counts) (s m : ℝ) (T : (ℝ → ℝ) → ℝ) : Prop where
  hidden : 0 ≤ s
  power : ∀ i, 0 ≤ p i
  total : (∑ i, p i) + s = m
  test : ∀ g, ProbeClass J.A g →
    |J.transform g p - T g| ≤ J.bias*m + J.span*s ∧
    (Monotone g → J.lower g p s ≤ T g ∧ T g ≤ J.upper g p s)

variable {J} {p q : J.Counts} {s m u v : ℝ} {T U : (ℝ → ℝ) → ℝ}

theorem Encloses.add (h : J.Encloses p s m T) (h' : J.Encloses q u v U) :
    J.Encloses (p+q) (s+u) (m+v) (fun g => T g + U g) := by
  refine ⟨add_nonneg h.hidden h'.hidden,fun i => add_nonneg (h.power i) (h'.power i),?_,?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [add_add_add_comm, h.total,h'.total]
  intro g hg
  obtain ⟨he,hb⟩ := h.test g hg
  obtain ⟨he',hb'⟩ := h'.test g hg
  constructor
  · simp only [transform,Pi.add_apply,add_mul,Finset.sum_add_distrib] at *
    rw [add_sub_add_comm,mul_add,mul_add,add_add_add_comm (J.bias*m)]
    exact (abs_add_le _ _).trans (add_le_add he he')
  intro hm
  have h₁ := add_le_add (hb hm).1 (hb' hm).1
  have h₂ := add_le_add (hb hm).2 (hb' hm).2
  simp only [lower,upper,Pi.add_apply,add_mul,Finset.sum_add_distrib] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem Encloses.transport (h : J.Encloses p s m T)
    (ht : ∀ g, ProbeClass J.A g → T g = U g) : J.Encloses p s m U := by
  refine ⟨h.hidden,h.power,h.total,?_⟩
  intro g hg
  rw [← ht g hg]
  exact h.test g hg

end Detector

end Fusion.Geometry
