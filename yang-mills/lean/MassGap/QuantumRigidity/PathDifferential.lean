module

public import MassGap.QuantumRigidity.LocalLog
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N : ℕ}

theorem pointAxisCost (f g : SUN N → ℝ) (i : Axis N)
    (hd : ∀ u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g u) 0)
    (C : ℝ) (hC : ∀ u, |g u| ≤ C) (t : ℝ) (u : SUN N) :
    |f (axisPath N i t*u)-f u| ≤ C*|t| := by
  have hh := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => f (axisPath N i s*u))
    (f' := fun s : ℝ => g (axisPath N i s*u))
    (fun s _ => (path_hasDeriv i f g hd u s).hasDerivWithinAt)
    (fun s _ => by simpa only [Real.norm_eq_abs] using hC (axisPath N i s*u))
    (mem_univ (0:ℝ)) (mem_univ t)
  simpa only [axisPath_zero,one_mul,sub_zero,Real.norm_eq_abs] using hh

theorem pointCost_mul (f : SUN N → ℝ) (a b u : SUN N) (A B : ℝ)
    (ha : ∀ u, |f (a*u)-f u| ≤ A) (hb : |f (b*u)-f u| ≤ B) :
    |f (a*b*u)-f u| ≤ A+B := by
  rw [mul_assoc]
  have heq : f (a*(b*u))-f u = (f (a*(b*u))-f (b*u))+(f (b*u)-f u) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add (ha _) hb)

theorem pointCost_list (f : SUN N → ℝ) (g : Axis N → SUN N → ℝ)
    (hd : ∀ i u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g i u) 0)
    (C : ℝ) (hC : ∀ i u, |g i u| ≤ C) (xs : List (Axis N × ℝ)) (t : ℝ) (u : SUN N) :
    |f (flowProduct (xs.map (fun ia => ia.2 • sunLieBasis N ia.1)) t*u)-f u| ≤
      C*|t| *(xs.map (fun ia => |ia.2|)).sum := by
  induction xs with
  | nil => simp [flowProduct_nil]
  | cons ia xs ih =>
    rw [List.map_cons,flowProduct_cons,scaled_axis_flow,List.map_cons,List.sum_cons,mul_add]
    apply pointCost_mul
    · intro v
      have h := pointAxisCost f (g ia.1) ia.1 (hd ia.1) C (hC ia.1) (t*ia.2) v
      rwa [abs_mul,← mul_assoc] at h
    · exact ih

theorem pointCost_pow (f : SUN N → ℝ) (a : SUN N) (A : ℝ) (ha : ∀ u, |f (a*u)-f u| ≤ A)
    (m : ℕ) (u : SUN N) : |f (a^m*u)-f u| ≤ (m:ℝ)*A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    have hh := pointCost_mul f a (a^m) u A ((m:ℝ)*A) ha ih
    push_cast
    linarith

theorem pointCost_flow (f : SUN N → ℝ) (g : Axis N → SUN N → ℝ)
    (hf : Continuous f)
    (hd : ∀ i u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g i u) 0)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ i u, |g i u| ≤ C)
    (X : sunLieAlgebra N) (u : SUN N) :
    |f (lieFlow X 1*u)-f u| ≤ C*(Fintype.card (Axis N):ℝ)*‖X.val‖ := by
  let a (i : Axis N) := inner ℝ (sunLieBasis N i) X
  let xs := List.ofFn (fun i : Axis N => (i,a i))
  let ys := xs.map (fun ia => ia.2 • sunLieBasis N ia.1)
  have hy : ys.sum = X := by
    simp only [ys,xs,List.map_ofFn,List.sum_ofFn,Function.comp_def,a]
    exact (sunLieBasis N).sum_repr' X
  have hsum : (xs.map (fun ia => |ia.2|)).sum = ∑ i, |a i| := by
    simp [xs,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have ha (i : Axis N) : |a i| ≤ ‖X.val‖ := by
    have hh := abs_real_inner_le_norm (sunLieBasis N i) X
    rw [(sunLieBasis N).orthonormal.norm_eq_one i,one_mul] at hh
    exact hh
  have hsumle : (∑ i, |a i|) ≤ (Fintype.card (Axis N):ℝ)*‖X.val‖ := by
    calc
      _ ≤ ∑ _ : Axis N, ‖X.val‖ := Finset.sum_le_sum fun i _ => ha i
      _ = _ := by simp
  have ht := flowProduct_trotter ys
  rw [hy] at ht
  have hgroup : Tendsto (fun m : ℕ => (flowProduct ys (((m+1:ℕ):ℝ)⁻¹))^(m+1)) atTop
      (𝓝 (lieFlow X 1)) := tendsto_subtype_rng.mpr ht
  have hc : Continuous (fun v : SUN N => |f (v*u)-f u|) :=
    ((hf.comp (continuous_id.mul continuous_const)).sub continuous_const).abs
  apply le_of_tendsto (hc.continuousAt.tendsto.comp hgroup)
  apply Eventually.of_forall
  intro m
  let t : ℝ := ((m+1:ℕ):ℝ)⁻¹
  have ht0 : 0 ≤ t := by positivity
  have hcost (v : SUN N) : |f (flowProduct ys t*v)-f v| ≤ C*t*(∑ i, |a i|) := by
    have h := pointCost_list f g hd C hC xs t v
    rw [hsum,abs_of_nonneg ht0] at h
    exact h
  calc
    _ ≤ ((m+1:ℕ):ℝ)*(C*t*(∑ i, |a i|)) := pointCost_pow f _ _ hcost _ _
    _ = C*(∑ i, |a i|) := by
      have hn : ((m+1:ℕ):ℝ) ≠ 0 := by positivity
      dsimp [t]
      field_simp [hn]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsumle hC0

theorem mul_inv_dist (a b : SUN N) :
    ‖(a*b⁻¹).val-1‖ = ‖a.val-b.val‖ := by
  have heq : (a*b⁻¹).val-1 = (a.val-b.val)*(b⁻¹).val := by
    rw [sub_mul]
    change a.val*(b⁻¹).val-1 = a.val*(b⁻¹).val-b.val*(b⁻¹).val
    rw [show b.val*(b⁻¹).val = (1:Mat N) from congrArg Subtype.val (mul_inv_cancel b)]
  rw [heq,right_unitary_norm]

theorem pointCost_near (hN : 0 < N) (f : SUN N → ℝ) (g : Axis N → SUN N → ℝ)
    (hf : Continuous f)
    (hd : ∀ i u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g i u) 0)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ i u, |g i u| ≤ C)
    (a b u : SUN N) (h : ‖a.val-b.val‖ < 1/(N:ℝ)) :
    |f (a*u)-f (b*u)| ≤
      C*(Fintype.card (Axis N):ℝ)*(Real.sqrt (N:ℝ)*(Real.pi/2))*‖a.val-b.val‖ := by
  obtain ⟨X,hX,hXe⟩ := sun_log_linear hN (a*b⁻¹) (by rwa [mul_inv_dist])
  rw [mul_inv_dist] at hX
  have hh := pointCost_flow f g hf hd C hC0 hC X (b*u)
  rw [hXe,← mul_assoc, mul_assoc a b⁻¹ b,inv_mul_cancel,mul_one] at hh
  exact hh.trans (by
    rw [mul_assoc (C*(Fintype.card (Axis N):ℝ))]
    exact mul_le_mul_of_nonneg_left hX (by positivity))

theorem axis_mean_value (f g : SUN N → ℝ) (i : Axis N)
    (hd : ∀ u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g u) 0)
    (u : SUN N) (t : ℝ) :
    ∃ z : ℝ, |z| ≤ |t| ∧ f (axisPath N i t*u)-f u = t*g (axisPath N i z*u) := by
  by_cases h : t=0
  · subst t
    exact ⟨0,by simp,by simp [axisPath_zero]⟩
  have hc : Continuous (fun s : ℝ => f (axisPath N i s*u)) :=
    continuous_iff_continuousAt.mpr fun s => (path_hasDeriv i f g hd u s).continuousAt
  rcases lt_or_gt_of_ne h with hneg | hpos
  · obtain ⟨z,hz,hval⟩ := exists_hasDerivAt_eq_slope
      (fun s => f (axisPath N i s*u)) (fun s => g (axisPath N i s*u)) hneg hc.continuousOn
      (fun s _ => path_hasDeriv i f g hd u s)
    refine ⟨z,?_,?_⟩
    · rw [abs_of_neg hneg,abs_of_neg hz.2]; linarith [hz.1]
    · rw [axisPath_zero,one_mul,zero_sub] at hval
      field_simp [h] at hval
      linarith
  · obtain ⟨z,hz,hval⟩ := exists_hasDerivAt_eq_slope
      (fun s => f (axisPath N i s*u)) (fun s => g (axisPath N i s*u)) hpos hc.continuousOn
      (fun s _ => path_hasDeriv i f g hd u s)
    refine ⟨z,?_,?_⟩
    · rw [abs_of_pos hpos,abs_of_pos hz.1]; exact hz.2.le
    · rw [axisPath_zero,one_mul,sub_zero] at hval
      field_simp [h] at hval
      linarith

theorem moving_axis_slope (f g : SUN N → ℝ) (i : Axis N) (hg : Continuous g)
    (hd : ∀ u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g u) 0)
    (v : ℝ → SUN N) (u : SUN N) (hv : Tendsto v (𝓝[≠] (0:ℝ)) (𝓝 u)) (c : ℝ) :
    Tendsto (fun t : ℝ => (f (axisPath N i (c*t)*v t)-f (v t))/t)
      (𝓝[≠] (0:ℝ)) (𝓝 (c*g u)) := by
  choose z hz hzE using fun t : ℝ => axis_mean_value f g i hd (v t) (c*t)
  have hzlim : Tendsto z (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh : Tendsto (fun t : ℝ => |c*t|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => c*t) := continuous_const.mul continuous_id
      have hh : Tendsto (fun t : ℝ => c*t) (𝓝[≠] (0:ℝ)) (𝓝 (c*0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [mul_zero,abs_zero] using hh.abs
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero (fun t => abs_nonneg _) hz hh
  have ha := ((axis_continuous i).tendsto 0).comp hzlim
  rw [axisPath_zero] at ha
  have hlim := ((hg.tendsto (1*u)).comp (ha.mul hv)).const_mul c
  rw [one_mul] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  change c*g (axisPath N i (z t)*v t) = (f (axisPath N i (c*t)*v t)-f (v t))/t
  rw [hzE]
  field_simp [ht]

theorem flowProduct_continuousAt_zero (ys : List (sunLieAlgebra N)) :
    Tendsto (flowProduct ys) (𝓝 (0:ℝ)) (𝓝 (1:SUN N)) := by
  have h := (flowProduct_deriv_zero ys).continuousAt.tendsto
  rw [flowProduct_zero] at h
  exact tendsto_subtype_rng.mpr h

theorem product_slope (f : SUN N → ℝ) (g : Axis N → SUN N → ℝ)
    (hg : ∀ i, Continuous (g i))
    (hd : ∀ i u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g i u) 0)
    (xs : List (Axis N × ℝ)) (u : SUN N) :
    Tendsto (fun t : ℝ => (f (flowProduct (xs.map (fun ia => ia.2 • sunLieBasis N ia.1)) t*u)-f u)/t)
      (𝓝[≠] (0:ℝ)) (𝓝 ((xs.map (fun ia => ia.2*g ia.1 u)).sum)) := by
  induction xs with
  | nil => simp [flowProduct_nil]
  | cons ia xs ih =>
    let ys := xs.map (fun ia => ia.2 • sunLieBasis N ia.1)
    let v := fun t => flowProduct ys t*u
    have hc : Tendsto v (𝓝[≠] (0:ℝ)) (𝓝 u) := by
      have hh : Tendsto (fun t => flowProduct ys t*u) (𝓝 (0:ℝ)) (𝓝 ((1:SUN N)*u)) :=
        (flowProduct_continuousAt_zero ys).mul tendsto_const_nhds
      simpa only [one_mul] using (hh.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    have hh := moving_axis_slope f (g ia.1) ia.1 (hg ia.1) (hd ia.1) v u hc ia.2
    have hlim := hh.add ih
    simp only [List.map_cons,List.sum_cons]
    apply hlim.congr'
    filter_upwards with t
    dsimp [v,ys]
    rw [flowProduct_cons,scaled_axis_flow,mul_assoc,mul_comm ia.2 t]
    ring

theorem arbitrary_axis_deriv (hN : 0 < N) (f : SUN N → ℝ) (g : Axis N → SUN N → ℝ)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g i u) 0)
    (X : sunLieAlgebra N) (u : SUN N) :
    HasDerivAt (fun t : ℝ => f (lieFlow X t*u))
      (∑ i, inner ℝ (sunLieBasis N i) X * g i u) 0 := by
  let a (i : Axis N) := inner ℝ (sunLieBasis N i) X
  let xs := List.ofFn (fun i : Axis N => (i,a i))
  let ys := xs.map (fun ia => ia.2 • sunLieBasis N ia.1)
  have hy : ys.sum = X := by
    simp only [ys,xs,List.map_ofFn,List.sum_ofFn,Function.comp_def,a]
    exact (sunLieBasis N).sum_repr' X
  have hsum : (xs.map (fun ia => ia.2*g ia.1 u)).sum = ∑ i, a i*g i u := by
    simp [xs,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have hprod := product_slope f g hg hd xs u
  rw [hsum] at hprod
  have hbounds (i : Axis N) : ∃ C : ℝ, ∀ v : SUN N, |g i v| ≤ C := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hg i).continuousOn
    exact ⟨C,fun v => by simpa only [Real.norm_eq_abs] using hC v (mem_univ _)⟩
  choose b hb using hbounds
  let C := ∑ i, |b i|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC (i : Axis N) (v : SUN N) : |g i v| ≤ C :=
    (hb i v).trans ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)))
  have hmat := (lieFlow_deriv_zero X).sub (flowProduct_deriv_zero ys)
  rw [hy,sub_self] at hmat
  have hlim := hmat.tendsto_slope_zero
  have hdiff : Tendsto (fun t : ℝ => t⁻¹ • ((lieFlow X t).val-(flowProduct ys t).val)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_add,Pi.sub_apply,lieFlow_zero,flowProduct_zero,sub_self,sub_zero,smul_zero] using hlim
  have hdiff0 : Tendsto (fun t : ℝ => (lieFlow X t).val-(flowProduct ys t).val) (𝓝 0) (𝓝 0) := by
    have hh := hmat.continuousAt.tendsto
    change Tendsto (fun t : ℝ => (lieFlow X t).val-(flowProduct ys t).val) (𝓝 0)
      (𝓝 ((lieFlow X 0).val-(flowProduct ys 0).val)) at hh
    simpa only [lieFlow_zero,flowProduct_zero,sub_self] using hh
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖(lieFlow X t).val-(flowProduct ys t).val‖ < 1/(N:ℝ) := by
    have hpos : (0:ℝ)<1/(N:ℝ) := by positivity
    have hh := (Metric.tendsto_nhds.mp hdiff0 (1/(N:ℝ)) hpos).filter_mono (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa only [dist_zero_right] using hh
  have hsmall : Tendsto (fun t : ℝ => (f (lieFlow X t*u)-f (flowProduct ys t*u))/t) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh := hdiff.norm
    rw [norm_zero] at hh
    have hbound := hh.const_mul (C*(Fintype.card (Axis N):ℝ)*(Real.sqrt (N:ℝ)*(Real.pi/2)))
    rw [mul_zero] at hbound
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hbound
    filter_upwards [hnear] with t ht
    rw [sub_zero,Real.norm_eq_abs,abs_div,norm_smul,Real.norm_eq_abs,abs_inv]
    have h := pointCost_near hN f g hf hd C hC0 hC (lieFlow X t) (flowProduct ys t) u ht
    rw [div_eq_mul_inv, mul_comm _ (|t|⁻¹),← mul_assoc]
    calc
      _ ≤ |t|⁻¹ * (C*(Fintype.card (Axis N):ℝ)*(Real.sqrt (N:ℝ)*(Real.pi/2))*‖(lieFlow X t).val-(flowProduct ys t).val‖) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (abs_nonneg _))
      _ = _ := by ring
  rw [hasDerivAt_iff_tendsto_slope]
  have hh := hsmall.add hprod
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with t
  change (f (lieFlow X t*u)-f (flowProduct ys t*u))/t +
    (f (flowProduct ys t*u)-f u)/t = slope (fun t => f (lieFlow X t*u)) 0 t
  rw [slope_def_field,sub_zero,lieFlow_zero,one_mul]
  ring

end SUNRigidity
end YMMassGap
