module

public import MassGap.QuantumRigidity.GroundVacuum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
open scoped BigOperators ENNReal
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N n r k : ℕ} [Fact (2 ≤ N)]

def absWave (x : WaveHilbert N (n+1)) : WaveHilbert N (n+1) :=
  (Lp.memLp x).norm.toLp (fun u => ‖x u‖)

theorem absWave_ae (x : WaveHilbert N (n+1)) :
    absWave x =ᵐ[restHaar N (n+1)] fun u => |x u| := by
  exact (MemLp.coeFn_toLp (Lp.memLp x).norm).trans (Eventually.of_forall fun _ => Real.norm_eq_abs _)

theorem absWave_norm (x : WaveHilbert N (n+1)) : ‖absWave x‖ = ‖x‖ := by
  apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le <;>
    filter_upwards [absWave_ae x] with u hu <;> simp [hu,Real.norm_eq_abs]

theorem absWave_dist_le (x y : WaveHilbert N (n+1)) :
    dist (absWave x) (absWave y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (absWave x) (absWave y),Lp.coeFn_sub x y,absWave_ae x,absWave_ae y] with u h1 h2 h3 h4
  simp only [h1,h2,Pi.sub_apply,h3,h4,Real.norm_eq_abs]
  exact abs_abs_sub_abs_le_abs_sub _ _

theorem absWave_cont : Continuous (absWave (N := N) (n := n)) :=
  (LipschitzWith.of_dist_le_mul fun x y => by simpa using absWave_dist_le x y :
    LipschitzWith 1 (absWave (N := N) (n := n))).continuous

def smoothAbs (f : RestState N (n+1)) (ε : ℝ) (hε : 0 < ε) : RestState N (n+1) where
  wave := fun x => Real.sqrt ((f.wave x)^2+ε^2)
  grad := fun e i x => f.wave x * f.grad e i x / Real.sqrt ((f.wave x)^2+ε^2)
  cont := ((f.cont.pow 2).add continuous_const).sqrt
  grad_cont := fun e i => (f.cont.mul (f.grad_cont e i)).div
    (((f.cont.pow 2).add continuous_const).sqrt) (fun x => (Real.sqrt_pos.2 (by positivity)).ne')
  deriv_eq := fun e i x => by
    have hh := ((f.deriv_eq e i x).pow 2).add_const (ε^2)
    rw [restRotate_zero] at hh
    have hp : (f.wave x)^2+ε^2 ≠ 0 := by positivity
    have hp' : ((fun t : ℝ => f.wave (restRotate e i t x)) ^ 2) 0 + ε^2 ≠ 0 := by
      simpa only [Pi.pow_apply,restRotate_zero] using hp
    have hd := hh.sqrt hp'
    simp only [Pi.pow_apply,restRotate_zero] at hd
    convert hd using 1
    field_simp [Real.sqrt_ne_zero'.2 (by positivity : 0 < (f.wave x)^2+ε^2)]
    ring

theorem smoothAbs_wave_sq (f : RestState N (n+1)) (ε : ℝ) (hε : 0 < ε) (x : RestCfg N (n+1)) :
    ((smoothAbs f ε hε).wave x)^2 = (f.wave x)^2+ε^2 :=
  Real.sq_sqrt (by positivity)

theorem smoothAbs_grad_sq (f : RestState N (n+1)) (ε : ℝ) (hε : 0 < ε)
    (e : Fin (n+1)) (i : Axis N) (x : RestCfg N (n+1)) :
    ((smoothAbs f ε hε).grad e i x)^2 ≤ (f.grad e i x)^2 := by
  change (f.wave x*f.grad e i x / Real.sqrt ((f.wave x)^2+ε^2))^2 ≤ _
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  apply (div_le_iff₀ (by positivity : 0 < (f.wave x)^2+ε^2)).mpr
  nlinarith [mul_nonneg (sq_nonneg (f.grad e i x)) (sq_nonneg ε)]

theorem smoothAbs_axisEnergy (f : RestState N (n+1)) (ε : ℝ) (hε : 0 < ε) :
    cfgAxisEnergy (smoothAbs f ε hε).grad ≤ cfgAxisEnergy f.grad := by
  unfold cfgAxisEnergy cfgLinkEnergy
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro i _
  exact integral_mono (((smoothAbs f ε hε).grad_cont e i).pow 2 |>.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (((f.grad_cont e i).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (smoothAbs_grad_sq f ε hε e i)

theorem smoothAbs_mass (f : RestState N (n+1)) (ε : ℝ) (hε : 0 < ε) :
    ‖waveLp (smoothAbs f ε hε)‖^2 = ‖waveLp f‖^2 + ε^2 := by
  rw [waveLp_norm_sq,waveLp_norm_sq]
  simp_rw [smoothAbs_wave_sq]
  rw [integral_add (f := fun x : RestCfg N (n+1) => (f.wave x)^2) (g := fun _ => ε^2)
    ((f.cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _)]
  simp

theorem smoothAbs_wave_dist (f : RestState N (n+1)) (ε : ℝ) (hε : 0 < ε) :
    dist (waveLp (smoothAbs f ε hε)) (absWave (waveLp f)) ≤ ε := by
  rw [dist_eq_norm]
  have hnorm : ‖waveLp (restConst (N := N) (n := n+1) ε)‖ = ε := by
    have hh := waveLp_norm_sq (restConst (N := N) (n := n+1) ε)
    simp [restConst] at hh
    change ‖waveLp (restConst (N := N) (n := n+1) ε)‖^2 = ε^2 at hh
    nlinarith [norm_nonneg (waveLp (restConst (N := N) (n := n+1) ε))]
  refine le_of_le_of_eq ?_ hnorm
  apply Lp.norm_le_norm_of_ae_le
  have h1 := (coreMap (smoothAbs f ε hε)).coeFn_toLp (p := 2) (𝕜 := ℝ) (restHaar N (n+1))
  have h2 := (coreMap f).coeFn_toLp (p := 2) (𝕜 := ℝ) (restHaar N (n+1))
  have h3 := (coreMap (restConst (N := N) (n := n+1) ε)).coeFn_toLp (p := 2) (𝕜 := ℝ) (restHaar N (n+1))
  filter_upwards [Lp.coeFn_sub (waveLp (smoothAbs f ε hε)) (absWave (waveLp f)),
    absWave_ae (waveLp f),h1,h2,h3] with u ha hb hc hd he
  change _ ≤ ‖waveLp (restConst ε) u‖
  rw [ha,Pi.sub_apply,hb]
  change ‖(ContinuousMap.toLp 2 (restHaar N (n+1)) ℝ (coreMap (smoothAbs f ε hε))) u -
    |(ContinuousMap.toLp 2 (restHaar N (n+1)) ℝ (coreMap f)) u|‖ ≤ _
  rw [hc,hd]
  change abs (Real.sqrt ((f.wave u)^2+ε^2)-abs (f.wave u)) ≤ ‖(ContinuousMap.toLp 2 (restHaar N (n+1)) ℝ (coreMap (restConst ε))) u‖
  rw [he]
  change abs (Real.sqrt ((f.wave u)^2+ε^2)-abs (f.wave u)) ≤ |ε|
  have hsq := Real.sq_sqrt (show 0 ≤ (f.wave u)^2+ε^2 by positivity)
  have hlo : |f.wave u| ≤ Real.sqrt ((f.wave u)^2+ε^2) := by
    have h := Real.sqrt_le_sqrt (show (f.wave u)^2 ≤ (f.wave u)^2+ε^2 by linarith [sq_nonneg ε])
    rwa [Real.sqrt_sq_eq_abs] at h
  have hhi : Real.sqrt ((f.wave u)^2+ε^2) ≤ |f.wave u|+ε := by
    have h : (f.wave u)^2 + ε^2 ≤ (|f.wave u|+ε)^2 := by
      nlinarith [sq_abs (f.wave u),mul_nonneg (abs_nonneg (f.wave u)) hε.le]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [hsq]
    exact h
  rw [abs_of_nonneg (sub_nonneg.mpr hlo),abs_of_pos hε]
  linarith

theorem fullClosedForm_rest_core (M : LocalModel N n r k) (κ J : ℝ) (hJ : 0 ≤ J)
    (f : RestState N (n+1)) :
    fullClosedForm M κ J (coreInclusion f) (coreInclusion f) =
      κ*cfgAxisEnergy f.grad + (∫ x, fullPotential M J x*(f.wave x)^2 ∂restHaar N (n+1)) := by
  obtain ⟨g,rfl⟩ := fullToCore_surjective f
  rw [fullClosedForm_core M κ J hJ, fullEnergy_core M κ J g]

theorem smoothAbs_energy_le (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : RestState N (n+1)) (ε : ℝ) (hε : 0 < ε) :
    fullClosedForm M κ J (coreInclusion (smoothAbs f ε hε)) (coreInclusion (smoothAbs f ε hε)) ≤
      fullClosedForm M κ J (coreInclusion f) (coreInclusion f) +
      ε^2*(∫ x, fullPotential M J x ∂restHaar N (n+1)) := by
  rw [fullClosedForm_rest_core M κ J hJ,fullClosedForm_rest_core M κ J hJ]
  simp_rw [smoothAbs_wave_sq,mul_add]
  rw [integral_add (f := fun x => fullPotential M J x*(f.wave x)^2)
    (g := fun x => fullPotential M J x*ε^2)
    (((fullPotential_cont M J).mul (f.cont.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((fullPotential_cont M J).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),integral_mul_const]
  linarith [mul_le_mul_of_nonneg_left (smoothAbs_axisEnergy f ε hε) hκ]

theorem closedMinimizer_abs (M : LocalModel N n r k) (κ J : ℝ)
    (hκ : 0 < κ) (hJ : 0 ≤ J) (x : closedGraph N (n+1))
    (hx : ‖graphInclusion x‖ = 1) (hE : fullClosedForm M κ J x x = groundEnergy M κ J hκ) :
    ∃ z : closedGraph N (n+1), graphInclusion z = absWave (graphInclusion x) ∧
      ‖graphInclusion z‖ = 1 ∧ fullClosedForm M κ J z z = fullBottom M κ J := by
  let E := groundEnergy M κ J hκ
  let ell := ‖fullShiftResolvent M κ J hκ‖
  have hell : 0 < ell := norm_pos_iff.mpr (fullShiftResolvent_ne_zero M κ J hκ)
  let ε (m : ℕ) : ℝ := ((m+1:ℕ):ℝ)⁻¹
  have hε (m : ℕ) : 0 < ε m := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_inv_nat_succ_punctured.mono_right nhdsWithin_le_nhds
  have hex (m : ℕ) : ∃ f : RestState N (n+1), dist (coreInclusion f) x < ε m := by
    obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp x.property (ε m) (hε m)
    obtain ⟨f,rfl⟩ := hz
    refine ⟨f,?_⟩
    change dist (graphVector f) x.val < ε m
    rw [dist_comm]
    exact hd
  choose f hf using hex
  have hfLim : Tendsto (fun m => coreInclusion (f m)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun m => (hf m).le) hεlim)
  have hwLim : Tendsto (fun m => waveLp (f m)) atTop (𝓝 (graphInclusion x)) :=
    (graphInclusion.continuous.tendsto x).comp hfLim
  let y (m : ℕ) := coreInclusion (smoothAbs (f m) (ε m) (hε m))
  let v := absWave (graphInclusion x)
  have hv : ‖v‖ = 1 := (absWave_norm _).trans hx
  have habsLim : Tendsto (fun m => absWave (waveLp (f m))) atTop (𝓝 v) :=
    (absWave_cont.continuousAt.tendsto).comp hwLim
  have hyWave : Tendsto (fun m => graphInclusion (y m)) atTop (𝓝 v) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have habs := tendsto_iff_dist_tendsto_zero.mp habsLim
    have ht := hεlim.add habs
    rw [add_zero] at ht
    apply squeeze_zero (fun _ => dist_nonneg) _ ht
    intro m
    exact (dist_triangle _ (absWave (waveLp (f m))) _).trans
      (add_le_add_left ((smoothAbs_wave_dist (f m) (ε m) (hε m))) _)
  let w (m : ℕ) := ell⁻¹ • weakSolve graphInclusion (potentialInclusion M J) κ hκ (graphInclusion (y m))
  let z := ell⁻¹ • weakSolve graphInclusion (potentialInclusion M J) κ hκ v
  have hw : Tendsto w atTop (𝓝 z) :=
    (((weakSolve graphInclusion (potentialInclusion M J) κ hκ).continuous.tendsto v).comp hyWave).const_smul _
  let C := ∫ u, fullPotential M J u ∂restHaar N (n+1)
  let upper (m : ℕ) := fullClosedForm M κ J (coreInclusion (f m)) (coreInclusion (f m)) +
    (ε m)^2*C-E*(‖waveLp (f m)‖^2+(ε m)^2)
  have hupperLim : Tendsto upper atTop (𝓝 0) := by
    have hform := ((fullClosedForm_cont M κ J).tendsto x).comp hfLim
    have hmass := hwLim.norm.pow 2
    rw [hx,one_pow] at hmass
    have he := hεlim.pow 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at he
    have hh := (hform.add (he.mul_const C)).sub ((hmass.add he).const_mul E)
    rw [hE,zero_mul,add_zero,add_zero,mul_one] at hh
    change Tendsto upper atTop (𝓝 (E-E)) at hh
    simpa only [sub_self] using hh
  have hdefect (m : ℕ) : κ*‖y m-w m‖^2 ≤ upper m := by
    have h := shiftedBilin_defect graphInclusion (potentialInclusion M J) κ hκ
      (fullShiftResolvent_ne_zero M κ J hκ) (y m)
    change κ*‖y m-w m‖^2 ≤ shiftedBilin (potentialInclusion M J) κ (y m) (y m) -
      ell⁻¹*‖graphInclusion (y m)‖^2 at h
    have hh : shiftedBilin (potentialInclusion M J) κ (y m) (y m) -
      ell⁻¹*‖graphInclusion (y m)‖^2 =
      fullClosedForm M κ J (y m) (y m)-E*‖graphInclusion (y m)‖^2 := by
      rw [fullClosedForm,real_inner_self_eq_norm_sq]
      change _ = _ - (ell⁻¹-κ)*_
      ring
    rw [hh] at h
    refine h.trans ?_
    have he := smoothAbs_energy_le M κ J hκ.le hJ (f m) (ε m) (hε m)
    change fullClosedForm M κ J (y m) (y m) ≤ _ at he
    change fullClosedForm M κ J (y m) (y m)-E*‖waveLp (smoothAbs (f m) (ε m) (hε m))‖^2 ≤ upper m
    rw [smoothAbs_mass]
    exact sub_le_sub_right he _
  have hdist (m : ℕ) : dist (y m) (w m) ≤ Real.sqrt (upper m / κ) := by
    have hh : ‖y m-w m‖^2 ≤ upper m / κ := (le_div_iff₀ hκ).mpr (by rw [mul_comm]; exact hdefect m)
    have h := Real.sqrt_le_sqrt hh
    simpa only [Real.sqrt_sq (norm_nonneg _),dist_eq_norm] using h
  have hdistLim : Tendsto (fun m => dist (y m) (w m)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) hdist
      (by simpa only [zero_div,Real.sqrt_zero,Function.comp_def] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp (hupperLim.div_const κ)))
  have hyLim : Tendsto y atTop (𝓝 z) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht := hdistLim.add (tendsto_iff_dist_tendsto_zero.mp hw)
    rw [add_zero] at ht
    exact squeeze_zero (fun _ => dist_nonneg) (fun m => dist_triangle _ _ _) ht
  have hzi : graphInclusion z = v :=
    tendsto_nhds_unique ((graphInclusion.continuous.tendsto z).comp hyLim) hyWave
  have hzMass : ‖graphInclusion z‖ = 1 := hzi ▸ hv
  have hzEnergy : fullClosedForm M κ J z z = E := by
    apply le_antisymm
    · have hform := ((fullClosedForm_cont M κ J).tendsto z).comp hyLim
      have hupper := (((fullClosedForm_cont M κ J).tendsto x).comp hfLim).add ((hεlim.pow 2).mul_const C)
      rw [hE,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,add_zero] at hupper
      exact le_of_tendsto_of_tendsto' hform hupper
        (fun m => smoothAbs_energy_le M κ J hκ.le hJ (f m) (ε m) (hε m))
    · have h := fullClosedForm_ground_lower M κ J hκ z
      simpa only [hzMass,one_pow,mul_one] using h
  exact ⟨z,hzi,hzMass,hzEnergy.trans (groundEnergy_eq_fullBottom M κ J hκ hJ)⟩

theorem exists_nonnegative_closed_minimizer (M : LocalModel N n r k) (κ J : ℝ)
    (hκ : 0 < κ) (hJ : 0 ≤ J) :
    ∃ x : closedGraph N (n+1), ‖graphInclusion x‖ = 1 ∧
      fullClosedForm M κ J x x = fullBottom M κ J ∧
      (∀ᵐ u ∂restHaar N (n+1), 0 ≤ graphInclusion x u) := by
  obtain ⟨x,hx,hE⟩ := fullClosedForm_minimizer M κ J hκ
  obtain ⟨z,hzi,hzMass,hzEnergy⟩ := closedMinimizer_abs M κ J hκ hJ x hx hE
  refine ⟨z,hzMass,hzEnergy,?_⟩
  rw [hzi]
  filter_upwards [absWave_ae (graphInclusion x)] with u hu
  rw [hu]
  exact abs_nonneg _

theorem closedMinimizer_eigen (M : LocalModel N n r k) (κ J : ℝ)
    (hκ : 0 < κ) (hJ : 0 ≤ J) (x : closedGraph N (n+1)) (hx : ‖graphInclusion x‖=1)
    (hE : fullClosedForm M κ J x x = fullBottom M κ J) :
    ∃ y : (fullHamiltonian M κ J hκ).domain, y.val = graphInclusion x ∧
      fullHamiltonian M κ J hκ y = fullBottom M κ J • y.val := by
  let ell := ‖fullShiftResolvent M κ J hκ‖
  have hell : 0 < ell := norm_pos_iff.mpr (fullShiftResolvent_ne_zero M κ J hκ)
  let z := weakSolve graphInclusion (potentialInclusion M J) κ hκ (graphInclusion x)
  have h := shiftedBilin_defect graphInclusion (potentialInclusion M J) κ hκ
    (fullShiftResolvent_ne_zero M κ J hκ) x
  change κ*‖x-ell⁻¹ • z‖^2 ≤ shiftedBilin (potentialInclusion M J) κ x x - ell⁻¹*‖graphInclusion x‖^2 at h
  have he : shiftedBilin (potentialInclusion M J) κ x x - ell⁻¹*‖graphInclusion x‖^2 = 0 := by
    have hh := groundEnergy_eq_fullBottom M κ J hκ hJ
    change ell⁻¹-κ = fullBottom M κ J at hh
    unfold fullClosedForm at hE
    rw [real_inner_self_eq_norm_sq,hx,one_pow,mul_one] at hE
    rw [hx,one_pow,mul_one]
    linarith
  rw [he] at h
  have hz0 : ‖x-ell⁻¹ • z‖^2 ≤ 0 := by
    have hh := (mul_le_mul_iff_right₀ hκ).mp (h.trans_eq (mul_zero κ).symm)
    exact hh
  have hEq : x = ell⁻¹ • z := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-ell⁻¹ • z)]))
  let v := ell⁻¹ • graphInclusion x
  have hv : fullShiftResolvent M κ J hκ v = graphInclusion x := by
    dsimp [v]
    rw [map_smul]
    change ell⁻¹ • graphInclusion z = graphInclusion x
    rw [← map_smul,← hEq]
  refine ⟨Harg M κ J hκ v,hv,?_⟩
  change inverseShift (fullShiftResolvent M κ J hκ) (fullShiftResolvent_inj M κ J hκ) κ
    (inverseShift_arg _ _ _ v) = fullBottom M κ J • fullShiftResolvent M κ J hκ v
  rw [inverseShift_apply,hv,← groundEnergy_eq_fullBottom M κ J hκ hJ]
  change ell⁻¹ • graphInclusion x - κ • graphInclusion x = (ell⁻¹-κ) • graphInclusion x
  rw [sub_smul]

theorem exists_nonnegative_ground_eigen (M : LocalModel N n r k) (κ J : ℝ)
    (hκ : 0 < κ) (hJ : 0 ≤ J) :
    ∃ y : (fullHamiltonian M κ J hκ).domain, ‖y.val‖=1 ∧
      fullHamiltonian M κ J hκ y = fullBottom M κ J • y.val ∧
      (∀ᵐ u ∂restHaar N (n+1), 0 ≤ y.val u) := by
  obtain ⟨x,hx,hE,hp⟩ := exists_nonnegative_closed_minimizer M κ J hκ hJ
  obtain ⟨y,hy,hEig⟩ := closedMinimizer_eigen M κ J hκ hJ x hx hE
  exact ⟨y,hy ▸ hx,hEig,hy ▸ hp⟩

end SUNRigidity
end YMMassGap
