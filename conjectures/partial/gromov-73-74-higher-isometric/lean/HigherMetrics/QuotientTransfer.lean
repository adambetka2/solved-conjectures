module

public import HigherMetrics.GramReconstruction

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Metric
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric

namespace HigherMetrics

section OmegaLowerBound

variable {n m q : ℕ}

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α]
    (S : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod {α ι : Type*} [TopologicalSpace α]
    (S : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma linearIndependent_iff_gram_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → EuclideanSpace ℝ (Fin q)) :
    LinearIndependent ℝ v ↔
      (Matrix.of fun i j : ι => inner ℝ (v i) (v j)).det ≠ 0 := by
  let G : Matrix ι ι ℝ := Matrix.of fun i j => inner ℝ (v i) (v j)
  constructor
  · intro hli hdet
    obtain ⟨c, hc_ne, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hnorm0 : inner ℝ (∑ i : ι, c i • v i) (∑ j : ι, c j • v j) = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [real_inner_smul_left, inner_sum]
      have hi : ∑ j : ι, inner ℝ (v i) (c j • v j) = 0 := by
        have hrow := congrFun hGc i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hrow
        convert hrow using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_right, mul_comm]
      rw [hi, mul_zero]
    have hsum0 : ∑ i : ι, c i • v i = 0 := inner_self_eq_zero.mp hnorm0
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c hsum0))
  · intro hdet
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have hGc : G.mulVec c = 0 := by
      ext i
      have h0 : inner ℝ (v i) (∑ j : ι, c j • v j) = 0 := by rw [hc, inner_zero_right]
      rw [inner_sum] at h0
      simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, Pi.zero_apply]
      convert h0 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, mul_comm]
    have hmul := congrArg G.adjugate.mulVec hGc
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact congrFun ((smul_eq_zero.mp hmul).resolve_left hdet)

private lemma lift_add_smul {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    {f g : O → ℝ} (hf : Smooth pt f) (hg : Smooth pt g) (τ : ℝ) (x : O) (a : MI n) :
    RealChart.lift pt (fun y => f y + τ * g y) x a =
      RealChart.lift pt f x a + τ * RealChart.lift pt g x a := by
  have hiter : ∀ (l : List (Fin n)) (x : O),
      iterD pt l (fun y => f y + τ * g y) x = iterD pt l f x + τ * iterD pt l g x := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons i l ih =>
      intro x
      have hfn : iterD pt l (fun y => f y + τ * g y) = fun y => iterD pt l f y + τ * iterD pt l g y :=
        funext ih
      change partialD pt i (iterD pt l _) x = partialD pt i (iterD pt l f) x + τ * partialD pt i (iterD pt l g) x
      rw [hfn]
      unfold partialD
      have hfl := (hf.iter hO l x).differentiableAt (by simp)
      have hgl := (hg.iter hO l x).differentiableAt (by simp)
      have hfd := fderiv_fun_add hfl (hgl.const_mul τ)
      rw [hfd, fderiv_const_mul hgl]
      rfl
  exact hiter (word_exists a).choose x

private lemma chartOscFree_eventually_add_smul {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    {X U : Fin q → O → ℝ} (hX : ∀ r, Smooth pt (X r)) (hU : ∀ r, Smooth pt (U r))
    (k : ℕ) (x : O) (hfree : ChartOscFree pt k X x) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ChartOscFree pt k (fun r y => X r y + τ * U r y) x := by
  let G (τ : ℝ) : Matrix (OscIndex n k) (OscIndex n k) ℝ :=
    Matrix.of fun i j =>
      inner ℝ (chartLiftVec pt (fun r y => X r y + τ * U r y) x (miOfTuple (repT i.2)))
        (chartLiftVec pt (fun r y => X r y + τ * U r y) x (miOfTuple (repT j.2)))
  have hcont_entry (i j : OscIndex n k) : Continuous (fun τ : ℝ => G τ i j) := by
    have heq : (fun τ : ℝ => G τ i j) = fun τ =>
        ∑ r : Fin q,
          (RealChart.lift pt (X r) x (miOfTuple (repT i.2)) +
            τ * RealChart.lift pt (U r) x (miOfTuple (repT i.2))) *
          (RealChart.lift pt (X r) x (miOfTuple (repT j.2)) +
            τ * RealChart.lift pt (U r) x (miOfTuple (repT j.2))) := by
      funext τ
      simp only [G, Matrix.of_apply, chartLiftVec, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [lift_add_smul hO pt (hX r) (hU r), lift_add_smul hO pt (hX r) (hU r), mul_comm]
    rw [heq]
    fun_prop
  have hcont_det : Continuous (fun τ : ℝ => (G τ).det) := by
    have : (fun τ : ℝ => (G τ).det) =
        fun τ => ∑ σ : Equiv.Perm (OscIndex n k), (Equiv.Perm.sign σ : ℝ) * ∏ i, G τ (σ i) i := by
      funext τ; simp [Matrix.det_apply']
    rw [this]
    refine continuous_sum _ _ fun σ _ => continuous_const.mul (continuous_prod _ _ fun i _ => hcont_entry _ _)
  have h0 : (G 0).det ≠ 0 := by
    have hG0 : G 0 = Matrix.of fun i j =>
        inner ℝ (chartLiftVec pt X x (miOfTuple (repT i.2)))
          (chartLiftVec pt X x (miOfTuple (repT j.2))) := by
      ext i j; simp [G, chartLiftVec]
    rw [hG0]
    exact (linearIndependent_iff_gram_det_ne_zero _).mp hfree
  filter_upwards [hcont_det.continuousAt.eventually_ne h0] with τ hτ
  exact (linearIndependent_iff_gram_det_ne_zero _).mpr hτ

private lemma smooth_psiMChart {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    {X : Fin q → O → ℝ} (hX : ∀ r, Smooth pt (X r)) (s : SlotM n m) :
    Smooth pt (fun y => psiMChart pt m X y s) := fun y =>
  contDiffAt_const.mul (ContDiffAt.sum fun _ _ => ContDiffAt.sum fun r _ =>
    ((lift_regular (hX r) hO).good _ y).mul ((lift_regular (hX r) hO).good _ y))

private lemma smooth_linPsiMChart {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    {X U : Fin q → O → ℝ} (hX : ∀ r, Smooth pt (X r)) (hU : ∀ r, Smooth pt (U r)) (s : SlotM n m) :
    Smooth pt (fun y => linPsiMChart pt m X U y s) := fun y =>
  contDiffAt_const.mul (ContDiffAt.sum fun _ _ => ContDiffAt.sum fun r _ =>
    (((lift_regular (hX r) hO).good _ y).mul ((lift_regular (hU r) hO).good _ y)).add
    (((lift_regular (hU r) hO).good _ y).mul ((lift_regular (hX r) hO).good _ y)))

private lemma hasDerivAt_lift_psiMChart {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    {X U : Fin q → O → ℝ} (hX : ∀ r, Smooth pt (X r)) (hU : ∀ r, Smooth pt (U r))
    (x : O) (s : SlotM n m) (c : MI n) :
    HasDerivAt
      (fun τ : ℝ => RealChart.lift pt (fun y => psiMChart pt m (fun r w => X r w + τ * U r w) y s) x c)
      (RealChart.lift pt (fun y => linPsiMChart pt m X U y s) x c) 0 := by
  have hquad (τ : ℝ) :
      (fun y : O => psiMChart pt m (fun r w => X r w + τ * U r w) y s) =
      fun y => psiMChart pt m X y s + τ * linPsiMChart pt m X U y s + τ ^ 2 * psiMChart pt m U y s := by
    funext y
    unfold psiMChart linPsiMChart
    have hterm (σ : Equiv.Perm (Fin (2 * (s.1.1 + 1)))) (r : Fin q) :
        RealChart.lift pt (fun w => X r w + τ * U r w) y (miOfTuple (leftHalf s.2 σ)) *
          RealChart.lift pt (fun w => X r w + τ * U r w) y (miOfTuple (rightHalf s.2 σ)) =
        RealChart.lift pt (X r) y (miOfTuple (leftHalf s.2 σ)) *
          RealChart.lift pt (X r) y (miOfTuple (rightHalf s.2 σ)) +
        τ * (RealChart.lift pt (X r) y (miOfTuple (leftHalf s.2 σ)) *
              RealChart.lift pt (U r) y (miOfTuple (rightHalf s.2 σ)) +
             RealChart.lift pt (U r) y (miOfTuple (leftHalf s.2 σ)) *
              RealChart.lift pt (X r) y (miOfTuple (rightHalf s.2 σ))) +
        τ ^ 2 * (RealChart.lift pt (U r) y (miOfTuple (leftHalf s.2 σ)) *
          RealChart.lift pt (U r) y (miOfTuple (rightHalf s.2 σ))) := by
      rw [lift_add_smul hO pt (hX r) (hU r), lift_add_smul hO pt (hX r) (hU r)]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  have hpoly :
      (fun τ : ℝ => RealChart.lift pt (fun y => psiMChart pt m (fun r w => X r w + τ * U r w) y s) x c) =
      fun τ => RealChart.lift pt (fun y => psiMChart pt m X y s) x c +
        τ * RealChart.lift pt (fun y => linPsiMChart pt m X U y s) x c +
        τ ^ 2 * RealChart.lift pt (fun y => psiMChart pt m U y s) x c := by
    funext τ
    rw [hquad τ]
    have h1 := smooth_psiMChart hO pt hX s
    have h2 := smooth_linPsiMChart hO pt hX hU s
    have h3 := smooth_psiMChart hO pt hU s
    have h12 : Smooth pt (fun y => psiMChart pt m X y s + τ * linPsiMChart pt m X U y s) :=
      fun y => (h1 y).add (contDiffAt_const.mul (h2 y))
    rw [lift_add_smul hO pt h12 h3 (τ ^ 2) x c, lift_add_smul hO pt h1 h2 τ x c]
  rw [hpoly]
  have hd1 := (hasDerivAt_const (0 : ℝ) (RealChart.lift pt (fun y => psiMChart pt m X y s) x c)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (RealChart.lift pt (fun y => linPsiMChart pt m X U y s) x c))
  have hd2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (RealChart.lift pt (fun y => psiMChart pt m U y s) x c))
  convert hd1.add hd2 using 1
  · funext τ; rfl
  · simp

theorem omegaM_no_right_inverse_le_threshold : TargetOmegaMLowerBound := by
  intro n m q hn hm hq O hO pt X hX hfree
  rintro ⟨R, hinv⟩
  have hne : Nonempty (SlotM n m) := ⟨⟨⟨0, hm⟩, symOfTuple fun _ => ⟨0, hn⟩⟩⟩
  have : Nonempty O := ⟨pt⟩
  let G : O → SlotM n m → MI n → ℝ := fun y s c =>
    RealChart.lift pt (fun w => psiMChart pt m X w s) y c
  have hG : ∀ s c, Smooth pt (fun y => G y s c) := fun s c =>
    (lift_regular (smooth_psiMChart hO pt hX s) hO).good c
  have hgood (s : SlotM n m) (y : O) : (omegaCorr m s).Good (G y) :=
    (omegaCorr_chart hn hO pt hX y (hfree y) s).1
  let M_rows (s : SlotM n m) : Formula (calculus pt) (SlotM n m) :=
    .add (.term s 0 (lift pt (fun _ => 1))
        (lift_regular (show Smooth pt (fun _ => (1 : ℝ)) from fun _ => contDiffAt_const) hO))
      (PsiFormula.scaleFormula hO pt (fun _ => -1)
        (show Smooth pt (fun _ => (-1 : ℝ)) from fun _ => contDiffAt_const)
        (PsiFormula.linFormula hO pt G hG (omegaCorr m s) (hgood s)))
  have hM_bound (s : SlotM n m) : (M_rows s).bound ≤ 2 * m := by
    refine max_le ?_ ?_
    · change deg (0 : MI n) ≤ 2 * m
      have h0 : deg (0 : MI n) = 0 := Finset.sum_const_zero
      omega
    · change (PsiFormula.scaleFormula hO pt (fun _ => -1) _ _).bound ≤ 2 * m
      rw [PsiFormula.scaleFormula_bound]
      exact PsiFormula.linFormula_bound hO pt G hG (omegaCorr m s) (hgood s)
        (PsiFormula.uses_mono (omegaCorr_uses hn s) fun _ _ h => h.2)
  have hM_lin (U : Fin q → O → ℝ) (hU : ∀ r, Smooth pt (U r)) (x : O) (s : SlotM n m) :
      (M_rows s).value x (liftAll pt (fun s' y => linPsiMChart pt m X U y s') x) =
        linOmegaMChart pt m X U x s := by
    let Xτ (τ : ℝ) : Fin q → O → ℝ := fun r y => X r y + τ * U r y
    have hXτ (τ : ℝ) (r : Fin q) : Smooth pt (Xτ τ r) :=
      fun y => (hX r y).add (contDiffAt_const.mul (hU r y))
    let Gτ (τ : ℝ) : SlotM n m → MI n → ℝ := fun s' c =>
      RealChart.lift pt (fun y => psiMChart pt m (Xτ τ) y s') x c
    have hGτ0 : Gτ 0 = G x := by
      funext s' c
      have h0 : Xτ 0 = X := by funext r y; simp [Xτ]
      simp [Gτ, G, h0]
    have hGτ_deriv (s' : SlotM n m) (c : MI n) :
        HasDerivAt (fun τ => Gτ τ s' c) (liftAll pt (fun s'' y => linPsiMChart pt m X U y s'') x s' c) 0 :=
      hasDerivAt_lift_psiMChart hO pt hX hU x s' c
    have hd_corr := PsiFormula.linFormula_hasDerivAt hO pt G hG (omegaCorr m s) (hgood s)
      x Gτ (liftAll pt (fun s'' y => linPsiMChart pt m X U y s'') x) hGτ0 hGτ_deriv
    have hd_psi : HasDerivAt (fun τ => psiMChart pt m (Xτ τ) x s) (linPsiMChart pt m X U x s) 0 := by
      have h := hasDerivAt_lift_psiMChart hO pt hX hU x s 0
      have h1 : (fun τ => RealChart.lift pt (fun y => psiMChart pt m (Xτ τ) y s) x 0) =
          fun τ => psiMChart pt m (Xτ τ) x s :=
        funext fun τ => lift_zero (smooth_psiMChart hO pt (hXτ τ) s) hO x
      have h2 : RealChart.lift pt (fun y => linPsiMChart pt m X U y s) x 0 =
          linPsiMChart pt m X U x s := lift_zero (smooth_linPsiMChart hO pt hX hU s) hO x
      rw [h1, h2] at h
      exact h
    have hd_diff := hd_psi.sub hd_corr
    have hev : (fun τ => omegaMChart pt m (Xτ τ) x s) =ᶠ[𝓝 (0 : ℝ)]
        fun τ => psiMChart pt m (Xτ τ) x s - (omegaCorr m s).eval (Gτ τ) := by
      filter_upwards [chartOscFree_eventually_add_smul hO pt hX hU (m - 1) x (hfree x)] with τ hτ
      exact (omegaCorr_chart hn hO pt (hXτ τ) x hτ s).2
    have hd_omega := hd_diff.congr_of_eventuallyEq hev
    rw [linOmegaMChart, hd_omega.deriv]
    have h1 := lift_zero (p := pt) (f := fun _ : O => (1 : ℝ)) (fun _ => contDiffAt_const) hO x
    have h2 := lift_zero (p := pt) (f := fun y => linPsiMChart pt m X U y s)
      (smooth_linPsiMChart hO pt hX hU s) hO x
    change lift pt (fun _ => (1 : ℝ)) x 0 * lift pt (fun y => linPsiMChart pt m X U y s) x 0 +
      (PsiFormula.scaleFormula hO pt (fun _ => -1) _ _).value x
        (liftAll pt (fun s' y => linPsiMChart pt m X U y s') x) = _
    rw [h1, h2, PsiFormula.scaleFormula_value]
    ring
  let E := frame hO pt
  let D_psi : Op n O (Fin q) (SlotM n m) ℝ := Formula.system (psiMFormulaRow hO pt X hX)
  let M_op : Op n O (SlotM n m) (SlotM n m) ℝ := Formula.system M_rows
  let D_omega : Op n O (Fin q) (SlotM n m) ℝ := fun x => (M_op x).comp (D_psi x)
  let Rf : Fin q → Formula (calculus pt) (SlotM n m) := fun r => translateTerms hO (R r)
  let Rop : Op n O (SlotM n m) (Fin q) ℝ := Formula.system Rf
  have hD_psi : Prolonged (calculus pt) D_psi := Formula.system_prolonged E _
  have hM_op : Prolonged (calculus pt) M_op := Formula.system_prolonged E M_rows
  have hD_omega : Prolonged (calculus pt) D_omega := hM_op.comp hD_psi
  have hRop : Prolonged (calculus pt) Rop := Formula.system_prolonged E Rf
  have hloss_psi : Loss D_psi m := fun x z s a hz =>
    (psiMFormulaRow hO pt X hX s).finite x z a fun r c hc =>
      hz r c fun i => (hc i).trans (Nat.add_le_add_left (psiMFormulaRow_bound hO pt X hX s) _)
  have hloss_M : Loss M_op (2 * m) := fun x z s a hz =>
    (M_rows s).finite x z a fun s' c hc =>
      hz s' c fun i => (hc i).trans (Nat.add_le_add_left (hM_bound s) _)
  have hloss : Loss D_omega (2 * m + m) := fun x z s a hz =>
    hloss_M x (D_psi x z) s a fun s' c hc =>
      hloss_psi x z s' c fun r b hb =>
        hz r b fun i => (hb i).trans (by have := hc i; omega)
  have htrans : ∀ x r, D_omega x (spike r 0) = 0 := by
    intro x r
    have hpsi0 : D_psi x (spike r 0) = 0 :=
      (hD_psi.holonomic (holonomic_const_spike r)).zero (fun y s => by
        change (psiMFormulaRow hO pt X hX s).act y (spike r 0) 0 = 0
        rw [Formula.act_value]
        exact psiMFormulaRow_const hO pt X hX s y r) x
    change M_op x (D_psi x (spike r 0)) = 0
    rw [hpsi0, map_zero]
  have hP := (hD_omega.comp hRop).complement
  have heq : ∀ x y, D_omega x (Rop x y) = y := by
    have hzero := zero_on_tests E hP (by
      intro z hz x s
      change z x s 0 - D_omega x (Rop x (z x)) s 0 = 0
      have hholR : Holonomic (calculus pt) (fun y => Rop y (z y)) := hRop.holonomic hz
      let h : SlotM n m → O → ℝ := fun s' y => z y s' 0
      have hh : ∀ s', Smooth pt (h s') := fun s' => hz.regular s' 0
      have hvalR (y : O) (r : Fin q) : Rop y (z y) r 0 = evalRow pt (R r) h y := by
        change (Rf r).act y (z y) 0 = _
        rw [Formula.act_value]
        exact translateTerms_eval hO (R r) hz y
      let U : Fin q → O → ℝ := fun r => evalRow pt (R r) h
      have hU : ∀ r, Smooth pt (U r) := fun r => by
        have : U r = fun y => Rop y (z y) r 0 := funext fun y => (hvalR y r).symm
        rw [this]; exact hholR.regular r 0
      have hjetR (y : O) : Rop y (z y) = liftAll pt U y := by
        have hholL := lift_holonomic hO hU
        have hdiff : Holonomic (calculus pt) (fun w => Rop w (z w) - liftAll pt U w) :=
          ⟨fun r a => (calculus pt).sub_good _ _ (hholR.regular r a) (hholL.regular r a),
           fun i r a w => by
             change (calculus pt).d i ((fun v => Rop v (z v) r a) - (fun v => liftAll pt U v r a)) w = _
             rw [(calculus pt).d_sub i _ _ (hholR.regular r a) (hholL.regular r a), Pi.sub_apply,
               hholR.deriv i r a w, hholL.deriv i r a w]; rfl⟩
        exact sub_eq_zero.mp (hdiff.zero (fun w r => by
          change Rop w (z w) r 0 - lift pt (U r) w 0 = 0
          rw [lift_zero (hU r) hO, hvalR w r, sub_self]) y)
      let W : SlotM n m → O → ℝ := fun s' y => linPsiMChart pt m X U y s'
      have hW : ∀ s', Smooth pt (W s') := fun s' => smooth_linPsiMChart hO pt hX hU s'
      have hholPsi : Holonomic (calculus pt) (fun y => D_psi y (Rop y (z y))) :=
        hD_psi.holonomic hholR
      have hjetPsi (y : O) : D_psi y (Rop y (z y)) = liftAll pt W y := by
        have hholL := lift_holonomic hO hW
        have hdiff : Holonomic (calculus pt) (fun w => D_psi w (Rop w (z w)) - liftAll pt W w) :=
          ⟨fun s' a => (calculus pt).sub_good _ _ (hholPsi.regular s' a) (hholL.regular s' a),
           fun i s' a w => by
             change (calculus pt).d i ((fun v => D_psi v (Rop v (z v)) s' a) - (fun v => liftAll pt W v s' a)) w = _
             rw [(calculus pt).d_sub i _ _ (hholPsi.regular s' a) (hholL.regular s' a), Pi.sub_apply,
               hholPsi.deriv i s' a w, hholL.deriv i s' a w]; rfl⟩
        exact sub_eq_zero.mp (hdiff.zero (fun w s' => by
          change D_psi w (Rop w (z w)) s' 0 - lift pt (W s') w 0 = 0
          rw [lift_zero (hW s') hO]
          change (psiMFormulaRow hO pt X hX s').act w (Rop w (z w)) 0 - W s' w = 0
          rw [Formula.act_value, hjetR w, psiMFormulaRow_value_lift hO pt X hX U s' w, sub_self]) y)
      have hM0 : D_omega x (Rop x (z x)) s 0 = (M_rows s).value x (liftAll pt W x) := by
        change (M_rows s).act x (D_psi x (Rop x (z x))) 0 = _
        rw [Formula.act_value, hjetPsi x]
      rw [hM0, hM_lin U hU x s, hinv h hh x s, sub_self])
    intro x y
    exact (sub_eq_zero.mp (hzero x y)).symm
  have hlt := strict_threshold_order hD_omega hRop hloss heq htrans
  rw [slotM_card, Fintype.card_fin] at hlt
  omega

end OmegaLowerBound

section StageTransfer

variable {n m q : ℕ}

abbrev PsiIdx (n m : ℕ) :=
  {p : SlotM n m × Box n (2 * m + 1) // deg (coord p.2) ≤ 2 * m}

abbrev PsiData (n m : ℕ) := PsiIdx n m → ℝ

def evalBox (v : PsiData n m) (s : SlotM n m) (c : MI n) : ℝ :=
  if h : deg c ≤ 2 * m then
    let box : Box n (2 * m + 1) := fun i =>
      ⟨c i, lt_of_le_of_lt (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        (Nat.lt_succ_of_le h)⟩
    v ⟨(s, box), by
      have hcb : coord box = c := rfl
      rw [hcb]; exact h⟩
  else 0

def recordPsi (m : ℕ) (g : R n → TargetM n m) (x : R n) : PsiData n m :=
  fun p => dMI (coord p.1.2) (fun y => g y p.1.1) x

lemma evalBox_recordPsi (g : R n → TargetM n m) (x : R n) (s : SlotM n m)
    {c : MI n} (hc : deg c ≤ 2 * m) :
    evalBox (recordPsi m g x) s c = dMI c (fun y => g y s) x := by
  unfold evalBox recordPsi
  simp only [hc, ↓reduceDIte]
  rfl

lemma evalBox_add (u v : PsiData n m) (s : SlotM n m) (c : MI n) :
    evalBox (u + v) s c = evalBox u s c + evalBox v s c := by
  unfold evalBox
  split_ifs <;> simp

lemma evalBox_zero (s : SlotM n m) (c : MI n) :
    evalBox (0 : PsiData n m) s c = 0 := by
  unfold evalBox
  split_ifs <;> simp

lemma evalBox_continuous (s : SlotM n m) (c : MI n) :
    Continuous (fun v : PsiData n m => evalBox v s c) := by
  unfold evalBox
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

lemma evalBox_contDiff (s : SlotM n m) (c : MI n) :
    ContDiff ℝ ∞ (fun v : PsiData n m => evalBox v s c) := by
  unfold evalBox
  split_ifs
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PsiIdx n m => ℝ) _).contDiff
  · exact contDiff_const

lemma dMI_add_ev {g₁ g₂ : R n → ℝ} {x : R n} (hg₁ : Reg g₁ x) (hg₂ : Reg g₂ x) (c : MI n) :
    dMI c (g₁ + g₂) x = dMI c g₁ x + dMI c g₂ x :=
  dTuple_add hg₁ hg₂ _

lemma dMI_sub_ev {g₁ g₂ : R n → ℝ} {x : R n} (hg₁ : Reg g₁ x) (hg₂ : Reg g₂ x) (c : MI n) :
    dMI c (g₁ - g₂) x = dMI c g₁ x - dMI c g₂ x :=
  dTuple_sub hg₁ hg₂ _

lemma dMI_zero_fun (c : MI n) (x : R n) : dMI c (0 : R n → ℝ) x = 0 := by
  unfold dMI dTuple
  simp [iteratedFDeriv_zero]

lemma dMI_congr {g₁ g₂ : R n → ℝ} {x : R n} (h : g₁ =ᶠ[𝓝 x] g₂) (c : MI n) :
    dMI c g₁ x = dMI c g₂ x :=
  dTuple_congr h _

lemma reg_dMI {g : R n → ℝ} {x : R n} (hg : Reg g x) (c : MI n) : Reg (dMI c g) x :=
  reg_dTuple hg _

lemma reg_recordPsi {g : R n → TargetM n m} {x : R n} (hg : Reg g x) :
    Reg (recordPsi m g) x :=
  reg_pi fun p => reg_dMI (reg_coord hg p.1.1) (coord p.1.2)

lemma control_recordPsi {k : ℕ} {g : R n → TargetM n m} {x : R n} {B : ℝ}
    (hg : Reg g x) (hB : Control (k + 2 * m) g x B) :
    Control k (recordPsi m g) x B := by
  refine control_pi (reg_recordPsi hg) hB.nonneg fun p => ?_
  have hlen : (word_exists (coord p.1.2)).choose.length ≤ 2 * m := by
    rw [length_word_exists]; exact p.2
  have hmono : Control (k + (word_exists (coord p.1.2)).choose.length) g x B :=
    hB.mono (by omega) le_rfl
  exact control_dTuple (reg_coord hg p.1.1) (control_coord hg hmono p.1.1) _

lemma recordPsi_sub_ev {g₁ g₂ : R n → TargetM n m} {x : R n} (hg₁ : Reg g₁ x) (hg₂ : Reg g₂ x) :
    recordPsi m g₁ - recordPsi m g₂ =ᶠ[𝓝 x] recordPsi m (g₁ - g₂) := by
  filter_upwards [eventually_eventually_nhds.mpr hg₁, eventually_eventually_nhds.mpr hg₂] with y h1 h2
  funext p
  exact (dMI_sub_ev (reg_coord h1 p.1.1) (reg_coord h2 p.1.1) (coord p.1.2)).symm

lemma recordPsi_add_at {g₁ g₂ : R n → TargetM n m} {x : R n} (hg₁ : Reg g₁ x) (hg₂ : Reg g₂ x) :
    recordPsi m (g₁ + g₂) x = recordPsi m g₁ x + recordPsi m g₂ x := by
  funext p
  exact dMI_add_ev (reg_coord hg₁ p.1.1) (reg_coord hg₂ p.1.1) (coord p.1.2)

lemma recordPsi_zero (x : R n) : recordPsi m (0 : R n → TargetM n m) x = 0 := by
  funext p; exact dMI_zero_fun (coord p.1.2) x

def stageChange (m : ℕ) (j : Fin m) (p : PsiData n m × PsiData n m) :
    SymSlotP n (2 * (j.1 + 1)) → ℝ :=
  fun t =>
    (omegaCorr m ⟨j, t⟩).eval (evalBox (p.1 + p.2)) -
    (omegaCorr m ⟨j, t⟩).eval (evalBox p.1)

def GoodStage (m : ℕ) (j : Fin m) : Set (PsiData n m × PsiData n m) :=
  {p | ∀ t : SymSlotP n (2 * (j.1 + 1)),
    (omegaCorr m ⟨j, t⟩).Good (evalBox p.1) ∧
    (omegaCorr m ⟨j, t⟩).Good (evalBox (p.1 + p.2))}

lemma goodStage_isOpen (j : Fin m) : IsOpen (GoodStage (n := n) m j) := by
  have h1 (t : SymSlotP n (2 * (j.1 + 1))) :
      IsOpen {p : PsiData n m × PsiData n m | (omegaCorr m ⟨j, t⟩).Good (evalBox p.1)} :=
    PsiFormula.good_isOpen (fun s c => (evalBox_continuous s c).comp continuous_fst) _
  have h2 (t : SymSlotP n (2 * (j.1 + 1))) :
      IsOpen {p : PsiData n m × PsiData n m | (omegaCorr m ⟨j, t⟩).Good (evalBox (p.1 + p.2))} :=
    PsiFormula.good_isOpen
      (fun s c => (evalBox_continuous s c).comp (continuous_fst.add continuous_snd)) _
  have heq : GoodStage (n := n) m j = ⋂ t : SymSlotP n (2 * (j.1 + 1)),
      ({p | (omegaCorr m ⟨j, t⟩).Good (evalBox p.1)} ∩
       {p | (omegaCorr m ⟨j, t⟩).Good (evalBox (p.1 + p.2))}) := by
    ext p; simp [GoodStage]
  rw [heq]
  exact isOpen_iInter_of_finite fun t => (h1 t).inter (h2 t)

lemma stageChange_smooth (j : Fin m) :
    ContDiffOn ℝ ∞ (stageChange (n := n) m j) (GoodStage (n := n) m j) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt (contDiffAt_pi.mpr fun t => ContDiffAt.sub ?_ ?_)
  · exact PsiFormula.eval_contDiffAt
      (fun s c => ((evalBox_contDiff s c).comp (contDiff_fst.add contDiff_snd)).contDiffAt) (hp t).2
  · exact PsiFormula.eval_contDiffAt
      (fun s c => ((evalBox_contDiff s c).comp contDiff_fst).contDiffAt) (hp t).1

lemma stageChange_zero (j : Fin m) (b : PsiData n m) : stageChange m j (b, 0) = 0 := by
  funext t
  simp [stageChange]

def eStage (base pert : R n → TargetM n m) : ℕ → (R n → TargetM n m)
  | 0 => pert
  | k + 1 => fun x s =>
    if s.1.1 = k then
      pert x s + stageChange m s.1 (recordPsi m base x, recordPsi m (eStage base pert k) x) s.2
    else eStage base pert k x s

lemma eStage_eq_below (base pert : R n → TargetM n m) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (x : R n) (s : SlotM n m) (hs : s.1.1 < k₁) :
    eStage base pert k₂ x s = eStage base pert k₁ x s := by
  induction hk with
  | refl => rfl
  | @step k hle ih =>
    have hle' : k₁ ≤ k := hle
    have hne : s.1.1 ≠ k := by omega
    simp only [eStage, hne, ↓reduceIte]
    exact ih

lemma eStage_eq_stage (hn : 0 < n) (base pert : R n → TargetM n m)
    {k : ℕ} (x : R n) (s : SlotM n m) (hsk : s.1.1 < k) :
    eStage base pert k x s =
      pert x s + stageChange m s.1 (recordPsi m base x, recordPsi m (eStage base pert k) x) s.2 := by
  rw [eStage_eq_below base pert (Nat.succ_le_of_lt hsk) x s (Nat.lt_succ_self s.1.1)]
  simp only [eStage, ↓reduceIte]
  congr 1
  unfold stageChange
  congr 1
  refine PsiFormula.uses_congr (omegaCorr_uses hn s) fun slot γ hγ => ?_
  rw [evalBox_add, evalBox_add]
  congr 1
  rw [evalBox_recordPsi _ _ _ hγ.2, evalBox_recordPsi _ _ _ hγ.2]
  have hfun : (fun y => eStage base pert s.1.1 y slot) = fun y => eStage base pert k y slot :=
    funext fun y => (eStage_eq_below base pert (Nat.le_of_lt hsk) y slot hγ.1).symm
  rw [hfun]

lemma eStage_off (K : Set (R n)) (hK : IsClosed K) (base pert : R n → TargetM n m)
    (hoff : Off K pert) (k : ℕ) : Off K (eStage base pert k) := by
  induction k with
  | zero => exact hoff
  | succ k ih =>
    intro x hx
    have hpert0 : pert x = 0 := hoff x hx
    have hev : eStage base pert k =ᶠ[𝓝 x] 0 := ih.near hK hx
    have hrec0 : recordPsi m (eStage base pert k) x = 0 := by
      funext p
      have hcoord : (fun y => eStage base pert k y p.1.1) =ᶠ[𝓝 x] (0 : R n → ℝ) :=
        hev.mono fun y hy => by simp [hy]
      rw [recordPsi, dMI_congr hcoord, dMI_zero_fun]
      rfl
    funext s
    simp only [eStage, hpert0, Pi.zero_apply, zero_add, hrec0, stageChange_zero]
    split_ifs
    · rfl
    · exact congrFun (ih x hx) s

lemma dTuple_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} (I : Fin d → Fin n) (f : R n → F) (z : R n) (x : R n) :
    dTuple I (fun y => f (y + z)) x = dTuple I f (x + z) := by
  unfold dTuple
  rw [iteratedFDeriv_comp_add_right]

lemma eStage_periodic {base pert : R n → TargetM n m}
    (hbase : ∀ x (z : Fin n → ℤ), base (fun i => x i + (z i : ℝ)) = base x)
    (hpert : ∀ x (z : Fin n → ℤ), pert (fun i => x i + (z i : ℝ)) = pert x)
    (k : ℕ) (x : R n) (z : Fin n → ℤ) :
    eStage base pert k (fun i => x i + (z i : ℝ)) = eStage base pert k x := by
  induction k generalizing x z with
  | zero => exact hpert x z
  | succ k ih =>
    have hrec_per (g : R n → TargetM n m)
        (hg : ∀ y (w : Fin n → ℤ), g (fun i => y i + (w i : ℝ)) = g y) :
        recordPsi m g (fun i => x i + (z i : ℝ)) = recordPsi m g x := by
      funext p
      let sh : R n := fun i => (z i : ℝ)
      have hfn : (fun y => g (y + sh) p.1.1) = fun y => g y p.1.1 :=
        funext fun y => congrFun (hg y z) p.1.1
      have h1 := dTuple_translate (word_exists (coord p.1.2)).choose.get (fun y => g y p.1.1) sh x
      rw [hfn] at h1
      exact h1.symm
    funext s
    simp only [eStage, hpert x z, hrec_per base hbase, hrec_per (eStage base pert k) (fun y w => ih y w)]
    split_ifs
    · rfl
    · exact congrFun (ih x z) s

lemma dTuple_control_diff_psiM {k : ℕ} {Y : R n → R q} {L : Set (R n)}
    (hY : ContDiff ℝ ∞ Y) (hL : IsCompact L) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X : R n → R q}, ∀ x ∈ L, Reg X x →
      Control (k + m) (X - Y) x δ →
      Control k (PsiM m X - PsiM m Y) x ε := by
  let B_fun : R n → ℝ := fun x => ‖jet (k + m) Y x‖
  have hcont : ContinuousOn B_fun L := fun x _ =>
    (jet_smooth hY.contDiffAt (k + m)).continuousAt.norm.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := hL.exists_bound_of_continuousOn hcont
  let B : ℝ := max 1 B₀
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBY (x : R n) (hx : x ∈ L) : Control (k + m) Y x B :=
    (control_iff.mpr ((le_abs_self _).trans (hB₀ x hx))).mono le_rfl (le_max_right _ _)
  let C : ℝ := (q : ℝ) * (2 * (2 ^ k * B) + 2 ^ k) + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min 1 (ε / C)
  refine ⟨δ, lt_min zero_lt_one (div_pos hε hC_pos), fun {X} x hx hX hXY => ?_⟩
  have hYr : Reg Y x := Reg.of_global hY
  have heq : PsiM m X - PsiM m Y =ᶠ[𝓝 x] linPsiM m Y (X - Y) + PsiM m (X - Y) := by
    filter_upwards [eventually_eventually_nhds.mpr hX, eventually_eventually_nhds.mpr hYr] with y hXy hYy
    have hq := psiM_exact_quadratic_at (m := m) hYy (Reg.sub hXy hYy)
    have hadd : Y + (X - Y) = X := add_sub_cancel Y X
    rw [hadd] at hq
    change PsiM m X y - PsiM m Y y = linPsiM m Y (X - Y) y + PsiM m (X - Y) y
    rw [hq]
    abel
  have h1 := control_linPsiM hYr (hX.sub hYr) (hBY x hx) hXY
  have h2 := control_psiM (hX.sub hYr) hXY
  have hsum := h1.add h2 (reg_linPsiM hYr (hX.sub hYr)).atPt (reg_psiM (hX.sub hYr)).atPt
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ0 : 0 ≤ δ := le_of_lt (lt_min zero_lt_one (div_pos hε hC_pos))
  have hle : (q : ℝ) * (2 * (2 ^ k * B * δ)) + (q : ℝ) * (2 ^ k * δ * δ) ≤ ε := by
    have hsq : δ * δ ≤ δ := by nlinarith
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have hbound : (q : ℝ) * (2 * (2 ^ k * B * δ)) + (q : ℝ) * (2 ^ k * δ * δ) ≤ C * δ := by
      dsimp only [C]
      nlinarith [mul_nonneg hq0 h2k]
    have hCδ : C * δ ≤ ε := by
      calc C * δ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    exact hbound.trans hCδ
  intro a ha
  rw [(heq.iteratedFDeriv ℝ a).eq_of_nhds]
  exact (hsum a ha).trans hle

lemma eStage_compact_step (hn : 0 < n) {Y : R n → R q} {L : Set (R n)}
    (hY : ContDiff ℝ ∞ Y) (hL : IsCompact L) (hfree : ∀ x ∈ L, OsculatingFree (m - 1) Y x)
    (k : ℕ) (hk : k ≤ m) (s_out : ℕ) (ε_out : ℝ) (hε : 0 < ε_out) :
    ∃ (s_in : ℕ) (δ_in : ℝ), 0 < δ_in ∧
      ∀ {X : R n → R q} {pert : R n → TargetM n m},
        (∀ x ∈ L, Reg X x) → (∀ x ∈ L, Control s_in (X - Y) x δ_in) →
        (∀ x ∈ L, Reg pert x) → (∀ x ∈ L, Control s_in pert x δ_in) →
        (∀ x ∈ L, Reg (eStage (PsiM m X) pert k) x) ∧
        (∀ x ∈ L, Control s_out (eStage (PsiM m X) pert k) x ε_out) := by
  induction k generalizing s_out ε_out with
  | zero =>
    exact ⟨s_out, ε_out, hε, fun _ _ hpr hp => ⟨hpr, hp⟩⟩
  | succ k ih =>
    have hkm : k < m := hk
    let j : Fin m := ⟨k, hkm⟩
    let w₀ : R n → PsiData n m × PsiData n m := fun x => (recordPsi m (PsiM m Y) x, 0)
    have hw₀_reg (x : R n) (_ : x ∈ L) : Reg w₀ x :=
      reg_prodMk (reg_recordPsi (reg_psiM (Reg.of_global hY)))
        (Eventually.of_forall fun _ => contDiffAt_const)
    have hw₀_good (x : R n) (hx : x ∈ L) : w₀ x ∈ GoodStage m j := by
      intro t
      have hgood := (omegaCorr_euclid hn (Reg.of_global hY) (hfree x hx) ⟨j, t⟩).1
      have hev : (omegaCorr m ⟨j, t⟩).Good (evalBox (recordPsi m (PsiM m Y) x)) := by
        refine (PsiFormula.uses_good_congr (omegaCorr_uses hn ⟨j, t⟩) ?_).mpr hgood
        intro slot γ hγ
        exact evalBox_recordPsi (PsiM m Y) x slot hγ.2
      exact ⟨hev, by simpa [w₀] using hev⟩
    obtain ⟨δ_comp, hδc, hcomp⟩ := control_comp (w₀ := w₀) (goodStage_isOpen j)
      (stageChange_smooth j) hL hw₀_reg hw₀_good s_out (half_pos hε)
    obtain ⟨δ_psi, hδp, hpsi_diff⟩ := dTuple_control_diff_psiM (m := m) (k := s_out + 2 * m)
      hY hL δ_comp hδc
    obtain ⟨s_prev, δ_prev, hδpr, hprev⟩ := ih (by omega) (s_out + 2 * m) (min (ε_out / 2) δ_comp)
      (lt_min (half_pos hε) hδc)
    let s_in := max s_prev (s_out + 2 * m + m)
    let δ_in := min (min δ_prev δ_psi) (ε_out / 2)
    have hδ_in : 0 < δ_in := lt_min (lt_min hδpr hδp) (half_pos hε)
    refine ⟨s_in, δ_in, hδ_in, fun {X pert} hX hXY hpr hp => ?_⟩
    obtain ⟨he_reg, he_ctrl⟩ := hprev hX
      (fun x hx => (hXY x hx).mono (le_max_left _ _) ((min_le_left _ _).trans (min_le_left _ _)))
      hpr
      (fun x hx => (hp x hx).mono (le_max_left _ _) ((min_le_left _ _).trans (min_le_left _ _)))
    let w : R n → PsiData n m × PsiData n m := fun x =>
      (recordPsi m (PsiM m X) x, recordPsi m (eStage (PsiM m X) pert k) x)
    have hw_prop (x : R n) (hx : x ∈ L) :
        w x ∈ GoodStage m j ∧ Control s_out (stageChange m j ∘ w - stageChange m j ∘ w₀) x (ε_out / 2) := by
      have hw_reg : Reg w x :=
        reg_prodMk (reg_recordPsi (reg_psiM (hX x hx))) (reg_recordPsi (he_reg x hx))
      have h1 : Control (s_out + 2 * m) (PsiM m X - PsiM m Y) x δ_comp :=
        hpsi_diff x hx (hX x hx)
          ((hXY x hx).mono (le_max_right _ _) ((min_le_left _ _).trans (min_le_right _ _)))
      have hrec1 : Control s_out (recordPsi m (PsiM m X) - recordPsi m (PsiM m Y)) x δ_comp := by
        have hev := recordPsi_sub_ev (m := m) (reg_psiM (hX x hx)) (reg_psiM (Reg.of_global hY))
        have hc := control_recordPsi ((reg_psiM (hX x hx)).sub (reg_psiM (Reg.of_global hY))) h1
        intro a ha
        rw [(hev.iteratedFDeriv ℝ a).eq_of_nhds]
        exact hc a ha
      have hrec2 : Control s_out (recordPsi m (eStage (PsiM m X) pert k) - 0) x δ_comp := by
        rw [sub_zero]
        exact control_recordPsi (he_reg x hx) ((he_ctrl x hx).mono le_rfl (min_le_right _ _))
      have hw_ctrl : Control s_out (w - w₀) x δ_comp :=
        control_prodMk ((reg_recordPsi (reg_psiM (hX x hx))).sub (reg_recordPsi (reg_psiM (Reg.of_global hY))))
          ((reg_recordPsi (he_reg x hx)).sub (Eventually.of_forall fun _ => contDiffAt_const))
          hrec1 hrec2
      exact hcomp x hx hw_reg hw_ctrl
    have hc_reg (x : R n) (hx : x ∈ L) : Reg (stageChange m j ∘ w) x := by
      have hw_reg : Reg w x :=
        reg_prodMk (reg_recordPsi (reg_psiM (hX x hx))) (reg_recordPsi (he_reg x hx))
      have hopen : ∀ᶠ y in 𝓝 x, w y ∈ GoodStage m j :=
        hw_reg.atPt.continuousAt ((goodStage_isOpen j).mem_nhds (hw_prop x hx).1)
      filter_upwards [hopen, hw_reg] with y hy hwy
      exact ((stageChange_smooth j).contDiffAt ((goodStage_isOpen j).mem_nhds hy)).comp y hwy
    have hc_ctrl (x : R n) (hx : x ∈ L) : Control s_out (stageChange m j ∘ w) x (ε_out / 2) := by
      have h0 : stageChange m j ∘ w₀ = 0 := funext fun y => stageChange_zero j _
      have h := (hw_prop x hx).2
      rwa [h0, sub_zero] at h
    have hreg_next (x : R n) (hx : x ∈ L) : Reg (eStage (PsiM m X) pert (k + 1)) x :=
      reg_pi fun ⟨s1, s2⟩ => by
        by_cases hs : s1.1 = k
        · have hjeq : s1 = j := Fin.ext hs
          subst hjeq
          have hfn : (fun y => eStage (PsiM m X) pert (k + 1) y ⟨j, s2⟩) =
              fun y => pert y ⟨j, s2⟩ + (stageChange m j ∘ w) y s2 := by
            funext y
            simp only [eStage, hs, ↓reduceIte, Function.comp_apply, w]
          rw [hfn]
          exact (reg_coord (hpr x hx) ⟨j, s2⟩).add (reg_coord (hc_reg x hx) s2)
        · have hfn : (fun y => eStage (PsiM m X) pert (k + 1) y ⟨s1, s2⟩) =
              fun y => eStage (PsiM m X) pert k y ⟨s1, s2⟩ := by
            funext y; simp [eStage, hs]
          rw [hfn]
          exact reg_coord (he_reg x hx) ⟨s1, s2⟩
    refine ⟨hreg_next, fun x hx => control_pi (hreg_next x hx) hε.le fun ⟨s1, s2⟩ => ?_⟩
    by_cases hs : s1.1 = k
    · have hjeq : s1 = j := Fin.ext hs
      subst hjeq
      have hfn : (fun y => eStage (PsiM m X) pert (k + 1) y ⟨j, s2⟩) =
          fun y => pert y ⟨j, s2⟩ + (stageChange m j ∘ w) y s2 := by
        funext y; simp only [eStage, hs, ↓reduceIte, Function.comp_apply, w]
      rw [hfn]
      have h1 : Control s_out (fun y => pert y ⟨j, s2⟩) x (ε_out / 2) :=
        control_coord (hpr x hx)
          ((hp x hx).mono (le_trans (by omega : s_out ≤ s_out + 2 * m + m) (le_max_right _ _))
            (min_le_right _ _)) ⟨j, s2⟩
      have h2 : Control s_out (fun y => (stageChange m j ∘ w) y s2) x (ε_out / 2) :=
        control_coord (hc_reg x hx) (hc_ctrl x hx) s2
      exact (h1.add h2 (reg_coord (hpr x hx) ⟨j, s2⟩).atPt (reg_coord (hc_reg x hx) s2).atPt).mono
        le_rfl (by linarith)
    · have hfn : (fun y => eStage (PsiM m X) pert (k + 1) y ⟨s1, s2⟩) =
          fun y => eStage (PsiM m X) pert k y ⟨s1, s2⟩ := by
        funext y; simp [eStage, hs]
      rw [hfn]
      exact control_coord (he_reg x hx)
        ((he_ctrl x hx).mono (by omega) ((min_le_left _ _).trans (by linarith))) ⟨s1, s2⟩

lemma osculatingFree_stable_compact {Y : R n → R q} {L : Set (R n)}
    (hY : ContDiff ℝ ∞ Y) (hL : IsCompact L) (k : ℕ)
    (hfree : ∀ x ∈ L, OsculatingFree k Y x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {Z : R n → R q}, ∀ x ∈ L, Reg Z x →
      Control k (Z - Y) x ρ → OsculatingFree k Z x := by
  let D : Set (Tower n k (R q)) :=
    {τ | (Matrix.of fun i j : OscIndex n k =>
      ∑ r : Fin q,
        τ ⟨i.1.1 + 1, Nat.lt_succ_of_le i.1.isLt⟩ (fun a => basisVector (repT i.2 a)) r *
        τ ⟨j.1.1 + 1, Nat.lt_succ_of_le j.1.isLt⟩ (fun a => basisVector (repT j.2 a)) r).det ≠ 0}
  have hD_open : IsOpen D := by
    have hentry (i j : OscIndex n k) : Continuous fun τ : Tower n k (R q) =>
        ∑ r : Fin q,
          τ ⟨i.1.1 + 1, Nat.lt_succ_of_le i.1.isLt⟩ (fun a => basisVector (repT i.2 a)) r *
          τ ⟨j.1.1 + 1, Nat.lt_succ_of_le j.1.isLt⟩ (fun a => basisVector (repT j.2 a)) r := by
      refine continuous_sum _ _ fun r _ => ?_
      have hcomp (idx : OscIndex n k) : Continuous fun τ : Tower n k (R q) =>
          τ ⟨idx.1.1 + 1, Nat.lt_succ_of_le idx.1.isLt⟩ (fun a => basisVector (repT idx.2 a)) r :=
        (continuous_apply r).comp
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (idx.1.1 + 1) => R n) (R q)
            (fun a => basisVector (repT idx.2 a))).continuous.comp (continuous_apply _))
      exact (hcomp i).mul (hcomp j)
    have hdet : Continuous fun τ : Tower n k (R q) =>
        (Matrix.of fun i j : OscIndex n k =>
          ∑ r : Fin q,
            τ ⟨i.1.1 + 1, Nat.lt_succ_of_le i.1.isLt⟩ (fun a => basisVector (repT i.2 a)) r *
            τ ⟨j.1.1 + 1, Nat.lt_succ_of_le j.1.isLt⟩ (fun a => basisVector (repT j.2 a)) r).det := by
      have heq : (fun τ : Tower n k (R q) =>
          (Matrix.of fun i j : OscIndex n k =>
            ∑ r : Fin q,
              τ ⟨i.1.1 + 1, Nat.lt_succ_of_le i.1.isLt⟩ (fun a => basisVector (repT i.2 a)) r *
              τ ⟨j.1.1 + 1, Nat.lt_succ_of_le j.1.isLt⟩ (fun a => basisVector (repT j.2 a)) r).det) =
          fun τ => ∑ σ : Equiv.Perm (OscIndex n k), (Equiv.Perm.sign σ : ℝ) *
            ∏ i, (∑ r : Fin q,
              τ ⟨(σ i).1.1 + 1, Nat.lt_succ_of_le (σ i).1.isLt⟩ (fun a => basisVector (repT (σ i).2 a)) r *
              τ ⟨i.1.1 + 1, Nat.lt_succ_of_le i.1.isLt⟩ (fun a => basisVector (repT i.2 a)) r) := by
        funext τ; simp [Matrix.det_apply']
      rw [heq]
      refine continuous_sum _ _ fun σ _ => continuous_const.mul
        (continuous_prod _ _ fun i _ => hentry _ _)
    exact isOpen_ne_fun hdet continuous_const
  have hmem_iff (Z : R n → R q) (x : R n) : jet k Z x ∈ D ↔ OsculatingFree k Z x := by
    rw [OsculatingFree, linearIndependent_iff_gram_det_ne_zero]
    have hmat : (Matrix.of fun i j : OscIndex n k =>
        ∑ r : Fin q,
          jet k Z x ⟨i.1.1 + 1, Nat.lt_succ_of_le i.1.isLt⟩ (fun a => basisVector (repT i.2 a)) r *
          jet k Z x ⟨j.1.1 + 1, Nat.lt_succ_of_le j.1.isLt⟩ (fun a => basisVector (repT j.2 a)) r) =
        Matrix.of fun i j : OscIndex n k =>
          inner ℝ (dTupleVec (repT i.2) Z x) (dTupleVec (repT j.2) Z x) := by
      ext i j
      simp only [Matrix.of_apply, dTupleVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        star_trivial, jet, dTuple]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    simp only [D, Set.mem_ofPred_eq, hmat]
  have : ProperSpace (Tower n k (R q)) := FiniteDimensional.proper ℝ _
  have himg := hL.image_of_continuousOn (f := jet k Y)
    (fun x _ => (jet_smooth hY.contDiffAt k).continuousAt.continuousWithinAt)
  obtain ⟨ρ, hρ, hthick⟩ := himg.exists_cthickening_subset_open hD_open
    (Set.image_subset_iff.mpr fun x hx => (hmem_iff Y x).mpr (hfree x hx))
  refine ⟨ρ, hρ, fun {Z} x hx hZ hctrl => (hmem_iff Z x).mp ?_⟩
  apply hthick
  refine Metric.closedBall_subset_cthickening (Set.mem_image_of_mem _ hx) ρ (Metric.mem_closedBall.mpr ?_)
  rw [dist_eq_norm, ← jet_sub hZ.atPt hY.contDiffAt]
  exact control_iff.mp hctrl

theorem omegaM_transfer (hn : 0 < n) {Y : R n → R q} {K L : Set (R n)}
    (hY : ContDiff ℝ ∞ Y) (hfree : ∀ x ∈ L, OsculatingFree (m - 1) Y x)
    (hK : IsCompact K) (hL : IsCompact L) (hs : K ⊆ interior L)
    (h : UniformCompactOpen (PsiM (n := n) (q := q) m) (fun _ => True) Y K L) :
    UniformCompactOpen (OmegaM (n := n) (q := q) m) (fun _ => True) Y K L := by
  intro k r hr
  obtain ⟨ρ, hρ, hfree_stab⟩ := osculatingFree_stable_compact hY hL (m - 1) hfree
  obtain ⟨s_psi, ε_psi, hε_psi, H⟩ := h (max k (m - 1)) (min r (ρ / 2)) (lt_min hr (half_pos hρ))
  obtain ⟨s_tr, δ_tr, hδ_tr, Htr⟩ := eStage_compact_step hn hY hL hfree m le_rfl s_psi ε_psi hε_psi
  let s := max (max s_psi s_tr) (m - 1)
  let ε := min (min ε_psi δ_tr) (ρ / 2)
  refine ⟨s, ε, lt_min (lt_min hε_psi hδ_tr) (half_pos hρ), ?_⟩
  intro X e hX hXY hes _ hoff hsm
  have hKL : K ⊆ L := hs.trans interior_subset
  let eTilde := eStage (PsiM m X) e m
  have htr := Htr hX (fun x hx => (hXY x hx).mono (le_trans (le_max_right _ _) (le_max_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)))
    (fun x _ => Reg.of_global hes)
    (fun x _ => (hsm x).mono (le_trans (le_max_right _ _) (le_max_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)))
  have hoff_t : Off K eTilde := eStage_off K hK.isClosed (PsiM m X) e hoff m
  have hsm_t : ContDiff ℝ ∞ eTilde := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ K
    · exact (htr.1 x (hKL hx)).atPt
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff_t.near hK.isClosed hx)
  have hsmall_t : Gromov.Nash.Small s_psi eTilde ε_psi := by
    intro x
    by_cases hx : x ∈ K
    · exact htr.2 x (hKL hx)
    · intro a _
      rw [((hoff_t.near hK.isClosed hx).iteratedFDeriv ℝ a).eq_of_nhds]
      simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact hε_psi.le
  obtain ⟨u, hu, huL, hus, heq⟩ := H (X := X) (e := eTilde) hX
    (fun x hx => (hXY x hx).mono (le_trans (le_max_left _ _) (le_max_left _ _))
      ((min_le_left _ _).trans (min_le_left _ _)))
    hsm_t (fun _ => trivial) hoff_t hsmall_t
  refine ⟨u, hu, huL, hus.mono (le_max_left _ _) (min_le_left _ _), ?_⟩
  funext x s_slot
  by_cases hx : x ∈ L
  · have hXx := hX x hx
    have hXu : Reg (X + u) x := hXx.add (Reg.of_global hu)
    have hfreeX : OsculatingFree (m - 1) X x :=
      hfree_stab x hx hXx ((hXY x hx).mono (le_max_right _ _) ((min_le_right _ _).trans (by linarith)))
    have hfreeXu : OsculatingFree (m - 1) (X + u) x := by
      have hctrl : Control (m - 1) ((X + u) - Y) x ρ := by
        have hsub : (X + u) - Y = (X - Y) + u := by abel
        rw [hsub]
        exact (((hXY x hx).mono (le_max_right _ _) (min_le_right _ _)).add
          ((hus x).mono (le_max_right _ _) (min_le_right _ _))
          (hXx.sub (Reg.of_global hY)).atPt hu.contDiffAt).mono le_rfl (add_halves ρ).le
      exact hfree_stab x hx hXu hctrl
    have hOmX := (omegaCorr_euclid hn hXx hfreeX s_slot).2
    have hOmXu := (omegaCorr_euclid hn hXu hfreeXu s_slot).2
    have hstage := eStage_eq_stage hn (PsiM m X) e x s_slot s_slot.1.isLt
    change eTilde x s_slot = e x s_slot +
      ((omegaCorr m s_slot).eval (evalBox (recordPsi m (PsiM m X) x + recordPsi m eTilde x)) -
       (omegaCorr m s_slot).eval (evalBox (recordPsi m (PsiM m X) x))) at hstage
    have heval1 : (omegaCorr m s_slot).eval (evalBox (recordPsi m (PsiM m X) x)) =
        (omegaCorr m s_slot).eval (fun s' c => dMI c (fun y => PsiM m X y s') x) :=
      PsiFormula.uses_congr (omegaCorr_uses hn s_slot) fun slot γ hγ =>
        evalBox_recordPsi (PsiM m X) x slot hγ.2
    have heval2 : (omegaCorr m s_slot).eval (evalBox (recordPsi m (PsiM m X) x + recordPsi m eTilde x)) =
        (omegaCorr m s_slot).eval (fun s' c => dMI c (fun y => PsiM m (X + u) y s') x) := by
      refine PsiFormula.uses_congr (omegaCorr_uses hn s_slot) fun slot γ hγ => ?_
      rw [← recordPsi_add_at (reg_psiM hXx) (Reg.of_global hsm_t),
        evalBox_recordPsi _ x slot hγ.2, ← heq]
    have hpsi_pt : PsiM m (X + u) x s_slot = PsiM m X x s_slot + eTilde x s_slot :=
      congrFun (congrFun heq x) s_slot
    change OmegaM m (X + u) x s_slot = OmegaM m X x s_slot + e x s_slot
    rw [hOmXu, hOmX, hpsi_pt, hstage, heval1, heval2]
    ring
  · have hu0 : u =ᶠ[𝓝 x] 0 := huL.near hL.isClosed hx
    have hXu : X + u =ᶠ[𝓝 x] X := by
      filter_upwards [hu0] with y hy
      change X y + u y = X y; rw [hy]; exact add_zero (X y)
    have hex : e x s_slot = 0 := congrFun (hoff x fun hk => hx (hKL hk)) s_slot
    change OmegaM m (X + u) x s_slot = OmegaM m X x s_slot + e x s_slot
    rw [hex, add_zero]
    have hd_eq {d : ℕ} (I : Fin d → Fin n) : dTupleVec I (X + u) x = dTupleVec I X x := by
      unfold dTupleVec; rw [dTuple_congr hXu I]
    have hosc_eq : osculatingSpace s_slot.1.1 (X + u) x = osculatingSpace s_slot.1.1 X x := by
      unfold osculatingSpace; congr 1; ext w; simp only [Set.mem_range]
      exact exists_congr fun idx => by rw [hd_eq]
    have hp_congr : ∀ {K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin q))},
        K₁ = K₂ → ∀ v, perpSub K₁ v = perpSub K₂ v := by rintro K₁ _ rfl v; rfl
    have hnorm_eq {d : ℕ} (I : Fin d → Fin n) :
        normalDeriv s_slot.1.1 I (X + u) x = normalDeriv s_slot.1.1 I X x := by
      change perpSub (osculatingSpace s_slot.1.1 (X + u) x) (dTupleVec I (X + u) x) =
        perpSub (osculatingSpace s_slot.1.1 X x) (dTupleVec I X x)
      rw [hd_eq, hp_congr hosc_eq]
    unfold OmegaM
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun σ _ => by rw [hnorm_eq, hnorm_eq]

theorem omegaM_all_points_openness : TargetOmegaMAllPointsOpen := by
  intro n m q hn hm hq
  obtain ⟨d, S, U, _, _, hgen, hprops⟩ := psiM_machine_with_free hn hm hq
  refine ⟨U, hgen, fun X hX => ?_⟩
  obtain ⟨hfree, _, _, hopen⟩ := hprops X hX
  refine ⟨hfree, fun K L hK hL hKL => ?_⟩
  exact omegaM_transfer hn (hgen.1 X hX) (fun x _ => osculatingFree_mono (Nat.sub_le m 1) (hfree x))
    hK hL hKL (hopen K L hK hL hKL)

end StageTransfer

end HigherMetrics
end
