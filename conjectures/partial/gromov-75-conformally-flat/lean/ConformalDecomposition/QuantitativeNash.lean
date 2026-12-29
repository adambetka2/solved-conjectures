module

public import ConformalDecomposition.WeightedOp
public import WeightedPullbacks.Positive
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere
open Wave3.Pullbacks

namespace ConformalDecomposition

section ExplicitNash

variable {n a d k m : ℕ} {c : Assignment a d}

def towerConst (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (k j : ℕ) : ℝ :=
  (tower_estimate n F k j).choose

lemma one_le_towerConst (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (k j : ℕ) :
    1 ≤ towerConst n F k j :=
  (tower_estimate n F k j).choose_spec.1

lemma towerConst_apply (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (k j : ℕ)
    {f : R n → F} {x : R n} {B t : ℝ}
    (hf : Reg f x) (ht : 1 ≤ t) (h : Growth k j f x B t) :
    Growth 0 j (jet k f) x (towerConst n F k j * B) t :=
  (tower_estimate n F k j).choose_spec.2 hf ht h

def highConst (n a d k j : ℕ) (C_coeff B : ℝ) : ℝ :=
  ‖ContinuousLinearMap.id ℝ (Lin (Tower n k (Mat n)) (R (a + d)))‖ *
    2 ^ j * ((j.factorial : ℝ) * C_coeff * (towerConst n (R (a + d)) k j * B) ^ j) *
    (towerConst n (Mat n) k j * (B + (d : ℝ) * ((2 ^ (k + j)) ^ 3 * B ^ 4)))

lemma high_explicit (S : GenMachine (sqOp c) k) (P : S.Region) (j : ℕ)
    {C_coeff B : ℝ} (hC : 1 ≤ C_coeff) (hB : 1 ≤ B)
    (hcoeff : ∀ z ∈ P.carrier, Control j S.coeff z C_coeff)
    {X : R n → R (a + d)} {h : R n → Mat n} {x : R n} {t : ℝ}
    (hX : Reg X x) (hp : jet k X x ∈ P.carrier) (hh : Reg h x) (ht : 1 ≤ t)
    (hx : Growth (k + 1) j X x B t) (hr : Growth k j h x B t) :
    Growth 0 j (S.correction X h) x (highConst n a d k j C_coeff B) t := by
  have hD := one_le_towerConst n (R (a + d)) k j
  have ha := S.coeff_reg (P.inside hp)
  have hd := towerConst_apply n (R (a + d)) k j hX ht (hx.mono ht (by omega) (by omega) le_rfl)
  have hf := hd.comp ht (one_le_mul_of_one_le_of_one_le hD hB) (hX.jet_reg k) ha (hcoeff _ hp)
  have hphi := growth_sqPhi (c := c) hX hB ht hx
  have hs := hr.sub hphi hh.atPt ((sqOp c).reg_phi hX).atPt
  have hv := (hh.sub ((sqOp c).reg_phi hX)).jet_reg k
  have hres := hf.bilin (towerConst_apply n (Mat n) k j (hh.sub ((sqOp c).reg_phi hX)) ht hs) ht
    (ha.comp (hX.jet_reg k)) hv (ContinuousLinearMap.id ℝ (Lin (Tower n k (Mat n)) (R (a + d))))
  simpa [highConst, zero_add] using hres

lemma setup_high_explicit {S : GenMachine (sqOp c) k} (Z : GenSetup S m) (j : ℕ)
    {C_coeff B : ℝ} (hC : 1 ≤ C_coeff) (hB : 1 ≤ B)
    (hcoeff : ∀ z ∈ Z.P.carrier, Control j S.coeff z C_coeff)
    {X : R n → R (a + d)} {g₀ : R n → Mat n} {cl : Clock m} {i : ℕ} {u : R n → R (a + d)}
    (I : GenInput Z X g₀) (h : GenStage Z cl i u) (hdata : GenDataBound Z.outer X g₀ (m + 1 + j) B) :
    Gromov.Nash.Small j (S.correction (X + u) g₀)
      (highConst n a d k j C_coeff (B + ceiling n (a + d) (k + 1 + j) Z.D) *
        cl.prev i ^ j) := by
  have hp := ceiling_nn n (a + d) (k + 1 + j) Z.nonneg
  have hB' : 1 ≤ B + ceiling n (a + d) (k + 1 + j) Z.D := hB.trans (le_add_of_nonneg_right hp)
  have hA0 : 0 ≤ highConst n a d k j C_coeff (B + ceiling n (a + d) (k + 1 + j) Z.D) := by
    have hC0 : 0 ≤ C_coeff := zero_le_one.trans hC
    have hD0 : 0 ≤ towerConst n (R (a + d)) k j := zero_le_one.trans (one_le_towerConst _ _ _ _)
    have hE0 : 0 ≤ towerConst n (Mat n) k j := zero_le_one.trans (one_le_towerConst _ _ _ _)
    have hB0 : 0 ≤ B + ceiling n (a + d) (k + 1 + j) Z.D := zero_le_one.trans hB'
    unfold highConst; positivity
  intro x
  have ht := cl.prev_one i
  have ha := Z.hm
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hs := Z.sub i hx
    obtain ⟨hx', hg'⟩ := hdata x hs
    have hu : Growth (k + 1) j X x B (cl.prev i) := (hx'.mono (by omega) le_rfl).growth ht
    have hv := hu.add (history_high_gen h.bounds Z.nonneg ha x j) (I.map x hs).atPt h.smooth.contDiffAt
    have hg : Growth k j g₀ x (B + ceiling n (a + d) (k + 1 + j) Z.D) (cl.prev i) :=
      (hg'.mono (by omega) (le_add_of_nonneg_right hp)).growth ht
    have he := high_explicit S Z.P j hC hB' hcoeff ((I.map x hs).add (Reg.of_global h.smooth))
      (I.guard x hs u h.smooth.contDiffAt (h.small x)) (I.target x hs) ht hv hg
    exact fun l hl => (he l (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hl) hA0)
  · rw [control_iff, jet_zero ((I.vanish h).near (Z.closed i) hx), norm_zero]
    exact mul_nonneg hA0 (pow_nonneg (zero_le_one.trans ht) _)

def explicitClockVal (n a d k m : ℕ) (C_coeff B D δ : ℝ) : ℝ :=
  let j₀ := m + start m
  let A := highConst n a d k j₀ C_coeff (B + ceiling n (a + d) (k + 1 + j₀) D)
  let M_step := (d : ℝ) * (11 * (2 ^ k) ^ 3 * (max (B + δ) 1) ^ 3)
  let L := (Ksmooth n (a + d) m).cost * D
  let C_imp := M_step * (A + L ^ 2)
  let Q := max (max C_imp L) (max (2 ^ start m / δ) (ceiling n (a + d) m D / δ))
  max Q (max 16 (2 ^ start m))

def makeClock (m : ℕ) (Q : ℝ) : Clock m :=
  let T := max Q (max 16 (2 ^ start m))
  let t : ℕ → ℝ := Nat.rec T (fun _ x => Real.sqrt (x ^ 3))
  have hs : 16 ≤ t 0 := (le_max_left _ _).trans (le_max_right _ _)
  have hp : ∀ i, 0 < t i := fun i => by
    induction i with
    | zero => linarith
    | succ i ih => exact Real.sqrt_pos.mpr (pow_pos ih 3)
  ⟨t, hs, (le_max_right _ _).trans (le_max_right _ _), hp,
    fun i => Real.sq_sqrt (pow_nonneg (hp i).le 3)⟩

lemma makeClock_zero (m : ℕ) (Q : ℝ) : (makeClock m Q).t 0 = max Q (max 16 (2 ^ start m)) := rfl

theorem compact_inversion_explicit {S : GenMachine (sqOp c) k} (Z : GenSetup S m)
    {C_coeff : ℝ} (hC : 1 ≤ C_coeff)
    (hcoeff : ∀ z ∈ Z.P.carrier, Control (m + start m) S.coeff z C_coeff)
    {X : R n → R (a + d)} {g₀ : R n → Mat n} (I : GenInput Z X g₀)
    (h0 : Gromov.Nash.Small k (g₀ - sqPhi c X)
      (1 / explicitClockVal n a d k m C_coeff Z.B Z.D Z.δ ^ power m)) :
    ∃ u : R n → R (a + d), ContDiff ℝ ∞ u ∧ Off Z.outer u ∧ Gromov.Nash.Small m u Z.δ ∧
      sqPhi c (X + u) = g₀ := by
  let j₀ := m + start m
  let A := highConst n a d k j₀ C_coeff (Z.B + ceiling n (a + d) (k + 1 + j₀) Z.D)
  have hA0 : 0 ≤ A := by
    have hC0 : 0 ≤ C_coeff := zero_le_one.trans hC
    have hD0 : 0 ≤ towerConst n (R (a + d)) k j₀ := zero_le_one.trans (one_le_towerConst _ _ _ _)
    have hE0 : 0 ≤ towerConst n (Mat n) k j₀ := zero_le_one.trans (one_le_towerConst _ _ _ _)
    have hB0 : 0 ≤ Z.B + ceiling n (a + d) (k + 1 + j₀) Z.D :=
      add_nonneg (zero_le_one.trans Z.large) (ceiling_nn n (a + d) (k + 1 + j₀) Z.nonneg)
    dsimp only [A]; unfold highConst; positivity
  let M_step := (d : ℝ) * (11 * (2 ^ k) ^ 3 * (max (Z.B + Z.δ) 1) ^ 3)
  have hM0 : 0 ≤ M_step := by dsimp only [M_step]; positivity
  let L := (Ksmooth n (a + d) m).cost * Z.D
  have hL0 : 0 ≤ L := mul_nonneg (zero_le_one.trans (Ksmooth n (a + d) m).pos) Z.nonneg
  let C_imp := M_step * (A + L ^ 2)
  let Q := max (max C_imp L) (max (2 ^ start m / Z.δ) (ceiling n (a + d) m Z.D / Z.δ))
  let cl : Clock m := makeClock m Q
  have hQ : Q ≤ cl.t 0 := le_max_left _ _
  obtain ⟨hCL, hC'⟩ := max_le_iff.mp hQ
  obtain ⟨hCimp, hL⟩ := max_le_iff.mp hCL
  obtain ⟨ht, hl⟩ := max_le_iff.mp hC'
  have h0' : Gromov.Nash.Small k (g₀ - sqPhi c X) (1 / cl.t 0 ^ power m) := by
    simpa [cl, makeClock_zero, explicitClockVal, Q, C_imp, M_step, L, A, j₀] using h0
  have good (i : ℕ) : GenStage Z cl i (genPath S cl X g₀ i) ∧
      GenError (sqOp c) cl X g₀ (genPath S cl X g₀ i) k i (power m) := by
    induction i with
    | zero =>
      have h := history_zero (n := n) (q := a + d) cl Z.D
      change GenStage Z cl 0 0 ∧ GenError (sqOp c) cl X g₀ 0 k 0 (power m)
      refine ⟨⟨contDiff_const, fun _ _ => rfl, h, h.low Z.nonneg Z.pos hl⟩, ?_⟩
      rwa [GenError, add_zero]
    | succ i ih =>
      have hn := I.next ih.1 ih.2 ht hl
      have hstep : Gromov.Nash.Small k (g₀ - sqPhi c (X + genStep S cl X g₀ i (genPath S cl X g₀ i)))
          (C_imp / cl.t (i + 1) ^ (power m + 2)) := by
        intro x
        have hs := I.smooth ih.1
        have hc := I.compact ih.1
        have hy := cl.update_low hs hc Z.nonneg (I.low ih.1 ih.2)
        have hv := cl.update_error hs hc hA0
          (setup_high_explicit Z j₀ hC Z.large hcoeff I ih.1 I.bound) (Nat.le_add_right _ _)
        by_cases hx : x ∈ Z.outer
        · have hX := (I.map x hx).add (Reg.of_global ih.1.smooth)
          have he := S.exact_step hX (Z.P.inside (I.guard x hx _ ih.1.smooth.contDiffAt (ih.1.small x)))
            (I.target x hx) (I.valid x hx)
          have ha := ((I.bound x hx).1.mono (show k + 1 ≤ order m by
            have := Z.hm; unfold order; omega) le_rfl).add
            ((ih.1.small x).mono Z.hm le_rfl) (I.map x hx).atPt ih.1.smooth.contDiffAt
          have hC1 : L * cl.t i ^ (m + 1) / cl.t i ^ power m ≤ 1 := clock_step_le_one hL0 hL le_rfl i
          rw [genStep, ← add_assoc]
          have hbd := sqPhi_step_bound hX (Reg.of_global (smooth_reg hs _ _)) (Reg.of_global hs)
            he ha ((hy x).mono Z.hm le_rfl) hC1 ((hv x).mono Z.hm le_rfl)
          refine hbd.mono le_rfl ?_
          have hsq := cl.squared le_rfl i L
          conv_rhs => rw [mul_div_assoc, add_div]
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hM0
        · have he := I.unchanged hn (fun hz => hx (Z.sub _ hz))
          have hz : g₀ - sqPhi c (X + genStep S cl X g₀ i (genPath S cl X g₀ i)) =ᶠ[𝓝 x] 0 :=
            he.mono fun _ hy => sub_eq_zero.mpr hy
          rw [control_iff, jet_zero hz, norm_zero]
          have ht' := cl.pos (i + 1)
          positivity
      exact ⟨hn, hstep.mono le_rfl (cl.reset hCimp i _)⟩
  have R₀ : GenRun Z cl X g₀ := ⟨I, hL, fun i => (good i).1, fun i => (good i).2⟩
  exact ⟨genSolution S cl X g₀, R₀.limit_smooth, R₀.off_outer, R₀.small, R₀.exact⟩

end ExplicitNash

section RationalBounds

lemma iteratedDeriv_inv_eq (m : ℕ) {y : ℝ} (hy : y ≠ 0) :
    iteratedDeriv m (fun t : ℝ => t⁻¹) y = (-1 : ℝ) ^ m * (m.factorial : ℝ) / y ^ (m + 1) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun t : ℝ => t⁻¹) =ᶠ[𝓝 y]
        fun t : ℝ => (-1 : ℝ) ^ m * (m.factorial : ℝ) / t ^ (m + 1) := by
      filter_upwards [isOpen_ne.eventually_mem hy] with t ht
      exact ih ht
    rw [hev.deriv_eq]
    have hderiv : HasDerivAt (fun t : ℝ => ((-1 : ℝ) ^ m * (m.factorial : ℝ)) * (t ^ (m + 1))⁻¹)
        (((-1 : ℝ) ^ m * (m.factorial : ℝ)) * (-(((m + 1 : ℕ) : ℝ) * y ^ m) / (y ^ (m + 1)) ^ 2)) y := by
      have hp : HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * y ^ m) y := by
        simpa using hasDerivAt_pow (m + 1) y
      exact (hp.inv (pow_ne_zero (m + 1) hy)).const_mul _
    have hfun : (fun t : ℝ => (-1 : ℝ) ^ m * (m.factorial : ℝ) / t ^ (m + 1)) =
        fun t : ℝ => ((-1 : ℝ) ^ m * (m.factorial : ℝ)) * (t ^ (m + 1))⁻¹ := by
      funext t; rw [div_eq_mul_inv]
    rw [hfun, hderiv.deriv]
    have hy0 : y ^ m ≠ 0 := pow_ne_zero m hy
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ, pow_succ]
    field_simp [hy, hy0]
    ring

lemma control_inv_real (j : ℕ) {y η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hy : η ≤ |y|) :
    Control j (fun t : ℝ => t⁻¹) y ((j.factorial : ℝ) / η ^ (j + 1)) := by
  intro m hm
  have hy0 : y ≠ 0 := fun h => by rw [h, abs_zero] at hy; linarith
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_inv_eq m hy0]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  have hfac : (m.factorial : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hm
  have hpow : η ^ (j + 1) ≤ |y| ^ (m + 1) := by
    calc
      η ^ (j + 1) ≤ η ^ (m + 1) := pow_le_pow_of_le_one hη.le hη1 (by omega)
      _ ≤ |y| ^ (m + 1) := pow_le_pow_left₀ hη.le hy (m + 1)
  exact div_le_div₀ (by positivity) hfac (pow_pos hη (j + 1)) hpow

lemma control_comp_normed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {u : ℝ → ℝ} {f : E → ℝ} {z : E} {B C : ℝ}
    (hu : Reg u (f z)) (hf : Reg f z)
    (hB : 1 ≤ B) (hC : Control j u (f z) C) (h : Control j f z B) :
    Control j (u ∘ f) z ((j.factorial : ℝ) * C * B ^ j) := by
  obtain ⟨U, huo, hux, hus⟩ := hu.openSet
  obtain ⟨V, hvo, hvx, hvs⟩ := hf.openSet
  obtain ⟨W, hw, hwo, hwx⟩ := _root_.mem_nhds_iff.mp
    (hf.atPt.continuousAt (huo.mem_nhds hux))
  have hs := hvo.inter hwo
  have hx : z ∈ V ∩ W := ⟨hvx, hwx⟩
  have hm : MapsTo f (V ∩ W) U := fun _ h' => hw h'.2
  have hC0 : 0 ≤ C := hC.nonneg
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  intro i hi
  have e := norm_iteratedFDerivWithin_comp_le (n := i) hus (hvs.mono inter_subset_left)
    (by simp) huo.uniqueDiffOn hs.uniqueDiffOn hm hx (C := C) (D := B)
    (fun a ha => by rw [iteratedFDerivWithin_of_isOpen a huo hux]; exact hC a (ha.trans hi))
    (fun a ha ha' => by
      rw [iteratedFDerivWithin_of_isOpen a hs hx]
      exact (h a (ha'.trans hi)).trans (le_self_pow₀ hB (by omega)))
  rw [iteratedFDerivWithin_of_isOpen i hs hx] at e
  refine e.trans ?_
  have hij := Nat.factorial_le hi
  have hBp : B ^ i ≤ B ^ j := pow_le_pow_right₀ hB hi
  gcongr

lemma control_smul_normed {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ} {f : E → ℝ} {g : E → F} {z : E} {B C : ℝ}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (h1 : Control j f z B) (h2 : Control j g z C) :
    Control j (fun w => f w • g w) z (2 ^ j * B * C) := by
  have hB0 : 0 ≤ B := h1.nonneg
  have hC0 : 0 ≤ C := h2.nonneg
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg r) fun v => ?_
    change ‖r • v‖ ≤ ‖r‖ * ‖v‖
    rw [norm_smul]
  intro i hi
  have e := L.norm_iteratedFDeriv_le_of_bilinear hf hg (n := i) (by simp)
  refine e.trans ?_
  calc
    ‖L‖ * ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) *
        ‖iteratedFDeriv ℝ a f z‖ * ‖iteratedFDeriv ℝ (i - a) g z‖
        ≤ 1 * ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * B * C := by
          refine mul_le_mul hL ?_ (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
          refine Finset.sum_le_sum fun a ha => ?_
          have ha' := Finset.mem_range.mp ha
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (h1 a (by omega)) (Nat.cast_nonneg _))
            (h2 (i - a) (by omega)) (norm_nonneg _) (by positivity)
    _ = 2 ^ i * B * C := by
          rw [one_mul]
          have hsum : ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * B * C =
              (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ)) * (B * C) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hsum, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
          ring
    _ ≤ 2 ^ j * B * C := by gcongr; norm_num

lemma rational_coeff_control {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : E → ℝ} {N : E → F} (hD : ContDiff ℝ ∞ D) (hN : ContDiff ℝ ∞ N)
    (p j : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {z : E} {η : ℝ}, z ∈ Metric.closedBall (0 : E) R →
      0 < η → η ≤ 1 → η ≤ |D z| →
      Control j (fun w => (D w ^ p)⁻¹ • N w) z (K / η ^ (p * (j + 1))) := by
  have hK : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hDp : ContDiff ℝ ∞ (fun w : E => D w ^ p) := hD.pow p
  obtain ⟨B₁, hB₁, H₁⟩ := compact_control hK (fun w _ => hDp.contDiffAt) j
  obtain ⟨B₂, hB₂, H₂⟩ := compact_control hK (fun w _ => hN.contDiffAt) j
  let K : ℝ := max 1 (2 ^ j * ((j.factorial : ℝ) * (j.factorial : ℝ) * B₁ ^ j) * B₂)
  refine ⟨K, le_max_left _ _, ?_⟩
  intro z η hz hη hη1 hDz
  have hDp_nz : D z ^ p ≠ 0 := by
    have hDnz : D z ≠ 0 := fun h => by rw [h, abs_zero] at hDz; linarith
    exact pow_ne_zero p hDnz
  have hηp_pos : 0 < η ^ p := pow_pos hη p
  have hηp_le1 : η ^ p ≤ 1 := pow_le_one₀ hη.le hη1
  have hDzp : η ^ p ≤ |D z ^ p| := by
    rw [abs_pow]
    exact pow_le_pow_left₀ hη.le hDz p
  have hinv_u : Reg (fun t : ℝ => t⁻¹) (D z ^ p) := by
    filter_upwards [isOpen_ne.eventually_mem hDp_nz] with t ht
    exact contDiffAt_inv ℝ ht
  have hinv_bd := control_inv_real j hηp_pos hηp_le1 hDzp
  have hcomp_bd := control_comp_normed hinv_u (Reg.of_global hDp) hB₁ hinv_bd (H₁ z hz)
  have hsmul_bd := control_smul_normed (hinv_u.atPt.comp z hDp.contDiffAt) hN.contDiffAt
    hcomp_bd (H₂ z hz)
  refine hsmul_bd.mono le_rfl ?_
  have hpow : (η ^ p) ^ (j + 1) = η ^ (p * (j + 1)) := by rw [← pow_mul]
  rw [hpow]
  have hrew : 2 ^ j * ((j.factorial : ℝ) * ((j.factorial : ℝ) / η ^ (p * (j + 1))) * B₁ ^ j) * B₂ =
      (2 ^ j * ((j.factorial : ℝ) * (j.factorial : ℝ) * B₁ ^ j) * B₂) / η ^ (p * (j + 1)) := by
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hη.le _)

end RationalBounds

section BumpAndTaylor

variable {n : ℕ}

def boxBump (rIn rOut : ℝ) (hr : 0 < rIn) (hio : rIn < rOut) (x : R n) : ℝ :=
  let b : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hr, hio⟩
  ∏ i : Fin n, b (x i)

lemma contDiff_boxBump {rIn rOut : ℝ} (hr : 0 < rIn) (hio : rIn < rOut) :
    ContDiff ℝ ∞ (boxBump (n := n) rIn rOut hr hio) := by
  let b : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hr, hio⟩
  refine ContDiff.prod fun i _ => b.contDiff.comp (contDiff_apply ℝ ℝ i)

lemma boxBump_one {rIn rOut : ℝ} (hr : 0 < rIn) (hio : rIn < rOut) {x : R n}
    (hx : x ∈ Metric.closedBall (0 : R n) rIn) :
    boxBump rIn rOut hr hio x = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hr, hio⟩
  unfold boxBump
  refine Finset.prod_eq_one fun i _ => ?_
  apply b.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  exact (norm_le_pi_norm x i).trans hx

lemma boxBump_off {rIn rOut : ℝ} (hr : 0 < rIn) (hio : rIn < rOut) :
    Off (Metric.closedBall (0 : R n) rOut) (boxBump rIn rOut hr hio) := by
  let b : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hr, hio⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hlt : ∃ i : Fin n, rOut < ‖x i‖ := by
    by_contra hall
    push Not at hall
    have hle : ‖x‖ ≤ rOut := (pi_norm_le_iff_of_nonneg (hr.trans hio).le).mpr hall
    linarith
  obtain ⟨i, hi⟩ := hlt
  unfold boxBump
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  apply b.zero_of_le_dist
  rw [dist_zero_right]
  exact hi.le

lemma iteratedFDeriv_zero_shift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : R n → F} (he : ContDiff ℝ ∞ e) {M : ℕ} (hvan : ∀ l ≤ M, iteratedFDeriv ℝ l e 0 = 0)
    (k : ℕ) : ∀ l ≤ M - k, iteratedFDeriv ℝ l (iteratedFDeriv ℝ k e) 0 = 0 := by
  induction k with
  | zero =>
    intro l hl
    have h1 := norm_iteratedFDeriv_iteratedFDeriv (𝕜 := ℝ) (f := e) (x := (0 : R n)) (m := 0) (k := l)
    rw [zero_add] at h1
    have h0 : ‖iteratedFDeriv ℝ l (iteratedFDeriv ℝ 0 e) 0‖ = 0 := by
      rw [h1, hvan l (by omega), norm_zero]
    exact norm_eq_zero.mp h0
  | succ k ih =>
    intro l hl
    have h1 := norm_iteratedFDeriv_iteratedFDeriv (𝕜 := ℝ) (f := e) (x := (0 : R n)) (m := k + 1) (k := l)
    have h0 : ‖iteratedFDeriv ℝ l (iteratedFDeriv ℝ (k + 1) e) 0‖ = 0 := by
      rw [h1, hvan (k + 1 + l) (by omega), norm_zero]
    exact norm_eq_zero.mp h0

lemma taylor_vanishing_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : R n → F} (he : ContDiff ℝ ∞ e) (N : ℕ)
    (hvan : ∀ l < N, iteratedFDeriv ℝ l e 0 = 0) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall (0 : R n) R, ‖e x‖ ≤ C * ‖x‖ ^ N := by
  induction N generalizing e F with
  | zero =>
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R n) R).exists_bound_of_continuousOn
      he.continuous.continuousOn
    refine ⟨max 0 C, le_max_left _ _, fun x hx => ?_⟩
    simpa using (hC x hx).trans (le_max_right 0 C)
  | succ N ih =>
    have hfd_cont : ContDiff ℝ ∞ (fderiv ℝ e) := he.fderiv_right (m := ∞) (by simp)
    have hfd_van : ∀ l < N, iteratedFDeriv ℝ l (fderiv ℝ e) 0 = 0 := by
      intro l hl
      have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := e) (x := (0 : R n)) (n := l)
      have h0 : ‖iteratedFDeriv ℝ l (fderiv ℝ e) 0‖ = 0 := by
        rw [h1, hvan (l + 1) (by omega), norm_zero]
      exact norm_eq_zero.mp h0
    obtain ⟨C, hC0, hC⟩ := ih hfd_cont hfd_van
    refine ⟨C, hC0, fun x hx => ?_⟩
    have he0 : e 0 = 0 := by
      have h0 := hvan 0 (Nat.zero_lt_succ N)
      have := congrArg (fun M => M 0) h0
      simpa [iteratedFDeriv_zero_apply] using this
    have hconv : Convex ℝ (Metric.closedBall (0 : R n) ‖x‖) := convex_closedBall 0 ‖x‖
    have hsub : Metric.closedBall (0 : R n) ‖x‖ ⊆ Metric.closedBall (0 : R n) R := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
      exact hy.trans hx
    have hbound : ∀ y ∈ Metric.closedBall (0 : R n) ‖x‖, ‖fderiv ℝ e y‖ ≤ C * ‖x‖ ^ N := by
      intro y hy
      have hyR := hsub hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact (hC y hyR).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy N) hC0)
    have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le (fun y _ => he.differentiable (by simp) y)
      hbound (Metric.mem_closedBall_self (norm_nonneg x))
      (by rw [Metric.mem_closedBall, dist_zero_right])
    rw [he0, sub_zero, sub_zero] at hmvt
    simpa [pow_succ] using hmvt

lemma iteratedFDeriv_comp_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : R n → F} (he : ContDiff ℝ ∞ e) (r : ℝ) (l : ℕ) (x : R n) :
    ‖iteratedFDeriv ℝ l (fun y : R n => e (r • y)) x‖ ≤ |r| ^ l * ‖iteratedFDeriv ℝ l e (r • x)‖ := by
  let L : R n →L[ℝ] R n := r • ContinuousLinearMap.id ℝ (R n)
  have hfn : (fun y : R n => e (r • y)) = e ∘ L := rfl
  rw [hfn, L.iteratedFDeriv_comp_right he.contDiffAt (i := l) (by simp)]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hL : ‖L‖ ≤ |r| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg r) fun w => ?_
    change ‖r • w‖ ≤ |r| * ‖w‖
    rw [norm_smul, Real.norm_eq_abs]
  change ‖iteratedFDeriv ℝ l e (L x) (fun i => L (v i))‖ ≤ _
  refine ((iteratedFDeriv ℝ l e (L x)).le_opNorm _).trans ?_
  have hprod : ∏ i : Fin l, ‖L (v i)‖ ≤ |r| ^ l * ∏ i : Fin l, ‖v i‖ := by
    have h1 : ∏ i : Fin l, ‖L (v i)‖ ≤ ∏ i : Fin l, (|r| * ‖v i‖) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
        (L.le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    simpa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] using h1
  calc
    ‖iteratedFDeriv ℝ l e (L x)‖ * ∏ i : Fin l, ‖L (v i)‖
        ≤ ‖iteratedFDeriv ℝ l e (L x)‖ * (|r| ^ l * ∏ i : Fin l, ‖v i‖) :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = |r| ^ l * ‖iteratedFDeriv ℝ l e (r • x)‖ * ∏ i : Fin l, ‖v i‖ := by ring

lemma rescaled_error_small {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : R n → F} (he : ContDiff ℝ ∞ e) {M s : ℕ} (hsM : s ≤ M)
    (hvan : ∀ l ≤ M, iteratedFDeriv ℝ l e 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      Gromov.Nash.Small s (fun x : R n =>
        boxBump 1 (3 / 2 : ℝ) zero_lt_one (by norm_num) x • e (r • x)) (C * r ^ (M + 1)) := by
  let χ : R n → ℝ := boxBump 1 (3 / 2 : ℝ) zero_lt_one (by norm_num)
  have hχ_sm : ContDiff ℝ ∞ χ := contDiff_boxBump zero_lt_one (by norm_num)
  obtain ⟨Bχ, hBχ1, hBχ⟩ := compact_control (isCompact_closedBall (0 : R n) 2)
    (fun x _ => hχ_sm.contDiffAt) s
  have hper (l : Fin (s + 1)) : ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ x ∈ Metric.closedBall (0 : R n) 2,
      ‖iteratedFDeriv ℝ l.val e x‖ ≤ Cl * ‖x‖ ^ (M + 1 - l.val) := by
    have hcont_l : ContDiff ℝ ∞ (iteratedFDeriv ℝ l.val e) :=
      he.iteratedFDeriv_right (m := ∞) (by simp)
    have hvan_l : ∀ j < M + 1 - l.val, iteratedFDeriv ℝ j (iteratedFDeriv ℝ l.val e) 0 = 0 := by
      intro j hj
      have h1 := norm_iteratedFDeriv_iteratedFDeriv (𝕜 := ℝ) (f := e) (x := (0 : R n)) (m := l.val) (k := j)
      have h0 : ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ l.val e) 0‖ = 0 := by
        rw [h1, hvan (l.val + j) (by omega), norm_zero]
      exact norm_eq_zero.mp h0
    exact taylor_vanishing_bound hcont_l (M + 1 - l.val) hvan_l 2 (by norm_num)
  choose Cl hCl0 hCl using hper
  let Cmax : ℝ := Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ s⟩, Finset.mem_univ _⟩
    (fun l : Fin (s + 1) => Cl l * 2 ^ (M + 1 - l.val))
  have hCmax0 : 0 ≤ Cmax := by
    have h0 := Finset.le_sup' (f := fun l : Fin (s + 1) => Cl l * 2 ^ (M + 1 - l.val))
      (Finset.mem_univ ⟨0, Nat.zero_lt_succ s⟩)
    have := hCl0 ⟨0, Nat.zero_lt_succ s⟩
    linarith [mul_nonneg this (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (M + 1))]
  refine ⟨2 ^ s * Bχ * Cmax, by have := zero_le_one.trans hBχ1; positivity, ?_⟩
  intro r hr0 hr1 x
  by_cases hx : x ∈ Metric.closedBall (0 : R n) (3 / 2 : ℝ)
  · have hx2 : x ∈ Metric.closedBall (0 : R n) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢; linarith
    have he_ctrl : Control s (fun y : R n => e (r • y)) x (Cmax * r ^ (M + 1)) := by
      intro l hl
      have hrx2 : r • x ∈ Metric.closedBall (0 : R n) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
        rw [Metric.mem_closedBall, dist_zero_right] at hx2
        nlinarith
      have h1 := iteratedFDeriv_comp_smul he r l x
      rw [abs_of_pos hr0] at h1
      have h2 := hCl ⟨l, by omega⟩ (r • x) hrx2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mul_pow] at h2
      have hxn : ‖x‖ ≤ 2 := by rwa [Metric.mem_closedBall, dist_zero_right] at hx2
      have hxp : ‖x‖ ^ (M + 1 - l) ≤ 2 ^ (M + 1 - l) := pow_le_pow_left₀ (norm_nonneg x) hxn _
      have hcl_le : Cl ⟨l, by omega⟩ * 2 ^ (M + 1 - l) ≤ Cmax :=
        Finset.le_sup' (f := fun j : Fin (s + 1) => Cl j * 2 ^ (M + 1 - j.val))
          (Finset.mem_univ ⟨l, by omega⟩)
      have hrp : r ^ l * r ^ (M + 1 - l) = r ^ (M + 1) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      calc
        ‖iteratedFDeriv ℝ l (fun y => e (r • y)) x‖
            ≤ r ^ l * (Cl ⟨l, by omega⟩ * (r ^ (M + 1 - l) * ‖x‖ ^ (M + 1 - l))) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0.le l))
        _ = (Cl ⟨l, by omega⟩ * ‖x‖ ^ (M + 1 - l)) * (r ^ l * r ^ (M + 1 - l)) := by ring
        _ = (Cl ⟨l, by omega⟩ * ‖x‖ ^ (M + 1 - l)) * r ^ (M + 1) := by rw [hrp]
        _ ≤ (Cl ⟨l, by omega⟩ * 2 ^ (M + 1 - l)) * r ^ (M + 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hxp (hCl0 ⟨l, by omega⟩)) (pow_nonneg hr0.le _)
        _ ≤ Cmax * r ^ (M + 1) := mul_le_mul_of_nonneg_right hcl_le (pow_nonneg hr0.le _)
    have hsm := control_smul_normed hχ_sm.contDiffAt
      (he.comp (contDiff_const.smul contDiff_id)).contDiffAt (hBχ x hx2) he_ctrl
    exact hsm.mono le_rfl (le_of_eq (by ring))
  · have hev : (fun y : R n => χ y • e (r • y)) =ᶠ[𝓝 x] 0 := by
      have hnear := (boxBump_off (n := n) (rIn := 1) (rOut := 3 / 2) zero_lt_one (by norm_num)).near
        isClosed_closedBall hx
      filter_upwards [hnear] with y hy
      simp [χ, hy]
    rw [control_iff, jet_zero hev, norm_zero]
    have := zero_le_one.trans hBχ1
    positivity

lemma control_rescaleMap_uniform {a d : ℕ} {X : R n → R (a + d)} (hX : ContDiff ℝ ∞ X)
    (hX0 : ∀ r : Fin d, X 0 (Fin.natAdd a r) = 0) (s : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ Metric.closedBall (0 : R n) R,
      Control s (rescaleMap a d r X) x B := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨B₀, hB₀1, hB₀⟩ := compact_control (isCompact_closedBall (0 : R n) R)
    (fun y _ => hX.contDiffAt) (max s 1)
  refine ⟨B₀ * R, one_le_mul_of_one_le_of_one_le hB₀1 hR, ?_⟩
  intro r hr0 hr1 x hx
  have hrx : r • x ∈ Metric.closedBall (0 : R n) R := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith
  have hB0 : 0 ≤ B₀ := zero_le_one.trans hB₀1
  have hres : Reg (rescaleMap a d r X) x := Reg.of_global (contDiff_rescaleMap hX)
  refine control_pi hres (by positivity) fun idx => ?_
  refine Fin.addCases (fun i => ?_) (fun k => ?_) idx
  · have hfn : (fun y => rescaleMap a d r X y (Fin.castAdd d i)) =
        fun y => (fun z => X z (Fin.castAdd d i)) (r • y) :=
      funext fun y => rescaleMap_weight r X y i
    rw [hfn]
    intro l hl
    have hXi : ContDiff ℝ ∞ (fun z => X z (Fin.castAdd d i)) :=
      (contDiff_apply ℝ ℝ (Fin.castAdd d i)).comp hX
    have h1 := iteratedFDeriv_comp_smul hXi r l x
    rw [abs_of_pos hr0] at h1
    have h2 : ‖iteratedFDeriv ℝ l (fun z => X z (Fin.castAdd d i)) (r • x)‖ ≤ B₀ :=
      control_coord (Reg.of_global hX) (hB₀ (r • x) hrx) (Fin.castAdd d i) l (hl.trans (le_max_left _ _))
    have hrp : r ^ l ≤ 1 := pow_le_one₀ hr0.le hr1
    calc
      ‖iteratedFDeriv ℝ l (fun y => X (r • y) (Fin.castAdd d i)) x‖
          ≤ r ^ l * B₀ := h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0.le l))
      _ ≤ 1 * B₀ := mul_le_mul_of_nonneg_right hrp hB0
      _ = B₀ := one_mul B₀
      _ ≤ B₀ * R := le_mul_of_one_le_right hB0 hR
  · have hfn : (fun y => rescaleMap a d r X y (Fin.natAdd a k)) =
        fun y => r⁻¹ • ((fun z => X z (Fin.natAdd a k)) (r • y)) :=
      funext fun y => rescaleMap_potential r X y k
    rw [hfn]
    have hXk : ContDiff ℝ ∞ (fun z => X z (Fin.natAdd a k)) :=
      (contDiff_apply ℝ ℝ (Fin.natAdd a k)).comp hX
    intro l hl
    cases l with
    | zero =>
      rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]
      have hconv : Convex ℝ (Metric.closedBall (0 : R n) R) := convex_closedBall 0 R
      have hfd : ∀ y ∈ Metric.closedBall (0 : R n) R,
          ‖fderiv ℝ (fun z => X z (Fin.natAdd a k)) y‖ ≤ B₀ := by
        intro y hy
        have h1 := control_coord (Reg.of_global hX) (hB₀ y hy) (Fin.natAdd a k) 1 (le_max_right s 1)
        simpa [norm_iteratedFDeriv_one] using h1
      have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hXk.differentiable (by simp) y) hfd
        (Metric.mem_closedBall_self hR0) hrx
      rw [hX0 k, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at hmvt
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      calc
        r⁻¹ * ‖X (r • x) (Fin.natAdd a k)‖ ≤ r⁻¹ * (B₀ * (r * ‖x‖)) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hr0.le)
        _ = (r⁻¹ * r) * (B₀ * ‖x‖) := by ring
        _ = B₀ * ‖x‖ := by rw [inv_mul_cancel₀ hr0.ne', one_mul]
        _ ≤ B₀ * R := mul_le_mul_of_nonneg_left hx hB0
    | succ l =>
      have hsm := iteratedFDeriv_const_smul_apply (R := ℝ) (a := r⁻¹)
        (f := fun y : R n => X (r • y) (Fin.natAdd a k)) (i := l + 1)
        ((hXk.comp (contDiff_const.smul contDiff_id)).contDiffAt.of_le (by simp))
      rw [hsm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]
      have h1 := iteratedFDeriv_comp_smul hXk r (l + 1) x
      rw [abs_of_pos hr0] at h1
      have h2 : ‖iteratedFDeriv ℝ (l + 1) (fun z => X z (Fin.natAdd a k)) (r • x)‖ ≤ B₀ :=
        control_coord (Reg.of_global hX) (hB₀ (r • x) hrx) (Fin.natAdd a k) (l + 1)
          (hl.trans (le_max_left _ _))
      have hrp : r⁻¹ * r ^ (l + 1) = r ^ l := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
      have hrle : r ^ l ≤ 1 := pow_le_one₀ hr0.le hr1
      calc
        r⁻¹ * ‖iteratedFDeriv ℝ (l + 1) (fun y => X (r • y) (Fin.natAdd a k)) x‖
            ≤ r⁻¹ * (r ^ (l + 1) * B₀) :=
              mul_le_mul_of_nonneg_left
                (h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0.le _)))
                (inv_nonneg.mpr hr0.le)
        _ = (r⁻¹ * r ^ (l + 1)) * B₀ := by ring
        _ = r ^ l * B₀ := by rw [hrp]
        _ ≤ 1 * B₀ := mul_le_mul_of_nonneg_right hrle hB0
        _ = B₀ := one_mul B₀
        _ ≤ B₀ * R := le_mul_of_one_le_right hB0 hR

end BumpAndTaylor

section RescaledInversion

variable {n a d k : ℕ} {c : Assignment a d}

def rescaledOrder (k p d₀ : ℕ) : ℕ :=
  let m := k + 1
  let j₀ := m + start m
  let E := ((2 * j₀ + 5) * p + 1) * d₀
  max (order m) (E * power m)

lemma ceiling_le_mul (n q r : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ceiling n q r D ≤ ((Ksmooth n q r).cost * 2 + 1) * D := by
  unfold ceiling
  have h1 : 0 ≤ (Ksmooth n q r).cost := zero_le_one.trans (Ksmooth n q r).pos
  nlinarith

theorem exact_flat_of_high_order_jet (S : GenMachine (sqOp c) k)
    {D : Tower n k (R (a + d)) → ℝ}
    {N : Tower n k (R (a + d)) → Lin (Tower n k (Mat n)) (R (a + d))}
    (hD_sm : ContDiff ℝ ∞ D) (hN_sm : ContDiff ℝ ∞ N) (p : ℕ)
    (hdom : S.domain = {z | D z ≠ 0})
    (hcoeff : ∀ z ∈ S.domain, S.coeff z = (D z ^ p)⁻¹ • N z)
    (d₀ : ℕ)
    {X : R n → R (a + d)} (hX : ContDiff ℝ ∞ X)
    (hX0 : ∀ r : Fin d, X 0 (Fin.natAdd a r) = 0)
    {g₀ : Mat n} (hg₀_symm : IsSymMat g₀)
    (hvan : ∀ l ≤ rescaledOrder k p d₀, iteratedFDeriv ℝ l (fun y => g₀ - sqPhi c X y) 0 = 0)
    {c₀ r₀ : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hlower : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ x ∈ Metric.closedBall (0 : R n) 2,
      c₀ * r ^ d₀ ≤ |D (jet k (rescaleMap a d r X) x)|)
    {ε_u : ℝ} (hε_u : 0 < ε_u) :
    ∃ (r : ℝ) (u : R n → R (a + d)), 0 < r ∧ r ≤ r₀ ∧
      ContDiff ℝ ∞ u ∧ Gromov.Nash.Small (k + 1) u ε_u ∧
      (∀ x ∈ Metric.closedBall (0 : R n) 1, sqPhi c (rescaleMap a d r X + u) x = g₀) ∧
      (∀ x ∈ Metric.closedBall (0 : R n) 1, jet k (rescaleMap a d r X + u) x ∈ S.domain) := by
  let m : ℕ := k + 1
  let j₀ : ℕ := m + start m
  let M : ℕ := rescaledOrder k p d₀
  let E_exp : ℕ := ((2 * j₀ + 5) * p + 1) * d₀
  have hM_ord : order m ≤ M := le_max_left _ _
  have hM_pow : E_exp * power m ≤ M := le_max_right _ _
  have hk_ord : k ≤ order m := by unfold order; omega
  obtain ⟨BX, hBX1, hBX⟩ := control_rescaleMap_uniform hX hX0 (order m + 1) 2 (by norm_num)
  have hBX0 : 0 ≤ BX := zero_le_one.trans hBX1
  let Rjet : ℝ := BX + 1
  have hRjet : 1 ≤ Rjet := by dsimp only [Rjet]; linarith
  have hRjet0 : 0 ≤ Rjet := zero_le_one.trans hRjet
  obtain ⟨K_lip, hKlip1, hKlip⟩ := compact_control (isCompact_closedBall (0 : Tower n k (R (a + d))) Rjet)
    (fun z _ => hD_sm.contDiffAt) 1
  have hKlip0 : 0 < K_lip := zero_lt_one.trans_le hKlip1
  have hD_lip : ∀ z w, z ∈ Metric.closedBall (0 : Tower n k (R (a + d))) Rjet →
      w ∈ Metric.closedBall (0 : Tower n k (R (a + d))) Rjet →
      ‖D z - D w‖ ≤ K_lip * ‖z - w‖ := by
    intro z w hz hw
    refine (convex_closedBall (0 : Tower n k (R (a + d))) Rjet).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hD_sm.differentiable (by simp) y) (fun y hy => ?_) hw hz
    simpa [norm_iteratedFDeriv_one] using hKlip y hy 1 le_rfl
  obtain ⟨KN0, hKN01, hKN0⟩ := rational_coeff_control hD_sm hN_sm p 0 Rjet hRjet0
  obtain ⟨KNj, hKNj1, hKNj⟩ := rational_coeff_control hD_sm hN_sm p j₀ Rjet hRjet0
  let χ : R n → ℝ := boxBump 1 (3 / 2 : ℝ) zero_lt_one (by norm_num)
  have hχ_sm : ContDiff ℝ ∞ χ := contDiff_boxBump zero_lt_one (by norm_num)
  have he_sm : ContDiff ℝ ∞ (fun y : R n => g₀ - sqPhi c X y) :=
    contDiff_const.sub (contDiff_iff_contDiffAt.mpr fun y => ((sqOp c).reg_phi (Reg.of_global hX)).atPt)
  obtain ⟨Cerr, hCerr0, hCerr⟩ := rescaled_error_small he_sm hM_ord hvan
  let Bφ : ℝ := (d : ℝ) * ((2 ^ (order m + 0)) ^ 3 * BX ^ 4)
  let B_unif : ℝ := max BX (Bφ + Cerr)
  have hBunif1 : 1 ≤ B_unif := hBX1.trans (le_max_left _ _)
  have hBunif0 : 0 ≤ B_unif := zero_le_one.trans hBunif1
  let c₁ : ℝ := min (c₀ / 2) 1
  have hc₁_pos : 0 < c₁ := lt_min (half_pos hc₀) zero_lt_one
  have hc₁_le1 : c₁ ≤ 1 := min_le_right _ _
  have hc₁_half : 2 * c₁ ≤ c₀ := by have := min_le_left (c₀ / 2) 1; linarith
  let c_δ : ℝ := min ε_u (min (1 / 4) (c₁ / K_lip))
  have hcδ_pos : 0 < c_δ := lt_min hε_u (lt_min (by norm_num) (div_pos hc₁_pos hKlip0))
  have hcδ_le_eps : c_δ ≤ ε_u := min_le_left _ _
  have hcδ_le_qtr : c_δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hcδ_le_lip : c_δ ≤ c₁ / K_lip := (min_le_right _ _).trans (min_le_right _ _)
  have hP_mk (r : ℝ) (hr : 0 < r) : ∃ P : S.Region,
      P.carrier = {z ∈ Metric.closedBall (0 : Tower n k (R (a + d))) Rjet | c₁ * r ^ d₀ ≤ |D z|} := by
    have hη_pos : 0 < c₁ * r ^ d₀ := mul_pos hc₁_pos (pow_pos hr d₀)
    refine ⟨⟨{z ∈ Metric.closedBall (0 : Tower n k (R (a + d))) Rjet | c₁ * r ^ d₀ ≤ |D z|},
      (isCompact_closedBall (0 : Tower n k (R (a + d))) Rjet).of_isClosed_subset
        (isClosed_closedBall.inter (isClosed_le continuous_const (continuous_abs.comp hD_sm.continuous)))
        (fun _ hz => hz.1),
      fun z hz => by rw [hdom]; intro h0; rw [h0, abs_zero] at hz; linarith [hz.2]⟩, rfl⟩
  have hsetup (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ r₀) :
      ∃ Z : GenSetup S m,
        Z.K = Metric.closedBall (0 : R n) (3 / 2 : ℝ) ∧
        Z.δ = c_δ * r ^ d₀ ∧
        Z.B = B_unif ∧
        Z.D = KN0 / (c₁ * r ^ d₀) ^ p ∧
        (∀ x ∈ Metric.closedBall (0 : R n) 1, ∀ v : R n → R (a + d),
          ContDiffAt ℝ ∞ v x → Control m v x Z.δ →
          jet k (rescaleMap a d r X + v) x ∈ S.domain) ∧
        GenInput Z (rescaleMap a d r X)
          (fun x => sqPhi c (rescaleMap a d r X) x + χ x • (g₀ - sqPhi c X (r • x))) ∧
        (∀ h_sm : Gromov.Nash.Small k
            ((fun x => sqPhi c (rescaleMap a d r X) x + χ x • (g₀ - sqPhi c X (r • x))) -
              sqPhi c (rescaleMap a d r X))
            (1 / explicitClockVal n a d k m
              (KNj / (c₁ * r ^ d₀) ^ (p * (j₀ + 1))) Z.B Z.D Z.δ ^ power m),
          ∃ u : R n → R (a + d), ContDiff ℝ ∞ u ∧ Off Z.outer u ∧ Gromov.Nash.Small m u Z.δ ∧
            sqPhi c (rescaleMap a d r X + u) =
              fun x => sqPhi c (rescaleMap a d r X) x + χ x • (g₀ - sqPhi c X (r • x))) := by
    have hrle1 : r ≤ 1 := hr1.trans hr₀1
    have hη_pos : 0 < c₁ * r ^ d₀ := mul_pos hc₁_pos (pow_pos hr0 d₀)
    have hη_le1 : c₁ * r ^ d₀ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hrle1) hc₁_pos.le).trans (by linarith)
    obtain ⟨Pr, hPr⟩ := hP_mk r hr0
    let Dr : ℝ := KN0 / (c₁ * r ^ d₀) ^ p
    let Cr : ℝ := KNj / (c₁ * r ^ d₀) ^ (p * (j₀ + 1))
    let δr : ℝ := c_δ * r ^ d₀
    have hDr1 : 1 ≤ Dr := by
      dsimp only [Dr]
      rw [one_le_div (pow_pos hη_pos p)]
      exact (pow_le_one₀ hη_pos.le hη_le1).trans hKN01
    have hCr1 : 1 ≤ Cr := by
      dsimp only [Cr]
      rw [one_le_div (pow_pos hη_pos _)]
      exact (pow_le_one₀ hη_pos.le hη_le1).trans hKNj1
    have hδr_pos : 0 < δr := mul_pos hcδ_pos (pow_pos hr0 d₀)
    have hδr_qtr : δr ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hrle1) hcδ_pos.le).trans (by linarith)
    have hcoeff_congr {z : Tower n k (R (a + d))} (hz : z ∈ S.domain) :
        S.coeff =ᶠ[𝓝 z] fun w => (D w ^ p)⁻¹ • N w := by
      filter_upwards [S.isOpen.eventually_mem hz] with w hw
      exact hcoeff w hw
    have hDr_bd : ∀ z ∈ Pr.carrier, ‖S.coeff z‖ ≤ Dr := by
      intro z hz
      rw [hPr] at hz
      have h0 := hKN0 hz.1 hη_pos hη_le1 hz.2 0 le_rfl
      rw [norm_iteratedFDeriv_zero] at h0
      rw [hcoeff z (Pr.inside (by rwa [hPr]))]
      simpa [Dr] using h0
    have hCr_bd : ∀ z ∈ Pr.carrier, Control j₀ S.coeff z Cr := by
      intro z hz
      have hdomz : z ∈ S.domain := Pr.inside hz
      rw [hPr] at hz
      exact (hKNj hz.1 hη_pos hη_le1 hz.2).congr (hcoeff_congr hdomz).symm
    let Z : GenSetup S m :=
      { hm := le_rfl
        K := Metric.closedBall (0 : R n) (3 / 2 : ℝ)
        compact := isCompact_closedBall 0 (3 / 2 : ℝ)
        δ := δr
        pos := hδr_pos
        P := Pr
        D := Dr
        nonneg := zero_le_one.trans hDr1
        coeff := hDr_bd
        B := B_unif
        large := hBunif1 }
    have houter_sub : Z.outer ⊆ Metric.closedBall (0 : R n) 2 := by
      intro x hx
      have h1 : x ∈ Metric.cthickening (1 / 2 : ℝ) (Metric.closedBall (0 : R n) (3 / 2 : ℝ)) :=
        Metric.cthickening_mono (show Z.δ * 2 ≤ 1 / 2 by dsimp only [Z]; linarith) _ hx
      have h2 := Metric.cthickening_closedBall (x := (0 : R n)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [h2] at h1
      simpa [show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num] using h1
    have hguard_aux : ∀ x ∈ Metric.closedBall (0 : R n) 2, ∀ v : R n → R (a + d),
        ContDiffAt ℝ ∞ v x → Control m v x Z.δ →
        jet k (rescaleMap a d r X + v) x ∈ Z.P.carrier := by
      intro x hx v hv hvc
      rw [hPr]
      have hXr : ContDiff ℝ ∞ (rescaleMap a d r X) := contDiff_rescaleMap hX
      have hjX : ‖jet k (rescaleMap a d r X) x‖ ≤ BX :=
        control_iff.mp ((hBX r hr0 hrle1 x hx).mono (by omega) le_rfl)
      have hjv : ‖jet k v x‖ ≤ Z.δ :=
        control_iff.mp (hvc.mono (by omega) le_rfl)
      have hjadd : jet k (rescaleMap a d r X + v) x = jet k (rescaleMap a d r X) x + jet k v x :=
        jet_add hXr.contDiffAt hv k
      have hz_in : jet k (rescaleMap a d r X + v) x ∈ Metric.closedBall (0 : Tower n k (R (a + d))) Rjet := by
        rw [Metric.mem_closedBall, dist_zero_right, hjadd]
        have hsum := (norm_add_le _ _).trans (add_le_add hjX hjv)
        dsimp only [Rjet, Z]; linarith
      have hx_in : jet k (rescaleMap a d r X) x ∈ Metric.closedBall (0 : Tower n k (R (a + d))) Rjet := by
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only [Rjet]; linarith
      refine ⟨hz_in, ?_⟩
      have hlip := hD_lip (jet k (rescaleMap a d r X + v) x) (jet k (rescaleMap a d r X) x) hz_in hx_in
      rw [hjadd, add_sub_cancel_left, Real.norm_eq_abs] at hlip
      have hdiff_le : |D (jet k (rescaleMap a d r X + v) x) - D (jet k (rescaleMap a d r X) x)| ≤ c₁ * r ^ d₀ := by
        calc
          |D (jet k (rescaleMap a d r X + v) x) - D (jet k (rescaleMap a d r X) x)|
              ≤ K_lip * ‖jet k v x‖ := hlip
          _ ≤ K_lip * (c_δ * r ^ d₀) := mul_le_mul_of_nonneg_left hjv hKlip0.le
          _ ≤ K_lip * ((c₁ / K_lip) * r ^ d₀) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hcδ_le_lip (pow_nonneg hr0.le d₀)) hKlip0.le
          _ = c₁ * r ^ d₀ := by field_simp [hKlip0.ne']
      have hlo := hlower r hr0 hr1 x hx
      have htri := abs_sub_abs_le_abs_sub (D (jet k (rescaleMap a d r X) x))
        (D (jet k (rescaleMap a d r X + v) x))
      rw [abs_sub_comm] at htri
      have h2c : 2 * (c₁ * r ^ d₀) ≤ c₀ * r ^ d₀ := by
        calc
          2 * (c₁ * r ^ d₀) = (2 * c₁) * r ^ d₀ := by ring
          _ ≤ c₀ * r ^ d₀ := mul_le_mul_of_nonneg_right hc₁_half (pow_nonneg hr0.le d₀)
      linarith
    have hXr_sm : ContDiff ℝ ∞ (rescaleMap a d r X) := contDiff_rescaleMap hX
    let g_target : R n → Mat n :=
      fun x => sqPhi c (rescaleMap a d r X) x + χ x • (g₀ - sqPhi c X (r • x))
    have hg_sm : ContDiff ℝ ∞ g_target :=
      (contDiff_iff_contDiffAt.mpr fun y => ((sqOp c).reg_phi (Reg.of_global hXr_sm)).atPt).add
        (hχ_sm.smul (he_sm.comp (contDiff_const.smul contDiff_id)))
    have hI : GenInput Z (rescaleMap a d r X) g_target := by
      refine ⟨fun x _ => Reg.of_global hXr_sm, fun x _ => Reg.of_global hg_sm, fun x _ => ?_,
        fun x hx => ?_, fun x hx => ?_, fun x hx v hv hvc => hguard_aux x (houter_sub hx) v hv hvc⟩
      · refine Filter.Eventually.of_forall fun y i j => ?_
        dsimp only [g_target]
        have h1 := sqPhi_symm c (rescaleMap a d r X) y i j
        have h2 := sqPhi_symm c X (r • y) i j
        have h3 := hg₀_symm i j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [h1, h2, h3]
      · have h0 : χ x = 0 := boxBump_off zero_lt_one (by norm_num) x hx
        simp [g_target, h0]
      · have hx2 : x ∈ Metric.closedBall (0 : R n) 2 := houter_sub hx
        have hXc : Control (order m + 1) (rescaleMap a d r X) x BX := hBX r hr0 hrle1 x hx2
        have hXord : Control (order m) (rescaleMap a d r X) x B_unif :=
          (hXc.mono (Nat.le_add_right _ 1) le_rfl).mono le_rfl (le_max_left _ _)
        have hphic : Control (order m) (sqPhi c (rescaleMap a d r X)) x Bφ :=
          (growth_sqPhi (c := c) (Reg.of_global hXr_sm) hBX1 le_rfl (hXc.growth (j := 0) le_rfl)).low
        have herrc : Control (order m) (fun y => χ y • (g₀ - sqPhi c X (r • y))) x Cerr := by
          have h1 := hCerr r hr0 hrle1 x
          refine h1.mono le_rfl ?_
          have hp : r ^ (M + 1) ≤ 1 := pow_le_one₀ hr0.le hrle1
          calc Cerr * r ^ (M + 1) ≤ Cerr * 1 := mul_le_mul_of_nonneg_left hp hCerr0
            _ = Cerr := mul_one Cerr
        have hgc : Control (order m) g_target x (Bφ + Cerr) :=
          hphic.add herrc ((sqOp c).reg_phi (Reg.of_global hXr_sm)).atPt
            (hχ_sm.smul (he_sm.comp (contDiff_const.smul contDiff_id))).contDiffAt
        exact ⟨hXord, hgc.mono le_rfl (le_max_right _ _)⟩
    refine ⟨Z, rfl, rfl, rfl, rfl, ?_, hI, fun hsm => compact_inversion_explicit Z hCr1 hCr_bd hI hsm⟩
    intro x hx v hv hvc
    have hx2 : x ∈ Metric.closedBall (0 : R n) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢; linarith
    exact Z.P.inside (hguard_aux x hx2 v hv hvc)
  have hpoly : ∃ K_T : ℝ, 1 ≤ K_T ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      explicitClockVal n a d k m (KNj / (c₁ * r ^ d₀) ^ (p * (j₀ + 1)))
        B_unif (KN0 / (c₁ * r ^ d₀) ^ p) (c_δ * r ^ d₀) ≤ K_T / r ^ E_exp := by
    have hDt0 : 0 ≤ towerConst n (R (a + d)) k j₀ := zero_le_one.trans (one_le_towerConst _ _ _ _)
    have hEt0 : 0 ≤ towerConst n (Mat n) k j₀ := zero_le_one.trans (one_le_towerConst _ _ _ _)
    let CD : ℝ := KN0 / c₁ ^ p
    let CC : ℝ := KNj / c₁ ^ (p * (j₀ + 1))
    let Cδ : ℝ := c_δ⁻¹
    have hCD1 : 1 ≤ CD := by
      dsimp only [CD]; rw [one_le_div (pow_pos hc₁_pos p)]
      exact (pow_le_one₀ hc₁_pos.le hc₁_le1).trans hKN01
    have hCC1 : 1 ≤ CC := by
      dsimp only [CC]; rw [one_le_div (pow_pos hc₁_pos _)]
      exact (pow_le_one₀ hc₁_pos.le hc₁_le1).trans hKNj1
    have hCδ0 : 0 < Cδ := inv_pos.mpr hcδ_pos
    let Kceil : ℝ := (Ksmooth n (a + d) (k + 1 + j₀)).cost * 2 + 1
    have hKceil0 : 0 ≤ Kceil := by
      have := zero_le_one.trans (Ksmooth n (a + d) (k + 1 + j₀)).pos
      dsimp only [Kceil]; linarith
    let KB : ℝ := B_unif + Kceil * CD
    have hKB1 : 1 ≤ KB := by
      have := mul_nonneg hKceil0 (zero_le_one.trans hCD1)
      dsimp only [KB]; linarith
    let KA : ℝ := highConst n a d k j₀ CC KB
    have hKA0 : 0 ≤ KA := by
      have hCC0 := zero_le_one.trans hCC1
      have hKB0 := zero_le_one.trans hKB1
      dsimp only [KA]; unfold highConst; positivity
    let KM : ℝ := (d : ℝ) * (11 * (2 ^ k) ^ 3 * (max (B_unif + 1 / 4) 1) ^ 3)
    have hKM0 : 0 ≤ KM := by dsimp only [KM]; positivity
    let KL : ℝ := (Ksmooth n (a + d) m).cost * CD
    have hKL0 : 0 ≤ KL := mul_nonneg (zero_le_one.trans (Ksmooth n (a + d) m).pos) (zero_le_one.trans hCD1)
    let Kceilm : ℝ := (Ksmooth n (a + d) m).cost * 2 + 1
    have hKceilm0 : 0 ≤ Kceilm := by
      have := zero_le_one.trans (Ksmooth n (a + d) m).pos
      dsimp only [Kceilm]; linarith
    let K_T : ℝ := max (max (max (KM * (KA + KL ^ 2)) KL) (max (2 ^ start m * Cδ) (Kceilm * CD * Cδ)))
      (max 16 (2 ^ start m))
    have hKT1 : 1 ≤ K_T := le_trans (by norm_num) ((le_max_left 16 (2 ^ start m)).trans (le_max_right _ _))
    refine ⟨K_T, hKT1, ?_⟩
    intro r hr0 hr1
    have hpow_le {e₁ e₂ : ℕ} (he : e₁ ≤ e₂) : (1 : ℝ) / r ^ e₁ ≤ 1 / r ^ e₂ := by
      rw [one_div, one_div]
      exact inv_anti₀ (pow_pos hr0 e₂) (pow_le_pow_of_le_one hr0.le hr1 he)
    have hmul_pow {X_c : ℝ} (hXc : 0 ≤ X_c) {e₁ e₂ : ℕ} (he : e₁ ≤ e₂) :
        X_c / r ^ e₁ ≤ X_c / r ^ e₂ := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hpow_le he) hXc
    have hDr_eq : KN0 / (c₁ * r ^ d₀) ^ p = CD / r ^ (p * d₀) := by
      dsimp only [CD]; rw [mul_pow, ← pow_mul, div_div, div_mul_eq_div_div]
    have hCr_eq : KNj / (c₁ * r ^ d₀) ^ (p * (j₀ + 1)) = CC / r ^ (p * (j₀ + 1) * d₀) := by
      dsimp only [CC]; rw [mul_pow, ← pow_mul, div_div, div_mul_eq_div_div]
    have hDr1 : 1 ≤ CD / r ^ (p * d₀) := by
      rw [one_le_div (pow_pos hr0 _)]
      exact (pow_le_one₀ hr0.le hr1).trans hCD1
    have hB_le : B_unif + ceiling n (a + d) (k + 1 + j₀) (CD / r ^ (p * d₀)) ≤ KB / r ^ (p * d₀) := by
      have h1 := ceiling_le_mul n (a + d) (k + 1 + j₀) hDr1
      have h2 : B_unif ≤ B_unif / r ^ (p * d₀) := by
        rw [le_div_iff₀ (pow_pos hr0 _)]
        exact mul_le_of_le_one_right hBunif0 (pow_le_one₀ hr0.le hr1)
      have h3 : Kceil * (CD / r ^ (p * d₀)) = (Kceil * CD) / r ^ (p * d₀) := by ring
      dsimp only [KB, Kceil] at h1 h3 ⊢
      rw [add_div]
      linarith
    have hA_le : highConst n a d k j₀ (CC / r ^ (p * (j₀ + 1) * d₀))
        (B_unif + ceiling n (a + d) (k + 1 + j₀) (CD / r ^ (p * d₀))) ≤
        KA / r ^ ((p * (j₀ + 1) + (j₀ + 4) * p) * d₀) := by
      let u := 1 / r ^ (p * d₀)
      have hu1 : 1 ≤ u := by
        dsimp only [u]; rw [one_le_div (pow_pos hr0 _)]; exact pow_le_one₀ hr0.le hr1
      have hu0 : 0 ≤ u := zero_le_one.trans hu1
      have hKB0 : 0 ≤ KB := zero_le_one.trans hKB1
      have hKBu : KB / r ^ (p * d₀) = KB * u := by dsimp only [u]; ring
      have hA_mono : highConst n a d k j₀ (CC / r ^ (p * (j₀ + 1) * d₀))
          (B_unif + ceiling n (a + d) (k + 1 + j₀) (CD / r ^ (p * d₀))) ≤
          highConst n a d k j₀ (CC / r ^ (p * (j₀ + 1) * d₀)) (KB * u) := by
        unfold highConst
        have hBn0 : 0 ≤ B_unif + ceiling n (a + d) (k + 1 + j₀) (CD / r ^ (p * d₀)) :=
          add_nonneg hBunif0 (ceiling_nn n (a + d) (k + 1 + j₀) (zero_le_one.trans hDr1))
        have hCCr0 : 0 ≤ CC / r ^ (p * (j₀ + 1) * d₀) := by
          have := zero_le_one.trans hCC1; positivity
        rw [← hKBu]
        gcongr
      refine hA_mono.trans ?_
      have h1 : (KB * u + (d : ℝ) * ((2 ^ (k + j₀)) ^ 3 * (KB * u) ^ 4)) ≤
          (KB + (d : ℝ) * ((2 ^ (k + j₀)) ^ 3 * KB ^ 4)) * u ^ 4 := by
        rw [mul_pow]
        have hu14 : u ≤ u ^ 4 := le_self_pow₀ hu1 (by omega)
        have hKB_le : KB * u ≤ KB * u ^ 4 := mul_le_mul_of_nonneg_left hu14 hKB0
        linarith
      have h2 : (towerConst n (R (a + d)) k j₀ * (KB * u)) ^ j₀ =
          (towerConst n (R (a + d)) k j₀ * KB) ^ j₀ * u ^ j₀ := by
        rw [← mul_assoc, mul_pow]
      have h3 : highConst n a d k j₀ (CC / r ^ (p * (j₀ + 1) * d₀)) (KB * u) ≤
          KA * (u ^ j₀ * u ^ 4) / r ^ (p * (j₀ + 1) * d₀) := by
        unfold highConst KA
        rw [h2]
        have hCC0 := zero_le_one.trans hCC1
        have hpos1 : 0 ≤ ‖ContinuousLinearMap.id ℝ (Lin (Tower n k (Mat n)) (R (a + d)))‖ *
            2 ^ j₀ * ((j₀.factorial : ℝ) * (CC / r ^ (p * (j₀ + 1) * d₀)) *
              ((towerConst n (R (a + d)) k j₀ * KB) ^ j₀ * u ^ j₀)) := by
          positivity
        have hstep := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 hEt0) hpos1
        refine hstep.trans (le_of_eq ?_)
        ring
      refine h3.trans (le_of_eq ?_)
      dsimp only [u]
      rw [one_div_pow, one_div_pow, ← pow_mul, ← pow_mul, div_mul_eq_mul_div, mul_one_div,
        div_div, div_div, ← pow_add, ← pow_add]
      congr 2
      ring
    have hA_le' : highConst n a d k j₀ (CC / r ^ (p * (j₀ + 1) * d₀))
        (B_unif + ceiling n (a + d) (k + 1 + j₀) (CD / r ^ (p * d₀))) ≤ KA / r ^ E_exp := by
      refine hA_le.trans (hmul_pow hKA0 ?_)
      dsimp only [E_exp]
      have hle : p * (j₀ + 1) + (j₀ + 4) * p ≤ (2 * j₀ + 5) * p + 1 := by
        have : p * (j₀ + 1) + (j₀ + 4) * p = (2 * j₀ + 5) * p := by ring
        omega
      exact Nat.mul_le_mul_right d₀ hle
    have hL_eq : (Ksmooth n (a + d) m).cost * (CD / r ^ (p * d₀)) = KL / r ^ (p * d₀) := by
      dsimp only [KL]; ring
    have hL_le : KL / r ^ (p * d₀) ≤ KL / r ^ E_exp := by
      refine hmul_pow hKL0 ?_
      dsimp only [E_exp]
      exact Nat.mul_le_mul_right d₀ (by nlinarith)
    have hL2_le : (KL / r ^ (p * d₀)) ^ 2 ≤ KL ^ 2 / r ^ E_exp := by
      rw [div_pow, ← pow_mul]
      refine hmul_pow (sq_nonneg KL) ?_
      dsimp only [E_exp]
      have : p * d₀ * 2 = (2 * p) * d₀ := by ring
      rw [this]
      exact Nat.mul_le_mul_right d₀ (by nlinarith)
    have hM_le : (d : ℝ) * (11 * (2 ^ k) ^ 3 * (max (B_unif + c_δ * r ^ d₀) 1) ^ 3) ≤ KM := by
      have hδq : c_δ * r ^ d₀ ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1) hcδ_pos.le).trans (by linarith)
      dsimp only [KM]
      gcongr
    have hCimp_le : (d : ℝ) * (11 * (2 ^ k) ^ 3 * (max (B_unif + c_δ * r ^ d₀) 1) ^ 3) *
        (highConst n a d k j₀ (CC / r ^ (p * (j₀ + 1) * d₀))
          (B_unif + ceiling n (a + d) (k + 1 + j₀) (CD / r ^ (p * d₀))) +
          ((Ksmooth n (a + d) m).cost * (CD / r ^ (p * d₀))) ^ 2) ≤
        KM * (KA + KL ^ 2) / r ^ E_exp := by
      rw [hL_eq]
      have hsum : highConst n a d k j₀ (CC / r ^ (p * (j₀ + 1) * d₀))
          (B_unif + ceiling n (a + d) (k + 1 + j₀) (CD / r ^ (p * d₀))) +
          (KL / r ^ (p * d₀)) ^ 2 ≤ (KA + KL ^ 2) / r ^ E_exp := by
        rw [add_div]
        exact add_le_add hA_le' hL2_le
      have hnn : 0 ≤ highConst n a d k j₀ (CC / r ^ (p * (j₀ + 1) * d₀))
          (B_unif + ceiling n (a + d) (k + 1 + j₀) (CD / r ^ (p * d₀))) +
          (KL / r ^ (p * d₀)) ^ 2 := by
        have hCC0 := zero_le_one.trans hCC1
        have hBn0 : 0 ≤ B_unif + ceiling n (a + d) (k + 1 + j₀) (CD / r ^ (p * d₀)) :=
          add_nonneg hBunif0 (ceiling_nn n (a + d) (k + 1 + j₀) (zero_le_one.trans hDr1))
        have h1 : 0 ≤ highConst n a d k j₀ (CC / r ^ (p * (j₀ + 1) * d₀))
            (B_unif + ceiling n (a + d) (k + 1 + j₀) (CD / r ^ (p * d₀))) := by
          unfold highConst; positivity
        linarith [sq_nonneg (KL / r ^ (p * d₀))]
      calc
        _ ≤ KM * ((KA + KL ^ 2) / r ^ E_exp) := mul_le_mul hM_le hsum hnn hKM0
        _ = KM * (KA + KL ^ 2) / r ^ E_exp := by ring
    have hht_le : (2 : ℝ) ^ start m / (c_δ * r ^ d₀) ≤ (2 ^ start m * Cδ) / r ^ E_exp := by
      have hrew : (2 : ℝ) ^ start m / (c_δ * r ^ d₀) = (2 ^ start m * Cδ) / r ^ d₀ := by
        dsimp only [Cδ]; field_simp [hcδ_pos.ne']
      rw [hrew]
      refine hmul_pow (by positivity) ?_
      dsimp only [E_exp]
      exact Nat.le_mul_of_pos_left d₀ (by omega)
    have hhl_le : ceiling n (a + d) m (CD / r ^ (p * d₀)) / (c_δ * r ^ d₀) ≤
        (Kceilm * CD * Cδ) / r ^ E_exp := by
      have h1 := ceiling_le_mul n (a + d) m hDr1
      have h2 : ceiling n (a + d) m (CD / r ^ (p * d₀)) / (c_δ * r ^ d₀) ≤
          (Kceilm * CD * Cδ) / r ^ ((p + 1) * d₀) := by
        have hdiv := div_le_div_of_nonneg_right h1 (mul_pos hcδ_pos (pow_pos hr0 d₀)).le
        refine hdiv.trans (le_of_eq ?_)
        dsimp only [Cδ, Kceilm]
        rw [add_mul, one_mul, pow_add]
        field_simp [hcδ_pos.ne', (pow_pos hr0 (p * d₀)).ne', (pow_pos hr0 d₀).ne']
      refine h2.trans (hmul_pow (by have := zero_le_one.trans hCD1; positivity) ?_)
      dsimp only [E_exp]
      exact Nat.mul_le_mul_right d₀ (by nlinarith)
    have hconst_le : max (16 : ℝ) (2 ^ start m) ≤ max (16 : ℝ) (2 ^ start m) / r ^ E_exp := by
      rw [le_div_iff₀ (pow_pos hr0 E_exp)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0.le hr1)
    unfold explicitClockVal
    rw [hDr_eq, hCr_eq]
    dsimp only [K_T]
    refine max_le ?_ (hconst_le.trans (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hr0.le _)))
    refine max_le ?_ ?_
    · refine max_le ?_ ?_
      · exact hCimp_le.trans (div_le_div_of_nonneg_right
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) (pow_nonneg hr0.le _))
      · rw [hL_eq]
        exact hL_le.trans (div_le_div_of_nonneg_right
          (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) (pow_nonneg hr0.le _))
    · refine max_le ?_ ?_
      · exact hht_le.trans (div_le_div_of_nonneg_right
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) (pow_nonneg hr0.le _))
      · exact hhl_le.trans (div_le_div_of_nonneg_right
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) (pow_nonneg hr0.le _))
  obtain ⟨K_T, hKT1, hKT⟩ := hpoly
  let r : ℝ := min r₀ (1 / ((Cerr + 1) * K_T ^ power m))
  have hKT0 : 0 < K_T := zero_lt_one.trans_le hKT1
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_le_r0 : r ≤ r₀ := min_le_left _ _
  have hr_le_1 : r ≤ 1 := hr_le_r0.trans hr₀1
  have hr_small : r ≤ 1 / ((Cerr + 1) * K_T ^ power m) := min_le_right _ _
  obtain ⟨Z, hZK, hZδ, hZB, hZD, hguard1, hI, Hrun⟩ := hsetup r hr_pos hr_le_r0
  have hclock_le : explicitClockVal n a d k m (KNj / (c₁ * r ^ d₀) ^ (p * (j₀ + 1)))
      Z.B Z.D Z.δ ≤ K_T / r ^ E_exp := by
    rw [hZB, hZD, hZδ]
    exact hKT r hr_pos hr_le_1
  have hclock_pos : 0 < explicitClockVal n a d k m (KNj / (c₁ * r ^ d₀) ^ (p * (j₀ + 1)))
      Z.B Z.D Z.δ := by
    have h16 : (16 : ℝ) ≤ explicitClockVal n a d k m (KNj / (c₁ * r ^ d₀) ^ (p * (j₀ + 1)))
        Z.B Z.D Z.δ := (le_max_left 16 (2 ^ start m)).trans (le_max_right _ _)
    linarith
  have hinv_le : Cerr * r ^ (M + 1) ≤
      1 / explicitClockVal n a d k m (KNj / (c₁ * r ^ d₀) ^ (p * (j₀ + 1))) Z.B Z.D Z.δ ^ power m := by
    have h1 : 1 / (K_T / r ^ E_exp) ^ power m ≤
        1 / explicitClockVal n a d k m (KNj / (c₁ * r ^ d₀) ^ (p * (j₀ + 1))) Z.B Z.D Z.δ ^ power m :=
      one_div_le_one_div_of_le (pow_pos hclock_pos _) (pow_le_pow_left₀ hclock_pos.le hclock_le _)
    refine le_trans ?_ h1
    rw [div_pow, one_div_div, ← pow_mul]
    have hrpow : r ^ (M + 1) ≤ r * r ^ (E_exp * power m) := by
      rw [← pow_succ']
      exact pow_le_pow_of_le_one hr_pos.le hr_le_1 (by omega)
    have hC_r : Cerr * r ≤ 1 / K_T ^ power m := by
      have h1' : Cerr * r ≤ (Cerr + 1) * r := by linarith
      have h2' : (Cerr + 1) * r ≤ 1 / K_T ^ power m := by
        calc
          (Cerr + 1) * r ≤ (Cerr + 1) * (1 / ((Cerr + 1) * K_T ^ power m)) :=
            mul_le_mul_of_nonneg_left hr_small (by linarith)
          _ = 1 / K_T ^ power m := by field_simp [(show Cerr + 1 ≠ 0 by linarith), (pow_pos hKT0 _).ne']
      exact h1'.trans h2'
    calc
      Cerr * r ^ (M + 1) ≤ Cerr * (r * r ^ (E_exp * power m)) := mul_le_mul_of_nonneg_left hrpow hCerr0
      _ = (Cerr * r) * r ^ (E_exp * power m) := by ring
      _ ≤ (1 / K_T ^ power m) * r ^ (E_exp * power m) :=
            mul_le_mul_of_nonneg_right hC_r (pow_nonneg hr_pos.le _)
      _ = r ^ (E_exp * power m) / K_T ^ power m := by ring
  have hsmall_k : Gromov.Nash.Small k
      ((fun x => sqPhi c (rescaleMap a d r X) x + χ x • (g₀ - sqPhi c X (r • x))) -
        sqPhi c (rescaleMap a d r X))
      (1 / explicitClockVal n a d k m (KNj / (c₁ * r ^ d₀) ^ (p * (j₀ + 1))) Z.B Z.D Z.δ ^ power m) := by
    have hsub : (fun x => sqPhi c (rescaleMap a d r X) x + χ x • (g₀ - sqPhi c X (r • x))) -
        sqPhi c (rescaleMap a d r X) = fun x => χ x • (g₀ - sqPhi c X (r • x)) := by
      funext x; simp
    rw [hsub]
    intro x
    exact ((hCerr r hr_pos hr_le_1 x).mono hk_ord le_rfl).mono le_rfl hinv_le
  obtain ⟨u, hu_sm, _, hu_small, hu_eq⟩ := Hrun hsmall_k
  refine ⟨r, u, hr_pos, hr_le_r0, hu_sm, ?_, ?_, ?_⟩
  · intro x
    have hδ_le : Z.δ ≤ ε_u := by
      rw [hZδ]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_le_1) hcδ_pos.le).trans (by linarith)
    exact (hu_small x).mono le_rfl hδ_le
  · intro x hx
    have h := congrFun hu_eq x
    have hχ1 : χ x = 1 := boxBump_one zero_lt_one (by norm_num) hx
    have hsc : sqPhi c (rescaleMap a d r X) x = sqPhi c X (r • x) :=
      sqPhi_rescaleMap hr_pos.ne' hX.contDiffAt
    rw [h, hχ1, one_smul, hsc, add_sub_cancel]
  · intro x hx
    exact hguard1 x hx u hu_sm.contDiffAt (hu_small x)

end RescaledInversion

section LocalRealization

variable {n a d k : ℕ} {c : Assignment a d}

lemma contDiff_affine_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : R n → F} (hg : ContDiff ℝ ∞ g) (x₀ : R n) (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    ContDiff ℝ ∞ (fun y : R n => g (x₀ + lam • A.mulVec y)) := by
  let L : R n →L[ℝ] R n := (Matrix.mulVecLin A).toContinuousLinearMap
  have h1 : ContDiff ℝ ∞ (fun y : R n => x₀ + lam • L y) :=
    contDiff_const.add (contDiff_const.smul L.contDiff)
  exact hg.comp h1

lemma partialDeriv_affine_pullback {f : R n → ℝ} (hf : Differentiable ℝ f)
    (x₀ : R n) (B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (y : R n) (i : Fin n) :
    partialDeriv (fun z : R n => lam * f (lam⁻¹ • B.mulVec (z - x₀))) i y =
      if lam = 0 then 0 else
        ∑ k : Fin n, B k i * partialDeriv f k (lam⁻¹ • B.mulVec (y - x₀)) := by
  by_cases hlam : lam = 0
  · subst hlam; simp [partialDeriv]
  · simp only [hlam, ↓reduceIte]
    let L : R n →L[ℝ] R n := lam⁻¹ • (Matrix.mulVecLin B).toContinuousLinearMap
    let aff : R n → R n := fun z => L (z - x₀)
    have haff_fderiv : HasFDerivAt aff L y := by
      have hsub : HasFDerivAt (fun z : R n => z - x₀) (ContinuousLinearMap.id ℝ (R n)) y :=
        (hasFDerivAt_id y).sub_const x₀
      simpa using L.hasFDerivAt.comp y hsub
    have hcomp : HasFDerivAt (fun z : R n => f (aff z)) ((fderiv ℝ f (aff y)).comp L) y :=
      (hf (aff y)).hasFDerivAt.comp y haff_fderiv
    have hmul : HasFDerivAt (fun z : R n => lam * f (aff z))
        (lam • ((fderiv ℝ f (aff y)).comp L)) y := by
      simpa [smul_eq_mul] using hcomp.const_smul lam
    have hfn : (fun z : R n => lam * f (lam⁻¹ • B.mulVec (z - x₀))) = fun z => lam * f (aff z) := by
      funext z; simp [aff, L]
    unfold partialDeriv
    rw [hfn, hmul.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    have hLv : L (basisVector i) = ∑ k : Fin n, (lam⁻¹ * B k i) • basisVector k := by
      funext j
      simp only [L, ContinuousLinearMap.smul_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, basisVector]
      rw [Matrix.mulVec, dotProduct]
      have hsum1 : ∑ m : Fin n, B j m * Pi.single i (1 : ℝ) m = B j i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hm; simp [Pi.single_eq_of_ne hm]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hsum2 : ∑ k : Fin n, lam⁻¹ * B k i * Pi.single k (1 : ℝ) j = lam⁻¹ * B j i := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne (Ne.symm hk)]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum1, hsum2]
    rw [hLv, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    have : lam * (lam⁻¹ * B k i * fderiv ℝ f (aff y) (basisVector k)) =
        (lam * lam⁻¹) * (B k i * fderiv ℝ f (aff y) (basisVector k)) := by ring
    rw [this, mul_inv_cancel₀ hlam, one_mul]
    rfl

lemma local_realization_of_flat_base (S : GenMachine (sqOp c) k)
    {X_flat : R n → R (a + d)} (hXf : ContDiff ℝ ∞ X_flat)
    {g₀ : Matrix (Fin n) (Fin n) ℝ} (hg₀_pd : g₀.PosDef)
    (hflat : ∀ x ∈ Metric.closedBall (0 : R n) 1, sqPhi c X_flat x = fun i j => g₀ i j)
    (hdom : ∀ x ∈ Metric.closedBall (0 : R n) 1, jet k X_flat x ∈ S.domain)
    (hw_pos : ∀ x ∈ Metric.closedBall (0 : R n) 1, ∀ i : Fin a, 0 < X_flat x (Fin.castAdd d i))
    {r_pert : ℝ} (hr_pert : 0 < r_pert)
    {g : R n → Matrix (Fin n) (Fin n) ℝ} {x₀ : R n}
    (hg : ContDiff ℝ ∞ g) (hg_symm : ∀ x, (g x).IsSymm) (hg_pd : (g x₀).PosDef) :
    ∃ (O : Set (R n)) (A : (Matrix (Fin n) (Fin n) ℝ)ˣ) (lam : ℝ) (u : R n → R (a + d)),
      IsOpen O ∧ x₀ ∈ O ∧ 0 < lam ∧ ContDiff ℝ ∞ u ∧ Gromov.Nash.Small (k + 1) u r_pert ∧
      (∀ y ∈ O, lam⁻¹ • (A⁻¹.val).mulVec (y - x₀) ∈ Metric.closedBall (0 : R n) (1 / 2 : ℝ)) ∧
      (∀ y ∈ O, ∀ i : Fin a, 0 < (X_flat + u) (lam⁻¹ • (A⁻¹.val).mulVec (y - x₀)) (Fin.castAdd d i)) ∧
      (∀ y ∈ O, g y = weightedPullbackMat c
        (fun z i => (X_flat + u) (lam⁻¹ • (A⁻¹.val).mulVec (z - x₀)) (Fin.castAdd d i))
        (fun z r => lam * (X_flat + u) (lam⁻¹ • (A⁻¹.val).mulVec (z - x₀)) (Fin.natAdd a r)) y) := by
  obtain ⟨A₀, hA₀⟩ := Wave3.Pullbacks.Frame.align hg_pd hg₀_pd
  let A : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨A₀.valᵀ, (A₀⁻¹).valᵀ, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  have hAtGA : A.valᵀ * g x₀ * A.val = g₀ := by
    change (A₀.valᵀ)ᵀ * g x₀ * A₀.valᵀ = g₀
    rw [Matrix.transpose_transpose]
    exact hA₀
  have hK : IsCompact (Metric.closedBall (0 : R n) (3 / 4 : ℝ)) := isCompact_closedBall 0 (3 / 4 : ℝ)
  have hL : IsCompact (Metric.closedBall (0 : R n) 1) := isCompact_closedBall 0 1
  have hKL : Metric.closedBall (0 : R n) (3 / 4 : ℝ) ⊆ interior (Metric.closedBall (0 : R n) 1) := by
    intro x hx
    have hball : Metric.ball (0 : R n) 1 ⊆ interior (Metric.closedBall (0 : R n) 1) :=
      interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    linarith
  have hw_min : ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ x ∈ Metric.closedBall (0 : R n) 1, ∀ i : Fin a,
      w₀ ≤ X_flat x (Fin.castAdd d i) := by
    by_cases ha : a = 0
    · refine ⟨1, zero_lt_one, fun _ _ i => Fin.elim0 (ha ▸ i)⟩
    · have hper (i : Fin a) : ∃ m_i : ℝ, 0 < m_i ∧ ∀ x ∈ Metric.closedBall (0 : R n) 1,
          m_i ≤ X_flat x (Fin.castAdd d i) := by
        obtain ⟨x_min, hx_min, hle⟩ := hL.exists_isMinOn
          ⟨0, Metric.mem_closedBall_self zero_le_one⟩
          (((continuous_apply (Fin.castAdd d i)).comp hXf.continuous).continuousOn)
        exact ⟨X_flat x_min (Fin.castAdd d i), hw_pos x_min hx_min i, fun x hx => hle hx⟩
      choose m_i hm_pos hm_le using hper
      let w₀ : ℝ := Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero ha⟩, Finset.mem_univ _⟩ m_i
      refine ⟨w₀, (Finset.lt_inf'_iff _).mpr fun i _ => hm_pos i, fun x hx i => ?_⟩
      exact (Finset.inf'_le m_i (Finset.mem_univ i)).trans (hm_le i x hx)
  obtain ⟨w₀, hw₀_pos, hw₀_le⟩ := hw_min
  let r_use : ℝ := min r_pert (w₀ / 2)
  have hr_use : 0 < r_use := lt_min hr_pert (half_pos hw₀_pos)
  obtain ⟨ε, hε, Hloc⟩ := localized_gen S (m := k + 1) le_rfl hK hL hKL
    (fun x _ => Reg.of_global hXf) hdom hr_use
  let s : ℕ := lossGen (k + 1) 1
  let χ : R n → ℝ := boxBump (1 / 2 : ℝ) (3 / 4 : ℝ) (by norm_num) (by norm_num)
  have hχ_sm : ContDiff ℝ ∞ χ := contDiff_boxBump (by norm_num) (by norm_num)
  let h_base : R n → Mat n := fun y =>
    fun i j => (A.valᵀ * g (x₀ + A.val.mulVec y) * A.val - g₀) i j
  have hh_sm : ContDiff ℝ ∞ h_base := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    have hcomp := contDiff_affine_comp hg x₀ A.val 1
    have h1 : ContDiff ℝ ∞ (fun y : R n => (A.valᵀ * g (x₀ + A.val.mulVec y) * A.val) i j) := by
      have heq : (fun y : R n => (A.valᵀ * g (x₀ + A.val.mulVec y) * A.val) i j) =
          fun y => ∑ p : Fin n, ∑ q : Fin n, A.val p i * g (x₀ + A.val.mulVec y) p q * A.val q j := by
        funext y
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [heq]
      refine ContDiff.sum fun p _ => ContDiff.sum fun q _ => ?_
      have hgpq : ContDiff ℝ ∞ (fun y : R n => g (x₀ + A.val.mulVec y) p q) := by
        have hcomp1 : ContDiff ℝ ∞ (fun y : R n => g (x₀ + A.val.mulVec y)) := by
          simpa using hcomp
        exact ((contDiff_apply ℝ ℝ q).comp ((contDiff_apply ℝ ℝ p).comp hcomp1))
      exact (contDiff_const.mul hgpq).mul contDiff_const
    exact h1.sub contDiff_const
  have hh0 : h_base 0 = 0 := by
    funext i j
    simp [h_base, Matrix.mulVec_zero, hAtGA]
  have hh_van : ∀ l < 1, iteratedFDeriv ℝ l h_base 0 = 0 := by
    intro l hl
    have hl0 : l = 0 := by omega
    subst hl0
    ext v
    simp [iteratedFDeriv_zero_apply, hh0]
  obtain ⟨Bχ, hBχ1, hBχ⟩ := compact_control (isCompact_closedBall (0 : R n) 1)
    (fun x _ => hχ_sm.contDiffAt) s
  obtain ⟨Bh, hBh1, hBh⟩ := compact_control (isCompact_closedBall (0 : R n) 1)
    (fun x _ => hh_sm.contDiffAt) s
  obtain ⟨Ch0, hCh0, hCh_lip⟩ := taylor_vanishing_bound hh_sm 1 hh_van 1 zero_le_one
  let C_dil : ℝ := max Ch0 Bh
  have hCdil0 : 0 ≤ C_dil := hCh0.trans (le_max_left _ _)
  let lam : ℝ := min 1 (ε / (2 ^ s * Bχ * (C_dil + 1)))
  have hBχ0 : 0 < Bχ := zero_lt_one.trans_le hBχ1
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hlam_bd : lam ≤ ε / (2 ^ s * Bχ * (C_dil + 1)) := min_le_right _ _
  let e_lam : R n → Mat n := fun x => χ x • h_base (lam • x)
  have he_sm : ContDiff ℝ ∞ e_lam := hχ_sm.smul (hh_sm.comp (contDiff_const.smul contDiff_id))
  have he_symm : ∀ x, IsSymMat (e_lam x) := by
    intro x i j
    have hA_symm : (A.valᵀ * g (x₀ + A.val.mulVec (lam • x)) * A.val).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (hg_symm _).eq, Matrix.mul_assoc]
    have hg0_symm : g₀.IsSymm := hg₀_pd.isHermitian.isSymm
    dsimp only [e_lam, h_base]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.sub_apply]
    have h1 : (A.valᵀ * g (x₀ + A.val.mulVec (lam • x)) * A.val) i j =
        (A.valᵀ * g (x₀ + A.val.mulVec (lam • x)) * A.val) j i :=
      congrFun (congrFun hA_symm.eq j) i |>.symm
    have h2 : g₀ i j = g₀ j i := congrFun (congrFun hg0_symm.eq j) i |>.symm
    rw [h1, h2]
  have he_off : Off (Metric.closedBall (0 : R n) (3 / 4 : ℝ)) e_lam := by
    intro x hx
    have h0 : χ x = 0 := boxBump_off (by norm_num) (by norm_num) x hx
    simp [e_lam, h0]
  have he_small : Gromov.Nash.Small s e_lam ε := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : R n) (3 / 4 : ℝ)
    · have hx1 : x ∈ Metric.closedBall (0 : R n) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢; linarith
      have hctrl_h : Control s (fun y => h_base (lam • y)) x (C_dil * lam) := by
        intro l hl
        have hlx1 : lam • x ∈ Metric.closedBall (0 : R n) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right] at hx1 ⊢
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]; nlinarith
        cases l with
        | zero =>
          rw [norm_iteratedFDeriv_zero]
          have h1 := hCh_lip (lam • x) hlx1
          rw [pow_one, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos] at h1
          rw [Metric.mem_closedBall, dist_zero_right] at hx1
          calc
            ‖h_base (lam • x)‖ ≤ Ch0 * (lam * ‖x‖) := h1
            _ ≤ Ch0 * (lam * 1) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hx1 hlam_pos.le) hCh0
            _ = Ch0 * lam := by ring
            _ ≤ C_dil * lam := mul_le_mul_of_nonneg_right (le_max_left _ _) hlam_pos.le
        | succ l =>
          have h1 := iteratedFDeriv_comp_smul hh_sm lam (l + 1) x
          rw [abs_of_pos hlam_pos] at h1
          have h2 : ‖iteratedFDeriv ℝ (l + 1) h_base (lam • x)‖ ≤ Bh := hBh (lam • x) hlx1 (l + 1) hl
          have hpow : lam ^ (l + 1) ≤ lam := by
            rw [pow_succ']
            exact mul_le_of_le_one_right hlam_pos.le (pow_le_one₀ hlam_pos.le hlam1)
          calc
            ‖iteratedFDeriv ℝ (l + 1) (fun y => h_base (lam • y)) x‖
                ≤ lam ^ (l + 1) * Bh := h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hlam_pos.le _))
            _ ≤ lam * Bh := mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hBh1)
            _ = Bh * lam := by ring
            _ ≤ C_dil * lam := mul_le_mul_of_nonneg_right (le_max_right _ _) hlam_pos.le
      have hsm := control_smul_normed hχ_sm.contDiffAt
        (hh_sm.comp (contDiff_const.smul contDiff_id)).contDiffAt (hBχ x hx1) hctrl_h
      refine hsm.mono le_rfl ?_
      have h1 : 2 ^ s * Bχ * (C_dil * lam) ≤ 2 ^ s * Bχ * (C_dil + 1) * lam := by
        have : 0 ≤ 2 ^ s * Bχ * lam := by positivity
        nlinarith
      have h2 : 2 ^ s * Bχ * (C_dil + 1) * lam ≤ ε := by
        calc
          2 ^ s * Bχ * (C_dil + 1) * lam
              ≤ 2 ^ s * Bχ * (C_dil + 1) * (ε / (2 ^ s * Bχ * (C_dil + 1))) :=
                mul_le_mul_of_nonneg_left hlam_bd (by positivity)
          _ = ε := by
                have hne : 2 ^ s * Bχ * (C_dil + 1) ≠ 0 := by positivity
                field_simp [hne]
      exact h1.trans h2
    · have hev : e_lam =ᶠ[𝓝 x] 0 := he_off.near isClosed_closedBall hx
      rw [control_iff, jet_zero hev, norm_zero]
      exact hε.le
  obtain ⟨u, hu_sm, _, hu_small, hu_eq⟩ := Hloc (X := X_flat) (e := e_lam)
    (fun x _ => Reg.of_global hXf)
    (fun x _ => by
      rw [sub_self]
      intro l _
      cases l with
      | zero => simpa using hε.le
      | succ l => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l), norm_zero]; exact hε.le)
    he_sm he_symm he_off he_small
  let invAff : R n → R n := fun y => lam⁻¹ • (A⁻¹.val).mulVec (y - x₀)
  have hinvAff_cont : Continuous invAff :=
    continuous_const.smul ((Matrix.mulVecLin A⁻¹.val).toContinuousLinearMap.continuous.comp
      (continuous_id.sub continuous_const))
  let O : Set (R n) := invAff ⁻¹' Metric.ball (0 : R n) (1 / 2 : ℝ)
  have hO_open : IsOpen O := Metric.isOpen_ball.preimage hinvAff_cont
  have hx₀_O : x₀ ∈ O := by
    change invAff x₀ ∈ Metric.ball (0 : R n) (1 / 2 : ℝ)
    simp [invAff, Metric.mem_ball]
  refine ⟨O, A, lam, u, hO_open, hx₀_O, hlam_pos, hu_sm,
    fun x => (hu_small x).mono le_rfl (min_le_left _ _), ?_, ?_, ?_⟩
  · intro y hy
    exact Metric.ball_subset_closedBall hy
  · intro y hy i
    have hmem : invAff y ∈ Metric.closedBall (0 : R n) 1 := by
      have h1 : invAff y ∈ Metric.ball (0 : R n) (1 / 2 : ℝ) := hy
      rw [Metric.mem_ball, dist_zero_right] at h1
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hw_lo := hw₀_le (invAff y) hmem i
    have hu_bd : ‖u (invAff y) (Fin.castAdd d i)‖ ≤ w₀ / 2 := by
      have h0 := hu_small (invAff y) 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at h0
      exact ((norm_le_pi_norm (u (invAff y)) (Fin.castAdd d i)).trans h0).trans (min_le_right _ _)
    rw [Real.norm_eq_abs] at hu_bd
    have h1 := neg_abs_le (u (invAff y) (Fin.castAdd d i))
    simp only [Pi.add_apply]
    linarith
  · intro y hy
    have hball : invAff y ∈ Metric.closedBall (0 : R n) (1 / 2 : ℝ) := Metric.ball_subset_closedBall hy
    have hball1 : invAff y ∈ Metric.closedBall (0 : R n) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hball ⊢; linarith
    have hsq_eq := congrFun hu_eq (invAff y)
    have hχ1 : χ (invAff y) = 1 := boxBump_one (by norm_num) (by norm_num) hball
    have hfl := hflat (invAff y) hball1
    have hinv_cancel : x₀ + A.val.mulVec (lam • invAff y) = y := by
      dsimp only [invAff]
      rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul, Matrix.mulVec_mulVec,
        Units.mul_inv, Matrix.one_mulVec, add_sub_cancel]
    have hsq_val : ∀ p q : Fin n,
        sqPhi c (X_flat + u) (invAff y) p q = (A.valᵀ * g y * A.val) p q := by
      intro p q
      have hpq := congrFun (congrFun hsq_eq p) q
      simp only [Pi.add_apply, e_lam, hχ1, one_smul, h_base, hinv_cancel, hfl, Matrix.sub_apply] at hpq
      linarith
    ext i j
    unfold weightedPullbackMat
    simp only [Matrix.of_apply]
    have hXu : ContDiff ℝ ∞ (X_flat + u) := hXf.add hu_sm
    have hpd (r : Fin d) (l : Fin n) :
        partialDeriv (fun z => lam * (X_flat + u) (lam⁻¹ • (A⁻¹.val).mulVec (z - x₀)) (Fin.natAdd a r)) l y =
          ∑ k : Fin n, A⁻¹.val k l * zDeriv (X_flat + u) r k (invAff y) := by
      have hdiff : Differentiable ℝ (fun z => (X_flat + u) z (Fin.natAdd a r)) :=
        ((contDiff_apply ℝ ℝ (Fin.natAdd a r)).comp hXu).differentiable (by simp)
      rw [partialDeriv_affine_pullback hdiff x₀ A⁻¹.val lam y l, if_neg hlam_pos.ne']
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hdXu := hXu.differentiable (by simp) (invAff y)
      simpa [partialDeriv, zDeriv, d1] using d1_eval_coord hdXu k (Fin.natAdd a r)
    have hrhs : (∑ r : Fin d,
        (match c r with
          | none => (1 : ℝ)
          | some a₀ => ((X_flat + u) (invAff y) (Fin.castAdd d a₀)) ^ 2) *
        (partialDeriv (fun z => lam * (X_flat + u) (lam⁻¹ • (A⁻¹.val).mulVec (z - x₀)) (Fin.natAdd a r)) i y *
         partialDeriv (fun z => lam * (X_flat + u) (lam⁻¹ • (A⁻¹.val).mulVec (z - x₀)) (Fin.natAdd a r)) j y)) =
        ∑ p : Fin n, ∑ q : Fin n, A⁻¹.val p i * A⁻¹.val q j * sqPhi c (X_flat + u) (invAff y) p q := by
      simp_rw [hpd, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold sqPhi wVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      cases c r <;> ring
    change g y i j = _
    rw [hrhs]
    have hmat : ((A⁻¹.val)ᵀ * (A.valᵀ * g y * A.val) * A⁻¹.val) i j = g y i j := by
      have h1 : (A⁻¹.val)ᵀ * A.valᵀ = 1 := by
        rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      have h2 : (A⁻¹.val)ᵀ * (A.valᵀ * g y * A.val) * A⁻¹.val =
          ((A⁻¹.val)ᵀ * A.valᵀ) * g y * (A.val * A⁻¹.val) := by
        simp only [Matrix.mul_assoc]
      rw [h2, h1, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
    rw [← hmat]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hsq_val p q]
    ring

end LocalRealization

end ConformalDecomposition
end


