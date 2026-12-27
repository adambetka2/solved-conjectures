module

public import SquareGap.TwoLinks
public import SquareGap.LogPartition
public import StrongCouplingGap.PlaquetteMarginal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

namespace Results.YMSquareBound

section Marginal

variable {E : Type*} [Fintype E] [DecidableEq E]

def marg (S : Fun E) (e : E) : Fun E where
  toFun U := Real.log (singleLinkZ S e U)
  continuous_toFun := by
    refine Continuous.log ?_ fun U => (singleLinkZ_pos (measurable S) (bounded S) e U).ne'
    exact continuous_average (S.continuous.comp (_root_.continuous_update e)).rexp

lemma exp_marg (S : Fun E) (e : E) (U : E → SU2) : Real.exp (marg S e U) = singleLinkZ S e U :=
  Real.exp_log (singleLinkZ_pos (measurable S) (bounded S) e U)

lemma marg_update (S : Fun E) (e : E) (U : E → SU2) (u : SU2) : marg S e (Function.update U e u) = marg S e U := by
  change Real.log (singleLinkZ S e (Function.update U e u)) = Real.log (singleLinkZ S e U)
  unfold singleLinkZ
  simp_rw [Function.update_idem]

lemma marg_free {S : Fun E} {e d : E} (hed : e ≠ d) (h : ∀ U u, S (Function.update U d u) = S U) (U : E → SU2)
    (u : SU2) : marg S e (Function.update U d u) = marg S e U := by
  change Real.log (singleLinkZ S e (Function.update U d u)) = Real.log (singleLinkZ S e U)
  unfold singleLinkZ
  simp_rw [Function.update_comm hed.symm, h]

lemma integral_split (e : E) (H : Fun E) :
    ∫ U, H U ∂piHaar E = ∫ U, (∫ u, H (Function.update U e u) ∂su2Haar) ∂piHaar E := by
  have cont : Continuous fun U : E → SU2 => ∫ u, H (Function.update U e u) ∂su2Haar :=
    continuous_average (H.continuous.comp (_root_.continuous_update e))
  rw [integral_piHaar_update e (measurable H) (bounded H),
    integral_piHaar_update e cont.measurable (bounded_of_continuous cont)]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  have h : ∀ u w : SU2, Function.update ((piUpdateEquiv e).symm (V, u)) e w = (piUpdateEquiv e).symm (V, w) :=
    fun u w => by
      funext d
      by_cases hd : d = e
      · subst hd; simp [piUpdateEquiv]
      · simp [piUpdateEquiv, hd]
  simp_rw [h]
  simp

theorem expect_marg (S : Fun E) (e : E) {F : Fun E} (hF : ∀ U u, F (Function.update U e u) = F U) :
    gibbsExpect (marg S e) F = gibbsExpect S F := by
  have num : ∀ G : Fun E, (∀ U u, G (Function.update U e u) = G U) →
      ∫ U, G U * Real.exp (marg S e U) ∂piHaar E = ∫ U, G U * Real.exp (S U) ∂piHaar E := fun G hG => by
    refine Eq.trans ?_ (integral_split e ⟨fun U => G U * Real.exp (S U), G.continuous.mul S.continuous.rexp⟩).symm
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change G U * Real.exp (marg S e U) = ∫ u, G (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar
    simp_rw [hG, exp_marg]
    rw [integral_const_mul]; rfl
  have den : gibbsPartition (marg S e) = gibbsPartition S := by
    have := num 1 fun _ _ => rfl
    simpa [gibbsPartition, gibbsWeight] using this
  unfold gibbsExpect
  rw [den]
  congr 1
  exact num F hF

lemma log_shift {X Y : SU2 → ℝ} (cX : Continuous X) (cY : Continuous Y) {c m : ℝ} (up : ∀ u, X u ≤ Y u + c)
    (low : ∫ u, (Y u + c - X u) * Real.exp (Y u) ∂su2Haar ≤ m * ∫ u, Real.exp (Y u) ∂su2Haar) :
    c - m ≤ Real.log (∫ u, Real.exp (X u) ∂su2Haar) - Real.log (∫ u, Real.exp (Y u) ∂su2Haar) ∧
      Real.log (∫ u, Real.exp (X u) ∂su2Haar) - Real.log (∫ u, Real.exp (Y u) ∂su2Haar) ≤ c := by
  have iX := integrable_haar cX.rexp
  have iY := integrable_haar cY.rexp
  have pos : ∀ {Z : SU2 → ℝ}, Continuous Z → 0 < ∫ u, Real.exp (Z u) ∂su2Haar := fun {Z} hZ => by
    have := singleLinkZ_pos (S := fun W : Unit → SU2 => Z (W ())) (hZ.comp (continuous_apply ())).measurable
      (bounded_of_continuous (hZ.comp (continuous_apply ()))) () fun _ => 1
    simpa [singleLinkZ] using this
  have pX := pos cX
  have pY := pos cY
  constructor
  · have cq : Continuous fun u => (Y u + c - X u) * Real.exp (Y u) := ((cY.add continuous_const).sub cX).mul cY.rexp
    have point : ∀ u, Real.exp (c - m) * ((1 + m) * Real.exp (Y u) - (Y u + c - X u) * Real.exp (Y u)) ≤ Real.exp (X u) :=
      fun u => by
        have h1 := Real.add_one_le_exp (m - (Y u + c - X u))
        have e : Real.exp (X u) = Real.exp (c - m) * (Real.exp (Y u) * Real.exp (m - (Y u + c - X u))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (Y u)).le]
    have h2 := integral_mono (((iY.const_mul (1 + m)).sub (integrable_haar cq)).const_mul (Real.exp (c - m))) iX point
    simp only [Pi.sub_apply] at h2
    rw [integral_const_mul, integral_sub (iY.const_mul _) (integrable_haar cq), integral_const_mul] at h2
    have h3 : Real.exp (c - m) * ∫ u, Real.exp (Y u) ∂su2Haar ≤ ∫ u, Real.exp (X u) ∂su2Haar :=
      (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans h2
    have h4 := Real.log_le_log (mul_pos (Real.exp_pos _) pY) h3
    rw [Real.log_mul (Real.exp_pos _).ne' pY.ne', Real.log_exp] at h4
    linarith
  · have h2 : ∫ u, Real.exp (X u) ∂su2Haar ≤ Real.exp c * ∫ u, Real.exp (Y u) ∂su2Haar := by
      rw [← integral_const_mul]
      refine integral_mono iX (iY.const_mul _) fun u => ?_
      beta_reduce
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [up u])
    have h4 := Real.log_le_log pX h2
    rw [Real.log_mul (Real.exp_pos _).ne' pY.ne', Real.log_exp] at h4
    linarith

end Marginal

section Square

lemma exists_dir (v : Fin 4 → ℝ) : ∃ n : SU2, v = fun j => √(qnormSq v) * n.1 j := by
  rcases (qnormSq_nonneg v).eq_or_lt with h | h
  · refine ⟨1, funext fun j => ?_⟩
    rw [← h, Real.sqrt_zero, zero_mul]
    have e : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 = 0 := h.symm
    fin_cases j <;> simp <;> nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2),
      mul_self_nonneg (v 3)]
  · have hr : 0 < √(qnormSq v) := Real.sqrt_pos.mpr h
    have r2 : √(qnormSq v) ^ 2 = qnormSq v := Real.sq_sqrt h.le
    refine ⟨⟨fun j => v j / √(qnormSq v), ?_⟩, funext fun j => by simp only; field_simp⟩
    have : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = √(qnormSq v) ^ 2 := by rw [r2]; unfold qnormSq qdot; ring
    field_simp; linarith

def outer (h : Fin 4 → Fin 4 → ℝ) (k : Fin 4) (U : Fin 4 → SU2) : ℝ := ∑ j ∈ univ.erase k, qdot (U j).1 (h j)

lemma square_update (b : ℝ) (h : Fin 4 → Fin 4 → ℝ) (k : Fin 4) (U : Fin 4 → SU2) (u : SU2) :
    squareAction b h (Function.update U k u) =
      qdot u.1 (fun j => h k j + b * (staple k U).1 j) + outer h k U := by
  change b * SU2.normTrace (square (Function.update U k u)) + ∑ j, qdot (Function.update U k u j).1 (h j) = _
  rw [square_staple, ← add_sum_erase _ _ (mem_univ k), Function.update_self,
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
  have : qdot u.1 (fun j => h k j + b * (staple k U).1 j) = qdot u.1 (h k) + b * qdot u.1 (staple k U).1 := by
    simp only [qdot]; ring
  rw [this]; unfold outer; ring

lemma marg_square (b : ℝ) (h : Fin 4 → Fin 4 → ℝ) (k : Fin 4) (U : Fin 4 → SU2) :
    marg (squareAction b h) k U = psiSU2 (qnormSq fun j => h k j + b * (staple k U).1 j) + outer h k U := by
  rw [← log_su2Z_eq_psiSU2, ← Real.log_exp (outer h k U), ← Real.log_mul (weight_pos _).ne' (Real.exp_pos _).ne']
  change Real.log (∫ u : SU2, Real.exp (squareAction b h (Function.update U k u)) ∂su2Haar) = _
  congr 1
  simp_rw [square_update, Real.exp_add]
  rw [integral_mul_const]; rfl

def drop (b r : ℝ) : ℝ := 2 * (b * r) * psiSU2' (r ^ 2 + b ^ 2)

def sag (b r : ℝ) : ℝ := 2 / 3 * bend (r ^ 2 + b ^ 2) + 1 / 3 * bend ((r - b) ^ 2)

lemma sag_nonneg (b r : ℝ) : 0 ≤ sag b r := by
  unfold sag; have := bend_nonneg (r ^ 2 + b ^ 2); have := bend_nonneg ((r - b) ^ 2); positivity

lemma abs_trace_square (U : Fin 4 → SU2) : |SU2.normTrace (square U)| ≤ 1 := SU2.abs_normTrace_le_one _

theorem integrate_sharp {b B : ℝ} (hb : 0 ≤ b) (h : Fin 4 → Fin 4 → ℝ) (k : Fin 4)
    (hB : sag b √(qnormSq (h k)) ≤ B) : ∃ (n : SU2) (c : ℝ), ∀ U : Fin 4 → SU2,
      0 ≤ squareAction (drop b √(qnormSq (h k))) h (Function.update U k n) + c - marg (squareAction b h) k U ∧
        squareAction (drop b √(qnormSq (h k))) h (Function.update U k n) + c - marg (squareAction b h) k U ≤
          2 * B * (b * √(qnormSq (h k))) ^ 2 * SU2.normTrace (square (Function.update U k n)) ^ 2 := by
  obtain ⟨n, hn⟩ := exists_dir (h k)
  set r := √(qnormSq (h k))
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r ^ 2 = qnormSq (h k) := Real.sq_sqrt (qnormSq_nonneg _)
  have B0 : 0 ≤ B := (sag_nonneg _ _).trans hB
  set T := r ^ 2 + b ^ 2
  refine ⟨n, psiSU2 T - r, fun U => ?_⟩
  set s := SU2.normTrace (square (Function.update U k n))
  have s1 := abs_le.mp (abs_trace_square (Function.update U k n))
  have hs : qdot n.1 (staple k U).1 = s := (square_staple U k n).symm
  have norm : qnormSq (fun j => h k j + b * (staple k U).1 j) = T + 2 * (b * r) * s := by
    have h1 : qnormSq (fun j => h k j + b * (staple k U).1 j) =
        qnormSq (h k) + b ^ 2 * qnormSq (staple k U).1 + 2 * b * qdot (h k) (staple k U).1 := by
      unfold qnormSq qdot; ring
    have h2 : qdot (h k) (staple k U).1 = r * qdot n.1 (staple k U).1 := by
      conv_lhs => rw [hn]
      unfold qdot; ring
    rw [h1, h2, qnormSq_su2, hs, ← r2]; ring
  have self : qdot n.1 (h k) = r := by
    have : qdot n.1 (h k) = r * qnormSq n.1 := by
      conv_lhs => rw [hn]
      unfold qnormSq qdot; ring
    rw [this, qnormSq_su2, mul_one]
  have frozen : squareAction (drop b r) h (Function.update U k n) = drop b r * s + r + outer h k U := by
    rw [square_update]
    have : qdot n.1 (fun j => h k j + drop b r * (staple k U).1 j) =
        qdot n.1 (h k) + drop b r * qdot n.1 (staple k U).1 := by unfold qdot; ring
    rw [this, self, hs]; ring
  rw [marg_square, norm, frozen]
  have e : drop b r * s + r + outer h k U + (psiSU2 T - r) - (psiSU2 (T + 2 * (b * r) * s) + outer h k U) =
      -(psiSU2 (T + 2 * (b * r) * s) - psiSU2 T - psiSU2' T * (2 * (b * r) * s)) := by unfold drop; ring
  rw [e]
  have w0 : 0 ≤ b * r := mul_nonneg hb r0
  rcases w0.eq_or_lt with hz | hz
  · rw [← hz]; simp
  have lo1 : (r - b) ^ 2 < T := by simp only [T]; nlinarith
  have lo2 : (r - b) ^ 2 ≤ T + 2 * (b * r) * s := by simp only [T]; nlinarith [s1.1]
  have main := tangent (sq_nonneg (r - b)) ((sq_nonneg _).trans lo2) lo1 lo2 hB
  have d : T + 2 * (b * r) * s - T = 2 * (b * r) * s := by ring
  rw [d] at main
  constructor
  · linarith [main.2]
  · linarith [main.1]

theorem integrate {b B : ℝ} (hb : 0 ≤ b) (h : Fin 4 → Fin 4 → ℝ) (k : Fin 4)
    (hB : sag b √(qnormSq (h k)) ≤ B) : ∃ (n : SU2) (c : ℝ), ∀ U : Fin 4 → SU2,
      |marg (squareAction b h) k U - squareAction (drop b √(qnormSq (h k))) h (Function.update U k n) - c| ≤
        B * (b * √(qnormSq (h k))) ^ 2 := by
  obtain ⟨n, c, near⟩ := integrate_sharp hb h k hB
  refine ⟨n, c - B * (b * √(qnormSq (h k))) ^ 2, fun U => ?_⟩
  obtain ⟨h1, h2⟩ := near U
  have B0 : 0 ≤ B := (sag_nonneg _ _).trans hB
  have s1 := abs_le.mp (abs_trace_square (Function.update U k n))
  have sq : SU2.normTrace (square (Function.update U k n)) ^ 2 ≤ 1 := by nlinarith [s1.1, s1.2]
  have h3 := mul_le_mul_of_nonneg_left sq (mul_nonneg (mul_nonneg zero_le_two B0) (sq_nonneg (b * √(qnormSq (h k)))))
  rw [abs_le]
  constructor <;> linarith

lemma spread (V : Fin 4 → ℝ) (w : SU2) {t : ℝ} (ht : √(qnormSq V) ≤ t) :
    su2Expect V (fun u => qdot u.1 w.1 ^ 2) ≤ 1 / 4 + 3 / 4 * M2UB t := by
  set r := √(qnormSq V)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have main := su2_vmf_quad_qdot_eq V w.1
  rw [qnormSq_su2, su2Expect_sub_cont V (fun u : SU2 => qdot u.1 w.1 ^ 2) (fun _ => 1 / 4 * 1)
    ((continuous_qdot_su2 w.1).pow 2) continuous_const, su2Expect_const_all] at main
  have a0 := su2Aniso2_nonneg_all r0
  have a1 : su2Aniso2 r ≤ M2UB t := (su2Aniso2_le_M2UB r0).trans (M2UB_mono r0 ht)
  have dir : (if r = 0 then (0 : ℝ) else (qdot V w.1 / r) ^ 2) ≤ 1 := by
    split_ifs with h
    · exact zero_le_one
    · have hr : 0 < r := lt_of_le_of_ne r0 (Ne.symm h)
      rw [div_pow, div_le_one (by positivity), Real.sq_sqrt (qnormSq_nonneg V)]
      simpa [qnormSq_su2] using qdot_sq_le V w.1
  have h1 : su2Aniso2 r * ((if r = 0 then (0 : ℝ) else (qdot V w.1 / r) ^ 2) - 1 / 4 * 1) ≤ 3 / 4 * M2UB t := by
    calc _ ≤ su2Aniso2 r * (3 / 4) := mul_le_mul_of_nonneg_left (by linarith) a0
      _ ≤ _ := by linarith
  linarith

theorem integrate_twice {b B D t : ℝ} (hb : 0 ≤ b) (h : Fin 4 → Fin 4 → ℝ) {k l : Fin 4} (hkl : k ≠ l)
    (hB : sag b √(qnormSq (h k)) ≤ B)
    (hD : sag (drop b √(qnormSq (h k))) √(qnormSq (h l)) ≤ D) (hd : 0 ≤ drop b √(qnormSq (h k)))
    (ht : √(qnormSq (h l)) + drop b √(qnormSq (h k)) ≤ t) :
    ∃ (n m : SU2) (c : ℝ), ∀ U : Fin 4 → SU2,
      |marg (marg (squareAction b h) k) l U -
        squareAction (drop (drop b √(qnormSq (h k))) √(qnormSq (h l))) h
          (Function.update (Function.update U k n) l m) - c| ≤
        B * (b * √(qnormSq (h k))) ^ 2 * (1 / 4 + 3 / 4 * M2UB t) +
          D * (drop b √(qnormSq (h k)) * √(qnormSq (h l))) ^ 2 := by
  obtain ⟨n, c, hn⟩ := integrate_sharp hb h k hB
  obtain ⟨m, d, hm⟩ := integrate hd h l hD
  set θ := drop b √(qnormSq (h k))
  set e := B * (b * √(qnormSq (h k))) ^ 2 * (1 / 4 + 3 / 4 * M2UB t)
  have B0 : 0 ≤ B := (sag_nonneg _ _).trans hB
  refine ⟨n, m, c - e + d, fun U => ?_⟩
  set U' := Function.update U k n
  have comm : ∀ u : SU2, Function.update (Function.update U l u) k n = Function.update U' l u := fun u =>
    Function.update_comm hkl.symm u n U
  set X : SU2 → ℝ := fun u => marg (squareAction b h) k (Function.update U l u)
  set Y : SU2 → ℝ := fun u => squareAction θ h (Function.update U' l u)
  set V : Fin 4 → ℝ := fun j => h l j + θ * (staple l U').1 j
  have cX : Continuous X := continuous_slice _ l U
  have cY : Continuous Y := continuous_slice _ l U'
  have formY : ∀ u, Y u = qdot u.1 V + outer h l U' := fun u => square_update θ h l U' u
  have q0 : ∀ u, X u ≤ Y u + c := fun u => by have := (hn (Function.update U l u)).1; rw [comm] at this; linarith
  have q1 : ∀ u, Y u + c - X u ≤ 2 * B * (b * √(qnormSq (h k))) ^ 2 * qdot u.1 (staple l U').1 ^ 2 := fun u => by
    have := (hn (Function.update U l u)).2
    rwa [comm, square_staple] at this
  have size : √(qnormSq V) ≤ t := by
    refine le_trans ?_ ht
    have e1 : V = h l + θ • (staple l U').1 := by funext j; rfl
    calc √(qnormSq V) = qnorm (h l + θ • (staple l U').1) := by rw [e1]; rfl
      _ ≤ qnorm (h l) + qnorm (θ • (staple l U').1) := qnorm_add_le _ _
      _ = √(qnormSq (h l)) + θ := by rw [qnorm_smul, qnorm_su2, mul_one, abs_of_nonneg hd]; rfl
  have low : ∫ u, (Y u + c - X u) * Real.exp (Y u) ∂su2Haar ≤ 2 * e * ∫ u, Real.exp (Y u) ∂su2Haar := by
    have cw : Continuous fun u : SU2 => qdot u.1 (staple l U').1 ^ 2 := (continuous_qdot_su2 _).pow 2
    have split : ∀ g : SU2 → ℝ, ∫ u, g u * Real.exp (Y u) ∂su2Haar =
        Real.exp (outer h l U') * ∫ u, g u * Real.exp (qdot u.1 V) ∂su2Haar := fun g => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      beta_reduce
      rw [formY, Real.exp_add]; ring
    have step1 : ∫ u, (Y u + c - X u) * Real.exp (Y u) ∂su2Haar ≤
        ∫ u, 2 * B * (b * √(qnormSq (h k))) ^ 2 * qdot u.1 (staple l U').1 ^ 2 * Real.exp (Y u) ∂su2Haar :=
      integral_mono (integrable_haar (((cY.add continuous_const).sub cX).mul cY.rexp))
        (integrable_haar ((continuous_const.mul cw).mul cY.rexp)) fun u =>
          mul_le_mul_of_nonneg_right (q1 u) (Real.exp_pos _).le
    refine step1.trans ?_
    have moment := spread V (staple l U') size
    have zp : 0 < ∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar := weight_pos V
    unfold su2Expect su2Z at moment
    rw [div_le_iff₀ zp] at moment
    have e1 := split fun u => 2 * B * (b * √(qnormSq (h k))) ^ 2 * qdot u.1 (staple l U').1 ^ 2
    have e2 : ∫ u, Real.exp (Y u) ∂su2Haar = Real.exp (outer h l U') * ∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar := by
      simpa only [one_mul] using split fun _ => 1
    rw [e1, e2]
    have e3 : ∫ u : SU2, 2 * B * (b * √(qnormSq (h k))) ^ 2 * qdot u.1 (staple l U').1 ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar =
        2 * B * (b * √(qnormSq (h k))) ^ 2 * ∫ u : SU2, qdot u.1 (staple l U').1 ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun u => by beta_reduce; ring)
    rw [e3]
    have k0 : 0 ≤ Real.exp (outer h l U') * (2 * B * (b * √(qnormSq (h k))) ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left moment k0
    simp only [e]
    linarith
  obtain ⟨a1, a2⟩ := log_shift cX cY q0 low
  have fin := hm U'
  change |Real.log (∫ u, Real.exp (X u) ∂su2Haar) - _ - _| ≤ _
  change |Real.log (∫ u, Real.exp (Y u) ∂su2Haar) - _ - _| ≤ _ at fin
  rw [abs_le] at fin ⊢
  constructor <;> linarith [fin.1, fin.2]

def blur (r e : ℝ) : ℝ := (r + (e + e ^ 2) + (e + e ^ 2) ^ 2) / (1 - (e + e ^ 2))

lemma blur_mono {r t e f : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (he : 0 ≤ e) (hef : e ≤ f) (hf : f + f ^ 2 < 1) :
    blur r e ≤ blur t f := by
  unfold blur
  have h1 : e + e ^ 2 ≤ f + f ^ 2 := by nlinarith
  have h2 : (e + e ^ 2) ^ 2 ≤ (f + f ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  exact div_le_div₀ (by have := hr.trans hrt; have := he.trans hef; positivity) (by linarith) (by linarith) (by linarith)

theorem linked_near {T : Fun (Fin 4)} {b c e : ℝ} {k : Fin 2 → ℝ} (hb : 0 ≤ b) (hk : ∀ m, 0 ≤ k m)
    (hlt : reach b k < 1) {h : Fin 4 → Fin 4 → ℝ} (ι : Fin 2 ↪ Fin 4)
    (strong : ∀ m, k m = 0 ∨ k m + b ≤ √(qnormSq (h (ι m)))) {φ : (Fin 4 → SU2) → Fin 4 → SU2} (V : Fin 4 → SU2)
    (move : ∀ w : Fin 2 → SU2, φ (Function.extend ι w V) = Function.extend ι w (φ V))
    (he : 0 ≤ e) (he1 : e + e ^ 2 < 1) (near : ∀ U, |T U - squareAction b h (φ U) - c| ≤ e) :
    Linked (fibre T ι V) (blur (reach b k) e) := by
  have h1 := linked_square hb hk hlt ι strong (φ V)
  refine h1.tilt (reach_nonneg hb k) (by positivity) he1 c fun w => ?_
  have h2 := near (Function.extend ι w V)
  rw [move] at h2
  change |Real.exp (T (Function.extend ι w V) - squareAction b h (Function.extend ι w (φ V)) - c) - 1| ≤ _
  set x := T (Function.extend ι w V) - squareAction b h (Function.extend ι w (φ V)) - c
  have e1 : e ≤ 1 := by nlinarith
  have h3 := Real.abs_exp_sub_one_sub_id_le (h2.trans e1)
  have h4 : x ^ 2 ≤ e ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h5 : Real.exp x - 1 = (Real.exp x - 1 - x) + x := by ring
  rw [h5]
  exact (abs_add_le _ _).trans (by linarith)

lemma extend_off {ι : Fin 2 ↪ Fin 4} {k : Fin 4} (hk : ∀ m, ι m ≠ k) (w : Fin 2 → SU2) (V : Fin 4 → SU2) (n : SU2) :
    Function.update (Function.extend ι w V) k n = Function.extend ι w (Function.update V k n) := by
  funext e
  by_cases he : ∃ m, ι m = e
  · obtain ⟨m, rfl⟩ := he
    rw [Function.update_of_ne (hk m), ι.injective.extend_apply, ι.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ he]
    by_cases hek : e = k
    · subst hek; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hek, Function.update_of_ne hek, Function.extend_apply' _ _ _ he]

end Square

end Results.YMSquareBound
