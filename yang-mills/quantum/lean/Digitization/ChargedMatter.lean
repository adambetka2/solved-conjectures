module

public import Digitization.MultiLinkForm
public import Digitization.GaugeGround
public import Digitization.AgmonWeight
public import Digitization.HardWall
public import Digitization.MagneticFastForward

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace
open MeasureTheory Set Finset Real Topology Filter Matrix
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
open Digitization.MultiLinkForm
open Digitization.GaugeGround
open Digitization.AgmonWeight
open Digitization.HardWall

namespace Digitization.ChargedMatter

section ConcreteHiggsModel

variable {N : ℕ} [Fact (2 ≤ N)]

private theorem cint {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def siteIdx {V M : ℕ} (x : Fin V) : Fin (V + M) := Fin.castAdd M x

def linkIdx {V M : ℕ} (e : Fin M) : Fin (V + M) := Fin.natAdd V e

theorem siteIdx_ne_linkIdx {V M : ℕ} (x : Fin V) (e : Fin M) :
    siteIdx (M := M) x ≠ linkIdx (V := V) e := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [siteIdx, linkIdx] at hv
  omega

def higgsGaugeAct {V M : ℕ} (src dst : Fin M → Fin V) (h : GaugeCfg N V)
    (z : Cfg N (V + M)) : Cfg N (V + M) :=
  fun i =>
    if hi : i.val < V then
      h ⟨i.val, hi⟩ * z i
    else
      let e : Fin M := ⟨i.val - V, by omega⟩
      h (src e) * z i * (h (dst e))⁻¹

theorem higgsGaugeAct_site {V M : ℕ} (src dst : Fin M → Fin V) (h : GaugeCfg N V)
    (z : Cfg N (V + M)) (x : Fin V) :
    higgsGaugeAct src dst h z (siteIdx x) = h x * z (siteIdx x) := by
  simp [higgsGaugeAct, siteIdx]

theorem higgsGaugeAct_link {V M : ℕ} (src dst : Fin M → Fin V) (h : GaugeCfg N V)
    (z : Cfg N (V + M)) (e : Fin M) :
    higgsGaugeAct src dst h z (linkIdx e) = h (src e) * z (linkIdx e) * (h (dst e))⁻¹ := by
  have hnot : ¬ (V + e.val < V) := by omega
  simp only [higgsGaugeAct, linkIdx, Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

def higgsBondWord {V M : ℕ} (src dst : Fin M → Fin V) (e : Fin M) :
    List (SignedLink (V + M)) :=
  [⟨siteIdx (src e), true⟩, ⟨linkIdx e, false⟩, ⟨siteIdx (dst e), false⟩]

theorem higgsBondWord_nodup {V M : ℕ} (src dst : Fin M → Fin V) (e : Fin M)
    (hne : src e ≠ dst e) :
    ((higgsBondWord src dst e).map SignedLink.link).Nodup := by
  simp only [higgsBondWord, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨siteIdx_ne_linkIdx (src e) e, ?_⟩, (siteIdx_ne_linkIdx (dst e) e).symm⟩
  intro h
  exact hne (Fin.ext (by simpa [siteIdx] using congrArg Fin.val h))

def higgsBondHol {V M : ℕ} (src dst : Fin M → Fin V) (e : Fin M) (z : Cfg N (V + M)) : SUN N :=
  wordHol (higgsBondWord src dst e) z

theorem higgsBondHol_eq {V M : ℕ} (src dst : Fin M → Fin V) (e : Fin M) (z : Cfg N (V + M)) :
    higgsBondHol src dst e z = (z (siteIdx (src e)))⁻¹ * z (linkIdx e) * z (siteIdx (dst e)) := by
  simp [higgsBondHol, higgsBondWord, wordHol, SignedLink.eval, mul_assoc]

theorem higgsBondHol_gaugeAct {V M : ℕ} (src dst : Fin M → Fin V) (e : Fin M)
    (h : GaugeCfg N V) (z : Cfg N (V + M)) :
    higgsBondHol src dst e (higgsGaugeAct src dst h z) = higgsBondHol src dst e z := by
  rw [higgsBondHol_eq, higgsBondHol_eq, higgsGaugeAct_site, higgsGaugeAct_link, higgsGaugeAct_site]
  group

def higgsBondDeficit {V M : ℕ} (src dst : Fin M → Fin V) (e : Fin M) (z : Cfg N (V + M)) : ℝ :=
  1 - normTrace (higgsBondHol src dst e z)

theorem higgsBondDeficit_nonneg {V M : ℕ} (src dst : Fin M → Fin V) (e : Fin M)
    (z : Cfg N (V + M)) : 0 ≤ higgsBondDeficit src dst e z := by
  unfold higgsBondDeficit
  linarith [(abs_le.mp (normTrace_abs (higgsBondHol src dst e z))).2]

theorem higgsBondDeficit_le_two {V M : ℕ} (src dst : Fin M → Fin V) (e : Fin M)
    (z : Cfg N (V + M)) : higgsBondDeficit src dst e z ≤ 2 := by
  unfold higgsBondDeficit
  linarith [(abs_le.mp (normTrace_abs (higgsBondHol src dst e z))).1]

theorem continuous_higgsBondDeficit {V M : ℕ} (src dst : Fin M → Fin V) (e : Fin M) :
    Continuous (higgsBondDeficit (N := N) src dst e) :=
  continuous_const.sub (continuous_normTrace.comp (continuous_wordHol _))

structure HiggsLattice (N V M P : ℕ) where
  gauge : GaugeLattice N V M P
  noLoop : ∀ e : Fin M, gauge.src e ≠ gauge.dst e
  plaqDeg : ℕ
  plaqDeg_bound : ∀ e : Fin M, gauge.model.linkDegree e ≤ plaqDeg
  siteDeg : ℕ
  siteDeg_bound : ∀ x : Fin V,
    (Finset.univ.filter fun e : Fin M => gauge.src e = x ∨ gauge.dst e = x).card ≤ siteDeg

def liftPlaqWord {V M : ℕ} (p : Plaquette M) : List (SignedLink (V + M)) :=
  p.word.map fun s => ⟨linkIdx s.link, s.inverse⟩

theorem liftPlaqWord_nodup {V M : ℕ} (p : Plaquette M) :
    ((liftPlaqWord (V := V) p).map SignedLink.link).Nodup := by
  rw [liftPlaqWord, List.map_map]
  have hcomp : (SignedLink.link ∘ fun s : SignedLink M =>
      (⟨linkIdx (V := V) s.link, s.inverse⟩ : SignedLink (V + M))) =
      linkIdx (V := V) ∘ SignedLink.link := rfl
  rw [hcomp, ← List.map_map]
  exact p.word_nodup.map (fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [linkIdx] at this; omega))

theorem wordHol_liftPlaqWord {V M : ℕ} (p : Plaquette M) (z : Cfg N (V + M)) :
    wordHol (liftPlaqWord (V := V) p) z = p.hol (fun e => z (linkIdx e)) := by
  unfold Plaquette.hol liftPlaqWord
  induction p.word with
  | nil => rfl
  | cons s ws ih =>
    change (⟨linkIdx s.link, s.inverse⟩ : SignedLink (V + M)).eval z *
        wordHol (ws.map fun s => ⟨linkIdx s.link, s.inverse⟩) z =
      s.eval (fun e => z (linkIdx e)) * wordHol ws (fun e => z (linkIdx e))
    have hs : (⟨linkIdx s.link, s.inverse⟩ : SignedLink (V + M)).eval z =
        s.eval (fun e => z (linkIdx e)) := by
      unfold SignedLink.eval; cases s.inverse <;> rfl
    rw [hs, ih]

def HiggsLattice.magPot {V M P : ℕ} (G : HiggsLattice N V M P) (z : Cfg N (V + M)) : ℝ :=
  G.gauge.model.potential (fun e => z (linkIdx e))

def HiggsLattice.higgsPot {V M P : ℕ} (G : HiggsLattice N V M P) (z : Cfg N (V + M)) : ℝ :=
  ∑ e : Fin M, higgsBondDeficit G.gauge.src G.gauge.dst e z

theorem HiggsLattice.continuous_magPot {V M P : ℕ} (G : HiggsLattice N V M P) :
    Continuous G.magPot :=
  G.gauge.model.continuous_potential.comp (continuous_pi fun e => continuous_apply (linkIdx e))

theorem HiggsLattice.continuous_higgsPot {V M P : ℕ} (G : HiggsLattice N V M P) :
    Continuous G.higgsPot :=
  continuous_finset_sum _ fun e _ => continuous_higgsBondDeficit _ _ e

theorem HiggsLattice.magPot_nonneg {V M P : ℕ} (G : HiggsLattice N V M P) (z : Cfg N (V + M)) :
    0 ≤ G.magPot z := G.gauge.model.potential_nonneg _

theorem HiggsLattice.higgsPot_nonneg {V M P : ℕ} (G : HiggsLattice N V M P) (z : Cfg N (V + M)) :
    0 ≤ G.higgsPot z := Finset.sum_nonneg fun e _ => higgsBondDeficit_nonneg _ _ e z

def HiggsLattice.anchorSrc {V M P : ℕ} (G : HiggsLattice N V M P) :
    Fin (V + M) → Fin (V + 1) := fun i =>
  if hi : i.val < V then Fin.castSucc ⟨i.val, hi⟩
  else Fin.castSucc (G.gauge.src ⟨i.val - V, by omega⟩)

def HiggsLattice.anchorDst {V M P : ℕ} (G : HiggsLattice N V M P) :
    Fin (V + M) → Fin (V + 1) := fun i =>
  if _hi : i.val < V then Fin.last V
  else Fin.castSucc (G.gauge.dst ⟨i.val - V, by omega⟩)

def extendAnchorGauge {V : ℕ} (h : GaugeCfg N V) : GaugeCfg N (V + 1) :=
  fun v => if hv : v.val < V then h ⟨v.val, hv⟩ else 1

theorem anchorGaugeAct_extend {V M P : ℕ} (G : HiggsLattice N V M P)
    (h : GaugeCfg N V) (z : Cfg N (V + M)) :
    gaugeAct G.anchorSrc G.anchorDst (extendAnchorGauge h) z =
      higgsGaugeAct G.gauge.src G.gauge.dst h z := by
  funext i
  by_cases hi : i.val < V
  · simp only [gaugeAct, higgsGaugeAct, HiggsLattice.anchorSrc, HiggsLattice.anchorDst,
      extendAnchorGauge, hi, ↓reduceDIte, Fin.val_castSucc, Fin.val_last, lt_self_iff_false,
      inv_one, mul_one]
  · have hs := (G.gauge.src ⟨i.val - V, by omega⟩).isLt
    have hd := (G.gauge.dst ⟨i.val - V, by omega⟩).isLt
    simp only [gaugeAct, higgsGaugeAct, HiggsLattice.anchorSrc, HiggsLattice.anchorDst,
      extendAnchorGauge, hi, ↓reduceDIte, Fin.val_castSucc, hs, hd]

theorem HiggsLattice.potentials_anchorGaugeAct {V M P : ℕ} (G : HiggsLattice N V M P)
    (h : GaugeCfg N (V + 1)) (z : Cfg N (V + M)) :
    G.magPot (gaugeAct G.anchorSrc G.anchorDst h z) = G.magPot z ∧
    G.higgsPot (gaugeAct G.anchorSrc G.anchorDst h z) = G.higgsPot z := by
  constructor
  · dsimp [HiggsLattice.magPot]
    let hV : GaugeCfg N V := fun v => h (Fin.castSucc v)
    have hlink : (fun e : Fin M => gaugeAct G.anchorSrc G.anchorDst h z (linkIdx e)) =
        gaugeAct G.gauge.src G.gauge.dst hV (fun e => z (linkIdx e)) := by
      funext e
      have hnot : ¬ (V + e.val < V) := by omega
      simp [gaugeAct, HiggsLattice.anchorSrc, HiggsLattice.anchorDst, linkIdx, hnot, hV]
    rw [hlink]
    exact G.gauge.potential_gaugeAct hV (fun e => z (linkIdx e))
  · dsimp [HiggsLattice.higgsPot, higgsBondDeficit]
    apply Finset.sum_congr rfl; intro e _
    rw [higgsBondHol_eq, higgsBondHol_eq]
    have hs : gaugeAct G.anchorSrc G.anchorDst h z (siteIdx (G.gauge.src e)) =
        h (Fin.castSucc (G.gauge.src e)) * z (siteIdx (G.gauge.src e)) * (h (Fin.last V))⁻¹ := by
      simp [gaugeAct, HiggsLattice.anchorSrc, HiggsLattice.anchorDst, siteIdx]
    have ht : gaugeAct G.anchorSrc G.anchorDst h z (siteIdx (G.gauge.dst e)) =
        h (Fin.castSucc (G.gauge.dst e)) * z (siteIdx (G.gauge.dst e)) * (h (Fin.last V))⁻¹ := by
      simp [gaugeAct, HiggsLattice.anchorSrc, HiggsLattice.anchorDst, siteIdx]
    have hl : gaugeAct G.anchorSrc G.anchorDst h z (linkIdx e) =
        h (Fin.castSucc (G.gauge.src e)) * z (linkIdx e) * (h (Fin.castSucc (G.gauge.dst e)))⁻¹ := by
      have hnot : ¬ (V + e.val < V) := by omega
      simp [gaugeAct, HiggsLattice.anchorSrc, HiggsLattice.anchorDst, linkIdx, hnot]
    rw [hs, ht, hl]
    have hconj :
        (h (Fin.castSucc (G.gauge.src e)) * z (siteIdx (G.gauge.src e)) * (h (Fin.last V))⁻¹)⁻¹ *
          (h (Fin.castSucc (G.gauge.src e)) * z (linkIdx e) * (h (Fin.castSucc (G.gauge.dst e)))⁻¹) *
          (h (Fin.castSucc (G.gauge.dst e)) * z (siteIdx (G.gauge.dst e)) * (h (Fin.last V))⁻¹) =
        h (Fin.last V) *
          ((z (siteIdx (G.gauge.src e)))⁻¹ * z (linkIdx e) * z (siteIdx (G.gauge.dst e))) *
          (h (Fin.last V))⁻¹ := by
      group
    rw [hconj, normTrace_mul_comm (_ * _), ← mul_assoc, inv_mul_cancel, one_mul]

def HiggsLattice.energyCoeff {V M P : ℕ} (_G : HiggsLattice N V M P) (g γ J : ℝ)
    (i : Fin (V + M)) : ℝ :=
  if i.val < V then γ / J else g ^ 2

def HiggsLattice.energy {V M P : ℕ} (G : HiggsLattice N V M P) (g γ J : ℝ)
    (f : MultiLinkState N (V + M)) : ℝ :=
  (∑ i : Fin (V + M), G.energyCoeff g γ J i * linkKin i f) +
  g⁻¹ ^ 2 * (∫ z, G.magPot z * f.wave z ^ 2 ∂cfgHaar N (V + M)) +
  J * (∫ z, G.higgsPot z * f.wave z ^ 2 ∂cfgHaar N (V + M))

theorem HiggsLattice.energy_nonneg {V M P : ℕ} (G : HiggsLattice N V M P)
    {g γ J : ℝ} (hg : 0 < g) (hγ : 0 < γ) (hJ : 0 < J) (f : MultiLinkState N (V + M)) :
    0 ≤ G.energy g γ J f := by
  dsimp [HiggsLattice.energy]
  have h1 : 0 ≤ ∑ i : Fin (V + M), G.energyCoeff g γ J i * linkKin i f := by
    apply Finset.sum_nonneg; intro i _
    have hc : 0 ≤ G.energyCoeff g γ J i := by
      dsimp [HiggsLattice.energyCoeff]; split_ifs <;> positivity
    have hk : 0 ≤ linkKin i f := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact mul_nonneg hc hk
  have h2 : 0 ≤ ∫ z, G.magPot z * f.wave z ^ 2 ∂cfgHaar N (V + M) :=
    integral_nonneg fun z => mul_nonneg (G.magPot_nonneg z) (sq_nonneg _)
  have h3 : 0 ≤ ∫ z, G.higgsPot z * f.wave z ^ 2 ∂cfgHaar N (V + M) :=
    integral_nonneg fun z => mul_nonneg (G.higgsPot_nonneg z) (sq_nonneg _)
  positivity

def HiggsLattice.coreBottom {V M P : ℕ} (G : HiggsLattice N V M P) (g γ J : ℝ) : ℝ :=
  sInf {v | ∃ f : SmoothCoreState N (V + M),
    0 < multiMass f.toMultiLinkState ∧ v = G.energy g γ J f.toMultiLinkState / multiMass f.toMultiLinkState}

def HiggsLattice.physCoreBottom {V M P : ℕ} (G : HiggsLattice N V M P) (g γ J : ℝ) : ℝ :=
  sInf {v | ∃ f : SmoothCoreState N (V + M),
    (∀ h z, f.wave (higgsGaugeAct G.gauge.src G.gauge.dst h z) = f.wave z) ∧
    0 < multiMass f.toMultiLinkState ∧ v = G.energy g γ J f.toMultiLinkState / multiMass f.toMultiLinkState}

theorem higgs_physCoreBottom_eq_coreBottom {V M P : ℕ} (G : HiggsLattice N V M P)
    {g γ J : ℝ} (hg : 0 < g) (hγ : 0 < γ) (hJ : 0 < J) :
    G.physCoreBottom g γ J = G.coreBottom g γ J := by
  have hne_phys : {v | ∃ f : SmoothCoreState N (V + M),
      (∀ h z, f.wave (higgsGaugeAct G.gauge.src G.gauge.dst h z) = f.wave z) ∧
      0 < multiMass f.toMultiLinkState ∧
      v = G.energy g γ J f.toMultiLinkState / multiMass f.toMultiLinkState}.Nonempty := by
    refine ⟨_, SmoothCoreState.constant N (V + M), fun _ _ => rfl, ?_, rfl⟩
    change 0 < multiMass (MultiLinkState.constant N (V + M))
    rw [multiMass_constant]; norm_num
  have hne_core : {v | ∃ f : SmoothCoreState N (V + M),
      0 < multiMass f.toMultiLinkState ∧
      v = G.energy g γ J f.toMultiLinkState / multiMass f.toMultiLinkState}.Nonempty := by
    refine ⟨_, SmoothCoreState.constant N (V + M), ?_, rfl⟩
    change 0 < multiMass (MultiLinkState.constant N (V + M))
    rw [multiMass_constant]; norm_num
  have hbdd_core : BddBelow {v | ∃ f : SmoothCoreState N (V + M),
      0 < multiMass f.toMultiLinkState ∧
      v = G.energy g γ J f.toMultiLinkState / multiMass f.toMultiLinkState} := by
    use 0
    rintro v ⟨f, hf, rfl⟩
    exact div_nonneg (G.energy_nonneg hg hγ hJ f.toMultiLinkState) hf.le
  have hbdd_phys : BddBelow {v | ∃ f : SmoothCoreState N (V + M),
      (∀ h z, f.wave (higgsGaugeAct G.gauge.src G.gauge.dst h z) = f.wave z) ∧
      0 < multiMass f.toMultiLinkState ∧
      v = G.energy g γ J f.toMultiLinkState / multiMass f.toMultiLinkState} := by
    use 0
    rintro v ⟨f, _, hf, rfl⟩
    exact div_nonneg (G.energy_nonneg hg hγ hJ f.toMultiLinkState) hf.le
  apply le_antisymm
  · apply le_csInf hne_core
    rintro v ⟨f, hf, rfl⟩
    by_contra hlt
    push Not at hlt
    let δ := G.physCoreBottom g γ J - G.energy g γ J f.toMultiLinkState / multiMass f.toMultiLinkState
    have hδ : 0 < δ := sub_pos.mpr hlt
    let P0 := g⁻¹ ^ 2 * (∫ z, G.magPot z ∂cfgHaar N (V + M)) +
      J * (∫ z, G.higgsPot z ∂cfgHaar N (V + M))
    have hP0 : 0 ≤ P0 := add_nonneg
      (mul_nonneg (by positivity) (integral_nonneg fun z => G.magPot_nonneg z))
      (mul_nonneg hJ.le (integral_nonneg fun z => G.higgsPot_nonneg z))
    let B := P0 + G.energy g γ J f.toMultiLinkState / multiMass f.toMultiLinkState + 1
    have hB : 0 < B := by
      have hE : 0 ≤ G.energy g γ J f.toMultiLinkState / multiMass f.toMultiLinkState :=
        div_nonneg (G.energy_nonneg hg hγ hJ f.toMultiLinkState) hf.le
      linarith
    let ε := Real.sqrt (δ * multiMass f.toMultiLinkState / (2 * B))
    have hε2 : ε ^ 2 = δ * multiMass f.toMultiLinkState / (2 * B) := Real.sq_sqrt (by positivity)
    have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    let F := gaugeAverage G.anchorSrc G.anchorDst f ε hε
    have hF_inv : ∀ h z, F.wave (higgsGaugeAct G.gauge.src G.gauge.dst h z) = F.wave z := by
      intro h z
      rw [← anchorGaugeAct_extend G h z]
      exact gaugeAverage_invariant G.anchorSrc G.anchorDst f ε hε (extendAnchorGauge h) z
    have hFm : 0 < multiMass F.toMultiLinkState := by
      rw [gaugeAverage_mass]; positivity
    have hkin : ∑ i : Fin (V + M), G.energyCoeff g γ J i * linkKin i F.toMultiLinkState ≤
        ∑ i : Fin (V + M), G.energyCoeff g γ J i * linkKin i f.toMultiLinkState := by
      apply Finset.sum_le_sum; intro i _
      have hc : 0 ≤ G.energyCoeff g γ J i := by dsimp [HiggsLattice.energyCoeff]; split_ifs <;> positivity
      exact mul_le_mul_of_nonneg_left (gaugeAverage_linkKin_le G.anchorSrc G.anchorDst f ε hε i) hc
    have hpot_id : ∀ (Q : Cfg N (V + M) → ℝ), Continuous Q →
        (∀ h z, Q (gaugeAct G.anchorSrc G.anchorDst h z) = Q z) →
        (∫ z, Q z * F.wave z ^ 2 ∂cfgHaar N (V + M)) =
          ε ^ 2 * (∫ z, Q z ∂cfgHaar N (V + M)) +
          ∫ z, Q z * f.wave z ^ 2 ∂cfgHaar N (V + M) := by
      intro Q hQ_cont hQ_inv
      have hsq : ∀ z, Q z * F.wave z ^ 2 = ε ^ 2 * Q z +
          ∫ h : GaugeCfg N (V + 1),
            Q (gaugeAct G.anchorSrc G.anchorDst h z) *
              f.wave (gaugeAct G.anchorSrc G.anchorDst h z) ^ 2 ∂gaugeHaar N (V + 1) := by
        intro z
        change Q z * Real.sqrt (gaugeAvgSq G.anchorSrc G.anchorDst f ε z) ^ 2 = _
        rw [Real.sq_sqrt (gaugeAvgSq_pos G.anchorSrc G.anchorDst f hε z).le]
        unfold gaugeAvgSq
        rw [mul_add, ← integral_const_mul]
        congr 1
        · ring
        · congr 1; funext h; rw [hQ_inv]
      simp_rw [hsq]
      have hjoint : Integrable (fun p : Cfg N (V + M) × GaugeCfg N (V + 1) =>
          Q (gaugeAct G.anchorSrc G.anchorDst p.2 p.1) *
            f.wave (gaugeAct G.anchorSrc G.anchorDst p.2 p.1) ^ 2)
          ((cfgHaar N (V + M)).prod (gaugeHaar N (V + 1))) :=
        cint ((hQ_cont.comp ((continuous_gaugeAct G.anchorSrc G.anchorDst).comp continuous_swap)).mul
          ((f.cont.comp ((continuous_gaugeAct G.anchorSrc G.anchorDst).comp continuous_swap)).pow 2))
      have h1 : Integrable (fun z => ε ^ 2 * Q z) (cfgHaar N (V + M)) :=
        cint (continuous_const.mul hQ_cont)
      have h2 : Integrable (fun z => ∫ h : GaugeCfg N (V + 1),
          Q (gaugeAct G.anchorSrc G.anchorDst h z) *
            f.wave (gaugeAct G.anchorSrc G.anchorDst h z) ^ 2 ∂gaugeHaar N (V + 1))
          (cfgHaar N (V + M)) := hjoint.integral_prod_left
      rw [integral_add h1 h2, integral_const_mul, integral_integral_swap hjoint]
      simp_rw [integral_gaugeAct_eq_self G.anchorSrc G.anchorDst _ (fun z => Q z * f.wave z ^ 2)]
      simp [integral_const, probReal_univ]
    have hEn : G.energy g γ J F.toMultiLinkState ≤ G.energy g γ J f.toMultiLinkState + ε ^ 2 * P0 := by
      unfold HiggsLattice.energy
      rw [hpot_id G.magPot G.continuous_magPot (fun h z => (G.potentials_anchorGaugeAct h z).1),
          hpot_id G.higgsPot G.continuous_higgsPot (fun h z => (G.potentials_anchorGaugeAct h z).2)]
      dsimp [P0]; linarith
    have hle : G.physCoreBottom g γ J ≤ G.energy g γ J F.toMultiLinkState / multiMass F.toMultiLinkState :=
      csInf_le hbdd_phys ⟨F, hF_inv, hFm, rfl⟩
    have hmul := (le_div_iff₀ hFm).mp hle
    rw [gaugeAverage_mass] at hmul
    have hphys_nn : 0 ≤ G.physCoreBottom g γ J := le_csInf hne_phys fun w ⟨u, _, hu, hw⟩ => by
      rw [hw]; exact div_nonneg (G.energy_nonneg hg hγ hJ u.toMultiLinkState) hu.le
    have hbound : ε ^ 2 * P0 < δ * multiMass f.toMultiLinkState := by
      rw [hε2]
      have hE0 : 0 ≤ G.energy g γ J f.toMultiLinkState / multiMass f.toMultiLinkState :=
        div_nonneg (G.energy_nonneg hg hγ hJ f.toMultiLinkState) hf.le
      have h1 : P0 < 2 * B := by dsimp [B]; linarith
      calc
        δ * multiMass f.toMultiLinkState / (2 * B) * P0
            = (δ * multiMass f.toMultiLinkState) * (P0 / (2 * B)) := by ring
        _ < (δ * multiMass f.toMultiLinkState) * 1 :=
          mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr h1) (by positivity)
        _ = δ * multiMass f.toMultiLinkState := mul_one _
    have hEq : δ * multiMass f.toMultiLinkState =
        G.physCoreBottom g γ J * multiMass f.toMultiLinkState - G.energy g γ J f.toMultiLinkState := by
      dsimp [δ]; field_simp [hf.ne']
    nlinarith [mul_nonneg hphys_nn (sq_nonneg ε)]
  · apply le_csInf hne_phys
    rintro v ⟨f, _, hf, rfl⟩
    exact csInf_le hbdd_core ⟨f, hf, rfl⟩

end ConcreteHiggsModel

section VariablePacketFreezing

variable {N : ℕ} [Fact (2 ≤ N)]

private theorem cintV {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def varProdPacket {K : ℕ} {S : Finset (Fin K)} (R : Fin K → ℝ)
    (a : SubCfg N K S) (u : SubCfg N K S) : ℝ :=
  ∏ e : {e : Fin K // e ∈ S}, shiftedPacket (R e.1) (a e) (u e)

theorem continuous_varProdPacket {K : ℕ} {S : Finset (Fin K)} (R : Fin K → ℝ)
    (a : SubCfg N K S) : Continuous (varProdPacket R a) :=
  continuous_finset_prod _ fun e _ => (shiftedPacket_cont (R e.1) (a e)).comp (continuous_apply e)

theorem varProdPacket_sq_eq {K : ℕ} {S : Finset (Fin K)} (R : Fin K → ℝ)
    (a u : SubCfg N K S) :
    varProdPacket R a u ^ 2 = ∏ e : {e : Fin K // e ∈ S}, shiftedPacket (R e.1) (a e) (u e) ^ 2 := by
  unfold varProdPacket; rw [Finset.prod_pow]

theorem varProdPacket_norm {K : ℕ} {S : Finset (Fin K)} {R : Fin K → ℝ}
    (hR : ∀ e ∈ S, 0 < R e) (a : SubCfg N K S) :
    ∫ u, varProdPacket R a u ^ 2 ∂subHaar N K S = 1 := by
  simp_rw [varProdPacket_sq_eq]
  unfold subHaar
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (e : {e : Fin K // e ∈ S}) (v : SUN N) => shiftedPacket (R e.1) (a e) v ^ 2)]
  apply Finset.prod_eq_one; intro e _
  exact shiftedPacket_norm (R e.1) (hR e.1 e.2) (a e)

def wordVarScalar {K : ℕ} (N : ℕ) [Fact (2 ≤ N)] (S : Finset (Fin K)) (R : Fin K → ℝ) :
    List (SignedLink K) → ℝ
  | [] => 1
  | s :: ws => (if s.link ∈ S then packetScalar N (R s.link) else 1) * wordVarScalar N S R ws

theorem wordVarScalar_nonneg {K : ℕ} (S : Finset (Fin K)) {R : Fin K → ℝ}
    (hR : ∀ e ∈ S, 0 < R e) (hR1 : ∀ e ∈ S, R e ≤ 1) (w : List (SignedLink K)) :
    0 ≤ wordVarScalar N S R w := by
  induction w with
  | nil => simp [wordVarScalar]
  | cons s ws ih =>
    dsimp [wordVarScalar]
    apply mul_nonneg _ ih
    split_ifs with hs
    · have h1 := packetScalar_ge (N := N) (hR s.link hs)
      have hN : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Fact.out : 2 ≤ N)
      have hRsq : R s.link ^ 2 ≤ 1 := by nlinarith [hR s.link hs, hR1 s.link hs]
      have hdiv : R s.link ^ 2 / (2 * (N : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · norm_num

theorem wordVarScalar_le_one {K : ℕ} (S : Finset (Fin K)) {R : Fin K → ℝ}
    (hR : ∀ e ∈ S, 0 < R e) (hR1 : ∀ e ∈ S, R e ≤ 1) (w : List (SignedLink K)) :
    wordVarScalar N S R w ≤ 1 := by
  induction w with
  | nil => simp [wordVarScalar]
  | cons s ws ih =>
    dsimp [wordVarScalar]
    split_ifs with hs
    · have h1 : packetScalar N (R s.link) ≤ 1 := (abs_le.mp (abs_packetScalar_le_one (hR s.link hs))).2
      exact (mul_le_mul h1 ih (wordVarScalar_nonneg S hR hR1 ws) zero_le_one).trans (one_mul 1).le
    · rw [one_mul]; exact ih

theorem one_sub_wordVarScalar_le {K : ℕ} (S : Finset (Fin K)) {R : Fin K → ℝ}
    (hR : ∀ e ∈ S, 0 < R e) (hR1 : ∀ e ∈ S, R e ≤ 1) (w : List (SignedLink K)) :
    1 - wordVarScalar N S R w ≤
      (w.map fun s => if s.link ∈ S then R s.link ^ 2 / (2 * (N : ℝ)) else 0).sum := by
  induction w with
  | nil => simp [wordVarScalar]
  | cons s ws ih =>
    simp only [wordVarScalar, List.map_cons, List.sum_cons]
    by_cases hs : s.link ∈ S
    · rw [ite_eq_left hs, ite_eq_left hs]
      have hlam_ge : 1 - R s.link ^ 2 / (2 * (N : ℝ)) ≤ packetScalar N (R s.link) :=
        packetScalar_ge (hR s.link hs)
      have hws_nn : 0 ≤ wordVarScalar N S R ws := wordVarScalar_nonneg S hR hR1 ws
      have hws_le : wordVarScalar N S R ws ≤ 1 := wordVarScalar_le_one S hR hR1 ws
      have hprod : 1 - packetScalar N (R s.link) * wordVarScalar N S R ws =
          (1 - packetScalar N (R s.link)) * wordVarScalar N S R ws + (1 - wordVarScalar N S R ws) := by ring
      rw [hprod]
      have h1 : (1 - packetScalar N (R s.link)) * wordVarScalar N S R ws ≤
          (R s.link ^ 2 / (2 * (N : ℝ))) * 1 :=
        mul_le_mul (by linarith) hws_le hws_nn (by positivity)
      linarith
    · rw [ite_eq_right hs, ite_eq_right hs, one_mul, zero_add]
      exact ih

theorem wordHol_varProdPacket_integral {K : ℕ} (S : Finset (Fin K)) {R : Fin K → ℝ}
    (hR : ∀ e ∈ S, 0 < R e) (a : SubCfg N K S) (y : CompCfg N K S) :
    ∀ (w : List (SignedLink K)), (w.map SignedLink.link).Nodup →
      ∀ i j : Fin N,
        (∫ u : SubCfg N K S,
          ((varProdPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol w (mergeCfg S u y)).val i j ∂subHaar N K S) =
        ((wordVarScalar N S R w : ℝ) : ℂ) * (wordHol w (mergeCfg S a y)).val i j
  | [], _, i, j => by
    have hnorm : (∫ u : SubCfg N K S, ((varProdPacket R a u ^ 2 : ℝ) : ℂ) ∂subHaar N K S) = 1 := by
      have hc : Integrable (fun u : SubCfg N K S => varProdPacket R a u ^ 2) (subHaar N K S) :=
        cintV ((continuous_varProdPacket R a).pow 2)
      have h := Complex.ofRealCLM.integral_comp_comm hc
      simp only [Complex.ofRealCLM_apply, varProdPacket_norm hR, Complex.ofReal_one] at h
      exact h
    simp only [wordHol, List.foldr_nil, wordVarScalar, Complex.ofReal_one, one_mul,
      integral_mul_const, hnorm]
  | s :: ws, hnodup, i, j => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hs_not_mem, hws_nodup⟩ := hnodup
    have hstep (u : SubCfg N K S) :
        (wordHol (s :: ws) (mergeCfg S u y)).val i j =
          ∑ k : Fin N, (s.eval (mergeCfg S u y)).val i k * (wordHol ws (mergeCfg S u y)).val k j := by
      simp [wordHol, Matrix.mul_apply]
    by_cases hsS : s.link ∈ S
    · let e : {x : Fin K // x ∈ S} := ⟨s.link, hsS⟩
      have hcont : Continuous (fun u : SubCfg N K S =>
          ((varProdPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol (s :: ws) (mergeCfg S u y)).val i j) :=
        (Complex.continuous_ofReal.comp ((continuous_varProdPacket R a).pow 2)).mul
          ((continuous_entry_c i j).comp ((continuous_wordHol (s :: ws)).comp
            ((continuous_mergeCfg S).comp (continuous_id.prodMk continuous_const))))
      rw [integral_sub_peel e hcont]
      have hsplit (v : SUN N) (w' : {x : {y : Fin K // y ∈ S} // x ≠ e} → SUN N) :
          let u : SubCfg N K S := fun x => if h : x = e then v else w' ⟨x, h⟩
          ((varProdPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol (s :: ws) (mergeCfg S u y)).val i j =
          ∑ k : Fin N,
            (((shiftedPacket (R e.1) (a e) v ^ 2 : ℝ) : ℂ) *
              (if s.inverse then (v⁻¹).val else v.val) i k) *
            (((∏ x ∈ Finset.univ.erase e,
                shiftedPacket (R x.1) (a x) (u x) ^ 2 : ℝ) : ℂ) *
              (wordHol ws (mergeCfg S (Function.update u e (a e)) y)).val k j) := by
        intro u
        have hpp : varProdPacket R a u ^ 2 =
            shiftedPacket (R e.1) (a e) v ^ 2 *
              ∏ x ∈ Finset.univ.erase e, shiftedPacket (R x.1) (a x) (u x) ^ 2 := by
          rw [varProdPacket_sq_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
          have hue : u e = v := by simp [u]
          rw [hue]
        have hse : (s.eval (mergeCfg S u y)).val = if s.inverse then (v⁻¹).val else v.val := by
          unfold SignedLink.eval
          have hm : mergeCfg S u y s.link = v := by
            simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hsS, u, e]
          rw [hm]; cases s.inverse <;> rfl
        have hws_eq : wordHol ws (mergeCfg S u y) =
            wordHol ws (mergeCfg S (Function.update u e (a e)) y) := by
          have hupd : mergeCfg S (Function.update u e (a e)) y =
              Function.update (mergeCfg S u y) s.link (a e) := by
            funext m
            by_cases hm : m = s.link
            · subst hm; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hsS, e]
            · by_cases hmS : m ∈ S
              · have hne : (⟨m, hmS⟩ : {x // x ∈ S}) ≠ e := fun h => hm (congrArg Subtype.val h)
                simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hmS, hm, hne]
              · simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hmS, hm]
          rw [hupd, wordHol_update_not_mem ws _ s.link hs_not_mem]
        rw [hstep u, hpp, hse, hws_eq, Complex.ofReal_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      simp_rw [hsplit]
      have hfactor (v : SUN N) :
          (∫ w' : {x : {y : Fin K // y ∈ S} // x ≠ e} → SUN N,
            ∑ k : Fin N,
              (((shiftedPacket (R e.1) (a e) v ^ 2 : ℝ) : ℂ) *
                (if s.inverse then (v⁻¹).val else v.val) i k) *
              (((∏ x ∈ Finset.univ.erase e,
                  shiftedPacket (R x.1) (a x) (if h : x = e then v else w' ⟨x, h⟩) ^ 2 : ℝ) : ℂ) *
                (wordHol ws (mergeCfg S (Function.update
                  (fun x => if h : x = e then v else w' ⟨x, h⟩) e (a e)) y)).val k j)
              ∂(Measure.pi fun _ => sunHaar N)) =
          ∑ k : Fin N,
            (((shiftedPacket (R e.1) (a e) v ^ 2 : ℝ) : ℂ) *
              (if s.inverse then (v⁻¹).val else v.val) i k) *
            (∫ u : SubCfg N K S, ((varProdPacket R a u ^ 2 : ℝ) : ℂ) *
              (wordHol ws (mergeCfg S u y)).val k j ∂subHaar N K S) := by
        have hci (k : Fin N) : Continuous (fun w' : {x : {y : Fin K // y ∈ S} // x ≠ e} → SUN N =>
            (((∏ x ∈ Finset.univ.erase e,
                shiftedPacket (R x.1) (a x) (if h : x = e then v else w' ⟨x, h⟩) ^ 2 : ℝ) : ℂ) *
              (wordHol ws (mergeCfg S (Function.update
                (fun x => if h : x = e then v else w' ⟨x, h⟩) e (a e)) y)).val k j)) := by
          have h1 : Continuous (fun w' : {x : {y : Fin K // y ∈ S} // x ≠ e} → SUN N =>
              ∏ x ∈ Finset.univ.erase e,
                shiftedPacket (R x.1) (a x) (if h : x = e then v else w' ⟨x, h⟩) ^ 2) := by
            refine continuous_finset_prod _ fun x hx => ?_
            have hne := Finset.ne_of_mem_erase hx
            simp only [dite_eq_right hne]
            exact ((shiftedPacket_cont (R x.1) (a x)).comp
              (continuous_apply (⟨x, hne⟩ : {x : {y : Fin K // y ∈ S} // x ≠ e}))).pow 2
          have h2 : Continuous (fun w' : {x : {y : Fin K // y ∈ S} // x ≠ e} → SUN N =>
              Function.update (fun x => if h : x = e then v else w' ⟨x, h⟩) e (a e)) := by
            refine continuous_pi fun x => ?_
            by_cases hx : x = e
            · subst hx; simp [continuous_const]
            · simp only [Function.update_of_ne hx, dite_eq_right hx]
              exact continuous_apply (⟨x, hx⟩ : {x : {y : Fin K // y ∈ S} // x ≠ e})
          exact (Complex.continuous_ofReal.comp h1).mul
            ((continuous_entry_c k j).comp ((continuous_wordHol ws).comp
              ((continuous_mergeCfg S).comp (h2.prodMk continuous_const))))
        rw [integral_finset_sum]
        · apply Finset.sum_congr rfl; intro k _
          rw [integral_const_mul]; congr 1
          have hcont_ws : Continuous (fun u : SubCfg N K S =>
              ((varProdPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol ws (mergeCfg S u y)).val k j) :=
            (Complex.continuous_ofReal.comp ((continuous_varProdPacket R a).pow 2)).mul
              ((continuous_entry_c k j).comp ((continuous_wordHol ws).comp
                ((continuous_mergeCfg S).comp (continuous_id.prodMk continuous_const))))
          rw [integral_sub_peel e hcont_ws]
          have hinner (v' : SUN N) :
              (∫ w' : {x : {y : Fin K // y ∈ S} // x ≠ e} → SUN N,
                ((varProdPacket R a (fun x => if h : x = e then v' else w' ⟨x, h⟩) ^ 2 : ℝ) : ℂ) *
                  (wordHol ws (mergeCfg S (fun x => if h : x = e then v' else w' ⟨x, h⟩) y)).val k j
                ∂(Measure.pi fun _ => sunHaar N)) =
              ((shiftedPacket (R e.1) (a e) v' ^ 2 : ℝ) : ℂ) *
                (∫ w' : {x : {y : Fin K // y ∈ S} // x ≠ e} → SUN N,
                  (((∏ x ∈ Finset.univ.erase e,
                      shiftedPacket (R x.1) (a x) (if h : x = e then v else w' ⟨x, h⟩) ^ 2 : ℝ) : ℂ) *
                    (wordHol ws (mergeCfg S (Function.update
                      (fun x => if h : x = e then v else w' ⟨x, h⟩) e (a e)) y)).val k j)
                  ∂(Measure.pi fun _ => sunHaar N)) := by
            rw [← integral_const_mul]; congr 1; funext w'
            have hpp : varProdPacket R a (fun x => if h : x = e then v' else w' ⟨x, h⟩) ^ 2 =
                shiftedPacket (R e.1) (a e) v' ^ 2 *
                  ∏ x ∈ Finset.univ.erase e,
                    shiftedPacket (R x.1) (a x) (if h : x = e then v else w' ⟨x, h⟩) ^ 2 := by
              rw [varProdPacket_sq_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
              simp only [↓reduceDIte]
              congr 1; apply Finset.prod_congr rfl; intro x hx; simp [Finset.ne_of_mem_erase hx]
            have hws_v : wordHol ws (mergeCfg S (fun x => if h : x = e then v' else w' ⟨x, h⟩) y) =
                wordHol ws (mergeCfg S (Function.update
                  (fun x => if h : x = e then v else w' ⟨x, h⟩) e (a e)) y) := by
              have hupd : mergeCfg S (Function.update
                  (fun x => if h : x = e then v else w' ⟨x, h⟩) e (a e)) y =
                  Function.update (mergeCfg S (fun x => if h : x = e then v' else w' ⟨x, h⟩) y)
                    s.link (a e) := by
                funext m
                by_cases hm : m = s.link
                · subst hm; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hsS, e]
                · by_cases hmS : m ∈ S
                  · have hne : (⟨m, hmS⟩ : {x // x ∈ S}) ≠ e := fun h => hm (congrArg Subtype.val h)
                    simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hmS, hm, hne]
                  · simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hmS, hm]
              rw [hupd, wordHol_update_not_mem ws _ s.link hs_not_mem]
            rw [hpp, hws_v, Complex.ofReal_mul, mul_assoc]
          simp_rw [hinner]
          rw [integral_mul_const]
          have hnorm1 : (∫ v' : SUN N, ((shiftedPacket (R e.1) (a e) v' ^ 2 : ℝ) : ℂ) ∂sunHaar N) = 1 := by
            have hc : Integrable (fun v' : SUN N => shiftedPacket (R e.1) (a e) v' ^ 2) (sunHaar N) :=
              cintV ((shiftedPacket_cont (R e.1) (a e)).pow 2)
            have h := Complex.ofRealCLM.integral_comp_comm hc
            simp only [Complex.ofRealCLM_apply, shiftedPacket_norm (R e.1) (hR e.1 e.2), Complex.ofReal_one] at h
            exact h
          rw [hnorm1, one_mul]
        · intro k _; exact cintV (continuous_const.mul (hci k))
      simp_rw [hfactor]
      have hih (k : Fin N) := wordHol_varProdPacket_integral S hR a y ws hws_nodup k j
      simp_rw [hih]
      rw [integral_finset_sum]
      · simp_rw [integral_mul_const, shiftedPacket_matrix_eval (a e) s.inverse]
        dsimp [wordVarScalar]
        rw [ite_eq_left hsS, Complex.ofReal_mul, hstep a, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        have hse_a : (s.eval (mergeCfg S a y)).val =
            if s.inverse then ((a e)⁻¹).val else (a e).val := by
          unfold SignedLink.eval
          have hm : mergeCfg S a y s.link = a e := by
            simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hsS, e]
          rw [hm]; cases s.inverse <;> rfl
        rw [hse_a]; dsimp [e]; ring
      · intro k _
        have hinv_c : Continuous (fun v : SUN N => (if s.inverse then (v⁻¹).val else v.val) i k) := by
          cases s.inverse
          · simpa using continuous_entry_c i k
          · simpa [Function.comp_def] using (continuous_entry_c i k).comp continuous_inv
        exact cintV (((Complex.continuous_ofReal.comp ((shiftedPacket_cont (R e.1) (a e)).pow 2)).mul
          hinv_c).mul continuous_const)
    · have hse_const (u : SubCfg N K S) :
          s.eval (mergeCfg S u y) = s.eval (mergeCfg S a y) := by
        unfold SignedLink.eval
        have hm : mergeCfg S u y s.link = mergeCfg S a y s.link := by
          simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hsS]
        rw [hm]
      have hrew : (fun u : SubCfg N K S =>
          ((varProdPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol (s :: ws) (mergeCfg S u y)).val i j) =
          fun u => ∑ k : Fin N, (s.eval (mergeCfg S a y)).val i k *
            (((varProdPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol ws (mergeCfg S u y)).val k j) := by
        funext u
        rw [hstep u, hse_const u, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hrew, integral_finset_sum]
      · simp_rw [integral_const_mul]
        have hih (k : Fin N) := wordHol_varProdPacket_integral S hR a y ws hws_nodup k j
        simp_rw [hih]
        dsimp [wordVarScalar]
        rw [ite_eq_right hsS, one_mul, hstep a, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      · intro k _
        exact cintV (continuous_const.mul
          ((Complex.continuous_ofReal.comp ((continuous_varProdPacket R a).pow 2)).mul
            ((continuous_entry_c k j).comp ((continuous_wordHol ws).comp
              ((continuous_mergeCfg S).comp (continuous_id.prodMk continuous_const))))))

theorem wordDeficit_varProdPacket_bound {K : ℕ} (S : Finset (Fin K)) {R : Fin K → ℝ}
    (hR : ∀ e ∈ S, 0 < R e) (hR1 : ∀ e ∈ S, R e ≤ 1)
    (w : List (SignedLink K)) (hw : (w.map SignedLink.link).Nodup)
    (a : SubCfg N K S) (y : CompCfg N K S) :
    (∫ u, (1 - normTrace (wordHol w (mergeCfg S u y))) * varProdPacket R a u ^ 2 ∂subHaar N K S) ≤
      (1 - normTrace (wordHol w (mergeCfg S a y))) +
        (w.map fun s => if s.link ∈ S then R s.link ^ 2 / (2 * (N : ℝ)) else 0).sum := by
  have hN : 0 < N := by have hh : 2 ≤ N := Fact.out; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htr : (∫ u, normTrace (wordHol w (mergeCfg S u y)) * varProdPacket R a u ^ 2 ∂subHaar N K S) =
      wordVarScalar N S R w * normTrace (wordHol w (mergeCfg S a y)) := by
    have hdiag (i : Fin N) :
        (∫ u, varProdPacket R a u ^ 2 * ((wordHol w (mergeCfg S u y)).val i i).re ∂subHaar N K S) =
          wordVarScalar N S R w * ((wordHol w (mergeCfg S a y)).val i i).re := by
      have hC := wordHol_varProdPacket_integral S hR a y w hw i i
      have hc : Integrable (fun u : SubCfg N K S =>
          ((varProdPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol w (mergeCfg S u y)).val i i)
          (subHaar N K S) := cintV
        ((Complex.continuous_ofReal.comp ((continuous_varProdPacket R a).pow 2)).mul
          ((continuous_entry_c i i).comp ((continuous_wordHol w).comp
            ((continuous_mergeCfg S).comp (continuous_id.prodMk (continuous_const (y := y)))))))
      have hre := congrArg Complex.reCLM hC
      rw [← Complex.reCLM.integral_comp_comm hc] at hre
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      exact hre
    unfold normTrace Matrix.trace
    simp_rw [Matrix.diag_apply, div_eq_mul_inv, Complex.re_sum]
    have hrew : (fun u : SubCfg N K S =>
        (∑ i : Fin N, ((wordHol w (mergeCfg S u y)).val i i).re) * (N : ℝ)⁻¹ * varProdPacket R a u ^ 2) =
        fun u => (∑ i : Fin N, varProdPacket R a u ^ 2 * ((wordHol w (mergeCfg S u y)).val i i).re) *
          (N : ℝ)⁻¹ := by
      funext u; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hrew, integral_mul_const, integral_finset_sum]
    · simp_rw [hdiag, ← Finset.mul_sum]; ring
    · intro i _
      exact cintV (((continuous_varProdPacket R a).pow 2).mul
        (Complex.continuous_re.comp ((continuous_entry_c i i).comp ((continuous_wordHol w).comp
          ((continuous_mergeCfg S).comp (continuous_id.prodMk (continuous_const (y := y))))))))
  have h1 : (∫ u, (1 - normTrace (wordHol w (mergeCfg S u y))) * varProdPacket R a u ^ 2 ∂subHaar N K S) =
      1 - wordVarScalar N S R w * normTrace (wordHol w (mergeCfg S a y)) := by
    have hsub : (fun u => (1 - normTrace (wordHol w (mergeCfg S u y))) * varProdPacket R a u ^ 2) =
        fun u => varProdPacket R a u ^ 2 -
          normTrace (wordHol w (mergeCfg S u y)) * varProdPacket R a u ^ 2 := by
      funext u; ring
    have h1a : Integrable (fun u : SubCfg N K S => varProdPacket R a u ^ 2) (subHaar N K S) :=
      cintV ((continuous_varProdPacket R a).pow 2)
    have h1b : Integrable (fun u : SubCfg N K S =>
        normTrace (wordHol w (mergeCfg S u y)) * varProdPacket R a u ^ 2) (subHaar N K S) :=
      cintV ((continuous_normTrace.comp ((continuous_wordHol w).comp
        ((continuous_mergeCfg S).comp (continuous_id.prodMk (continuous_const (y := y)))))).mul
        ((continuous_varProdPacket R a).pow 2))
    rw [hsub, integral_sub h1a h1b, varProdPacket_norm hR, htr]
  rw [h1]
  have habs := (abs_le.mp (normTrace_abs (wordHol w (mergeCfg S a y)))).2
  have hsc_le : wordVarScalar N S R w ≤ 1 := wordVarScalar_le_one S hR hR1 w
  have hdiff : (1 - wordVarScalar N S R w) * normTrace (wordHol w (mergeCfg S a y)) ≤
      1 - wordVarScalar N S R w := by nlinarith
  have hexp : (1 - wordVarScalar N S R w) * normTrace (wordHol w (mergeCfg S a y)) =
      normTrace (wordHol w (mergeCfg S a y)) -
        wordVarScalar N S R w * normTrace (wordHol w (mergeCfg S a y)) := by ring
  have h1s := one_sub_wordVarScalar_le (N := N) S hR hR1 w
  linarith

theorem higgs_varPacket_energy_restore {V M P : ℕ} (G : HiggsLattice N V M P)
    {g γ J C0 : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (_hγ : 0 < γ)
    (hJ1 : 1 ≤ J) (hJ_ub : J ≤ C0 * g⁻¹ ^ 2) (hC0 : 0 ≤ C0)
    (S : Finset (Fin (V + M))) (a : SubCfg N (V + M) S) (y : CompCfg N (V + M) S) :
    let R : Fin (V + M) → ℝ := fun i => if i.val < V then 1 / (2 * Real.sqrt J) else g / 2
    g⁻¹ ^ 2 * (∫ u, G.magPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S) +
    J * (∫ u, G.higgsPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S) ≤
      g⁻¹ ^ 2 * G.magPot (mergeCfg S a y) + J * G.higgsPot (mergeCfg S a y) +
      (((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ) := by
  intro R
  have hR_pos : ∀ i ∈ S, 0 < R i := by
    intro i _; dsimp [R]; split_ifs <;> positivity
  have hR_le1 : ∀ i ∈ S, R i ≤ 1 := by
    intro i _; dsimp [R]
    split_ifs
    · have hsq : 1 ≤ Real.sqrt J := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hJ1
      rw [div_le_iff₀ (by positivity)]; linarith
    · linarith
  have hmag : g⁻¹ ^ 2 * (∫ u, G.magPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S) ≤
      g⁻¹ ^ 2 * G.magPot (mergeCfg S a y) +
        ((G.plaqDeg : ℝ) / (8 * (N : ℝ))) * (S.card : ℝ) := by
    have hint_mag : ∫ u, G.magPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S =
        ∑ p : Fin P, ∫ u, (1 - normTrace (wordHol (liftPlaqWord (V := V) (G.gauge.model.plaq p))
          (mergeCfg S u y))) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S := by
      have hrew : ∀ u, G.magPot (mergeCfg S u y) * varProdPacket R a u ^ 2 =
          ∑ p : Fin P, (1 - normTrace (wordHol (liftPlaqWord (V := V) (G.gauge.model.plaq p))
            (mergeCfg S u y))) * varProdPacket R a u ^ 2 := by
        intro u
        unfold HiggsLattice.magPot PlaquetteModel.potential Plaquette.deficit
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p _
        rw [wordHol_liftPlaqWord]
      simp_rw [hrew]
      exact integral_finset_sum _ fun p _ => cintV
        ((continuous_const.sub (continuous_normTrace.comp ((continuous_wordHol _).comp
          ((continuous_mergeCfg S).comp (continuous_id.prodMk continuous_const))))).mul
          ((continuous_varProdPacket R a).pow 2))
    rw [hint_mag]
    have hsum_le : ∑ p : Fin P, ∫ u, (1 - normTrace (wordHol (liftPlaqWord (V := V) (G.gauge.model.plaq p))
          (mergeCfg S u y))) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S ≤
        G.magPot (mergeCfg S a y) +
          (g ^ 2 / (8 * (N : ℝ))) * ((G.plaqDeg : ℝ) * (S.card : ℝ)) := by
      have hp (p : Fin P) := wordDeficit_varProdPacket_bound S hR_pos hR_le1
        (liftPlaqWord (V := V) (G.gauge.model.plaq p)) (liftPlaqWord_nodup _) a y
      have hsum_p := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hp p
      rw [Finset.sum_add_distrib] at hsum_p
      have hmag_a : ∑ p : Fin P, (1 - normTrace (wordHol (liftPlaqWord (V := V) (G.gauge.model.plaq p))
          (mergeCfg S a y))) = G.magPot (mergeCfg S a y) := by
        unfold HiggsLattice.magPot PlaquetteModel.potential Plaquette.deficit
        apply Finset.sum_congr rfl; intro p _; rw [wordHol_liftPlaqWord]
      rw [hmag_a] at hsum_p
      refine hsum_p.trans (add_le_add le_rfl ?_)
      have hR_link (e : Fin M) : R (linkIdx e) ^ 2 / (2 * (N : ℝ)) = g ^ 2 / (8 * (N : ℝ)) := by
        have hnot : ¬ (V + e.val < V) := by omega
        dsimp [R, linkIdx]; rw [ite_eq_right hnot]; ring
      let S_link : Finset (Fin M) := Finset.univ.filter fun e : Fin M => linkIdx (V := V) e ∈ S
      have hmem_link : ∀ e : Fin M, e ∈ S_link ↔ linkIdx (V := V) e ∈ S := fun e => by simp [S_link]
      have hword_eq (p : Fin P) :
          ((liftPlaqWord (V := V) (G.gauge.model.plaq p)).map
            fun s => if s.link ∈ S then R s.link ^ 2 / (2 * (N : ℝ)) else 0).sum =
          (g ^ 2 / (8 * (N : ℝ))) * (wordHits (G.gauge.model.plaq p).word S_link : ℝ) := by
        unfold liftPlaqWord wordHits
        rw [List.map_map]
        induction (G.gauge.model.plaq p).word with
        | nil => simp
        | cons s ws ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, Function.comp_apply]
          by_cases hs : linkIdx (V := V) s.link ∈ S
          · have hs' : s.link ∈ S_link := (hmem_link s.link).mpr hs
            simp only [hs, hs', ↓reduceIte, decide_true, List.length_cons, Nat.cast_add, Nat.cast_one]
            rw [hR_link s.link, ih]; ring
          · have hs' : s.link ∉ S_link := mt (hmem_link s.link).mp hs
            simp only [hs, hs', ↓reduceIte, decide_false, Bool.false_eq_true, zero_add]
            exact ih
      simp_rw [hword_eq, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hhits := sum_wordHits_eq_sum_degree G.gauge.model S_link
      have hdeg_le : ∑ e ∈ S_link, (G.gauge.model.linkDegree e : ℝ) ≤ (G.plaqDeg : ℝ) * (S.card : ℝ) := by
        have h1 : ∑ e ∈ S_link, (G.gauge.model.linkDegree e : ℝ) ≤ ∑ _e ∈ S_link, (G.plaqDeg : ℝ) :=
          Finset.sum_le_sum fun e _ => by exact_mod_cast G.plaqDeg_bound e
        have hcard : S_link.card ≤ S.card := by
          have hinj : Function.Injective (linkIdx (V := V) (M := M)) := fun a b h =>
            Fin.ext (by have := congrArg Fin.val h; dsimp [linkIdx] at this; omega)
          have hsub : S_link.image (linkIdx (V := V)) ⊆ S := by
            intro i hi
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
            exact (Finset.mem_filter.mp he).2
          rw [← Finset.card_image_of_injective S_link hinj]
          exact Finset.card_le_card hsub
        calc
          ∑ e ∈ S_link, (G.gauge.model.linkDegree e : ℝ) ≤ (S_link.card : ℝ) * (G.plaqDeg : ℝ) := by
            simpa using h1
          _ ≤ (S.card : ℝ) * (G.plaqDeg : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
          _ = (G.plaqDeg : ℝ) * (S.card : ℝ) := by ring
      have hcast : (∑ p : Fin P, (wordHits (G.gauge.model.plaq p).word S_link : ℝ)) =
          ∑ e ∈ S_link, (G.gauge.model.linkDegree e : ℝ) := by
        exact_mod_cast hhits
      rw [hcast]; exact hdeg_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ g⁻¹ ^ 2)
    have hgg : g⁻¹ ^ 2 * g ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hg0.ne', one_pow]
    calc
      g⁻¹ ^ 2 * (∑ p : Fin P, ∫ u, (1 - normTrace (wordHol (liftPlaqWord (V := V) (G.gauge.model.plaq p))
            (mergeCfg S u y))) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S)
          ≤ g⁻¹ ^ 2 * (G.magPot (mergeCfg S a y) +
              (g ^ 2 / (8 * (N : ℝ))) * ((G.plaqDeg : ℝ) * (S.card : ℝ))) := hmul
      _ = g⁻¹ ^ 2 * G.magPot (mergeCfg S a y) +
            (g⁻¹ ^ 2 * g ^ 2) * ((G.plaqDeg : ℝ) / (8 * (N : ℝ))) * (S.card : ℝ) := by ring
      _ = g⁻¹ ^ 2 * G.magPot (mergeCfg S a y) +
            ((G.plaqDeg : ℝ) / (8 * (N : ℝ))) * (S.card : ℝ) := by rw [hgg, one_mul]
  have hhig : J * (∫ u, G.higgsPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S) ≤
      J * G.higgsPot (mergeCfg S a y) +
        ((C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ) := by
    have hint_hig : ∫ u, G.higgsPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S =
        ∑ e : Fin M, ∫ u, (1 - normTrace (wordHol (higgsBondWord G.gauge.src G.gauge.dst e)
          (mergeCfg S u y))) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S := by
      have hrew : ∀ u, G.higgsPot (mergeCfg S u y) * varProdPacket R a u ^ 2 =
          ∑ e : Fin M, (1 - normTrace (wordHol (higgsBondWord G.gauge.src G.gauge.dst e)
            (mergeCfg S u y))) * varProdPacket R a u ^ 2 := by
        intro u; unfold HiggsLattice.higgsPot higgsBondDeficit higgsBondHol; rw [Finset.sum_mul]
      simp_rw [hrew]
      exact integral_finset_sum _ fun e _ => cintV
        ((continuous_const.sub (continuous_normTrace.comp ((continuous_wordHol _).comp
          ((continuous_mergeCfg S).comp (continuous_id.prodMk continuous_const))))).mul
          ((continuous_varProdPacket R a).pow 2))
    rw [hint_hig]
    have he (e : Fin M) := wordDeficit_varProdPacket_bound S hR_pos hR_le1
      (higgsBondWord G.gauge.src G.gauge.dst e) (higgsBondWord_nodup _ _ e (G.noLoop e)) a y
    have hsum_e := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => he e
    rw [Finset.sum_add_distrib] at hsum_e
    have hR_site (x : Fin V) : R (siteIdx x) ^ 2 / (2 * (N : ℝ)) = 1 / (8 * (N : ℝ) * J) := by
      dsimp [R, siteIdx]
      rw [ite_eq_left x.isLt, div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have hR_link (e : Fin M) : R (linkIdx e) ^ 2 / (2 * (N : ℝ)) = g ^ 2 / (8 * (N : ℝ)) := by
      have hnot : ¬ (V + e.val < V) := by omega
      dsimp [R, linkIdx]; rw [ite_eq_right hnot]; ring
    have hbond_sum : J * ∑ e : Fin M,
        ((higgsBondWord G.gauge.src G.gauge.dst e).map
          fun s => if s.link ∈ S then R s.link ^ 2 / (2 * (N : ℝ)) else 0).sum ≤
        ((C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ) := by
      have hJg2 : J * g ^ 2 ≤ C0 := by
        have h := mul_le_mul_of_nonneg_right hJ_ub (sq_nonneg g)
        have hgg : g⁻¹ ^ 2 * g ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hg0.ne', one_pow]
        rw [mul_assoc, hgg, mul_one] at h
        exact h
      have hJ_cancel : J * (1 / (8 * (N : ℝ) * J)) = 1 / (8 * (N : ℝ)) := by
        have hJ_pos : 0 < J := by linarith
        have hN_pos : (0 : ℝ) < (N : ℝ) := by have : 2 ≤ N := Fact.out; exact_mod_cast (by omega : 0 < N)
        field_simp [hJ_pos.ne', hN_pos.ne']
      have hterm (e : Fin M) :
          J * ((higgsBondWord G.gauge.src G.gauge.dst e).map
            fun s => if s.link ∈ S then R s.link ^ 2 / (2 * (N : ℝ)) else 0).sum ≤
          (1 / (8 * (N : ℝ))) * (if siteIdx (G.gauge.src e) ∈ S then 1 else 0) +
          (C0 / (8 * (N : ℝ))) * (if linkIdx e ∈ S then 1 else 0) +
          (1 / (8 * (N : ℝ))) * (if siteIdx (G.gauge.dst e) ∈ S then 1 else 0) := by
        simp only [higgsBondWord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [mul_add, mul_add, ← add_assoc]
        apply add_le_add
        · apply add_le_add
          · split_ifs
            · rw [hR_site, hJ_cancel, mul_one]
            · simp
          · split_ifs
            · rw [hR_link, mul_one]
              calc J * (g ^ 2 / (8 * (N : ℝ))) = (J * g ^ 2) / (8 * (N : ℝ)) := by ring
                _ ≤ C0 / (8 * (N : ℝ)) := div_le_div_of_nonneg_right hJg2 (by positivity)
            · simp
        · split_ifs
          · rw [hR_site, hJ_cancel, mul_one]
          · simp
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
      let S_site : Finset (Fin V) := Finset.univ.filter fun x : Fin V => siteIdx (M := M) x ∈ S
      let S_link : Finset (Fin M) := Finset.univ.filter fun e : Fin M => linkIdx (V := V) e ∈ S
      have hlink_cnt : ∑ e : Fin M, (if linkIdx (V := V) e ∈ S then (1 : ℝ) else 0) ≤ (S_link.card : ℝ) := by
        rw [← Finset.sum_filter]; simp [S_link]
      have hsite_cnt :
          (∑ e : Fin M, if siteIdx (M := M) (G.gauge.src e) ∈ S then (1 : ℝ) else 0) +
          (∑ e : Fin M, if siteIdx (M := M) (G.gauge.dst e) ∈ S then (1 : ℝ) else 0) ≤
          (G.siteDeg : ℝ) * (S_site.card : ℝ) := by
        have hrew : (∑ e : Fin M, if siteIdx (M := M) (G.gauge.src e) ∈ S then (1 : ℝ) else 0) +
            (∑ e : Fin M, if siteIdx (M := M) (G.gauge.dst e) ∈ S then (1 : ℝ) else 0) =
            ∑ x ∈ S_site, ∑ e : Fin M,
              ((if G.gauge.src e = x then (1 : ℝ) else 0) + (if G.gauge.dst e = x then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_add_distrib, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro e _
          rw [Finset.sum_add_distrib]
          congr 1
          · symm
            by_cases h : siteIdx (M := M) (G.gauge.src e) ∈ S
            · rw [ite_eq_left h, Finset.sum_eq_single (G.gauge.src e)]
              · simp
              · intro x _ hx; rw [ite_eq_right (Ne.symm hx)]
              · intro hnot
                have hmem : G.gauge.src e ∈ S_site := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                exact absurd hmem hnot
            · rw [ite_eq_right h]; apply Finset.sum_eq_zero; intro x hx
              rw [ite_eq_right]; intro heq; rw [heq] at h; exact h (Finset.mem_filter.mp hx).2
          · symm
            by_cases h : siteIdx (M := M) (G.gauge.dst e) ∈ S
            · rw [ite_eq_left h, Finset.sum_eq_single (G.gauge.dst e)]
              · simp
              · intro x _ hx; rw [ite_eq_right (Ne.symm hx)]
              · intro hnot
                have hmem : G.gauge.dst e ∈ S_site := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                exact absurd hmem hnot
            · rw [ite_eq_right h]; apply Finset.sum_eq_zero; intro x hx
              rw [ite_eq_right]; intro heq; rw [heq] at h; exact h (Finset.mem_filter.mp hx).2
        rw [hrew]
        have heach (x : Fin V) :
            ∑ e : Fin M, ((if G.gauge.src e = x then (1 : ℝ) else 0) +
              (if G.gauge.dst e = x then (1 : ℝ) else 0)) ≤ (G.siteDeg : ℝ) := by
          have hpt (e : Fin M) :
              (if G.gauge.src e = x then (1 : ℝ) else 0) + (if G.gauge.dst e = x then (1 : ℝ) else 0) ≤
              if G.gauge.src e = x ∨ G.gauge.dst e = x then 1 else 0 := by
            by_cases hs : G.gauge.src e = x
            · have hd : G.gauge.dst e ≠ x := fun h => G.noLoop e (hs.trans h.symm)
              simp [hs, hd]
            · by_cases hd : G.gauge.dst e = x <;> simp [hs, hd]
          calc
            _ ≤ ∑ e : Fin M, if G.gauge.src e = x ∨ G.gauge.dst e = x then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun e _ => hpt e
            _ = ((Finset.univ.filter fun e : Fin M => G.gauge.src e = x ∨ G.gauge.dst e = x).card : ℝ) := by
              rw [← Finset.sum_filter]; simp
            _ ≤ (G.siteDeg : ℝ) := by exact_mod_cast G.siteDeg_bound x
        calc
          _ ≤ ∑ _x ∈ S_site, (G.siteDeg : ℝ) := Finset.sum_le_sum fun x _ => heach x
          _ = (G.siteDeg : ℝ) * (S_site.card : ℝ) := by simp [mul_comm]
      have hcard_sum : (S_site.card : ℝ) ≤ (S.card : ℝ) ∧ (S_link.card : ℝ) ≤ (S.card : ℝ) := by
        constructor
        · have hinj : Function.Injective (siteIdx (V := V) (M := M)) := fun a b h =>
            Fin.ext (by have := congrArg Fin.val h; dsimp [siteIdx] at this; omega)
          have hsub : S_site.image (siteIdx (M := M)) ⊆ S := by
            intro i hi; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_filter.mp hx).2
          exact_mod_cast (by rw [← Finset.card_image_of_injective S_site hinj]; exact Finset.card_le_card hsub)
        · have hinj : Function.Injective (linkIdx (V := V) (M := M)) := fun a b h =>
            Fin.ext (by have := congrArg Fin.val h; dsimp [linkIdx] at this; omega)
          have hsub : S_link.image (linkIdx (V := V)) ⊆ S := by
            intro i hi; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_filter.mp he).2
          exact_mod_cast (by rw [← Finset.card_image_of_injective S_link hinj]; exact Finset.card_le_card hsub)
      have h1 : (1 / (8 * (N : ℝ))) * (∑ e : Fin M, if siteIdx (M := M) (G.gauge.src e) ∈ S then 1 else 0) +
          (1 / (8 * (N : ℝ))) * (∑ e : Fin M, if siteIdx (M := M) (G.gauge.dst e) ∈ S then 1 else 0) ≤
          ((G.siteDeg : ℝ) / (8 * (N : ℝ))) * (S.card : ℝ) := by
        have hsum1 := mul_le_mul_of_nonneg_left hsite_cnt (by positivity : 0 ≤ 1 / (8 * (N : ℝ)))
        have hsum2 : (1 / (8 * (N : ℝ))) * ((G.siteDeg : ℝ) * (S_site.card : ℝ)) ≤
            ((G.siteDeg : ℝ) / (8 * (N : ℝ))) * (S.card : ℝ) := by
          have := mul_le_mul_of_nonneg_left hcard_sum.1 (by positivity : 0 ≤ (G.siteDeg : ℝ) / (8 * (N : ℝ)))
          linarith [show (1 / (8 * (N : ℝ))) * ((G.siteDeg : ℝ) * (S_site.card : ℝ)) =
            ((G.siteDeg : ℝ) / (8 * (N : ℝ))) * (S_site.card : ℝ) by ring]
        linarith
      have h2 : (C0 / (8 * (N : ℝ))) * (∑ e : Fin M, if linkIdx (V := V) e ∈ S then 1 else 0) ≤
          (C0 / (8 * (N : ℝ))) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left (hlink_cnt.trans hcard_sum.2) (by positivity)
      linarith [show ((C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ) =
        (C0 / (8 * (N : ℝ))) * (S.card : ℝ) + ((G.siteDeg : ℝ) / (8 * (N : ℝ))) * (S.card : ℝ) by ring]
    have hmul := mul_le_mul_of_nonneg_left hsum_e (by linarith : 0 ≤ J)
    rw [mul_add] at hmul
    have hhig_a : ∑ e : Fin M, (1 - normTrace (wordHol (higgsBondWord G.gauge.src G.gauge.dst e)
        (mergeCfg S a y))) = G.higgsPot (mergeCfg S a y) := rfl
    rw [hhig_a] at hmul
    linarith
  linarith [show (((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ) =
    ((G.plaqDeg : ℝ) / (8 * (N : ℝ))) * (S.card : ℝ) +
    ((C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ) by ring]

def varProdPacketDeriv {K : ℕ} {S : Finset (Fin K)} (R : Fin K → ℝ)
    (a : SubCfg N K S) (e : {x : Fin K // x ∈ S}) (i : Axis N) (u : SubCfg N K S) : ℝ :=
  shiftedDeriv (R e.1) (a e) i (u e) *
    ∏ x ∈ Finset.univ.erase e, shiftedPacket (R x.1) (a x) (u x)

def varPacketSub {K : ℕ} (R : Fin K → ℝ) (S : Finset (Fin K))
    (hR : ∀ e ∈ S, 0 < R e)
    (a : SubCfg N K S) (φ : CompState N K S) : MultiLinkState N K where
  wave := fun z => varProdPacket R a (fun e => z e.1) * φ.wave (fun e => z e.1)
  grad := fun e i z =>
    if h : e ∈ S then
      varProdPacketDeriv R a ⟨e, h⟩ i (fun k => z k.1) * φ.wave (fun k => z k.1)
    else
      varProdPacket R a (fun k => z k.1) * φ.grad ⟨e, h⟩ i (fun k => z k.1)
  cont := ((continuous_varProdPacket R a).comp (continuous_pi fun e => continuous_apply e.1)).mul
    (φ.cont.comp (continuous_pi fun e => continuous_apply e.1))
  grad_cont := fun e i => by
    by_cases h : e ∈ S
    · simp only [dite_eq_left h]
      have hd : Continuous (varProdPacketDeriv R a ⟨e, h⟩ i) :=
        ((shiftedDeriv_cont (R e) (a ⟨e, h⟩) i).comp
          (continuous_apply (⟨e, h⟩ : {x : Fin K // x ∈ S}))).mul
          (continuous_finset_prod _ fun x _ => (shiftedPacket_cont (R x.1) (a x)).comp (continuous_apply x))
      exact (hd.comp (continuous_pi fun k => continuous_apply k.1)).mul
        (φ.cont.comp (continuous_pi fun k => continuous_apply k.1))
    · simp only [dite_eq_right h]
      exact ((continuous_varProdPacket R a).comp (continuous_pi fun k => continuous_apply k.1)).mul
        ((φ.grad_cont ⟨e, h⟩ i).comp (continuous_pi fun k => continuous_apply k.1))
  deriv_eq := fun e i z => by
    by_cases h : e ∈ S
    · simp only [dite_eq_left h]
      have hfun : (fun t : ℝ => varProdPacket R a (fun k => cfgRotate e i t z k.1) *
            φ.wave (fun k => cfgRotate e i t z k.1)) =
          fun t => (shiftedPacket (R e) (a ⟨e, h⟩) (axisPath N i t * z e) *
            ∏ x ∈ Finset.univ.erase ⟨e, h⟩, shiftedPacket (R x.1) (a x) (z x.1)) *
            φ.wave (fun k => z k.1) := by
        funext t
        congr 1
        · unfold varProdPacket
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨e, h⟩)]
          congr 1
          · simp [cfgRotate]
          · apply Finset.prod_congr rfl; intro x hx
            have hne : x.1 ≠ e := fun heq => Finset.ne_of_mem_erase hx (Subtype.ext heq)
            simp [cfgRotate, Function.update_of_ne hne]
        · congr 1; funext k
          have hne : k.1 ≠ e := fun heq => k.2 (heq ▸ h)
          simp [cfgRotate, Function.update_of_ne hne]
      rw [hfun]
      exact ((shiftedPacket_hasDeriv (R e) (hR e h) (a ⟨e, h⟩) i (z e)).mul_const _).mul_const _
    · simp only [dite_eq_right h]
      have hfun : (fun t : ℝ => varProdPacket R a (fun k => cfgRotate e i t z k.1) *
            φ.wave (fun k => cfgRotate e i t z k.1)) =
          fun t => varProdPacket R a (fun k => z k.1) *
            φ.wave (compRotate ⟨e, h⟩ i t (fun k => z k.1)) := by
        funext t; congr 1
        · congr 1; funext k
          have hne : k.1 ≠ e := fun heq => h (heq ▸ k.2)
          simp [cfgRotate, Function.update_of_ne hne]
        · congr 1; funext k
          by_cases hk : k = ⟨e, h⟩
          · subst hk; simp [cfgRotate, compRotate]
          · have hne : k.1 ≠ e := fun heq => hk (Subtype.ext heq)
            simp [cfgRotate, compRotate, Function.update_of_ne hne, Function.update_of_ne hk]
      rw [hfun]
      exact (φ.deriv_eq ⟨e, h⟩ i (fun k => z k.1)).const_mul _

def HiggsLattice.bottom {V M P : ℕ} (G : HiggsLattice N V M P) (g γ J : ℝ) : ℝ :=
  sInf {v | ∃ f : MultiLinkState N (V + M), 0 < multiMass f ∧ v = G.energy g γ J f / multiMass f}

theorem higgs_simultaneous_freezing_large_J (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C_kin : ℝ, 0 ≤ C_kin ∧
      ∀ {V M P : ℕ} (G : HiggsLattice N V M P) {g γ J C0 : ℝ},
        0 < g → g ≤ 1 → 0 < γ → 1 ≤ J → J ≤ C0 * g⁻¹ ^ 2 → 0 ≤ C0 →
        ∀ (S : Finset (Fin (V + M))) (f : MultiLinkState N (V + M)),
          ∑ i ∈ S, G.energyCoeff g γ J i * linkKin i f ≤
            G.energy g γ J f - G.bottom g γ J * multiMass f +
              (4 * max 1 γ * C_kin +
                ((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) *
                (S.card : ℝ) * multiMass f := by
  obtain ⟨C_kin, hCkin_pos, hCkin⟩ := capK_over_mass_bound N
  refine ⟨C_kin, hCkin_pos, ?_⟩
  intro V M P G g γ J C0 hg0 hg1 hγ hJ1 hJ_ub hC0 S f
  let R : Fin (V + M) → ℝ := fun i => if i.val < V then 1 / (2 * Real.sqrt J) else g / 2
  have hR_pos : ∀ i ∈ S, 0 < R i := fun i _ => by dsimp [R]; split_ifs <;> positivity
  have hR_le1 : ∀ i ∈ S, R i ≤ 1 := fun i _ => by
    dsimp [R]; split_ifs
    · have hsq : 1 ≤ Real.sqrt J := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hJ1
      rw [div_le_iff₀ (by positivity)]; linarith
    · linarith
  let C_tot : ℝ := 4 * max 1 γ * C_kin + ((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))
  let compEn (a : SubCfg N (V + M) S) (φ : CompState N (V + M) S) : ℝ :=
    (∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
      ∫ y, ∑ ax : Axis N, φ.grad i ax y ^ 2 ∂compHaar N (V + M) S) +
    g⁻¹ ^ 2 * (∫ y, G.magPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S) +
    J * (∫ y, G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S)
  have hslice_lb (a : SubCfg N (V + M) S) (φ : CompState N (V + M) S) :
      (G.bottom g γ J - C_tot * (S.card : ℝ)) * compMass φ ≤ compEn a φ := by
    by_cases hφ : 0 < compMass φ
    · let trial := varPacketSub R S hR_pos a φ
      have hm1 (u : SubCfg N (V + M) S) (y : CompCfg N (V + M) S) :
          (fun e : {x // x ∈ S} => mergeCfg S u y e.1) = u := by
        funext e; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, e.2]
      have hm2 (u : SubCfg N (V + M) S) (y : CompCfg N (V + M) S) :
          (fun e : {x // x ∉ S} => mergeCfg S u y e.1) = y := by
        funext e; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, e.2]
      have hmass : multiMass trial = compMass φ := by
        unfold multiMass
        rw [integral_cfg_split S (F := fun z => trial.wave z ^ 2) (trial.cont.pow 2)]
        have hpt (u : SubCfg N (V + M) S) (y : CompCfg N (V + M) S) :
            trial.wave (mergeCfg S u y) ^ 2 = varProdPacket R a u ^ 2 * φ.wave y ^ 2 := by
          simp [trial, varPacketSub, hm1, hm2, mul_pow]
        simp_rw [hpt, integral_const_mul, integral_mul_const, varProdPacket_norm hR_pos, one_mul]
        rfl
      have hsub_kin (i : Fin (V + M)) (hi : i ∈ S) :
          G.energyCoeff g γ J i * linkKin i trial ≤ (4 * max 1 γ * C_kin) * compMass φ := by
        have hkin_eq : linkKin i trial = (capK (N := N) (R i) / capMass (N := N) (R i)) * compMass φ := by
          unfold linkKin
          rw [integral_cfg_split S (F := fun z => ∑ ax : Axis N, trial.grad i ax z ^ 2)
            (continuous_finset_sum _ fun ax _ => (trial.grad_cont i ax).pow 2)]
          have hpt (u : SubCfg N (V + M) S) (y : CompCfg N (V + M) S) :
              (∑ ax : Axis N, trial.grad i ax (mergeCfg S u y) ^ 2) =
                (∑ ax : Axis N, varProdPacketDeriv R a ⟨i, hi⟩ ax u ^ 2) * φ.wave y ^ 2 := by
            simp [trial, varPacketSub, hi, hm1, hm2, mul_pow, Finset.sum_mul]
          simp_rw [hpt, integral_const_mul, integral_mul_const]
          congr 1
          have hfun : (fun u : SubCfg N (V + M) S => ∑ ax : Axis N, varProdPacketDeriv R a ⟨i, hi⟩ ax u ^ 2) =
              fun u => ∏ x : {k : Fin (V + M) // k ∈ S},
                if x = ⟨i, hi⟩ then ∑ ax : Axis N, shiftedDeriv (R i) (a ⟨i, hi⟩) ax (u x) ^ 2
                else shiftedPacket (R x.1) (a x) (u x) ^ 2 := by
            funext u
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨i, hi⟩)]
            simp only [↓reduceIte]
            have hrest : ∏ x ∈ Finset.univ.erase ⟨i, hi⟩,
                (if x = ⟨i, hi⟩ then ∑ ax : Axis N, shiftedDeriv (R i) (a ⟨i, hi⟩) ax (u x) ^ 2
                 else shiftedPacket (R x.1) (a x) (u x) ^ 2) =
                (∏ x ∈ Finset.univ.erase ⟨i, hi⟩, shiftedPacket (R x.1) (a x) (u x)) ^ 2 := by
              rw [← Finset.prod_pow]
              apply Finset.prod_congr rfl; intro x hx; rw [ite_eq_right (Finset.ne_of_mem_erase hx)]
            rw [hrest, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro ax _; unfold varProdPacketDeriv; ring
          unfold subHaar
          rw [hfun, MeasureTheory.integral_fintype_prod_eq_prod
            (f := fun (x : {k : Fin (V + M) // k ∈ S}) (v : SUN N) =>
              if x = ⟨i, hi⟩ then ∑ ax : Axis N, shiftedDeriv (R i) (a ⟨i, hi⟩) ax v ^ 2
              else shiftedPacket (R x.1) (a x) v ^ 2),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨i, hi⟩)]
          have h1 : (∫ v : SUN N, (if (⟨i, hi⟩ : {k // k ∈ S}) = ⟨i, hi⟩ then
              ∑ ax : Axis N, shiftedDeriv (R i) (a ⟨i, hi⟩) ax v ^ 2
              else shiftedPacket (R i) (a ⟨i, hi⟩) v ^ 2) ∂sunHaar N) =
              capK (N := N) (R i) / capMass (N := N) (R i) := by
            simp only [↓reduceIte]; exact shiftedPacket_kinetic (R i) (hR_pos i hi) (a ⟨i, hi⟩)
          have h2 : ∏ x ∈ Finset.univ.erase ⟨i, hi⟩,
              (∫ v : SUN N, (if x = ⟨i, hi⟩ then ∑ ax : Axis N, shiftedDeriv (R i) (a ⟨i, hi⟩) ax v ^ 2
                else shiftedPacket (R x.1) (a x) v ^ 2) ∂sunHaar N) = 1 := by
            apply Finset.prod_eq_one; intro x hx
            simp only [ite_eq_right (Finset.ne_of_mem_erase hx)]
            exact shiftedPacket_norm (R x.1) (hR_pos x.1 x.2) (a x)
          rw [h1, h2, mul_one]
        rw [hkin_eq, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (compMass_nonneg φ)
        have hck : capK (N := N) (R i) / capMass (N := N) (R i) ≤ C_kin / (R i) ^ 2 :=
          (div_le_iff₀ (capMass_pos (N := N) (hR_pos i hi))).mpr (hCkin (R i) (hR_pos i hi))
        dsimp [HiggsLattice.energyCoeff, R] at hck ⊢
        split_ifs with hV
        · rw [ite_eq_left hV] at hck
          have hRsq : (1 / (2 * Real.sqrt J)) ^ 2 = 1 / (4 * J) := by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
          rw [hRsq] at hck
          have hmul : (γ / J) * (C_kin / (1 / (4 * J))) = 4 * γ * C_kin := by
            have hJpos : 0 < J := by linarith
            field_simp [hJpos.ne']
          have h1 := mul_le_mul_of_nonneg_left hck (by positivity : 0 ≤ γ / J)
          rw [hmul] at h1
          exact h1.trans (by nlinarith [le_max_right (1 : ℝ) γ])
        · rw [ite_eq_right hV] at hck
          have hRsq : (g / 2) ^ 2 = g ^ 2 / 4 := by ring
          rw [hRsq] at hck
          have hmul : g ^ 2 * (C_kin / (g ^ 2 / 4)) = 4 * C_kin := by
            field_simp [hg0.ne']
          have h1 := mul_le_mul_of_nonneg_left hck (sq_nonneg g)
          rw [hmul] at h1
          exact h1.trans (by nlinarith [le_max_left (1 : ℝ) γ])
      have hcomp_kin : ∑ i ∈ Sᶜ, G.energyCoeff g γ J i * linkKin i trial =
          ∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
            ∫ y, ∑ ax : Axis N, φ.grad i ax y ^ 2 ∂compHaar N (V + M) S := by
        have heach (i : {i : Fin (V + M) // i ∉ S}) :
            linkKin i.1 trial = ∫ y, ∑ ax : Axis N, φ.grad i ax y ^ 2 ∂compHaar N (V + M) S := by
          unfold linkKin
          rw [integral_cfg_split S (F := fun z => ∑ ax : Axis N, trial.grad i.1 ax z ^ 2)
            (continuous_finset_sum _ fun ax _ => (trial.grad_cont i.1 ax).pow 2)]
          have hpt (u : SubCfg N (V + M) S) (y : CompCfg N (V + M) S) :
              (∑ ax : Axis N, trial.grad i.1 ax (mergeCfg S u y) ^ 2) =
                varProdPacket R a u ^ 2 * ∑ ax : Axis N, φ.grad i ax y ^ 2 := by
            simp [trial, varPacketSub, i.2, hm1, hm2, mul_pow, Finset.mul_sum]
          simp_rw [hpt, integral_const_mul, integral_mul_const, varProdPacket_norm hR_pos, one_mul]
        rw [← Finset.sum_coe_sort Sᶜ]
        refine Finset.sum_bij (fun e _ => (⟨e.1, Finset.mem_compl.mp e.2⟩ : {i : Fin (V + M) // i ∉ S}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : {i : Fin (V + M) // i ∉ S} => x.1) h))
          (fun b _ => ⟨⟨b.1, Finset.mem_compl.mpr b.2⟩, Finset.mem_univ _, rfl⟩)
          (fun e _ => by rw [heach ⟨e.1, Finset.mem_compl.mp e.2⟩])
      have hpot :
          g⁻¹ ^ 2 * (∫ z, G.magPot z * trial.wave z ^ 2 ∂cfgHaar N (V + M)) +
          J * (∫ z, G.higgsPot z * trial.wave z ^ 2 ∂cfgHaar N (V + M)) ≤
          g⁻¹ ^ 2 * (∫ y, G.magPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S) +
          J * (∫ y, G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S) +
          (((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ) * compMass φ := by
        have hsplit_int (Q : Cfg N (V + M) → ℝ) (hQ : Continuous Q) :
            ∫ z, Q z * trial.wave z ^ 2 ∂cfgHaar N (V + M) =
            ∫ y, (∫ u, Q (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S) *
              φ.wave y ^ 2 ∂compHaar N (V + M) S := by
          rw [integral_cfg_split S (F := fun z => Q z * trial.wave z ^ 2) (hQ.mul (trial.cont.pow 2))]
          have hpt (u : SubCfg N (V + M) S) (y : CompCfg N (V + M) S) :
              Q (mergeCfg S u y) * trial.wave (mergeCfg S u y) ^ 2 =
                (Q (mergeCfg S u y) * varProdPacket R a u ^ 2) * φ.wave y ^ 2 := by
            simp [trial, varPacketSub, hm1, hm2, mul_pow, mul_assoc]
          simp_rw [hpt]
          have hjoint : Integrable (fun p : SubCfg N (V + M) S × CompCfg N (V + M) S =>
              (Q (mergeCfg S p.1 p.2) * varProdPacket R a p.1 ^ 2) * φ.wave p.2 ^ 2)
              ((subHaar N (V + M) S).prod (compHaar N (V + M) S)) :=
            cintV (((hQ.comp (continuous_mergeCfg S)).mul
              (((continuous_varProdPacket R a).comp continuous_fst).pow 2)).mul
              ((φ.cont.comp continuous_snd).pow 2))
          rw [integral_integral_swap hjoint]
          simp_rw [integral_mul_const]
        rw [hsplit_int G.magPot G.continuous_magPot, hsplit_int G.higgsPot G.continuous_higgsPot]
        have hi1 : Integrable (fun y => (∫ u, G.magPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S) *
            φ.wave y ^ 2) (compHaar N (V + M) S) := by
          have hj : Integrable (fun p : SubCfg N (V + M) S × CompCfg N (V + M) S =>
              (G.magPot (mergeCfg S p.1 p.2) * varProdPacket R a p.1 ^ 2) * φ.wave p.2 ^ 2)
              ((subHaar N (V + M) S).prod (compHaar N (V + M) S)) :=
            cintV (((G.continuous_magPot.comp (continuous_mergeCfg S)).mul
              (((continuous_varProdPacket R a).comp continuous_fst).pow 2)).mul
              ((φ.cont.comp continuous_snd).pow 2))
          simpa only [integral_mul_const] using hj.integral_prod_right
        have hi2 : Integrable (fun y => (∫ u, G.higgsPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S) *
            φ.wave y ^ 2) (compHaar N (V + M) S) := by
          have hj : Integrable (fun p : SubCfg N (V + M) S × CompCfg N (V + M) S =>
              (G.higgsPot (mergeCfg S p.1 p.2) * varProdPacket R a p.1 ^ 2) * φ.wave p.2 ^ 2)
              ((subHaar N (V + M) S).prod (compHaar N (V + M) S)) :=
            cintV (((G.continuous_higgsPot.comp (continuous_mergeCfg S)).mul
              (((continuous_varProdPacket R a).comp continuous_fst).pow 2)).mul
              ((φ.cont.comp continuous_snd).pow 2))
          simpa only [integral_mul_const] using hj.integral_prod_right
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
        have hrhs_int : Integrable (fun y =>
            (g⁻¹ ^ 2 * G.magPot (mergeCfg S a y) + J * G.higgsPot (mergeCfg S a y) +
              (((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ)) * φ.wave y ^ 2)
            (compHaar N (V + M) S) :=
          cintV ((((continuous_const.mul (G.continuous_magPot.comp ((continuous_mergeCfg S).comp
            (continuous_const.prodMk continuous_id)))).add
            (continuous_const.mul (G.continuous_higgsPot.comp ((continuous_mergeCfg S).comp
              (continuous_const.prodMk continuous_id))))).add continuous_const).mul (φ.cont.pow 2))
        have hmono : ∫ y, (g⁻¹ ^ 2 * ((∫ u, G.magPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S) * φ.wave y ^ 2) +
            J * ((∫ u, G.higgsPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S) * φ.wave y ^ 2))
            ∂compHaar N (V + M) S ≤
            ∫ y, (g⁻¹ ^ 2 * G.magPot (mergeCfg S a y) + J * G.higgsPot (mergeCfg S a y) +
              (((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ)) * φ.wave y ^ 2
            ∂compHaar N (V + M) S :=
          integral_mono ((hi1.const_mul (g⁻¹ ^ 2)).add (hi2.const_mul J)) hrhs_int (fun y => by
            have hres := higgs_varPacket_energy_restore G hg0 hg1 hγ hJ1 hJ_ub hC0 S a y
            dsimp only at hres
            have hm := mul_le_mul_of_nonneg_right hres (sq_nonneg (φ.wave y))
            have hring : (g⁻¹ ^ 2 * (∫ u, G.magPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S) +
                J * (∫ u, G.higgsPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S)) * φ.wave y ^ 2 =
                g⁻¹ ^ 2 * ((∫ u, G.magPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S) * φ.wave y ^ 2) +
                J * ((∫ u, G.higgsPot (mergeCfg S u y) * varProdPacket R a u ^ 2 ∂subHaar N (V + M) S) * φ.wave y ^ 2) := by
              ring
            rw [← hring]; exact hm)
        have hsplit_rhs : ∫ y, (g⁻¹ ^ 2 * G.magPot (mergeCfg S a y) + J * G.higgsPot (mergeCfg S a y) +
            (((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ)) * φ.wave y ^ 2
            ∂compHaar N (V + M) S =
            g⁻¹ ^ 2 * (∫ y, G.magPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S) +
            J * (∫ y, G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S) +
            (((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ) * compMass φ := by
          have hpt : ∀ y, (g⁻¹ ^ 2 * G.magPot (mergeCfg S a y) + J * G.higgsPot (mergeCfg S a y) +
              (((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ)) * φ.wave y ^ 2 =
              g⁻¹ ^ 2 * (G.magPot (mergeCfg S a y) * φ.wave y ^ 2) +
              J * (G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2) +
              ((((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ)) * φ.wave y ^ 2 := by
            intro y; ring
          simp_rw [hpt]
          have hc1 : Integrable (fun y => g⁻¹ ^ 2 * (G.magPot (mergeCfg S a y) * φ.wave y ^ 2))
              (compHaar N (V + M) S) :=
            (cintV ((G.continuous_magPot.comp ((continuous_mergeCfg S).comp
              (continuous_const.prodMk continuous_id))).mul (φ.cont.pow 2))).const_mul _
          have hc2 : Integrable (fun y => J * (G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2))
              (compHaar N (V + M) S) :=
            (cintV ((G.continuous_higgsPot.comp ((continuous_mergeCfg S).comp
              (continuous_const.prodMk continuous_id))).mul (φ.cont.pow 2))).const_mul _
          have hc12 : Integrable (fun y => g⁻¹ ^ 2 * (G.magPot (mergeCfg S a y) * φ.wave y ^ 2) +
              J * (G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2)) (compHaar N (V + M) S) := hc1.add hc2
          have hc3 : Integrable (fun y =>
              ((((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) * (S.card : ℝ)) * φ.wave y ^ 2)
              (compHaar N (V + M) S) :=
            (cintV (φ.cont.pow 2)).const_mul _
          rw [integral_add hc12 hc3, integral_add hc1 hc2,
            integral_const_mul, integral_const_mul, integral_const_mul]
          rfl
        exact hmono.trans_eq hsplit_rhs
      have htot_kin : ∑ i : Fin (V + M), G.energyCoeff g γ J i * linkKin i trial =
          (∑ i ∈ S, G.energyCoeff g γ J i * linkKin i trial) +
          (∑ i ∈ Sᶜ, G.energyCoeff g γ J i * linkKin i trial) :=
        (Finset.sum_add_sum_compl S _).symm
      have hsub_sum : ∑ i ∈ S, G.energyCoeff g γ J i * linkKin i trial ≤
          (4 * max 1 γ * C_kin) * (S.card : ℝ) * compMass φ := by
        calc
          _ ≤ ∑ _i ∈ S, (4 * max 1 γ * C_kin) * compMass φ := Finset.sum_le_sum fun i hi => hsub_kin i hi
          _ = (S.card : ℝ) * ((4 * max 1 γ * C_kin) * compMass φ) := by simp
          _ = (4 * max 1 γ * C_kin) * (S.card : ℝ) * compMass φ := by ring
      have htrial_en : G.energy g γ J trial ≤ compEn a φ + C_tot * (S.card : ℝ) * compMass φ := by
        unfold HiggsLattice.energy
        rw [htot_kin, hcomp_kin]
        dsimp [compEn, C_tot]; linarith
      have hbot_le : G.bottom g γ J ≤ G.energy g γ J trial / multiMass trial := by
        apply csInf_le
        · use 0; rintro v ⟨u, hu, rfl⟩; exact div_nonneg (G.energy_nonneg hg0 hγ (by linarith) u) hu.le
        · exact ⟨trial, by rwa [hmass], rfl⟩
      rw [hmass] at hbot_le
      have hmul := (le_div_iff₀ hφ).mp hbot_le
      linarith
    · have hm0 : compMass φ = 0 := le_antisymm (le_of_not_gt hφ) (compMass_nonneg φ)
      rw [hm0, mul_zero]
      dsimp [compEn]
      have h1 : 0 ≤ ∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
          ∫ y, ∑ ax : Axis N, φ.grad i ax y ^ 2 ∂compHaar N (V + M) S :=
        Finset.sum_nonneg fun i _ => mul_nonneg (by dsimp [HiggsLattice.energyCoeff]; split_ifs <;> positivity)
          (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h2 : 0 ≤ ∫ y, G.magPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S :=
        integral_nonneg fun y => mul_nonneg (G.magPot_nonneg _) (sq_nonneg _)
      have h3 : 0 ≤ ∫ y, G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S :=
        integral_nonneg fun y => mul_nonneg (G.higgsPot_nonneg _) (sq_nonneg _)
      positivity
  have hmass_split : multiMass f = ∫ a, compMass (f.slice S a) ∂subHaar N (V + M) S :=
    integral_cfg_split S (f.cont.pow 2)
  have hcomp_split :
      (∑ i ∈ Sᶜ, G.energyCoeff g γ J i * linkKin i f) +
      g⁻¹ ^ 2 * (∫ z, G.magPot z * f.wave z ^ 2 ∂cfgHaar N (V + M)) +
      J * (∫ z, G.higgsPot z * f.wave z ^ 2 ∂cfgHaar N (V + M)) =
      ∫ a, compEn a (f.slice S a) ∂subHaar N (V + M) S := by
    have hk_each (i : {i : Fin (V + M) // i ∉ S}) :
        linkKin i.1 f = ∫ a, ∫ y, ∑ ax : Axis N, (f.slice S a).grad i ax y ^ 2
          ∂compHaar N (V + M) S ∂subHaar N (V + M) S :=
      integral_cfg_split S (F := fun z => ∑ ax : Axis N, f.grad i.1 ax z ^ 2)
        (continuous_finset_sum _ fun ax _ => (f.grad_cont i.1 ax).pow 2)
    have hk_sum : ∑ i ∈ Sᶜ, G.energyCoeff g γ J i * linkKin i f =
        ∫ a, ∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
          ∫ y, ∑ ax : Axis N, (f.slice S a).grad i ax y ^ 2 ∂compHaar N (V + M) S
        ∂subHaar N (V + M) S := by
      rw [← Finset.sum_coe_sort Sᶜ]
      have hbij : ∑ e : ↥(Sᶜ), G.energyCoeff g γ J e.1 * linkKin e.1 f =
          ∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 * linkKin i.1 f :=
        Finset.sum_bij (fun e _ => (⟨e.1, Finset.mem_compl.mp e.2⟩ : {i : Fin (V + M) // i ∉ S}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : {i : Fin (V + M) // i ∉ S} => x.1) h))
          (fun b _ => ⟨⟨b.1, Finset.mem_compl.mpr b.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have hk_mul (i : {i : Fin (V + M) // i ∉ S}) :
          G.energyCoeff g γ J i.1 * linkKin i.1 f =
            ∫ a, G.energyCoeff g γ J i.1 *
              ∫ y, ∑ ax : Axis N, (f.slice S a).grad i ax y ^ 2 ∂compHaar N (V + M) S
            ∂subHaar N (V + M) S := by
        rw [hk_each i, ← integral_const_mul]
      rw [hbij]
      simp_rw [hk_mul]
      rw [← integral_finset_sum]
      intro i _
      exact ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
        (continuous_finset_sum _ fun ax _ =>
          ((f.grad_cont i.1 ax).comp (continuous_mergeCfg S)).pow 2)).integral_prod_left).const_mul _
    have hp1 : ∫ z, G.magPot z * f.wave z ^ 2 ∂cfgHaar N (V + M) =
        ∫ a, ∫ y, G.magPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S
        ∂subHaar N (V + M) S :=
      integral_cfg_split S (F := fun z => G.magPot z * f.wave z ^ 2) (G.continuous_magPot.mul (f.cont.pow 2))
    have hp2 : ∫ z, G.higgsPot z * f.wave z ^ 2 ∂cfgHaar N (V + M) =
        ∫ a, ∫ y, G.higgsPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S
        ∂subHaar N (V + M) S :=
      integral_cfg_split S (F := fun z => G.higgsPot z * f.wave z ^ 2) (G.continuous_higgsPot.mul (f.cont.pow 2))
    rw [hk_sum, hp1, hp2, ← integral_const_mul, ← integral_const_mul]
    have hi_k : Integrable (fun a => ∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
        ∫ y, ∑ ax : Axis N, (f.slice S a).grad i ax y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) :=
      integrable_finset_sum _ fun i _ =>
        ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
          (continuous_finset_sum _ fun ax _ =>
            ((f.grad_cont i.1 ax).comp (continuous_mergeCfg S)).pow 2)).integral_prod_left).const_mul _
    have hi_p1 : Integrable (fun a => g⁻¹ ^ 2 *
        ∫ y, G.magPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) :=
      ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
        ((G.continuous_magPot.comp (continuous_mergeCfg S)).mul
          ((f.cont.comp (continuous_mergeCfg S)).pow 2))).integral_prod_left).const_mul _
    have hi_kp1 : Integrable (fun a => (∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
        ∫ y, ∑ ax : Axis N, (f.slice S a).grad i ax y ^ 2 ∂compHaar N (V + M) S) +
        g⁻¹ ^ 2 * ∫ y, G.magPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) := hi_k.add hi_p1
    have hi_p2 : Integrable (fun a => J *
        ∫ y, G.higgsPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) :=
      ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
        ((G.continuous_higgsPot.comp (continuous_mergeCfg S)).mul
          ((f.cont.comp (continuous_mergeCfg S)).pow 2))).integral_prod_left).const_mul _
    rw [← integral_add hi_k hi_p1, ← integral_add hi_kp1 hi_p2]
  have hint_m : Integrable (fun a => (G.bottom g γ J - C_tot * (S.card : ℝ)) * compMass (f.slice S a))
      (subHaar N (V + M) S) :=
    ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
      ((f.cont.comp (continuous_mergeCfg S)).pow 2)).integral_prod_left).const_mul _
  have hint_c : Integrable (fun a => compEn a (f.slice S a)) (subHaar N (V + M) S) := by
    have hi_k : Integrable (fun a => ∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
        ∫ y, ∑ ax : Axis N, (f.slice S a).grad i ax y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) :=
      integrable_finset_sum _ fun i _ =>
        ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
          (continuous_finset_sum _ fun ax _ =>
            ((f.grad_cont i.1 ax).comp (continuous_mergeCfg S)).pow 2)).integral_prod_left).const_mul _
    have hi_p1 : Integrable (fun a => g⁻¹ ^ 2 *
        ∫ y, G.magPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) :=
      ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
        ((G.continuous_magPot.comp (continuous_mergeCfg S)).mul
          ((f.cont.comp (continuous_mergeCfg S)).pow 2))).integral_prod_left).const_mul _
    have hi_p2 : Integrable (fun a => J *
        ∫ y, G.higgsPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) :=
      ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
        ((G.continuous_higgsPot.comp (continuous_mergeCfg S)).mul
          ((f.cont.comp (continuous_mergeCfg S)).pow 2))).integral_prod_left).const_mul _
    exact (hi_k.add hi_p1).add hi_p2
  have hmono := integral_mono hint_m hint_c (fun a => hslice_lb a (f.slice S a))
  rw [integral_const_mul, ← hmass_split, ← hcomp_split] at hmono
  have htot : ∑ i : Fin (V + M), G.energyCoeff g γ J i * linkKin i f =
      (∑ i ∈ S, G.energyCoeff g γ J i * linkKin i f) +
      (∑ i ∈ Sᶜ, G.energyCoeff g γ J i * linkKin i f) :=
    (Finset.sum_add_sum_compl S _).symm
  unfold HiggsLattice.energy
  rw [htot]
  dsimp [C_tot] at hmono
  linarith

theorem higgs_site_deletion_concrete {V M P : ℕ} (G : HiggsLattice N V M P)
    {g γ J : ℝ} (hg0 : 0 < g) (hγ : 0 < γ) (hJ0 : 0 < J)
    (x : Fin V) (f : MultiLinkState N (V + M)) :
    (γ / J) * linkKin (siteIdx x) f ≤
      G.energy g γ J f - G.bottom g γ J * multiMass f +
        2 * J * (G.siteDeg : ℝ) * multiMass f := by
  let S : Finset (Fin (V + M)) := {siteIdx x}
  let compEn (a : SubCfg N (V + M) S) (φ : CompState N (V + M) S) : ℝ :=
    (∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
      ∫ y, ∑ ax : Axis N, φ.grad i ax y ^ 2 ∂compHaar N (V + M) S) +
    g⁻¹ ^ 2 * (∫ y, G.magPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S) +
    J * (∫ y, G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S)
  have hpot_diff (u a : SubCfg N (V + M) S) (y : CompCfg N (V + M) S) :
      G.magPot (mergeCfg S u y) = G.magPot (mergeCfg S a y) ∧
      G.higgsPot (mergeCfg S u y) ≤ G.higgsPot (mergeCfg S a y) + 2 * (G.siteDeg : ℝ) := by
    have hlink_eq (e : Fin M) : mergeCfg S u y (linkIdx e) = mergeCfg S a y (linkIdx e) := by
      have hnot : linkIdx (V := V) e ∉ S := by
        simp [S, (siteIdx_ne_linkIdx x e).symm]
      simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]
    constructor
    · dsimp [HiggsLattice.magPot]
      congr 1; funext e; exact hlink_eq e
    · dsimp [HiggsLattice.higgsPot]
      have hterm (e : Fin M) :
          higgsBondDeficit G.gauge.src G.gauge.dst e (mergeCfg S u y) ≤
            higgsBondDeficit G.gauge.src G.gauge.dst e (mergeCfg S a y) +
              if G.gauge.src e = x ∨ G.gauge.dst e = x then 2 else 0 := by
        by_cases hinc : G.gauge.src e = x ∨ G.gauge.dst e = x
        · rw [ite_eq_left hinc]
          linarith [higgsBondDeficit_le_two G.gauge.src G.gauge.dst e (mergeCfg S u y),
            higgsBondDeficit_nonneg G.gauge.src G.gauge.dst e (mergeCfg S a y)]
        · rw [ite_eq_right hinc, add_zero]
          push Not at hinc
          have hs_not : siteIdx (M := M) (G.gauge.src e) ∉ S := by
            simp only [S, Finset.mem_singleton]
            intro h; exact hinc.1 (Fin.ext (by simpa [siteIdx] using congrArg Fin.val h))
          have hd_not : siteIdx (M := M) (G.gauge.dst e) ∉ S := by
            simp only [S, Finset.mem_singleton]
            intro h; exact hinc.2 (Fin.ext (by simpa [siteIdx] using congrArg Fin.val h))
          unfold higgsBondDeficit
          rw [higgsBondHol_eq, higgsBondHol_eq, hlink_eq e]
          simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hs_not, hd_not]
      calc
        ∑ e : Fin M, higgsBondDeficit G.gauge.src G.gauge.dst e (mergeCfg S u y)
            ≤ ∑ e : Fin M, (higgsBondDeficit G.gauge.src G.gauge.dst e (mergeCfg S a y) +
                if G.gauge.src e = x ∨ G.gauge.dst e = x then 2 else 0) :=
          Finset.sum_le_sum fun e _ => hterm e
        _ = (∑ e : Fin M, higgsBondDeficit G.gauge.src G.gauge.dst e (mergeCfg S a y)) +
              2 * ((Finset.univ.filter fun e : Fin M => G.gauge.src e = x ∨ G.gauge.dst e = x).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp [mul_comm]
        _ ≤ (∑ e : Fin M, higgsBondDeficit G.gauge.src G.gauge.dst e (mergeCfg S a y)) +
              2 * (G.siteDeg : ℝ) := by
          gcongr; exact_mod_cast G.siteDeg_bound x
  have hslice_lb (a : SubCfg N (V + M) S) (φ : CompState N (V + M) S) :
      (G.bottom g γ J - 2 * J * (G.siteDeg : ℝ)) * compMass φ ≤ compEn a φ := by
    by_cases hφ : 0 < compMass φ
    · let trial : MultiLinkState N (V + M) :=
        { wave := fun z => φ.wave (fun k => z k.1)
          grad := fun i ax z => if h : i ∈ S then 0 else φ.grad ⟨i, h⟩ ax (fun k => z k.1)
          cont := φ.cont.comp (continuous_pi fun k => continuous_apply k.1)
          grad_cont := fun i ax => by
            by_cases h : i ∈ S
            · simp only [dite_eq_left h]; exact continuous_const
            · simp only [dite_eq_right h]; exact (φ.grad_cont ⟨i, h⟩ ax).comp (continuous_pi fun k => continuous_apply k.1)
          deriv_eq := fun i ax z => by
            by_cases h : i ∈ S
            · simp only [dite_eq_left h]
              have hconst : (fun t : ℝ => φ.wave (fun k : {m // m ∉ S} => cfgRotate i ax t z k.1)) =
                  fun _ => φ.wave (fun k => z k.1) := by
                funext t; congr 1; funext k
                have hne : k.1 ≠ i := fun heq => k.2 (heq ▸ h)
                simp [cfgRotate, Function.update_of_ne hne]
              rw [hconst]; exact hasDerivAt_const _ _
            · simp only [dite_eq_right h]
              have hfun : (fun t : ℝ => φ.wave (fun k : {m // m ∉ S} => cfgRotate i ax t z k.1)) =
                  fun t => φ.wave (compRotate ⟨i, h⟩ ax t (fun k => z k.1)) := by
                funext t; congr 1; funext k
                by_cases hk : k = ⟨i, h⟩
                · subst hk; simp [cfgRotate, compRotate]
                · have hne : k.1 ≠ i := fun heq => hk (Subtype.ext heq)
                  simp [cfgRotate, compRotate, Function.update_of_ne hne, Function.update_of_ne hk]
              rw [hfun]; exact φ.deriv_eq ⟨i, h⟩ ax (fun k => z k.1) }
      have hm2 (u : SubCfg N (V + M) S) (y : CompCfg N (V + M) S) :
          (fun e : {k // k ∉ S} => mergeCfg S u y e.1) = y := by
        funext e; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, e.2]
      have hmass : multiMass trial = compMass φ := by
        unfold multiMass
        rw [integral_cfg_split S (F := fun z => trial.wave z ^ 2) (trial.cont.pow 2)]
        have hpt (u : SubCfg N (V + M) S) (y : CompCfg N (V + M) S) :
            trial.wave (mergeCfg S u y) ^ 2 = φ.wave y ^ 2 := by
          simp [trial, hm2]
        simp_rw [hpt, integral_const, probReal_univ, one_smul]; rfl
      have hkin_S : ∑ i ∈ S, G.energyCoeff g γ J i * linkKin i trial = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hk0 : linkKin i trial = 0 := by
          unfold linkKin; simp [trial, hi]
        rw [hk0, mul_zero]
      have hkin_Sc : ∑ i ∈ Sᶜ, G.energyCoeff g γ J i * linkKin i trial =
          ∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
            ∫ y, ∑ ax : Axis N, φ.grad i ax y ^ 2 ∂compHaar N (V + M) S := by
        have heach (i : {i : Fin (V + M) // i ∉ S}) :
            linkKin i.1 trial = ∫ y, ∑ ax : Axis N, φ.grad i ax y ^ 2 ∂compHaar N (V + M) S := by
          unfold linkKin
          rw [integral_cfg_split S (F := fun z => ∑ ax : Axis N, trial.grad i.1 ax z ^ 2)
            (continuous_finset_sum _ fun ax _ => (trial.grad_cont i.1 ax).pow 2)]
          have hpt (u : SubCfg N (V + M) S) (y : CompCfg N (V + M) S) :
              (∑ ax : Axis N, trial.grad i.1 ax (mergeCfg S u y) ^ 2) =
                ∑ ax : Axis N, φ.grad i ax y ^ 2 := by
            simp [trial, i.2, hm2]
          simp_rw [hpt, integral_const, probReal_univ, one_smul]
        rw [← Finset.sum_coe_sort Sᶜ]
        exact Finset.sum_bij (fun e _ => (⟨e.1, Finset.mem_compl.mp e.2⟩ : {i : Fin (V + M) // i ∉ S}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : {i : Fin (V + M) // i ∉ S} => x.1) h))
          (fun b _ => ⟨⟨b.1, Finset.mem_compl.mpr b.2⟩, Finset.mem_univ _, rfl⟩)
          (fun e _ => by rw [heach ⟨e.1, Finset.mem_compl.mp e.2⟩])
      have hmag_eq : ∫ z, G.magPot z * trial.wave z ^ 2 ∂cfgHaar N (V + M) =
          ∫ y, G.magPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S := by
        rw [integral_cfg_split S (F := fun z => G.magPot z * trial.wave z ^ 2)
          (G.continuous_magPot.mul (trial.cont.pow 2))]
        have hpt (u : SubCfg N (V + M) S) (y : CompCfg N (V + M) S) :
            G.magPot (mergeCfg S u y) * trial.wave (mergeCfg S u y) ^ 2 =
              G.magPot (mergeCfg S a y) * φ.wave y ^ 2 := by
          rw [(hpot_diff u a y).1]; simp [trial, hm2]
        simp_rw [hpt, integral_const, probReal_univ, one_smul]
      have hhig_le : ∫ z, G.higgsPot z * trial.wave z ^ 2 ∂cfgHaar N (V + M) ≤
          (∫ y, G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S) +
            2 * (G.siteDeg : ℝ) * compMass φ := by
        rw [integral_cfg_split S (F := fun z => G.higgsPot z * trial.wave z ^ 2)
          (G.continuous_higgsPot.mul (trial.cont.pow 2))]
        have hjoint : Integrable (fun p : SubCfg N (V + M) S × CompCfg N (V + M) S =>
            G.higgsPot (mergeCfg S p.1 p.2) * trial.wave (mergeCfg S p.1 p.2) ^ 2)
            ((subHaar N (V + M) S).prod (compHaar N (V + M) S)) :=
          cintV ((G.continuous_higgsPot.comp (continuous_mergeCfg S)).mul
            ((trial.cont.comp (continuous_mergeCfg S)).pow 2))
        have hpt (u : SubCfg N (V + M) S) :
            ∫ y, G.higgsPot (mergeCfg S u y) * trial.wave (mergeCfg S u y) ^ 2 ∂compHaar N (V + M) S ≤
            (∫ y, G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S) +
              2 * (G.siteDeg : ℝ) * compMass φ := by
          have hlhs : Integrable (fun y => G.higgsPot (mergeCfg S u y) * trial.wave (mergeCfg S u y) ^ 2)
              (compHaar N (V + M) S) :=
            cintV ((G.continuous_higgsPot.comp ((continuous_mergeCfg S).comp (continuous_const.prodMk continuous_id))).mul
              ((trial.cont.comp ((continuous_mergeCfg S).comp (continuous_const.prodMk continuous_id))).pow 2))
          have ha1 : Integrable (fun y => G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2) (compHaar N (V + M) S) :=
            cintV ((G.continuous_higgsPot.comp ((continuous_mergeCfg S).comp
              (continuous_const.prodMk continuous_id))).mul (φ.cont.pow 2))
          have ha2 : Integrable (fun y => 2 * (G.siteDeg : ℝ) * φ.wave y ^ 2) (compHaar N (V + M) S) :=
            cintV (continuous_const.mul (φ.cont.pow 2))
          have hm : ∫ y, G.higgsPot (mergeCfg S u y) * trial.wave (mergeCfg S u y) ^ 2 ∂compHaar N (V + M) S ≤
              ∫ y, (G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2 + 2 * (G.siteDeg : ℝ) * φ.wave y ^ 2)
              ∂compHaar N (V + M) S :=
            integral_mono hlhs (ha1.add ha2) (fun y => by
              have hle := (hpot_diff u a y).2
              have hw : trial.wave (mergeCfg S u y) ^ 2 = φ.wave y ^ 2 := by simp [trial, hm2]
              rw [hw]
              nlinarith [sq_nonneg (φ.wave y)])
          rw [integral_add ha1 ha2, integral_const_mul] at hm
          exact hm
        have h2 := integral_mono hjoint.integral_prod_left (integrable_const _) hpt
        simpa [integral_const, probReal_univ] using h2
      have htot_kin : ∑ i : Fin (V + M), G.energyCoeff g γ J i * linkKin i trial =
          (∑ i ∈ S, G.energyCoeff g γ J i * linkKin i trial) +
          (∑ i ∈ Sᶜ, G.energyCoeff g γ J i * linkKin i trial) :=
        (Finset.sum_add_sum_compl S _).symm
      have htrial_en : G.energy g γ J trial ≤ compEn a φ + 2 * J * (G.siteDeg : ℝ) * compMass φ := by
        unfold HiggsLattice.energy
        rw [htot_kin, hkin_S, zero_add, hkin_Sc, hmag_eq]
        dsimp [compEn]
        nlinarith [mul_le_mul_of_nonneg_left hhig_le hJ0.le]
      have hbot_le : G.bottom g γ J ≤ G.energy g γ J trial / multiMass trial := by
        apply csInf_le
        · use 0; rintro v ⟨u, hu, rfl⟩; exact div_nonneg (G.energy_nonneg hg0 hγ hJ0 u) hu.le
        · exact ⟨trial, by rwa [hmass], rfl⟩
      rw [hmass] at hbot_le
      have hmul := (le_div_iff₀ hφ).mp hbot_le
      linarith
    · have hm0 : compMass φ = 0 := le_antisymm (le_of_not_gt hφ) (compMass_nonneg φ)
      rw [hm0, mul_zero]; dsimp [compEn]
      have h1 : 0 ≤ ∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
          ∫ y, ∑ ax : Axis N, φ.grad i ax y ^ 2 ∂compHaar N (V + M) S :=
        Finset.sum_nonneg fun i _ => mul_nonneg (by dsimp [HiggsLattice.energyCoeff]; split_ifs <;> positivity)
          (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h2 : 0 ≤ ∫ y, G.magPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S :=
        integral_nonneg fun y => mul_nonneg (G.magPot_nonneg _) (sq_nonneg _)
      have h3 : 0 ≤ ∫ y, G.higgsPot (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N (V + M) S :=
        integral_nonneg fun y => mul_nonneg (G.higgsPot_nonneg _) (sq_nonneg _)
      positivity
  have hmass_split : multiMass f = ∫ a, compMass (f.slice S a) ∂subHaar N (V + M) S :=
    integral_cfg_split S (f.cont.pow 2)
  have hcomp_split :
      (∑ i ∈ Sᶜ, G.energyCoeff g γ J i * linkKin i f) +
      g⁻¹ ^ 2 * (∫ z, G.magPot z * f.wave z ^ 2 ∂cfgHaar N (V + M)) +
      J * (∫ z, G.higgsPot z * f.wave z ^ 2 ∂cfgHaar N (V + M)) =
      ∫ a, compEn a (f.slice S a) ∂subHaar N (V + M) S := by
    have hk_each (i : {i : Fin (V + M) // i ∉ S}) :
        linkKin i.1 f = ∫ a, ∫ y, ∑ ax : Axis N, (f.slice S a).grad i ax y ^ 2
          ∂compHaar N (V + M) S ∂subHaar N (V + M) S :=
      integral_cfg_split S (F := fun z => ∑ ax : Axis N, f.grad i.1 ax z ^ 2)
        (continuous_finset_sum _ fun ax _ => (f.grad_cont i.1 ax).pow 2)
    have hk_sum : ∑ i ∈ Sᶜ, G.energyCoeff g γ J i * linkKin i f =
        ∫ a, ∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
          ∫ y, ∑ ax : Axis N, (f.slice S a).grad i ax y ^ 2 ∂compHaar N (V + M) S
        ∂subHaar N (V + M) S := by
      rw [← Finset.sum_coe_sort Sᶜ]
      have hbij : ∑ e : ↥(Sᶜ), G.energyCoeff g γ J e.1 * linkKin e.1 f =
          ∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 * linkKin i.1 f :=
        Finset.sum_bij (fun e _ => (⟨e.1, Finset.mem_compl.mp e.2⟩ : {i : Fin (V + M) // i ∉ S}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : {i : Fin (V + M) // i ∉ S} => x.1) h))
          (fun b _ => ⟨⟨b.1, Finset.mem_compl.mpr b.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have hk_mul (i : {i : Fin (V + M) // i ∉ S}) :
          G.energyCoeff g γ J i.1 * linkKin i.1 f =
            ∫ a, G.energyCoeff g γ J i.1 *
              ∫ y, ∑ ax : Axis N, (f.slice S a).grad i ax y ^ 2 ∂compHaar N (V + M) S
            ∂subHaar N (V + M) S := by
        rw [hk_each i, ← integral_const_mul]
      rw [hbij]; simp_rw [hk_mul]; rw [← integral_finset_sum]
      intro i _
      exact ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
        (continuous_finset_sum _ fun ax _ =>
          ((f.grad_cont i.1 ax).comp (continuous_mergeCfg S)).pow 2)).integral_prod_left).const_mul _
    have hp1 : ∫ z, G.magPot z * f.wave z ^ 2 ∂cfgHaar N (V + M) =
        ∫ a, ∫ y, G.magPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S
        ∂subHaar N (V + M) S :=
      integral_cfg_split S (F := fun z => G.magPot z * f.wave z ^ 2) (G.continuous_magPot.mul (f.cont.pow 2))
    have hp2 : ∫ z, G.higgsPot z * f.wave z ^ 2 ∂cfgHaar N (V + M) =
        ∫ a, ∫ y, G.higgsPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S
        ∂subHaar N (V + M) S :=
      integral_cfg_split S (F := fun z => G.higgsPot z * f.wave z ^ 2) (G.continuous_higgsPot.mul (f.cont.pow 2))
    rw [hk_sum, hp1, hp2, ← integral_const_mul, ← integral_const_mul]
    have hi_k : Integrable (fun a => ∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
        ∫ y, ∑ ax : Axis N, (f.slice S a).grad i ax y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) :=
      integrable_finset_sum _ fun i _ =>
        ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
          (continuous_finset_sum _ fun ax _ =>
            ((f.grad_cont i.1 ax).comp (continuous_mergeCfg S)).pow 2)).integral_prod_left).const_mul _
    have hi_p1 : Integrable (fun a => g⁻¹ ^ 2 *
        ∫ y, G.magPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) :=
      ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
        ((G.continuous_magPot.comp (continuous_mergeCfg S)).mul
          ((f.cont.comp (continuous_mergeCfg S)).pow 2))).integral_prod_left).const_mul _
    have hi_kp1 : Integrable (fun a => (∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
        ∫ y, ∑ ax : Axis N, (f.slice S a).grad i ax y ^ 2 ∂compHaar N (V + M) S) +
        g⁻¹ ^ 2 * ∫ y, G.magPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) := hi_k.add hi_p1
    have hi_p2 : Integrable (fun a => J *
        ∫ y, G.higgsPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) :=
      ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
        ((G.continuous_higgsPot.comp (continuous_mergeCfg S)).mul
          ((f.cont.comp (continuous_mergeCfg S)).pow 2))).integral_prod_left).const_mul _
    rw [← integral_add hi_k hi_p1, ← integral_add hi_kp1 hi_p2]
  have hint_m : Integrable (fun a => (G.bottom g γ J - 2 * J * (G.siteDeg : ℝ)) * compMass (f.slice S a))
      (subHaar N (V + M) S) :=
    ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
      ((f.cont.comp (continuous_mergeCfg S)).pow 2)).integral_prod_left).const_mul _
  have hint_c : Integrable (fun a => compEn a (f.slice S a)) (subHaar N (V + M) S) := by
    have hi_k : Integrable (fun a => ∑ i : {i : Fin (V + M) // i ∉ S}, G.energyCoeff g γ J i.1 *
        ∫ y, ∑ ax : Axis N, (f.slice S a).grad i ax y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) :=
      integrable_finset_sum _ fun i _ =>
        ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
          (continuous_finset_sum _ fun ax _ =>
            ((f.grad_cont i.1 ax).comp (continuous_mergeCfg S)).pow 2)).integral_prod_left).const_mul _
    have hi_p1 : Integrable (fun a => g⁻¹ ^ 2 *
        ∫ y, G.magPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) :=
      ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
        ((G.continuous_magPot.comp (continuous_mergeCfg S)).mul
          ((f.cont.comp (continuous_mergeCfg S)).pow 2))).integral_prod_left).const_mul _
    have hi_p2 : Integrable (fun a => J *
        ∫ y, G.higgsPot (mergeCfg S a y) * (f.slice S a).wave y ^ 2 ∂compHaar N (V + M) S)
        (subHaar N (V + M) S) :=
      ((cintV (μ := (subHaar N (V + M) S).prod (compHaar N (V + M) S))
        ((G.continuous_higgsPot.comp (continuous_mergeCfg S)).mul
          ((f.cont.comp (continuous_mergeCfg S)).pow 2))).integral_prod_left).const_mul _
    exact (hi_k.add hi_p1).add hi_p2
  have hmono := integral_mono hint_m hint_c (fun a => hslice_lb a (f.slice S a))
  rw [integral_const_mul, ← hmass_split, ← hcomp_split] at hmono
  have htot : ∑ i : Fin (V + M), G.energyCoeff g γ J i * linkKin i f =
      (∑ i ∈ S, G.energyCoeff g γ J i * linkKin i f) +
      (∑ i ∈ Sᶜ, G.energyCoeff g γ J i * linkKin i f) :=
    (Finset.sum_add_sum_compl S _).symm
  have hS_eq : ∑ i ∈ S, G.energyCoeff g γ J i * linkKin i f = (γ / J) * linkKin (siteIdx x) f := by
    simp [S, HiggsLattice.energyCoeff, siteIdx]
  unfold HiggsLattice.energy
  rw [htot, hS_eq]
  linarith

end VariablePacketFreezing

section HiggsAgmonUniform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure HiggsShellSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M P : ℕ) where
  k : Fin M → ℝ
  Jp : Fin P → ℝ
  kMax : ℕ
  Jstep : ℕ
  kUpper : ℝ
  C_coup : ℝ
  C0 : ℝ
  hk0 : ∀ i, 0 < k i
  hk_ub : ∀ i, k i ≤ kUpper
  hkUpper : 0 < kUpper
  hJp0 : ∀ p, 0 ≤ Jp p
  hC_coup : 0 < C_coup
  hC0 : 0 ≤ C0
  supp : Fin P → Finset (Fin M)
  hsupp : ∀ p, (supp p).card ≤ 4
  hdeg : ∀ i, (Finset.univ.filter fun p => i ∈ supp p).card ≤ kMax
  hcoup : ∀ p i, i ∈ supp p → Jp p * k i ≤ C_coup
  shells : Finset (Fin M → ℕ)
  Q : (Fin M → ℕ) → H →L[ℂ] H
  Q_sa : ∀ j, IsSelfAdjoint (Q j)
  Q_idem : ∀ j, Q j * Q j = Q j
  Q_orth : ∀ j j', j ≠ j' → Q j * Q j' = 0
  Q_sum : ∀ v : H, ∑ j ∈ shells, Q j v = v
  T : Fin M → H →L[ℂ] H
  T_sa : ∀ i, IsSelfAdjoint (T i)
  T_diag : ∀ i j, Q j * T i = T i * Q j
  T_lower : ∀ i j (v : H), k i * (j i : ℝ) ^ 2 * ‖Q j v‖ ^ 2 ≤ (⟪Q j v, T i (Q j v)⟫_ℂ).re
  V : Fin P → H →L[ℂ] H
  V_sa : ∀ p, IsSelfAdjoint (V p)
  V_norm : ∀ p, ‖V p‖ ≤ 2
  V_band : ∀ p j j' (v : H), Q j' (V p (Q j v)) ≠ 0 →
    (∀ i ∈ supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (Jstep : ℝ)) ∧ (∀ i ∉ supp p, j i = j' i)
  E0 : ℝ
  A : H →L[ℂ] H
  A_def : ∀ v : H, A v = ∑ i : Fin M, T i v + ∑ p : Fin P, (Jp p : ℂ) • V p v - (E0 : ℂ) • v
  freezing : ∀ (S : Finset (Fin M)) (u : H),
    ∑ i ∈ S, (⟪u, T i u⟫_ℂ).re ≤ (⟪u, A u⟫_ℂ).re + C0 * (S.card : ℝ) * ‖u‖ ^ 2

def HiggsShellSystem.diagWeight {M P : ℕ} (sys : HiggsShellSystem H M P)
    (w : (Fin M → ℕ) → ℝ) : H →L[ℂ] H :=
  ∑ j ∈ sys.shells, (w j : ℂ) • sys.Q j

def HiggsShellSystem.agmonWeight {M P : ℕ} (sys : HiggsShellSystem H M P)
    (S : Finset (Fin M)) (α b : ℝ) (j : Fin M → ℕ) : ℝ :=
  Real.exp (min b (∑ i ∈ S, agmonPhi α (Real.sqrt (sys.k i)) (j i)))

theorem var_capped_weight_rel_sq_diff_bound {M s : ℕ} (S p : Finset (Fin M))
    (hcard : (S ∩ p).card ≤ s) {α J : ℝ} (k : Fin M → ℝ) (hk : ∀ i, 0 < k i)
    (hα : 0 ≤ α) (hJ : 0 ≤ J) (hsmall : (s : ℝ) * α * J / 2 ≤ 1) (b : ℝ)
    (j j' : Fin M → ℕ)
    (hstep : ∀ i ∈ p, |(j i : ℝ) - (j' i : ℝ)| ≤ J)
    (hout : ∀ i ∉ p, j i = j' i) :
    let w : (Fin M → ℕ) → ℝ := fun q => Real.exp (min b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (q i)))
    (w j - w j') ^ 2 / (w j * w j') ≤
      (s : ℝ) ^ 2 * α ^ 2 * J ^ 2 * ∑ i ∈ S ∩ p, (k i) ^ 2 * ((j i : ℝ) + J) ^ 2 := by
  intro w
  have hw1 : 0 < w j := Real.exp_pos _
  have hw2 : 0 < w j' := Real.exp_pos _
  rw [rel_sq_diff_eq_sinh hw1 hw2]
  simp only [w, Real.log_exp]
  have hcap : |min b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i)) -
      min b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i))| ≤
      |∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i) - ∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i)| := by
    rw [abs_sub_le_iff]
    constructor
    · by_cases h1 : b ≤ ∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i)
      · rw [min_eq_left h1]; linarith [min_le_left b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i)),
          abs_nonneg (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i) - ∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i))]
      · rw [min_eq_right (le_of_not_ge h1)]
        linarith [min_le_right b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i)),
          le_abs_self (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i) - ∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i))]
    · by_cases h1 : b ≤ ∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i)
      · rw [min_eq_left h1]; linarith [min_le_left b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i)),
          abs_nonneg (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i) - ∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i))]
      · rw [min_eq_right (le_of_not_ge h1)]
        linarith [min_le_right b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i)),
          neg_le_abs (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i) - ∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i))]
  have hsum_eq : ∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i) -
      ∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i) =
      ∑ i ∈ S ∩ p, (agmonPhi α (Real.sqrt (k i)) (j i) - agmonPhi α (Real.sqrt (k i)) (j' i)) := by
    rw [← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hnot
    have hp : i ∉ p := fun h => hnot (Finset.mem_inter.mpr ⟨hi, h⟩)
    rw [hout i hp, sub_self]
  by_cases hempty : (S ∩ p).Nonempty
  · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (S ∩ p)
      (fun i => Real.arsinh (k i * ((j i : ℝ) + J))) hempty
    set X := Real.arsinh (k i0 * ((j i0 : ℝ) + J))
    have hX0 : 0 ≤ X := Real.arsinh_nonneg_iff.mpr (mul_nonneg (hk i0).le (by positivity))
    have hlog_le : |min b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i)) -
        min b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i))| ≤ (s : ℝ) * α * J * X := by
      calc
        _ ≤ |∑ i ∈ S ∩ p, (agmonPhi α (Real.sqrt (k i)) (j i) - agmonPhi α (Real.sqrt (k i)) (j' i))| := by
          rw [← hsum_eq]; exact hcap
        _ ≤ ∑ i ∈ S ∩ p, |agmonPhi α (Real.sqrt (k i)) (j i) - agmonPhi α (Real.sqrt (k i)) (j' i)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ S ∩ p, α * J * Real.arsinh (k i * ((j i : ℝ) + J)) := by
          apply Finset.sum_le_sum; intro i hi
          have hsq : Real.sqrt (k i) ^ 2 = k i := Real.sq_sqrt (hk i).le
          simpa only [hsq] using agmonPhi_diff_le hα (Real.sqrt_pos.mpr (hk i))
            (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hstep i (Finset.mem_inter.mp hi).2)
        _ ≤ ∑ _i ∈ S ∩ p, α * J * X :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (mul_nonneg hα hJ)
        _ = ((S ∩ p).card : ℝ) * (α * J * X) := by simp
        _ ≤ (s : ℝ) * (α * J * X) := by gcongr
        _ = (s : ℝ) * α * J * X := by ring
    set t := |min b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i)) -
      min b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i))| / 2
    have ht_eq : Real.sinh ((min b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i)) -
        min b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i))) / 2) ^ 2 = Real.sinh t ^ 2 := by
      rcases le_total 0 (min b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i)) -
          min b (∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i))) with h | h
      · simp [t, abs_of_nonneg h]
      · dsimp [t]
        rw [abs_of_nonpos h, neg_div, Real.sinh_neg, neg_sq]
    rw [ht_eq]
    have ht0 : 0 ≤ t := by positivity
    have hsinh_le := (Real.sinh_le_sinh.mpr (show t ≤ ((s : ℝ) * α * J / 2) * X by dsimp [t]; linarith)).trans
      (sinh_mul_le (by positivity) hsmall hX0)
    rw [Real.sinh_arsinh] at hsinh_le
    have hsq := pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr ht0) hsinh_le 2
    have hsingle : (k i0) ^ 2 * ((j i0 : ℝ) + J) ^ 2 ≤ ∑ i ∈ S ∩ p, (k i) ^ 2 * ((j i : ℝ) + J) ^ 2 :=
      Finset.single_le_sum (f := fun i => (k i) ^ 2 * ((j i : ℝ) + J) ^ 2)
        (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hi0
    calc
      4 * Real.sinh t ^ 2 ≤ 4 * (((s : ℝ) * α * J / 2) * (k i0 * ((j i0 : ℝ) + J))) ^ 2 := by linarith
      _ = (s : ℝ) ^ 2 * α ^ 2 * J ^ 2 * ((k i0) ^ 2 * ((j i0 : ℝ) + J) ^ 2) := by ring
      _ ≤ (s : ℝ) ^ 2 * α ^ 2 * J ^ 2 * ∑ i ∈ S ∩ p, (k i) ^ 2 * ((j i : ℝ) + J) ^ 2 := by gcongr
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_eq
    have heq : ∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j i) =
        ∑ i ∈ S, agmonPhi α (Real.sqrt (k i)) (j' i) := sub_eq_zero.mp hsum_eq
    simp [heq, hempty]

theorem HiggsShellSystem.agmon_uniform_bound {M P : ℕ} (sys : HiggsShellSystem H M P)
    (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E : ℝ) (hE : 0 ≤ E)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ E * ‖ψ‖)
    (S : Finset (Fin M)) (b : ℝ) :
    let α : ℝ := min (1 / (2 * ((sys.Jstep : ℝ) + 1)))
      (1 / (8 * ((sys.Jstep : ℝ) + 1) *
        Real.sqrt ((sys.C_coup * ((sys.kMax : ℝ) + 1) * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ)) *
          (1 + sys.kUpper * ((sys.Jstep : ℝ) + 1) ^ 2) + 1)))
    let W := sys.diagWeight (sys.agmonWeight S α b)
    let C1 := sys.C0 + 1
    ∀ φ ∈ Win, ‖W φ‖ ≤ Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ))) * ‖φ‖ := by
  intro α W C1
  have hα : 0 < α := by
    have := sys.hC_coup
    have := sys.hkUpper
    dsimp [α]; apply lt_min <;> positivity
  have hsmall : (4 : ℝ) * α * (sys.Jstep : ℝ) / 2 ≤ 1 := by
    have h1 : α ≤ 1 / (2 * ((sys.Jstep : ℝ) + 1)) := min_le_left _ _
    have hmul : 2 * α * ((sys.Jstep : ℝ) + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ((sys.Jstep : ℝ) + 1))
      field_simp [(by positivity : (2 * ((sys.Jstep : ℝ) + 1)) ≠ 0)] at this; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) sys.Jstep]
  have hD_bound :
      32 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * sys.C_coup * α ^ 2 *
        (sys.Jstep : ℝ) ^ 2 * (1 + sys.kUpper * (sys.Jstep : ℝ) ^ 2) ≤ 1 / 2 := by
    have h2 : α ≤ 1 / (8 * ((sys.Jstep : ℝ) + 1) *
        Real.sqrt ((sys.C_coup * ((sys.kMax : ℝ) + 1) * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ)) *
          (1 + sys.kUpper * ((sys.Jstep : ℝ) + 1) ^ 2) + 1)) := min_le_right _ _
    set D := Real.sqrt ((sys.C_coup * ((sys.kMax : ℝ) + 1) * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ)) *
      (1 + sys.kUpper * ((sys.Jstep : ℝ) + 1) ^ 2) + 1)
    have hDpos : 0 < D := Real.sqrt_pos.mpr (by have := sys.hC_coup; have := sys.hkUpper; positivity)
    have hD2 : D ^ 2 = (sys.C_coup * ((sys.kMax : ℝ) + 1) * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ)) *
        (1 + sys.kUpper * ((sys.Jstep : ℝ) + 1) ^ 2) + 1 :=
      Real.sq_sqrt (by have := sys.hC_coup; have := sys.hkUpper; positivity)
    have hprod : 8 * ((sys.Jstep : ℝ) + 1) * D * α ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * ((sys.Jstep : ℝ) + 1) * D)
      field_simp [(by positivity : 8 * ((sys.Jstep : ℝ) + 1) * D ≠ 0)] at this; linarith
    have hsq : 64 * ((sys.Jstep : ℝ) + 1) ^ 2 * D ^ 2 * α ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (by positivity) hprod 2; linarith
    have hJle : (sys.Jstep : ℝ) ^ 2 ≤ ((sys.Jstep : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) sys.Jstep]
    have hfac : ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * sys.C_coup *
        (1 + sys.kUpper * (sys.Jstep : ℝ) ^ 2) ≤ D ^ 2 := by
      rw [hD2]
      have h1 : 1 + sys.kUpper * (sys.Jstep : ℝ) ^ 2 ≤ 1 + sys.kUpper * ((sys.Jstep : ℝ) + 1) ^ 2 := by
        have := sys.hkUpper; nlinarith
      have h2 : ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * sys.C_coup ≤
          sys.C_coup * ((sys.kMax : ℝ) + 1) * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) := by
        have := sys.hC_coup; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 * sys.Jstep + 1 : ℕ)) 4]
      have hm := mul_le_mul h2 h1 (by have := sys.hkUpper; positivity) (by have := sys.hC_coup; positivity)
      linarith
    have hmain := mul_le_mul hfac hJle (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg α]
  have hQ_idem (j : Fin M → ℕ) (v : H) : sys.Q j (sys.Q j v) = sys.Q j v := by
    have h := congrArg (fun T : H →L[ℂ] H => T v) (sys.Q_idem j); simpa using h
  have hQ_orth {j j' : Fin M → ℕ} (h : j ≠ j') (v : H) : sys.Q j (sys.Q j' v) = 0 := by
    have h1 := congrArg (fun T : H →L[ℂ] H => T v) (sys.Q_orth j j' h); simpa using h1
  have hinner_orth {j j' : Fin M → ℕ} (h : j ≠ j') (v w : H) : ⟪sys.Q j v, sys.Q j' w⟫_ℂ = 0 := by
    rw [isSelfAdjoint_inner (sys.Q_sa j), hQ_orth h, inner_zero_right]
  have hparseval (v : H) : ∑ j ∈ sys.shells, ‖sys.Q j v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    have h2 : ⟪v, v⟫_ℂ = ∑ j ∈ sys.shells, ((‖sys.Q j v‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [← sys.Q_sum v]
      rw [sum_inner]
      apply Finset.sum_congr rfl; intro j hj
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        rfl
      · intro j' _ hj'; exact hinner_orth (Ne.symm hj') v v
      · intro h; exact absurd hj h
    have h3 := congrArg Complex.re (h1.trans h2)
    rw [Complex.ofReal_re, Complex.re_sum] at h3
    simp only [Complex.ofReal_re] at h3
    exact h3.symm
  have hdiag_Q (w : (Fin M → ℕ) → ℝ) {j : Fin M → ℕ} (hj : j ∈ sys.shells) (v : H) :
      sys.diagWeight w (sys.Q j v) = (w j : ℂ) • sys.Q j v := by
    unfold HiggsShellSystem.diagWeight
    rw [clm_sum_apply, Finset.sum_eq_single j]
    · simp [hQ_idem]
    · intro k _ hkj; simp [hQ_orth hkj]
    · intro h; exact absurd hj h
  have hdiag_sa (w : (Fin M → ℕ) → ℝ) : IsSelfAdjoint (sys.diagWeight w) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪sys.diagWeight w x, y⟫_ℂ = ⟪x, sys.diagWeight w y⟫_ℂ
    unfold HiggsShellSystem.diagWeight
    simp only [clm_sum_apply, clm_smul_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    apply Finset.sum_congr rfl; intro j _
    congr 1; exact isSelfAdjoint_inner (sys.Q_sa j) x y
  have hdiag_norm_sq (w : (Fin M → ℕ) → ℝ) (v : H) :
      ‖sys.diagWeight w v‖ ^ 2 = ∑ j ∈ sys.shells, (w j) ^ 2 * ‖sys.Q j v‖ ^ 2 := by
    rw [← hparseval (sys.diagWeight w v)]
    apply Finset.sum_congr rfl; intro j hj
    have hQ : sys.Q j (sys.diagWeight w v) = (w j : ℂ) • sys.Q j v := by
      unfold HiggsShellSystem.diagWeight
      rw [clm_sum_apply, map_sum, Finset.sum_eq_single j]
      · simp [hQ_idem]
      · intro k _ hkj; simp [hQ_orth (Ne.symm hkj)]
      · intro h; exact absurd hj h
    rw [hQ, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hT_inner_sum (i : Fin M) (v : H) :
      (⟪v, sys.T i v⟫_ℂ).re = ∑ j ∈ sys.shells, (⟪sys.Q j v, sys.T i (sys.Q j v)⟫_ℂ).re := by
    have h1 : ⟪v, sys.T i v⟫_ℂ = ∑ j ∈ sys.shells, ⟪sys.Q j v, sys.T i (sys.Q j v)⟫_ℂ := by
      conv_lhs => rw [← sys.Q_sum v]
      rw [map_sum, sum_inner]
      apply Finset.sum_congr rfl; intro j hj
      rw [inner_sum, Finset.sum_eq_single j]
      · intro j' _ hj'
        have hcomm : sys.T i (sys.Q j' v) = sys.Q j' (sys.T i v) := by
          have h := congrArg (fun op : H →L[ℂ] H => op v) (sys.T_diag i j'); simpa using h.symm
        rw [hcomm]; exact hinner_orth (Ne.symm hj') v (sys.T i v)
      · intro h; exact absurd hj h
    rw [h1, Complex.re_sum]
  by_cases htriv : ∀ φ ∈ Win, φ = 0
  · intro φ hφ; rw [htriv φ hφ]; simp
  · push Not at htriv
    obtain ⟨φ0, hφ0, hφ0ne⟩ := htriv
    let Sph : Set Win := Metric.sphere (0 : Win) 1
    have hSph_ne : Sph.Nonempty := ⟨(‖φ0‖⁻¹ : ℂ) • ⟨φ0, hφ0⟩, by simp [Sph, norm_smul, norm_inv, hφ0ne]⟩
    obtain ⟨ψs, hψs_mem, hψs_max⟩ := (isCompact_sphere (0 : Win) 1).exists_isMaxOn hSph_ne
      ((W.continuous.comp continuous_subtypeVal).norm).continuousOn
    let ψ : H := ψs.1
    have hψ_Win : ψ ∈ Win := ψs.2
    have hψ_norm : ‖ψ‖ = 1 := by simpa [Sph] using hψs_mem
    have hmax_all : ∀ φ ∈ Win, ‖W φ‖ ≤ ‖W ψ‖ * ‖φ‖ := by
      intro φ hφ
      by_cases h0 : φ = 0
      · subst h0; simp
      · have hn : 0 < ‖φ‖ := norm_pos_iff.mpr h0
        let v : Win := ((‖φ‖⁻¹ : ℝ) : ℂ) • ⟨φ, hφ⟩
        have hv : v ∈ Sph := by simp [Sph, v, norm_smul, hn.ne']
        have hm : ‖W v.1‖ ≤ ‖W ψ‖ := hψs_max hv
        have hWv : ‖W v.1‖ = ‖W φ‖ / ‖φ‖ := by
          change ‖W (((‖φ‖⁻¹ : ℝ) : ℂ) • φ)‖ = _
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
            inv_mul_eq_div]
        rw [hWv, div_le_iff₀ hn] at hm; exact hm
    let u : H := W ψ
    have hfirst : (⟪W (W ψ), sys.A ψ⟫_ℂ).re ≤ E * ‖u‖ ^ 2 := by
      have hWsa := isSelfAdjoint_inner (hdiag_sa (sys.agmonWeight S α b))
      rw [hWsa (W ψ) (sys.A ψ)]
      calc
        (⟪u, W (sys.A ψ)⟫_ℂ).re ≤ ‖⟪u, W (sys.A ψ)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖W (sys.A ψ)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖u‖ * ‖sys.A ψ‖) :=
          mul_le_mul_of_nonneg_left (hmax_all (sys.A ψ) (hWin_inv ψ hψ_Win)) (norm_nonneg _)
        _ ≤ ‖u‖ * (‖u‖ * (E * ‖ψ‖)) := by gcongr; exact hWin_norm ψ hψ_Win
        _ = E * ‖u‖ ^ 2 := by rw [hψ_norm]; ring
    let w := sys.agmonWeight S α b
    have hw_pos : ∀ j ∈ sys.shells, 0 < w j := fun j _ => Real.exp_pos _
    have hW_id : (⟪u, sys.A u⟫_ℂ).re = (⟪W (W ψ), sys.A ψ⟫_ℂ).re +
        (1 / 2 : ℝ) * ∑ p : Fin P, sys.Jp p *
          (2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re := by
      have hWsa := isSelfAdjoint_inner (hdiag_sa w)
      have hAsa : ∀ x y : H, ⟪sys.A x, y⟫_ℂ = ⟪x, sys.A y⟫_ℂ := by
        intro x y
        rw [sys.A_def, sys.A_def]
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
          sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        congr 1; congr 1
        · apply Finset.sum_congr rfl; intro i _
          exact isSelfAdjoint_inner (sys.T_sa i) x y
        · apply Finset.sum_congr rfl; intro p _; congr 1
          exact isSelfAdjoint_inner (sys.V_sa p) x y
      have hT_comm (i : Fin M) : W * sys.T i = sys.T i * W := by
        dsimp [W, HiggsShellSystem.diagWeight]
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [smul_mul_assoc, mul_smul_comm, sys.T_diag i j]
      have hT_cancel (i : Fin M) :
          2 * ⟪u, sys.T i u⟫_ℂ - ⟪W (W ψ), sys.T i ψ⟫_ℂ - ⟪ψ, sys.T i (W (W ψ))⟫_ℂ = 0 := by
        have h1 : ⟪W (W ψ), sys.T i ψ⟫_ℂ = ⟪u, sys.T i u⟫_ℂ := by
          rw [hWsa (W ψ) (sys.T i ψ)]
          have hc : W (sys.T i ψ) = sys.T i (W ψ) := congrArg (fun op : H →L[ℂ] H => op ψ) (hT_comm i)
          rw [hc]
        have h2 : ⟪ψ, sys.T i (W (W ψ))⟫_ℂ = ⟪u, sys.T i u⟫_ℂ := by
          have hc : sys.T i (W (W ψ)) = W (sys.T i (W ψ)) :=
            (congrArg (fun op : H →L[ℂ] H => op (W ψ)) (hT_comm i)).symm
          rw [hc, ← hWsa ψ (sys.T i (W ψ))]
        rw [h1, h2]; ring
      have hE_cancel : 2 * ⟪u, u⟫_ℂ - ⟪W (W ψ), ψ⟫_ℂ - ⟪ψ, W (W ψ)⟫_ℂ = 0 := by
        have h1 : ⟪W (W ψ), ψ⟫_ℂ = ⟪u, u⟫_ℂ := hWsa (W ψ) ψ
        have h2 : ⟪ψ, W (W ψ)⟫_ℂ = ⟪u, u⟫_ℂ := (hWsa ψ (W ψ)).symm
        rw [h1, h2]; ring
      have hcomm_eq : 2 * ⟪u, sys.A u⟫_ℂ - ⟪W (W ψ), sys.A ψ⟫_ℂ - ⟪ψ, sys.A (W (W ψ))⟫_ℂ =
          ∑ p : Fin P, (sys.Jp p : ℂ) *
            (2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ) := by
        simp only [sys.A_def, inner_sub_right, inner_add_right, inner_sum, inner_smul_right]
        have hTsum : 2 * ∑ i : Fin M, ⟪u, sys.T i u⟫_ℂ - ∑ i : Fin M, ⟪W (W ψ), sys.T i ψ⟫_ℂ -
            ∑ i : Fin M, ⟪ψ, sys.T i (W (W ψ))⟫_ℂ = 0 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun i _ => hT_cancel i
        have hVsum : 2 * ∑ p : Fin P, (sys.Jp p : ℂ) * ⟪u, sys.V p u⟫_ℂ -
            ∑ p : Fin P, (sys.Jp p : ℂ) * ⟪W (W ψ), sys.V p ψ⟫_ℂ -
            ∑ p : Fin P, (sys.Jp p : ℂ) * ⟪ψ, sys.V p (W (W ψ))⟫_ℂ =
            ∑ p : Fin P, (sys.Jp p : ℂ) *
              (2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro p _; ring
        have hEsum : 2 * ((sys.E0 : ℂ) * ⟪u, u⟫_ℂ) - (sys.E0 : ℂ) * ⟪W (W ψ), ψ⟫_ℂ -
            (sys.E0 : ℂ) * ⟪ψ, W (W ψ)⟫_ℂ = 0 := by
          calc _ = (sys.E0 : ℂ) * (2 * ⟪u, u⟫_ℂ - ⟪W (W ψ), ψ⟫_ℂ - ⟪ψ, W (W ψ)⟫_ℂ) := by ring
            _ = 0 := by rw [hE_cancel, mul_zero]
        linear_combination hTsum + hVsum - hEsum
      have hre_sym : (⟪ψ, sys.A (W (W ψ))⟫_ℂ).re = (⟪W (W ψ), sys.A ψ⟫_ℂ).re := by
        rw [← hAsa ψ (W (W ψ)), ← inner_conj_symm, Complex.conj_re]
      have hre := congrArg Complex.re hcomm_eq
      conv at hre =>
        lhs
        simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      conv at hre =>
        rhs
        simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre_sym] at hre
      linarith
    have hQ_W (j : Fin M → ℕ) (hj : j ∈ sys.shells) (v : H) :
        sys.Q j (W v) = (w j : ℂ) • sys.Q j v := by
      have hWv : W v = ∑ k ∈ sys.shells, (w k : ℂ) • sys.Q k v := by
        dsimp [W, w, HiggsShellSystem.diagWeight]; rw [clm_sum_apply]; rfl
      rw [hWv, map_sum, Finset.sum_eq_single j]
      · rw [map_smul, hQ_idem]
      · intro k _ hne; rw [map_smul, hQ_orth (Ne.symm hne), smul_zero]
      · intro h; exact absurd hj h
    have hp_bound (p : Fin P) :
        |(2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| ≤
        32 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * α ^ 2 * (sys.Jstep : ℝ) ^ 2 *
          ∑ j ∈ sys.shells, (∑ i ∈ S ∩ sys.supp p, (sys.k i) ^ 2 * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2) *
            ‖sys.Q j u‖ ^ 2 := by
      let R : (Fin M → ℕ) → ℝ := fun j =>
        16 * α ^ 2 * (sys.Jstep : ℝ) ^ 2 *
          ∑ i ∈ S ∩ sys.supp p, (sys.k i) ^ 2 * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2
      have hR : ∀ j ∈ sys.shells, ∀ j' ∈ sys.shells,
          (∀ i ∈ sys.supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (sys.Jstep : ℝ)) →
          (∀ i ∉ sys.supp p, j i = j' i) →
          (w j - w j') ^ 2 / (w j * w j') ≤ R j := fun j _ j' _ hstep hout => by
        have hc : (S ∩ sys.supp p).card ≤ 4 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (sys.hsupp p)
        simpa only [w, HiggsShellSystem.agmonWeight, R, Nat.cast_ofNat,
          show (4 : ℝ) ^ 2 = 16 by norm_num] using
          var_capped_weight_rel_sq_diff_bound S (sys.supp p) hc sys.k sys.hk0 hα.le
            (Nat.cast_nonneg _) hsmall b j j' hstep hout
      have hterm_eq : 2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ =
          ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
            (-((w j - w j') ^ 2 / (w j * w j') : ℝ) : ℂ) * ⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ := by
        have hWQ (j : Fin M → ℕ) (hj : j ∈ sys.shells) : sys.Q j u = (w j : ℂ) • sys.Q j ψ :=
          hQ_W j hj ψ
        have hWWQ (j : Fin M → ℕ) (hj : j ∈ sys.shells) :
            sys.Q j (W (W ψ)) = ((w j ^ 2 : ℝ) : ℂ) • sys.Q j ψ := by
          rw [hQ_W j hj (W ψ), hQ_W j hj ψ, smul_smul, ← Complex.ofReal_mul, ← sq]
        have hexp (x y : H) : ⟪x, sys.V p y⟫_ℂ =
            ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells, ⟪sys.Q j' x, sys.V p (sys.Q j y)⟫_ℂ := by
          conv_lhs => rw [← sys.Q_sum x, ← sys.Q_sum y]
          rw [map_sum, sum_inner]; simp_rw [inner_sum]; rw [Finset.sum_comm]
        rw [hexp u u, hexp (W (W ψ)) ψ, hexp ψ (W (W ψ)), Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j hj
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j' hj'
        rw [hWQ j hj, hWQ j' hj', hWWQ j hj, hWWQ j' hj']
        simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        have h1 : (w j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos j hj).ne'
        have h2 : (w j' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos j' hj').ne'
        push_cast; field_simp [h1, h2]; ring
      have hcard_nbr (j : Fin M → ℕ) :
          (sys.shells.filter fun j' =>
            (∀ i ∈ sys.supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
            (∀ i ∉ sys.supp p, j i = j' i)).card ≤ (2 * sys.Jstep + 1) ^ 4 := by
        let filt := sys.shells.filter fun j' =>
          (∀ i ∈ sys.supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
          (∀ i ∉ sys.supp p, j i = j' i)
        let f : (Fin M → ℕ) → (sys.supp p → Fin (2 * sys.Jstep + 1)) := fun j' i =>
          ⟨if h : j' i.1 + sys.Jstep - j i.1 < 2 * sys.Jstep + 1 then j' i.1 + sys.Jstep - j i.1 else 0,
            by split_ifs with h <;> omega⟩
        have hinj : Set.InjOn f (filt : Set (Fin M → ℕ)) := by
          intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          funext i
          by_cases hi : i ∈ sys.supp p
          · have hfa := congrArg (fun g => (g ⟨i, hi⟩).val) hab
            have h1a : |(j i : ℝ) - (a i : ℝ)| ≤ (sys.Jstep : ℝ) := ha'.1 i hi
            have h1b : |(j i : ℝ) - (b i : ℝ)| ≤ (sys.Jstep : ℝ) := hb'.1 i hi
            have ha_le : a i ≤ j i + sys.Jstep ∧ j i ≤ a i + sys.Jstep := by
              rw [abs_sub_le_iff] at h1a
              exact ⟨by exact_mod_cast (by push_cast; linarith : (a i : ℝ) ≤ ((j i + sys.Jstep : ℕ) : ℝ)),
                     by exact_mod_cast (by push_cast; linarith : (j i : ℝ) ≤ ((a i + sys.Jstep : ℕ) : ℝ))⟩
            have hb_le : b i ≤ j i + sys.Jstep ∧ j i ≤ b i + sys.Jstep := by
              rw [abs_sub_le_iff] at h1b
              exact ⟨by exact_mod_cast (by push_cast; linarith : (b i : ℝ) ≤ ((j i + sys.Jstep : ℕ) : ℝ)),
                     by exact_mod_cast (by push_cast; linarith : (j i : ℝ) ≤ ((b i + sys.Jstep : ℕ) : ℝ))⟩
            dsimp [f] at hfa
            simp only [show a i + sys.Jstep - j i < 2 * sys.Jstep + 1 by omega,
              show b i + sys.Jstep - j i < 2 * sys.Jstep + 1 by omega, ↓reduceIte] at hfa
            omega
          · exact (ha'.2 i hi).symm.trans (hb'.2 i hi)
        calc
          filt.card = (filt.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (sys.supp p → Fin (2 * sys.Jstep + 1)) := Finset.card_le_univ _
          _ = (2 * sys.Jstep + 1) ^ (sys.supp p).card := by simp
          _ ≤ (2 * sys.Jstep + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (sys.hsupp p)
      have hterm_le : |(2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| ≤
          2 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * ∑ j ∈ sys.shells, R j * ‖sys.Q j u‖ ^ 2 := by
        rw [hterm_eq, Complex.re_sum]
        have hstep1 : |∑ j ∈ sys.shells, (∑ j' ∈ sys.shells,
            (-((w j - w j') ^ 2 / (w j * w j') : ℝ) : ℂ) * ⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ).re| ≤
            ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
              if (∀ i ∈ sys.supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
                  (∀ i ∉ sys.supp p, j i = j' i) then
                R j * ‖sys.Q j u‖ ^ 2 + R j' * ‖sys.Q j' u‖ ^ 2
              else 0 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [Complex.re_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' hj' => ?_)
          by_cases hband : (∀ i ∈ sys.supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
              (∀ i ∉ sys.supp p, j i = j' i)
          · rw [ite_eq_left hband]
            have h1 := Complex.abs_re_le_norm ((-((w j - w j') ^ 2 / (w j * w j') : ℝ) : ℂ) *
              ⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ)
            have hdiv_nn : 0 ≤ (w j - w j') ^ 2 / (w j * w j') :=
              div_nonneg (sq_nonneg _) (mul_pos (hw_pos j hj) (hw_pos j' hj')).le
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hdiv_nn] at h1
            have h2 : ‖⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ‖ ≤ 2 * ‖sys.Q j' u‖ * ‖sys.Q j u‖ :=
              (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (sys.V_norm p) (norm_nonneg _))) (norm_nonneg _)).trans
                (by linarith))
            have hr1 := hR j hj j' hj' hband.1 hband.2
            have hr2 : (w j - w j') ^ 2 / (w j * w j') ≤ R j' := by
              have hsym : (w j - w j') ^ 2 / (w j * w j') = (w j' - w j) ^ 2 / (w j' * w j) := by ring
              rw [hsym]
              exact hR j' hj' j hj (fun i hi => by rw [abs_sub_comm]; exact hband.1 i hi)
                (fun i hi => (hband.2 i hi).symm)
            have hR_nn1 : 0 ≤ R j := (div_nonneg (sq_nonneg _) (mul_pos (hw_pos j hj) (hw_pos j' hj')).le).trans hr1
            have hR_nn2 : 0 ≤ R j' := (div_nonneg (sq_nonneg _) (mul_pos (hw_pos j hj) (hw_pos j' hj')).le).trans hr2
            have hgm : (w j - w j') ^ 2 / (w j * w j') ≤ Real.sqrt (R j * R j') := by
              rw [← Real.sqrt_sq (div_nonneg (sq_nonneg _) (mul_pos (hw_pos j hj) (hw_pos j' hj')).le)]
              exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul hr1 hr2 (div_nonneg (sq_nonneg _) (mul_pos (hw_pos j hj) (hw_pos j' hj')).le) hR_nn1)
            have ham : 2 * (Real.sqrt (R j) * ‖sys.Q j u‖) * (Real.sqrt (R j') * ‖sys.Q j' u‖) ≤
                R j * ‖sys.Q j u‖ ^ 2 + R j' * ‖sys.Q j' u‖ ^ 2 := by
              have hsq := sq_nonneg (Real.sqrt (R j) * ‖sys.Q j u‖ - Real.sqrt (R j') * ‖sys.Q j' u‖)
              rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hR_nn1, Real.sq_sqrt hR_nn2] at hsq
              linarith
            rw [Real.sqrt_mul hR_nn1] at hgm
            have h3 := mul_le_mul hgm h2 (norm_nonneg _) (by positivity)
            nlinarith [h1, h3, ham]
          · rw [ite_eq_right hband]
            have h0 : sys.Q j' (sys.V p (sys.Q j u)) = 0 := by
              by_contra hne; exact hband (sys.V_band p j j' u hne)
            have hin : ⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ = 0 := by
              rw [isSelfAdjoint_inner (sys.Q_sa j'), h0, inner_zero_right]
            simp [hin]
        refine hstep1.trans ?_
        have hsplit : ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
            (if (∀ i ∈ sys.supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
                (∀ i ∉ sys.supp p, j i = j' i) then
              R j * ‖sys.Q j u‖ ^ 2 + R j' * ‖sys.Q j' u‖ ^ 2 else 0) =
            2 * ∑ j ∈ sys.shells,
              ((sys.shells.filter fun j' =>
                (∀ i ∈ sys.supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
                (∀ i ∉ sys.supp p, j i = j' i)).card : ℝ) * (R j * ‖sys.Q j u‖ ^ 2) := by
          have h1 : ∀ j j', (if (∀ i ∈ sys.supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
                (∀ i ∉ sys.supp p, j i = j' i) then
              R j * ‖sys.Q j u‖ ^ 2 + R j' * ‖sys.Q j' u‖ ^ 2 else 0) =
              (if (∀ i ∈ sys.supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
                (∀ i ∉ sys.supp p, j i = j' i) then R j * ‖sys.Q j u‖ ^ 2 else 0) +
              (if (∀ i ∈ sys.supp p, |(j' i : ℝ) - (j i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
                (∀ i ∉ sys.supp p, j' i = j i) then R j' * ‖sys.Q j' u‖ ^ 2 else 0) := by
            intro j j'
            have heqv : ((∀ i ∈ sys.supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
                (∀ i ∉ sys.supp p, j i = j' i)) ↔
                ((∀ i ∈ sys.supp p, |(j' i : ℝ) - (j i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
                (∀ i ∉ sys.supp p, j' i = j i)) := by
              constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨fun i hi => by rw [abs_sub_comm]; exact h1 i hi,
                fun i hi => (h2 i hi).symm⟩
            by_cases h : (∀ i ∈ sys.supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
                (∀ i ∉ sys.supp p, j i = j' i)
            · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (heqv.mp h)]
            · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (mt heqv.mpr h), add_zero]
          simp_rw [h1, Finset.sum_add_distrib]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [← two_mul]
          congr 1; apply Finset.sum_congr rfl; intro j _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsplit, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum; intro j _
        have hRnn : 0 ≤ R j :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have hc : ((sys.shells.filter fun j' =>
            (∀ i ∈ sys.supp p, |(j i : ℝ) - (j' i : ℝ)| ≤ (sys.Jstep : ℝ)) ∧
            (∀ i ∉ sys.supp p, j i = j' i)).card : ℝ) ≤ ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) := by
          exact_mod_cast hcard_nbr j
        have := mul_le_mul_of_nonneg_right hc (mul_nonneg hRnn (sq_nonneg ‖sys.Q j u‖))
        linarith
      calc
        _ ≤ 2 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * ∑ j ∈ sys.shells, R j * ‖sys.Q j u‖ ^ 2 := hterm_le
        _ = 32 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * α ^ 2 * (sys.Jstep : ℝ) ^ 2 *
              ∑ j ∈ sys.shells, (∑ i ∈ S ∩ sys.supp p, (sys.k i) ^ 2 * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2) *
                ‖sys.Q j u‖ ^ 2 := by
          dsimp [R]; simp_rw [mul_assoc, ← Finset.mul_sum]; ring
    have hdcomm : |(1 / 2 : ℝ) * ∑ p : Fin P, sys.Jp p *
        (2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| ≤
        (1 / 2 : ℝ) * ∑ i ∈ S, (⟪u, sys.T i u⟫_ℂ).re + (1 / 2 : ℝ) * (S.card : ℝ) * ‖u‖ ^ 2 := by
      have habs : |(1 / 2 : ℝ) * ∑ p : Fin P, sys.Jp p *
          (2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| ≤
          (1 / 2 : ℝ) * ∑ p : Fin P, sys.Jp p *
            |(2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
        apply Finset.sum_le_sum; intro p _
        rw [abs_mul, abs_of_nonneg (sys.hJp0 p)]
      have hterm_p (p : Fin P) :
          sys.Jp p * |(2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| ≤
          32 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * sys.C_coup * α ^ 2 * (sys.Jstep : ℝ) ^ 2 *
            ∑ j ∈ sys.shells, (∑ i ∈ S ∩ sys.supp p, sys.k i * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2) *
              ‖sys.Q j u‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (hp_bound p) (sys.hJp0 p)
        refine h1.trans ?_
        have hinner : sys.Jp p * ∑ j ∈ sys.shells,
            (∑ i ∈ S ∩ sys.supp p, (sys.k i) ^ 2 * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2) * ‖sys.Q j u‖ ^ 2 ≤
            sys.C_coup * ∑ j ∈ sys.shells,
              (∑ i ∈ S ∩ sys.supp p, sys.k i * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2) * ‖sys.Q j u‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_le_sum; intro j _
          rw [← mul_assoc, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_le_sum; intro i hi
          have hc := sys.hcoup p i (Finset.mem_inter.mp hi).2
          have hrew : sys.Jp p * (sys.k i ^ 2 * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2) =
              (sys.Jp p * sys.k i) * (sys.k i * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hc (mul_nonneg (sys.hk0 i).le (sq_nonneg _))
        have hm := mul_le_mul_of_nonneg_left hinner
          (by positivity : 0 ≤ 32 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * α ^ 2 * (sys.Jstep : ℝ) ^ 2)
        linarith
      have hsum_swap : ∑ p : Fin P, ∑ j ∈ sys.shells,
          (∑ i ∈ S ∩ sys.supp p, sys.k i * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2) * ‖sys.Q j u‖ ^ 2 ≤
          (sys.kMax : ℝ) * ∑ i ∈ S,
            (2 * (⟪u, sys.T i u⟫_ℂ).re + 2 * sys.kUpper * (sys.Jstep : ℝ) ^ 2 * ‖u‖ ^ 2) := by
        have hrew (p : Fin P) : ∑ j ∈ sys.shells,
            (∑ i ∈ S ∩ sys.supp p, sys.k i * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2) * ‖sys.Q j u‖ ^ 2 =
            ∑ i ∈ S, if i ∈ sys.supp p then
              ∑ j ∈ sys.shells, sys.k i * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2 * ‖sys.Q j u‖ ^ 2 else 0 := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, ← Finset.sum_filter]
          apply Finset.sum_congr (by ext i; simp) (fun _ _ => rfl)
        simp_rw [hrew]; rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_le_sum; intro i _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hdeg_i : ((Finset.univ.filter fun p : Fin P => i ∈ sys.supp p).card : ℝ) ≤ (sys.kMax : ℝ) := by
          exact_mod_cast sys.hdeg i
        have hquad : ∑ j ∈ sys.shells, sys.k i * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2 * ‖sys.Q j u‖ ^ 2 ≤
            2 * (⟪u, sys.T i u⟫_ℂ).re + 2 * sys.kUpper * (sys.Jstep : ℝ) ^ 2 * ‖u‖ ^ 2 := by
          rw [hT_inner_sum i u, ← hparseval u, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro j _
          have hsq : ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2 ≤ 2 * (j i : ℝ) ^ 2 + 2 * (sys.Jstep : ℝ) ^ 2 := by
            nlinarith [sq_nonneg ((j i : ℝ) - (sys.Jstep : ℝ))]
          have hTl := sys.T_lower i j u
          have hki0 := (sys.hk0 i).le
          have hkub := sys.hk_ub i
          have h1 : sys.k i * ((j i : ℝ) + (sys.Jstep : ℝ)) ^ 2 ≤
              2 * (sys.k i * (j i : ℝ) ^ 2) + 2 * sys.kUpper * (sys.Jstep : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (sys.Jstep : ℝ)]
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖sys.Q j u‖)
          have hring : (2 * (sys.k i * (j i : ℝ) ^ 2) + 2 * sys.kUpper * (sys.Jstep : ℝ) ^ 2) * ‖sys.Q j u‖ ^ 2 =
              2 * (sys.k i * (j i : ℝ) ^ 2 * ‖sys.Q j u‖ ^ 2) +
              2 * sys.kUpper * (sys.Jstep : ℝ) ^ 2 * ‖sys.Q j u‖ ^ 2 := by ring
          linarith
        exact mul_le_mul hdeg_i hquad (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (sys.hk0 i).le (sq_nonneg _)) (sq_nonneg _))
          (Nat.cast_nonneg _)
      have htot : (1 / 2 : ℝ) * ∑ p : Fin P, sys.Jp p *
          |(2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| ≤
          (16 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * sys.C_coup * α ^ 2 * (sys.Jstep : ℝ) ^ 2) *
            (2 * ∑ i ∈ S, (⟪u, sys.T i u⟫_ℂ).re +
              2 * sys.kUpper * (sys.Jstep : ℝ) ^ 2 * (S.card : ℝ) * ‖u‖ ^ 2) := by
        have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hterm_p p
        rw [← Finset.mul_sum] at h1
        have h2 := mul_le_mul_of_nonneg_left hsum_swap
          (by have := sys.hC_coup; positivity : 0 ≤ 32 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * sys.C_coup * α ^ 2 * (sys.Jstep : ℝ) ^ 2)
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hsum_add : ∑ i ∈ S, (2 * (⟪u, sys.T i u⟫_ℂ).re + 2 * sys.kUpper * (sys.Jstep : ℝ) ^ 2 * ‖u‖ ^ 2) =
            2 * ∑ i ∈ S, (⟪u, sys.T i u⟫_ℂ).re + 2 * sys.kUpper * (sys.Jstep : ℝ) ^ 2 * (S.card : ℝ) * ‖u‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hsum_add] at h3
        linarith
      have hT_nn : 0 ≤ ∑ i ∈ S, (⟪u, sys.T i u⟫_ℂ).re := by
        apply Finset.sum_nonneg; intro i _
        rw [hT_inner_sum i u]
        exact Finset.sum_nonneg fun j _ => le_trans (mul_nonneg (mul_nonneg (sys.hk0 i).le (sq_nonneg _)) (sq_nonneg _))
          (sys.T_lower i j u)
      have hc1 : 32 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * sys.C_coup * α ^ 2 * (sys.Jstep : ℝ) ^ 2 ≤ 1 / 2 := by
        have h1 : 1 ≤ 1 + sys.kUpper * (sys.Jstep : ℝ) ^ 2 := by have := sys.hkUpper; nlinarith [sq_nonneg (sys.Jstep : ℝ)]
        have hnn : 0 ≤ 32 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * sys.C_coup * α ^ 2 * (sys.Jstep : ℝ) ^ 2 := by
          have := sys.hC_coup; positivity
        nlinarith
      have hc2 : 32 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * sys.C_coup * α ^ 2 *
          (sys.Jstep : ℝ) ^ 2 * (sys.kUpper * (sys.Jstep : ℝ) ^ 2) ≤ 1 / 2 := by
        have hnn : 0 ≤ 32 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * sys.C_coup * α ^ 2 * (sys.Jstep : ℝ) ^ 2 := by
          have := sys.hC_coup; positivity
        nlinarith
      have hm1 := mul_le_mul_of_nonneg_right hc1 hT_nn
      have hm2 := mul_le_mul_of_nonneg_right hc2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (sq_nonneg ‖u‖))
      have htot_eq :
          16 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * sys.C_coup * α ^ 2 * (sys.Jstep : ℝ) ^ 2 *
            (2 * ∑ i ∈ S, (⟪u, sys.T i u⟫_ℂ).re + 2 * sys.kUpper * (sys.Jstep : ℝ) ^ 2 * (S.card : ℝ) * ‖u‖ ^ 2) =
          32 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * sys.C_coup * α ^ 2 * (sys.Jstep : ℝ) ^ 2 *
            (∑ i ∈ S, (⟪u, sys.T i u⟫_ℂ).re) +
          32 * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * sys.C_coup * α ^ 2 *
            (sys.Jstep : ℝ) ^ 2 * (sys.kUpper * (sys.Jstep : ℝ) ^ 2) * ((S.card : ℝ) * ‖u‖ ^ 2) := by
        ring
      have hhalf_eq : (1 / 2 : ℝ) * ((S.card : ℝ) * ‖u‖ ^ 2) = (1 / 2 : ℝ) * (S.card : ℝ) * ‖u‖ ^ 2 := by ring
      linarith [habs, htot, hm1, hm2, htot_eq, hhalf_eq]
    have hfreeze := sys.freezing S u
    have hT_bound : (1 / 2 : ℝ) * ∑ i ∈ S, (⟪u, sys.T i u⟫_ℂ).re ≤ (E + C1 * (S.card : ℝ)) * ‖u‖ ^ 2 := by
      have hd := (abs_le.mp hdcomm).2
      have hring : (E + (sys.C0 + 1) * (S.card : ℝ)) * ‖u‖ ^ 2 =
          E * ‖u‖ ^ 2 + sys.C0 * (S.card : ℝ) * ‖u‖ ^ 2 + (S.card : ℝ) * ‖u‖ ^ 2 := by ring
      have hnn : 0 ≤ (S.card : ℝ) * ‖u‖ ^ 2 := by positivity
      dsimp [C1]; linarith
    set M_thr : ℝ := 4 * (E + C1 * (S.card : ℝ))
    have hM_nn : 0 ≤ M_thr := by
      have : 0 ≤ C1 := by dsimp [C1]; linarith [sys.hC0]
      positivity
    let low : Finset (Fin M → ℕ) := sys.shells.filter fun j => ∑ i ∈ S, sys.k i * (j i : ℝ) ^ 2 ≤ M_thr
    let high : Finset (Fin M → ℕ) := sys.shells.filter fun j => M_thr < ∑ i ∈ S, sys.k i * (j i : ℝ) ^ 2
    have hpart : ∑ j ∈ sys.shells, ‖sys.Q j u‖ ^ 2 =
        (∑ j ∈ low, ‖sys.Q j u‖ ^ 2) + (∑ j ∈ high, ‖sys.Q j u‖ ^ 2) := by
      have hdisj : Disjoint low high := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith
      have hunion : low ∪ high = sys.shells := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, low, high]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt (∑ i ∈ S, sys.k i * (j i : ℝ) ^ 2) M_thr with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hhigh_mass : M_thr * ∑ j ∈ high, ‖sys.Q j u‖ ^ 2 ≤ 2 * (E + C1 * (S.card : ℝ)) * ‖u‖ ^ 2 := by
      have h1 : M_thr * ∑ j ∈ high, ‖sys.Q j u‖ ^ 2 ≤
          ∑ j ∈ high, (∑ i ∈ S, sys.k i * (j i : ℝ) ^ 2) * ‖sys.Q j u‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hj).2.le (sq_nonneg _)
      have h2 : ∑ j ∈ high, (∑ i ∈ S, sys.k i * (j i : ℝ) ^ 2) * ‖sys.Q j u‖ ^ 2 ≤
          ∑ i ∈ S, (⟪u, sys.T i u⟫_ℂ).re := by
        calc
          _ ≤ ∑ j ∈ sys.shells, (∑ i ∈ S, sys.k i * (j i : ℝ) ^ 2) * ‖sys.Q j u‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j _ _ => mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (sys.hk0 i).le (sq_nonneg _)) (sq_nonneg _))
          _ = ∑ i ∈ S, ∑ j ∈ sys.shells, sys.k i * (j i : ℝ) ^ 2 * ‖sys.Q j u‖ ^ 2 := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          _ ≤ ∑ i ∈ S, ∑ j ∈ sys.shells, (⟪sys.Q j u, sys.T i (sys.Q j u)⟫_ℂ).re :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sys.T_lower i j u
          _ = ∑ i ∈ S, (⟪u, sys.T i u⟫_ℂ).re := Finset.sum_congr rfl fun i _ => (hT_inner_sum i u).symm
      linarith
    have hlow_half : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ∑ j ∈ low, ‖sys.Q j u‖ ^ 2 := by
      have hsum_eq : ‖u‖ ^ 2 = (∑ j ∈ low, ‖sys.Q j u‖ ^ 2) + (∑ j ∈ high, ‖sys.Q j u‖ ^ 2) := by
        rw [← hparseval u, hpart]
      by_cases hM0 : M_thr = 0
      · have hhigh0 : ∑ j ∈ high, ‖sys.Q j u‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hgt : 0 < ∑ i ∈ S, sys.k i * (j i : ℝ) ^ 2 := by rw [← hM0]; exact (Finset.mem_filter.mp hj).2
          have hT0 : ∑ i ∈ S, (⟪u, sys.T i u⟫_ℂ).re ≤ 0 := by
            have hzero : E + C1 * (S.card : ℝ) = 0 := by dsimp [M_thr] at hM0; linarith
            rw [hzero, zero_mul] at hT_bound
            linarith
          have hlow_j : (∑ i ∈ S, sys.k i * (j i : ℝ) ^ 2) * ‖sys.Q j u‖ ^ 2 ≤ 0 := by
            have hle : (∑ i ∈ S, sys.k i * (j i : ℝ) ^ 2) * ‖sys.Q j u‖ ^ 2 ≤
                ∑ i ∈ S, (⟪u, sys.T i u⟫_ℂ).re := by
              rw [Finset.sum_mul]
              apply Finset.sum_le_sum; intro i _
              rw [hT_inner_sum i u]
              exact (sys.T_lower i j u).trans (Finset.single_le_sum
                (fun k _ => le_trans (mul_nonneg (mul_nonneg (sys.hk0 i).le (sq_nonneg _)) (sq_nonneg _))
                  (sys.T_lower i k u)) (Finset.mem_filter.mp hj).1)
            linarith
          nlinarith [sq_nonneg ‖sys.Q j u‖]
        linarith [sq_nonneg ‖u‖]
      · have hMpos : 0 < M_thr := lt_of_le_of_ne hM_nn (Ne.symm hM0)
        have hh : ∑ j ∈ high, ‖sys.Q j u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
          dsimp [M_thr] at hhigh_mass hMpos; nlinarith
        linarith
    have hlow_bound : ∑ j ∈ low, ‖sys.Q j u‖ ^ 2 ≤
        Real.exp (4 * α * (E + C1 * (S.card : ℝ))) := by
      have hWQ (j : Fin M → ℕ) (hj : j ∈ sys.shells) : ‖sys.Q j u‖ ^ 2 = (w j) ^ 2 * ‖sys.Q j ψ‖ ^ 2 := by
        rw [hQ_W j hj ψ, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hw_low (j : Fin M → ℕ) (hj : j ∈ low) :
          (w j) ^ 2 ≤ Real.exp (4 * α * (E + C1 * (S.card : ℝ))) := by
        have hle_M := (Finset.mem_filter.mp hj).2
        have hphi_le : ∑ i ∈ S, agmonPhi α (Real.sqrt (sys.k i)) (j i) ≤
            (α / 2) * ∑ i ∈ S, sys.k i * (j i : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro i _
          unfold agmonPhi
          have hsq : Real.sqrt (sys.k i) ^ 2 = sys.k i := Real.sq_sqrt (sys.hk0 i).le
          rw [hsq]
          have hF := agmonF_le_half_sq (mul_nonneg (sys.hk0 i).le (Nat.cast_nonneg (j i)))
          have h1 := mul_le_mul_of_nonneg_left hF (by have := sys.hk0 i; positivity : 0 ≤ α * (sys.k i)⁻¹)
          have hki_ne : sys.k i ≠ 0 := (sys.hk0 i).ne'
          calc
            α * (sys.k i)⁻¹ * agmonF (sys.k i * (j i : ℝ))
                ≤ α * (sys.k i)⁻¹ * ((sys.k i * (j i : ℝ)) ^ 2 / 2) := h1
            _ = α / 2 * (sys.k i * (j i : ℝ) ^ 2) := by field_simp [hki_ne]
        have hmin : min b (∑ i ∈ S, agmonPhi α (Real.sqrt (sys.k i)) (j i)) ≤
            2 * α * (E + C1 * (S.card : ℝ)) := by
          calc
            _ ≤ ∑ i ∈ S, agmonPhi α (Real.sqrt (sys.k i)) (j i) := min_le_right _ _
            _ ≤ (α / 2) * ∑ i ∈ S, sys.k i * (j i : ℝ) ^ 2 := hphi_le
            _ ≤ (α / 2) * M_thr := mul_le_mul_of_nonneg_left hle_M (by positivity)
            _ = 2 * α * (E + C1 * (S.card : ℝ)) := by dsimp [M_thr]; ring
        dsimp [w, HiggsShellSystem.agmonWeight]
        rw [← Real.exp_natCast_mul]
        exact Real.exp_le_exp.mpr (by push_cast; linarith)
      calc
        ∑ j ∈ low, ‖sys.Q j u‖ ^ 2
            = ∑ j ∈ low, (w j) ^ 2 * ‖sys.Q j ψ‖ ^ 2 :=
          Finset.sum_congr rfl fun j hj => hWQ j (Finset.mem_filter.mp hj).1
        _ ≤ ∑ j ∈ low, Real.exp (4 * α * (E + C1 * (S.card : ℝ))) * ‖sys.Q j ψ‖ ^ 2 :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hw_low j hj) (sq_nonneg _)
        _ ≤ ∑ j ∈ sys.shells, Real.exp (4 * α * (E + C1 * (S.card : ℝ))) * ‖sys.Q j ψ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = Real.exp (4 * α * (E + C1 * (S.card : ℝ))) * ‖ψ‖ ^ 2 := by
          rw [← Finset.mul_sum, hparseval ψ]
        _ = Real.exp (4 * α * (E + C1 * (S.card : ℝ))) := by rw [hψ_norm, one_pow, mul_one]
    have hu_sq : ‖u‖ ^ 2 ≤ (Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_natCast_mul]
      have h4 : (2 : ℕ) * (2 * α * (E + C1 * (S.card : ℝ))) = 4 * α * (E + C1 * (S.card : ℝ)) := by
        push_cast; ring
      rw [h4]; linarith
    have hu_le : ‖u‖ ≤ Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ))) := by
      nlinarith [norm_nonneg u, mul_nonneg (Real.sqrt_nonneg 2) (Real.exp_pos (2 * α * (E + C1 * (S.card : ℝ)))).le]
    intro φ hφ
    exact (hmax_all φ hφ).trans (mul_le_mul_of_nonneg_right hu_le (norm_nonneg φ))

end HiggsAgmonUniform

section SmallStiffnessRegime

variable {N : ℕ} [Fact (2 ≤ N)]

theorem higgs_site_deletion_small_J {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (γ J E0 : ℝ) (deg : ℕ) (_hγ : 0 < γ) (_hJ : 0 < J)
    (Kx H_op H_rem V_inc : H →L[ℂ] H)
    (hsplit : ∀ v : H, H_op v = ((γ / J : ℝ) : ℂ) • Kx v + H_rem v + V_inc v)
    (hV_nn : ∀ v : H, 0 ≤ (⟪v, V_inc v⟫_ℂ).re)
    (hrem_lb : ∀ u : H, (E0 - 2 * J * (deg : ℝ)) * ‖u‖ ^ 2 ≤ (⟪u, H_rem u⟫_ℂ).re)
    (u : H) :
    ((γ / J) * (⟪u, Kx u⟫_ℂ).re) ≤
      ((⟪u, H_op u⟫_ℂ).re - E0 * ‖u‖ ^ 2) + (2 * J * (deg : ℝ)) * ‖u‖ ^ 2 := by
  have hre : (⟪u, H_op u⟫_ℂ).re =
      (γ / J) * (⟪u, Kx u⟫_ℂ).re + (⟪u, H_rem u⟫_ℂ).re + (⟪u, V_inc u⟫_ℂ).re := by
    rw [hsplit u, inner_add_right, inner_add_right, inner_smul_right]
    simp [Complex.add_re, Complex.mul_re]
  have h1 := hrem_lb u
  have h2 := hV_nn u
  linarith

theorem higgs_site_markov_band_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (γ J E b0 : ℝ) (deg : ℕ) (hγ : 0 < γ) (hJ : 0 < J) (hb0 : 0 < b0)
    (Kx P_high : H →L[ℂ] H) (ψ : H) (_hψ : ‖ψ‖ = 1)
    (hcasimir : (b0 ^ 2 / 2) * ‖P_high ψ‖ ^ 2 ≤ (⟪ψ, Kx ψ⟫_ℂ).re)
    (hsite : (γ / J) * (⟪ψ, Kx ψ⟫_ℂ).re ≤ E + 2 * J * (deg : ℝ)) :
    ‖P_high ψ‖ ^ 2 ≤ (2 * J * (E + 2 * J * (deg : ℝ))) / (γ * b0 ^ 2) := by
  have h1 : (γ / J) * (b0 ^ 2 / 2) * ‖P_high ψ‖ ^ 2 ≤ E + 2 * J * (deg : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hcasimir (by positivity : 0 ≤ γ / J)
    linarith
  have hden : 0 < γ * b0 ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hJmul := mul_le_mul_of_nonneg_right h1 hJ.le
  have hcancel : (γ / J) * (b0 ^ 2 / 2) * ‖P_high ψ‖ ^ 2 * J = (‖P_high ψ‖ ^ 2 * (γ * b0 ^ 2)) / 2 := by
    field_simp [hJ.ne']
  linarith

theorem higgs_small_J_dyson_buffer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (A_fast B_rem : H →L[ℂ] H) (P_shell : ℕ → H →L[ℂ] H)
    (hfast_comm : ∀ b : ℕ, A_fast * P_shell b = P_shell b * A_fast)
    (hrem_shift : ∀ b : ℕ, (1 - P_shell (b + 1)) * B_rem * P_shell b = 0)
    (hmono : ∀ a b : ℕ, a ≤ b → P_shell b * P_shell a = P_shell a) :
    ∀ (k b0 : ℕ) (s : Fin k → ℝ),
      (1 - P_shell (b0 + k)) *
        (List.ofFn fun i : Fin k =>
          NormedSpace.exp ((Complex.I * (s i : ℂ)) • A_fast) * B_rem *
            NormedSpace.exp ((-(Complex.I * (s i : ℂ))) • A_fast)).prod *
        P_shell b0 = 0 := by
  have hexp_comm : ∀ (z : ℂ) (b : ℕ),
      NormedSpace.exp (z • A_fast) * P_shell b = P_shell b * NormedSpace.exp (z • A_fast) := by
    intro z b
    have hc : Commute (z • A_fast) (P_shell b) := by
      change (z • A_fast) * P_shell b = P_shell b * (z • A_fast)
      rw [smul_mul_assoc, mul_smul_comm, hfast_comm b]
    exact hc.exp_left.eq
  intro k
  induction k with
  | zero =>
    intro b0 _
    simp only [add_zero, List.ofFn_zero, List.prod_nil, mul_one, sub_mul, one_mul]
    rw [hmono b0 b0 le_rfl, sub_self]
  | succ k ih =>
    intro b0 s
    rw [List.ofFn_succ, List.prod_cons]
    let E0 := NormedSpace.exp ((Complex.I * (s 0 : ℂ)) • A_fast) * B_rem *
      NormedSpace.exp ((-(Complex.I * (s 0 : ℂ))) • A_fast)
    let rest := (List.ofFn fun i : Fin k =>
      NormedSpace.exp ((Complex.I * (s i.succ : ℂ)) • A_fast) * B_rem *
        NormedSpace.exp ((-(Complex.I * (s i.succ : ℂ))) • A_fast)).prod
    have hrest_in : rest * P_shell b0 = P_shell (b0 + k) * (rest * P_shell b0) := by
      have h0 : (1 - P_shell (b0 + k)) * rest * P_shell b0 = 0 := ih b0 (fun i => s i.succ)
      rw [sub_mul, one_mul, sub_mul, mul_assoc, sub_eq_zero] at h0
      exact h0
    have hE0_shift : (1 - P_shell (b0 + k + 1)) * E0 * P_shell (b0 + k) = 0 := by
      dsimp [E0]
      have h1 : (1 - P_shell (b0 + k + 1)) * NormedSpace.exp ((Complex.I * (s 0 : ℂ)) • A_fast) =
          NormedSpace.exp ((Complex.I * (s 0 : ℂ)) • A_fast) * (1 - P_shell (b0 + k + 1)) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, hexp_comm]
      calc
        (1 - P_shell (b0 + k + 1)) * (NormedSpace.exp ((Complex.I * (s 0 : ℂ)) • A_fast) * B_rem *
            NormedSpace.exp ((-(Complex.I * (s 0 : ℂ))) • A_fast)) * P_shell (b0 + k)
            = ((1 - P_shell (b0 + k + 1)) * NormedSpace.exp ((Complex.I * (s 0 : ℂ)) • A_fast)) * B_rem *
              (NormedSpace.exp ((-(Complex.I * (s 0 : ℂ))) • A_fast) * P_shell (b0 + k)) := by
          simp only [mul_assoc]
        _ = NormedSpace.exp ((Complex.I * (s 0 : ℂ)) • A_fast) *
            ((1 - P_shell (b0 + k + 1)) * B_rem * P_shell (b0 + k)) *
            NormedSpace.exp ((-(Complex.I * (s 0 : ℂ))) • A_fast) := by
          rw [h1, hexp_comm]; simp only [mul_assoc]
        _ = 0 := by rw [hrem_shift (b0 + k), mul_zero, zero_mul]
    have hstep : (1 - P_shell (b0 + (k + 1))) * (E0 * rest) * P_shell b0 =
        ((1 - P_shell (b0 + k + 1)) * E0 * P_shell (b0 + k)) * (rest * P_shell b0) := by
      have hadd : b0 + (k + 1) = b0 + k + 1 := by omega
      rw [hadd]
      calc
        (1 - P_shell (b0 + k + 1)) * (E0 * rest) * P_shell b0
            = (1 - P_shell (b0 + k + 1)) * E0 * (rest * P_shell b0) := by simp only [mul_assoc]
        _ = (1 - P_shell (b0 + k + 1)) * E0 * (P_shell (b0 + k) * (rest * P_shell b0)) := by
          conv_lhs => rw [hrest_in]
        _ = ((1 - P_shell (b0 + k + 1)) * E0 * P_shell (b0 + k)) * (rest * P_shell b0) := by
          simp only [mul_assoc]
    rw [hstep, hE0_shift, zero_mul]

end SmallStiffnessRegime

section MatterReadout

theorem higgs_bond_insertion_readout {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A W P_high : H →L[ℂ] H) (E E' C_comm : ℝ) (_hE : 0 ≤ E) (hE' : 0 ≤ E') (_hC : 0 ≤ C_comm)
    (ψ : H) (_hψ : ‖ψ‖ = 1)
    (hW_norm : ‖W‖ ≤ 1)
    (hA_win : ‖(A + 1) ψ‖ ≤ 1 + E)
    (hcomm : ‖(A * W - W * A) ψ‖ ≤ C_comm)
    (hmarkov : (1 + E') * ‖P_high (W ψ)‖ ≤ ‖(A + 1) (W ψ)‖) :
    ‖(A + 1) (W ψ)‖ ≤ 1 + E + C_comm ∧
    ‖P_high (W ψ)‖ ≤ (1 + E + C_comm) / (1 + E') := by
  have h1 : (A + 1) (W ψ) = W ((A + 1) ψ) + (A * W - W * A) ψ := by
    change A (W ψ) + W ψ = W (A ψ + ψ) + (A (W ψ) - W (A ψ))
    rw [map_add]
    abel
  have hnorm : ‖(A + 1) (W ψ)‖ ≤ 1 + E + C_comm := by
    rw [h1]
    have hW1 : ‖W ((A + 1) ψ)‖ ≤ 1 + E :=
      (ContinuousLinearMap.le_opNorm W _).trans
        ((mul_le_mul hW_norm hA_win (norm_nonneg _) zero_le_one).trans (by linarith))
    exact (norm_add_le _ _).trans (add_le_add hW1 hcomm)
  refine ⟨hnorm, ?_⟩
  have hpos : 0 < 1 + E' := by linarith
  exact (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hmarkov.trans hnorm)

end MatterReadout

end Digitization.ChargedMatter
