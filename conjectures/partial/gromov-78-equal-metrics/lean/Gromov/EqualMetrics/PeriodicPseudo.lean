module

public import Gromov.EqualMetrics.Gromov78Tuples
public import Gromov.LocalDecomp.PseudoEmbed

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Metric
open Gromov Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.EqualMetrics
open Gromov.LocalDecomp.GenNash Gromov.LocalDecomp.PseudoEmbed

namespace Gromov.EqualMetrics.PseudoPeriodic

lemma pseudoPhi_comp_add_sub_const {n p m : ℕ} {f : R n → R (p + m)} (hf : ContDiff ℝ ∞ f)
    (s : R n) (c : R (p + m)) (y : R n) :
    pseudoPhi p m (fun w => f (w + s) - c) y = pseudoPhi p m f (y + s) := by
  have hfd : fderiv ℝ (fun w => f (w + s) - c) y = fderiv ℝ f (y + s) := by
    have h1 : HasFDerivAt (fun w => f (w + s)) (fderiv ℝ f (y + s)) y := by
      have ha : HasFDerivAt (fun w => w + s) (ContinuousLinearMap.id ℝ (R n)) y :=
        (hasFDerivAt_id y).add_const s
      simpa using ((hf.differentiable (by simp) (y + s)).hasFDerivAt).comp y ha
    exact (h1.sub_const c).fderiv
  simp [pseudoPhi_eq_pair, pseudoPair, hfd]

lemma pseudoPhi_scale_eq {n p m : ℕ} {f : R n → R (p + m)} (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) (x : R n) :
    pseudoPhi p m (fun w => a • f (b • w)) x = (a * b) ^ 2 • pseudoPhi p m f (b • x) := by
  have hfd : fderiv ℝ (fun w => a • f (b • w)) x = (a * b) • fderiv ℝ f (b • x) := by
    have h1 : HasFDerivAt (fun w : R n => b • w) (b • ContinuousLinearMap.id ℝ (R n)) x :=
      (hasFDerivAt_id x).const_smul b
    have h2 := ((hf.differentiable (by simp) (b • x)).hasFDerivAt).comp x h1
    have h3 := h2.const_smul a
    rw [h3.fderiv]
    ext v r
    simp [mul_assoc]
  funext i l
  simp only [pseudoPhi_eq_pair, pseudoPair, Pi.smul_apply, smul_eq_mul, hfd,
    ContinuousLinearMap.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma pseudo_periodic_one_color {n p m_neg k m : ℕ} (S : GenMachine (pseudoOp n p m_neg) k)
    (hm : k + 1 ≤ m) {ψ : R n → R (p + m_neg)} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_dom : ∀ y, jet k ψ y ∈ S.domain) (c : Fin n → Bool) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : ℕ), 0 < M → ∀ (X : R n → R (p + m_neg)) (e : R n → Mat n),
        ContDiff ℝ ∞ X → IsPeriodicN (2 * M) X →
        LocalCloseToPsi ψ (loss m) δ X →
        ContDiff ℝ ∞ e → IsPeriodicN (2 * M) e →
        (∀ y i j, e y i j = e y j i) → Small (loss m) e δ →
        ∃ u : R n → R (p + m_neg), ContDiff ℝ ∞ u ∧ IsPeriodicN (2 * M) u ∧ Small m u r ∧
          ∀ y, pseudoPhi p m_neg (X + u) y = pseudoPhi p m_neg X y + rhoColor c y • e y := by
  obtain ⟨ε_loc, hε_loc, hloc⟩ :=
    genLocalized S hm (isCompact_cellK n) (isCompact_cellL n)
      (cellK_subset_interior_cellL n) (fun y _ => Reg.of_global hψ_cd) (fun y _ => hψ_dom y) hr
  obtain ⟨C_ρ, hC_ρ1, hC_ρ⟩ := rhoCell_mul_bound n (loss m)
  let δ : ℝ := ε_loc / C_ρ
  have hδ_pos : 0 < δ := div_pos hε_loc (by linarith)
  have hδ_le : δ ≤ ε_loc := div_le_self hε_loc.le hC_ρ1
  refine ⟨δ, hδ_pos, fun M hM X e hX_cd hX_per hX_close he_cd he_per he_sym he_small => ?_⟩
  have hcell_solve : ∀ idx : Fin n → Fin M,
      ∃ u : R n → R (p + m_neg), ContDiff ℝ ∞ u ∧ Off (cellL n) u ∧ Small m u r ∧
        let s : R n := (fun i => (2 * (idx i).val : ℝ)) + shiftColor c
        ∀ w, pseudoPhi p m_neg (fun y => X (y + s) + u y) w =
          pseudoPhi p m_neg X (w + s) + rhoCell n w • e (w + s) := by
    intro idx
    let z : Fin n → ℤ := fun i => 2 * ((idx i).val : ℤ) + if c i then 1 else 0
    let s : R n := (fun i => (2 * (idx i).val : ℝ)) + shiftColor c
    have hzs : (fun i : Fin n => (z i : ℝ)) = s := by
      funext i; dsimp only [z, s]; simp only [Pi.add_apply]; cases hci : c i <;> simp [shiftColor, hci]
    obtain ⟨C₀, hC₀⟩ := hX_close z
    let X_loc : R n → R (p + m_neg) := fun w => X (w + s) - C₀
    let e_loc : R n → Mat n := fun w => rhoCell n w • e (w + s)
    have hX_loc_cd : ContDiff ℝ ∞ X_loc := (hX_cd.comp (contDiff_id.add contDiff_const)).sub contDiff_const
    have hX_loc_ctrl : ∀ y ∈ cellL n, Control (loss m) (X_loc - ψ) y ε_loc := fun y hy => by
      have h1 := (hC₀ y hy).mono le_rfl hδ_le
      have heq : (fun w => X (w + fun i => (z i : ℝ)) - C₀ - ψ w) = X_loc - ψ := by
        funext w; simp [X_loc, hzs]
      rwa [heq] at h1
    have he_sh_cd : ContDiff ℝ ∞ (fun w => e (w + s)) := he_cd.comp (contDiff_id.add contDiff_const)
    have he_sh_small : Small (loss m) (fun w => e (w + s)) δ := fun y i hi => by
      rw [iteratedFDeriv_comp_add_right i s y]; exact he_small (y + s) i hi
    have he_loc_cd : ContDiff ℝ ∞ e_loc := (rhoCell_contDiff n).smul he_sh_cd
    have he_loc_sym : ∀ w i j, e_loc w i j = e_loc w j i := fun w i j => by
      simp only [e_loc, Pi.smul_apply, smul_eq_mul, he_sym (w + s) i j]
    have he_loc_off : Off (cellK n) e_loc := fun w hw => by
      simp [e_loc, rhoCell_off n w hw]
    have he_loc_small : Small (loss m) e_loc ε_loc := by
      have h1 := hC_ρ he_sh_cd he_sh_small
      have hmul : C_ρ * δ = ε_loc := mul_div_cancel₀ ε_loc (by linarith)
      rwa [hmul] at h1
    obtain ⟨u, hu_cd, hu_off, hu_small, hphi⟩ :=
      hloc (fun _ _ => Reg.of_global hX_loc_cd) hX_loc_ctrl he_loc_cd he_loc_sym he_loc_off he_loc_small
    refine ⟨u, hu_cd, hu_off, hu_small, fun w => ?_⟩
    have h1 : pseudoPhi p m_neg (X_loc + u) w = pseudoPhi p m_neg X_loc w + e_loc w := congrFun hphi w
    have hlhs : pseudoPhi p m_neg (X_loc + u) w = pseudoPhi p m_neg (fun y => X (y + s) + u y) w := by
      have hfd : fderiv ℝ (X_loc + u) w = fderiv ℝ (fun y => X (y + s) + u y) w := by
        have heq : X_loc + u = (fun y => X (y + s) + u y) - (fun _ => C₀) := by
          funext y; simp [X_loc]; abel
        rw [heq]
        exact ((((hX_cd.comp (contDiff_id.add contDiff_const)).add hu_cd).differentiable (by simp) w).hasFDerivAt.sub_const C₀).fderiv
      simp [pseudoPhi_eq_pair, pseudoPair, hfd]
    have hrhs : pseudoPhi p m_neg X_loc w = pseudoPhi p m_neg X (w + s) :=
      pseudoPhi_comp_add_sub_const hX_cd s C₀ w
    rw [hlhs, hrhs] at h1
    exact h1
  choose uCell huCell_cd huCell_off huCell_small huCell_phi using hcell_solve
  let cellIdx : R n → Fin n → ℤ := fun y i => ⌊(y i - shiftColor c i + 1) / 2⌋
  let modIdx : R n → Fin n → Fin M := fun y i =>
    ⟨((cellIdx y i) % (M : ℤ)).toNat, by
      have hM_z : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
      have hnn : 0 ≤ (cellIdx y i) % (M : ℤ) := Int.emod_nonneg _ hM_z.ne'
      have hlt : (cellIdx y i) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM_z
      omega⟩
  let cellShift : R n → R n := fun y i => 2 * (cellIdx y i : ℝ) + shiftColor c i
  let u : R n → R (p + m_neg) := fun y => uCell (modIdx y) (y - cellShift y)
  have hloc_u : ∀ y : R n,
      ((u =ᶠ[𝓝 y] fun _ => 0) ∧ rhoColor c y = 0) ∨
      (∃ (idx : Fin n → Fin M) (k : Fin n → ℤ),
        let s₀ : R n := (fun i => 2 * (k i : ℝ)) + shiftColor c
        (∀ i, k i % (M : ℤ) = ((idx i).val : ℤ)) ∧
        (∀ i, y i - s₀ i ∈ Ioo (-1 : ℝ) 1) ∧
        (u =ᶠ[𝓝 y] fun w => uCell idx (w - s₀))) := by
    intro y
    let k : Fin n → ℤ := cellIdx y
    let s₀ : R n := (fun i => 2 * (k i : ℝ)) + shiftColor c
    have hlo (i : Fin n) : -1 ≤ y i - s₀ i := by
      dsimp only [s₀, k, cellIdx]; simp only [Pi.add_apply]
      linarith [Int.floor_le ((y i - shiftColor c i + 1) / 2)]
    have hhi (i : Fin n) : y i - s₀ i < 1 := by
      dsimp only [s₀, k, cellIdx]; simp only [Pi.add_apply]
      linarith [Int.lt_floor_add_one ((y i - shiftColor c i + 1) / 2)]
    by_cases hbd : ∃ i : Fin n, y i - s₀ i = -1
    · left
      rcases hbd with ⟨i₀, hi₀⟩
      constructor
      · have hopen : IsOpen {w : R n | w i₀ ∈ Ioo (y i₀ - 1 / 16) (y i₀ + 1 / 16)} :=
          isOpen_Ioo.preimage (continuous_apply i₀)
        filter_upwards [hopen.mem_nhds (⟨by linarith, by linarith⟩ :
          y i₀ ∈ Ioo (y i₀ - 1 / 16) (y i₀ + 1 / 16))] with w hw
        apply huCell_off (modIdx w)
        intro hL
        have hLi := hL i₀ trivial
        have h1 : |w i₀ - cellShift w i₀| ≤ 7 / 8 := abs_le.mpr hLi
        by_cases hge : y i₀ ≤ w i₀
        · have hfl : cellIdx w i₀ = k i₀ := Int.floor_eq_iff.mpr
            ⟨by dsimp [s₀] at hi₀; linarith, by dsimp [s₀] at hi₀; linarith [hw.2]⟩
          have hval : w i₀ - cellShift w i₀ < -(7 / 8) := by
            simp only [cellShift, hfl]; dsimp [s₀] at hi₀; linarith [hw.2]
          linarith [(abs_le.mp h1).1]
        · push Not at hge
          have hfl : cellIdx w i₀ = k i₀ - 1 := Int.floor_eq_iff.mpr
            ⟨by dsimp [s₀] at hi₀; push_cast; linarith [hw.1],
             by dsimp [s₀] at hi₀; push_cast; linarith⟩
          have hval : 7 / 8 < w i₀ - cellShift w i₀ := by
            simp only [cellShift, hfl, Int.cast_sub, Int.cast_one]
            dsimp [s₀] at hi₀; linarith [hw.1]
          linarith [(abs_le.mp h1).2]
      · have hsh : rhoColor c y = rhoColor (fun _ => false) (y - shiftColor c) := by
          have := (rhoColor_eq_shift c (y - shiftColor c)).symm
          rw [sub_add_cancel] at this
          exact this.symm
        rw [hsh]
        unfold rhoColor
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) (thetaColor_false_zero ?_)
        have hfl : ⌊(y i₀ - shiftColor c i₀ + 1) / 2⌋ = k i₀ := rfl
        rw [Pi.sub_apply, hfl]
        have heq : y i₀ - shiftColor c i₀ - 2 * (k i₀ : ℝ) = -1 := by dsimp [s₀] at hi₀; linarith
        rw [heq]; norm_num
    · right
      push Not at hbd
      have hoo (i : Fin n) : y i - s₀ i ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne (hlo i) (Ne.symm (hbd i)), hhi i⟩
      refine ⟨modIdx y, k, fun i => ?_, hoo, ?_⟩
      · have hM_z : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
        have hnn : 0 ≤ k i % (M : ℤ) := Int.emod_nonneg _ hM_z.ne'
        simpa [modIdx, k] using (Int.toNat_of_nonneg hnn).symm
      · let U : Set (R n) := Set.pi Set.univ fun i : Fin n => Ioo (s₀ i - 1) (s₀ i + 1)
        have hU_open : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
        have hyU : y ∈ U := fun i _ => ⟨by linarith [(hoo i).1], by linarith [(hoo i).2]⟩
        filter_upwards [hU_open.mem_nhds hyU] with w hw
        have hk_eq : cellIdx w = k := funext fun i => Int.floor_eq_iff.mpr
          ⟨by have h1 := (hw i trivial).1; simp only [s₀, Pi.add_apply] at h1; linarith,
           by have h2 := (hw i trivial).2; simp only [s₀, Pi.add_apply] at h2; linarith⟩
        have hmod_eq : modIdx w = modIdx y := funext fun i => Fin.ext (by simp [modIdx, hk_eq, k])
        have hsh_eq : cellShift w = s₀ := funext fun i => by simp [cellShift, hk_eq, s₀]
        simp only [u, hmod_eq, hsh_eq]; rfl
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    rcases hloc_u y with ⟨hu0, _⟩ | ⟨idx, k, _, _, hu_eq⟩
    · exact contDiffAt_const.congr_of_eventuallyEq hu0
    · exact ((huCell_cd idx).comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hu_eq
  · intro y j
    have hidx : cellIdx (y + ((2 * M : ℕ) : ℝ) • basisVector j) =
        fun i => cellIdx y i + if i = j then (M : ℤ) else 0 := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp only [cellIdx, Pi.add_apply, Pi.smul_apply, basisVector, Pi.single_eq_same,
          smul_eq_mul, mul_one, ↓reduceIte]
        have heq : (y i + ((2 * M : ℕ) : ℝ) - shiftColor c i + 1) / 2 =
            (y i - shiftColor c i + 1) / 2 + (M : ℤ) := by push_cast; ring
        rw [heq, Int.floor_add_intCast]
      · simp [cellIdx, basisVector, hij]
    have hmod : modIdx (y + ((2 * M : ℕ) : ℝ) • basisVector j) = modIdx y := by
      funext i; apply Fin.ext; dsimp only [modIdx]; rw [hidx]
      by_cases hij : i = j <;> simp [hij]
    have hdiff : (y + ((2 * M : ℕ) : ℝ) • basisVector j) -
        cellShift (y + ((2 * M : ℕ) : ℝ) • basisVector j) = y - cellShift y := by
      funext i; dsimp only [cellShift]; rw [hidx]
      by_cases hij : i = j
      · subst hij
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, basisVector, Pi.single_eq_same,
          smul_eq_mul, mul_one, ↓reduceIte, Int.cast_add, Int.cast_natCast, Nat.cast_mul,
          Nat.cast_ofNat]
        ring
      · simp [basisVector, hij]
    simp only [u, hmod, hdiff]
  · intro y i hi
    rcases hloc_u y with ⟨hu0, _⟩ | ⟨idx, k, _, _, hu_eq⟩
    · rw [(hu0.iteratedFDeriv ℝ i).eq_of_nhds]
      change ‖iteratedFDeriv ℝ i (0 : R n → R (p + m_neg)) y‖ ≤ r
      rw [iteratedFDeriv_zero]; simp [hr.le]
    · rw [(hu_eq.iteratedFDeriv ℝ i).eq_of_nhds]
      let s₀ : R n := (fun j => 2 * (k j : ℝ)) + shiftColor c
      have hsub : (fun w => uCell idx (w - s₀)) = fun w => uCell idx (w + (-s₀)) := by
        funext w; simp [sub_eq_add_neg]
      rw [hsub, iteratedFDeriv_comp_add_right i (-s₀) y]
      exact huCell_small idx (y + (-s₀)) i hi
  · intro y
    rcases hloc_u y with ⟨hu0, hρ0⟩ | ⟨idx, k, hmod_k, hoo, hu_eq⟩
    · have hsum_eq : X + u =ᶠ[𝓝 y] X := hu0.mono fun w hw => by simp [hw]
      simp only [pseudoPhi_eq_pair, pseudoPair, hsum_eq.fderiv_eq, hρ0, zero_smul, add_zero]
    · let s₀ : R n := (fun i => 2 * (k i : ℝ)) + shiftColor c
      let s_idx : R n := (fun i => (2 * (idx i).val : ℝ)) + shiftColor c
      let qk : Fin n → ℤ := fun i => k i / (M : ℤ)
      have hdiff_s : s₀ = s_idx + fun i => ((qk i * ((2 * M : ℕ) : ℤ) : ℤ) : ℝ) := by
        funext i
        dsimp only [s₀, s_idx, qk]
        have hdiv := Int.mul_ediv_add_emod (k i) (M : ℤ)
        rw [hmod_k i] at hdiv
        have hdivR : (M : ℤ) * (k i / (M : ℤ)) + ((idx i).val : ℤ) = k i := by linarith
        have hcast : (k i : ℝ) = (M : ℝ) * ((k i / (M : ℤ) : ℤ) : ℝ) + ((idx i).val : ℝ) := by
          simpa using congrArg (Int.cast (R := ℝ)) hdivR.symm
        simp only [Pi.add_apply]; push_cast; linarith
      have hX_sh (w : R n) : X (w + s₀) = X (w + s_idx) := by
        rw [hdiff_s, ← add_assoc]
        exact hX_per.add_int_mul (w + s_idx) qk
      have he_sh (w : R n) : e (w + s₀) = e (w + s_idx) := by
        rw [hdiff_s, ← add_assoc]
        exact he_per.add_int_mul (w + s_idx) qk
      have hsum_eq : X + u =ᶠ[𝓝 y] fun w => X w + uCell idx (w - s₀) :=
        hu_eq.mono fun w hw => by simp only [Pi.add_apply, hw]; rfl
      have hfd_shift : fderiv ℝ (X + u) y = fderiv ℝ (fun z => X (z + s_idx) + uCell idx z) (y - s₀) := by
        rw [hsum_eq.fderiv_eq]
        have hcomp_eq : (fun w => X w + uCell idx (w - s₀)) =
            (fun z => X (z + s_idx) + uCell idx z) ∘ (fun w => w + (-s₀)) := by
          funext w
          simp only [Function.comp_apply, ← sub_eq_add_neg, ← hX_sh (w - s₀), sub_add_cancel]
        rw [hcomp_eq]
        have hcd_in : ContDiff ℝ ∞ (fun z => X (z + s_idx) + uCell idx z) :=
          (hX_cd.comp (contDiff_id.add contDiff_const)).add (huCell_cd idx)
        have ha : HasFDerivAt (fun w : R n => w + (-s₀)) (ContinuousLinearMap.id ℝ (R n)) y :=
          (hasFDerivAt_id y).add_const (-s₀)
        have hcomp := ((hcd_in.differentiable (by simp) (y + (-s₀))).hasFDerivAt).comp y ha
        simpa [sub_eq_add_neg] using hcomp.fderiv
      have hphi_eq : pseudoPhi p m_neg (X + u) y =
          pseudoPhi p m_neg (fun z => X (z + s_idx) + uCell idx z) (y - s₀) := by
        simp [pseudoPhi_eq_pair, pseudoPair, hfd_shift]
      have hphiX_sh : pseudoPhi p m_neg X (y - s₀ + s_idx) = pseudoPhi p m_neg X y := by
        have hfdX : fderiv ℝ X (y - s₀ + s_idx) = fderiv ℝ X y := by
          have h1 : (fun w => X (w + s_idx)) = (fun w => X (w + s₀)) := funext fun w => (hX_sh w).symm
          have hfd_l : fderiv ℝ (fun w => X (w + s_idx)) (y - s₀) = fderiv ℝ X (y - s₀ + s_idx) := by
            have ha : HasFDerivAt (fun w : R n => w + s_idx) (ContinuousLinearMap.id ℝ (R n)) (y - s₀) :=
              (hasFDerivAt_id _).add_const s_idx
            exact (((hX_cd.differentiable (by simp) (y - s₀ + s_idx)).hasFDerivAt).comp (y - s₀) ha).fderiv
          have hfd_r : fderiv ℝ (fun w => X (w + s₀)) (y - s₀) = fderiv ℝ X y := by
            have ha : HasFDerivAt (fun w : R n => w + s₀) (ContinuousLinearMap.id ℝ (R n)) (y - s₀) :=
              (hasFDerivAt_id _).add_const s₀
            have hcomp := ((hX_cd.differentiable (by simp) (y - s₀ + s₀)).hasFDerivAt).comp (y - s₀) ha
            change fderiv ℝ (X ∘ fun w => w + s₀) (y - s₀) = fderiv ℝ X y
            rw [hcomp.fderiv, ContinuousLinearMap.comp_id, sub_add_cancel]
          rw [← hfd_l, h1, hfd_r]
        simp [pseudoPhi_eq_pair, pseudoPair, hfdX]
      rw [hphi_eq, huCell_phi idx (y - s₀)]
      change pseudoPhi p m_neg X (y - s₀ + s_idx) + rhoCell n (y - s₀) • e (y - s₀ + s_idx) = _
      rw [hphiX_sh, ← he_sh (y - s₀), sub_add_cancel]
      have hρ_eq : rhoCell n (y - s₀) = rhoColor c y := by
        have h_in : ∀ i : Fin n, (y - s₀) i ∈ Ioo (-1 : ℝ) 1 := hoo
        have h1 : rhoCell n (y - s₀) = rhoColor (fun _ => false) (y - s₀) := by
          simp only [rhoCell, h_in, implies_true, ↓reduceIte]
        rw [h1, ← rhoColor_eq_shift c (y - s₀)]
        have h2 : (y - s₀) + shiftColor c + (fun i => 2 * (k i : ℝ)) = y := by
          funext i; simp [s₀]; ring
        have h3 := rhoColor_periodic2 c ((y - s₀) + shiftColor c) k
        rw [h2] at h3
        exact h3.symm
      rw [hρ_eq]

lemma pseudo_periodic_color_rounds {n p m_neg k : ℕ} (S : GenMachine (pseudoOp n p m_neg) k)
    {ψ : R n → R (p + m_neg)} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_dom : ∀ y, jet k ψ y ∈ S.domain)
    (cs : List (Fin n → Bool)) (hnd : cs.Nodup) :
    ∀ (m : ℕ), k + 1 ≤ m → ∀ (r : ℝ), 0 < r →
    ∃ (L_ord : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ (M : ℕ), 0 < M → ∀ (X : R n → R (p + m_neg)) (e : R n → Mat n),
        ContDiff ℝ ∞ X → IsPeriodicN (2 * M) X →
        LocalCloseToPsi ψ L_ord δ X →
        ContDiff ℝ ∞ e → IsPeriodicN (2 * M) e →
        (∀ y i j, e y i j = e y j i) → Small L_ord e δ →
        ∃ u : R n → R (p + m_neg), ContDiff ℝ ∞ u ∧ IsPeriodicN (2 * M) u ∧ Small m u r ∧
          ∀ y, pseudoPhi p m_neg (X + u) y =
            pseudoPhi p m_neg X y + (∑ c ∈ cs.toFinset, rhoColor c y) • e y := by
  induction cs with
  | nil =>
    intro m _ r hr
    refine ⟨m, 1, one_pos, fun M _ X e _ _ _ _ _ _ _ => ⟨0, contDiff_const, fun _ _ => rfl, ?_, ?_⟩⟩
    · intro y i _; rw [iteratedFDeriv_zero]; simp [hr.le]
    · intro y; simp
  | cons c₀ cs ih =>
    intro m hm r hr
    obtain ⟨hc₀_not, hnd_cs⟩ := List.nodup_cons.mp hnd
    obtain ⟨δ₁, hδ₁, hstep₁⟩ := pseudo_periodic_one_color S hm hψ_cd hψ_dom c₀ (half_pos hr)
    let m' : ℕ := max m (loss m)
    have hm' : k + 1 ≤ m' := hm.trans (le_max_left _ _)
    let r' : ℝ := min (r / 2) (δ₁ / 2)
    have hr' : 0 < r' := lt_min (half_pos hr) (half_pos hδ₁)
    obtain ⟨L₀, δ₀, hδ₀, hprev⟩ := ih hnd_cs m' hm' r' hr'
    let L_ord : ℕ := max L₀ (loss m)
    let δ : ℝ := min δ₀ (δ₁ / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀ (half_pos hδ₁)
    refine ⟨L_ord, δ, hδ_pos, fun M hM X e hX_cd hX_per hX_cl he_cd he_per he_sym he_sm => ?_⟩
    obtain ⟨u₁, hu₁_cd, hu₁_per, hu₁_sm, hu₁_phi⟩ :=
      hprev M hM X e hX_cd hX_per
        (hX_cl.mono (le_max_left _ _) (min_le_left _ _))
        he_cd he_per he_sym (he_sm.mono (le_max_left _ _) (min_le_left _ _))
    have hXu₁_cl : LocalCloseToPsi ψ (loss m) δ₁ (X + u₁) := by
      have h1 := hX_cl.mono (le_max_right _ _) (min_le_right _ _)
      have h2 := hu₁_sm.mono (le_max_right _ _) (min_le_right _ _)
      have h3 := h1.add_small hX_cd hψ_cd hu₁_cd h2
      have hsum : δ₁ / 2 + δ₁ / 2 = δ₁ := by ring
      rwa [hsum] at h3
    have hXu₁_per : IsPeriodicN (2 * M) (X + u₁) := fun y i => by
      simp only [Pi.add_apply, hX_per y i, hu₁_per y i]
    obtain ⟨u₂, hu₂_cd, hu₂_per, hu₂_sm, hu₂_phi⟩ :=
      hstep₁ M hM (X + u₁) e (hX_cd.add hu₁_cd) hXu₁_per hXu₁_cl
        he_cd he_per he_sym (he_sm.mono (le_max_right _ _) ((min_le_right _ _).trans (by linarith)))
    refine ⟨u₁ + u₂, hu₁_cd.add hu₂_cd, fun y i => by simp only [Pi.add_apply, hu₁_per y i, hu₂_per y i], ?_, ?_⟩
    · intro y
      have h1 := (hu₁_sm y).mono (le_max_left _ _) (min_le_left _ _)
      have h2 := hu₂_sm y
      exact (h1.add h2 hu₁_cd.contDiffAt hu₂_cd.contDiffAt).mono le_rfl (by linarith)
    · intro y
      have hassoc : X + (u₁ + u₂) = (X + u₁) + u₂ := by abel
      rw [hassoc, hu₂_phi y, hu₁_phi y]
      have hfin : (c₀ :: cs).toFinset = insert c₀ cs.toFinset := List.toFinset_cons
      have hnot : c₀ ∉ cs.toFinset := by simpa [List.mem_toFinset] using hc₀_not
      rw [hfin, Finset.sum_insert hnot, add_smul, add_assoc]
      congr 1; exact add_comm _ _

lemma pseudo_periodic_full_solver {n p m_neg k : ℕ} (S : GenMachine (pseudoOp n p m_neg) k)
    {ψ : R n → R (p + m_neg)} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_dom : ∀ y, jet k ψ y ∈ S.domain)
    {r : ℝ} (hr : 0 < r) :
    ∃ (L_ord : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ (M : ℕ), 0 < M → ∀ (X : R n → R (p + m_neg)) (e : R n → Mat n),
        ContDiff ℝ ∞ X → IsPeriodicN (2 * M) X →
        LocalCloseToPsi ψ L_ord δ X →
        ContDiff ℝ ∞ e → IsPeriodicN (2 * M) e →
        (∀ y i j, e y i j = e y j i) → Small L_ord e δ →
        ∃ u : R n → R (p + m_neg), ContDiff ℝ ∞ u ∧ IsPeriodicN (2 * M) u ∧ Small (k + 1) u r ∧
          ∀ y, pseudoPhi p m_neg (X + u) y = pseudoPhi p m_neg X y + e y := by
  let cs : List (Fin n → Bool) := (Finset.univ : Finset (Fin n → Bool)).toList
  have hnd : cs.Nodup := Finset.nodup_toList _
  obtain ⟨L_ord, δ, hδ, hsolve⟩ := pseudo_periodic_color_rounds S hψ_cd hψ_dom cs hnd (k + 1) le_rfl r hr
  refine ⟨L_ord, δ, hδ, fun M hM X e hX_cd hX_per hX_cl he_cd he_per he_sym he_sm => ?_⟩
  obtain ⟨u, hu_cd, hu_per, hu_sm, hu_phi⟩ :=
    hsolve M hM X e hX_cd hX_per hX_cl he_cd he_per he_sym he_sm
  refine ⟨u, hu_cd, hu_per, hu_sm, fun y => ?_⟩
  have htoF : cs.toFinset = Finset.univ := Finset.toList_toFinset _
  rw [hu_phi y, htoF, rhoColor_sum y, one_smul]

def fstComp {n q : ℕ} (X : R n → R (q + q)) : R n → R q := fun x r => X x (Fin.castAdd q r)

def sndComp {n q : ℕ} (X : R n → R (q + q)) : R n → R q := fun x r => X x (Fin.natAdd q r)

lemma fderiv_fst_snd_comp {n q : ℕ} {X : R n → R (q + q)} {x : R n} (hX : DifferentiableAt ℝ X x)
    (v : R n) (r : Fin q) :
    fderiv ℝ (fstComp X) x v r = fderiv ℝ X x v (Fin.castAdd q r) ∧
    fderiv ℝ (sndComp X) x v r = fderiv ℝ X x v (Fin.natAdd q r) := by
  have h1 := fderiv_pi (φ := fun s y => X y s) (fun s => (differentiableAt_pi.mp hX) s)
  have hf_d : DifferentiableAt ℝ (fstComp X) x :=
    differentiableAt_pi.mpr fun s => (differentiableAt_pi.mp hX) (Fin.castAdd q s)
  have hs_d : DifferentiableAt ℝ (sndComp X) x :=
    differentiableAt_pi.mpr fun s => (differentiableAt_pi.mp hX) (Fin.natAdd q s)
  constructor
  · have h2 := fderiv_pi (φ := fun s y => fstComp X y s) (fun s => (differentiableAt_pi.mp hf_d) s)
    have a := congrFun (congrArg (fun L => L v) h1) (Fin.castAdd q r)
    have b := congrFun (congrArg (fun L => L v) h2) r
    simp only [ContinuousLinearMap.pi_apply] at a b
    rw [b, ← a]; rfl
  · have h2 := fderiv_pi (φ := fun s y => sndComp X y s) (fun s => (differentiableAt_pi.mp hs_d) s)
    have a := congrFun (congrArg (fun L => L v) h1) (Fin.natAdd q r)
    have b := congrFun (congrArg (fun L => L v) h2) r
    simp only [ContinuousLinearMap.pi_apply] at a b
    rw [b, ← a]; rfl

lemma equal_metric_of_pseudoPhi_zero {n q : ℕ} {X : R n → R (q + q)}
    (hX : ContDiff ℝ ∞ X) (hiso : ∀ x, pseudoPhi q q X x = 0) :
    EqualMetric (n := n) (fstComp X) (sndComp X) := by
  intro c x _
  rw [chart_rn_eq_refl c]
  funext i j
  have h0 := congrFun (congrFun (hiso x) i) j
  change ∑ r : Fin (q + q), signature q q r * fderiv ℝ X x (basisVector i) r *
      fderiv ℝ X x (basisVector j) r = 0 at h0
  rw [Fin.sum_univ_add] at h0
  have hs1 (r : Fin q) : signature q q (Fin.castAdd q r) = 1 := by
    simp [signature, Fin.is_lt]
  have hs2 (r : Fin q) : signature q q (Fin.natAdd q r) = -1 := by
    simp [signature]
  have hd := hX.differentiable (by simp) x
  have hc1 (r : Fin q) :
      signature q q (Fin.castAdd q r) * fderiv ℝ X x (basisVector i) (Fin.castAdd q r) *
        fderiv ℝ X x (basisVector j) (Fin.castAdd q r) =
      fderiv ℝ (fstComp X) x (basisVector i) r * fderiv ℝ (fstComp X) x (basisVector j) r := by
    rw [hs1, one_mul, (fderiv_fst_snd_comp hd _ r).1, (fderiv_fst_snd_comp hd _ r).1]
  have hc2 (r : Fin q) :
      signature q q (Fin.natAdd q r) * fderiv ℝ X x (basisVector i) (Fin.natAdd q r) *
        fderiv ℝ X x (basisVector j) (Fin.natAdd q r) =
      -(fderiv ℝ (sndComp X) x (basisVector i) r * fderiv ℝ (sndComp X) x (basisVector j) r) := by
    rw [hs2, (fderiv_fst_snd_comp hd _ r).2, (fderiv_fst_snd_comp hd _ r).2]; ring
  simp_rw [hc1, hc2, Finset.sum_neg_distrib] at h0
  change (∑ r : Fin q, fderiv ℝ (fstComp X) x (basisVector i) r *
      fderiv ℝ (fstComp X) x (basisVector j) r) =
    ∑ r : Fin q, fderiv ℝ (sndComp X) x (basisVector i) r *
      fderiv ℝ (sndComp X) x (basisVector j) r
  linarith

lemma contDiff_fst_snd_comp {n q : ℕ} {X : R n → R (q + q)} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fstComp X) ∧ ContDiff ℝ ∞ (sndComp X) :=
  ⟨contDiff_pi.mpr fun r => (contDiff_pi.mp hX) (Fin.castAdd q r),
   contDiff_pi.mpr fun r => (contDiff_pi.mp hX) (Fin.natAdd q r)⟩

lemma injective_fderiv_open_uniform {n q : ℕ} (hn : 0 < n) {ψ : R n → R q}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_per : IsPeriodicZ ψ)
    (hψ_inj : ∀ y, Function.Injective (fderiv ℝ ψ y)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (X : R n → R q) (y : R n),
      ContDiff ℝ ∞ X → ‖fderiv ℝ X y - fderiv ℝ ψ y‖ ≤ r₀ →
      Function.Injective (fderiv ℝ X y) := by
  let S : Set (R n) := {v | ‖v‖ = 1}
  let K : Set (R n × R n) := (Set.pi Set.univ fun _ : Fin n => Icc (0 : ℝ) 1) ×ˢ S
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_sphere 0 1)
  have hK_ne : K.Nonempty := by
    refine ⟨⟨0, basisVector ⟨0, hn⟩⟩, fun _ _ => ⟨le_refl 0, zero_le_one⟩, ?_⟩
    change ‖basisVector ⟨0, hn⟩‖ = 1
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      by_cases h : i = ⟨0, hn⟩ <;> simp [basisVector, h]
    · have := norm_le_pi_norm (basisVector ⟨0, hn⟩) ⟨0, hn⟩
      simpa [basisVector] using this
  have hcont : Continuous (fun p : R n × R n => ‖fderiv ℝ ψ p.1 p.2‖) := by
    have hd : Continuous (fderiv ℝ ψ) := (hψ_cd.continuous_fderiv (by simp))
    exact ((hd.comp continuous_fst).clm_apply continuous_snd).norm
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hK_ne hcont.continuousOn
  have hc_pos : 0 < ‖fderiv ℝ ψ p₀.1 p₀.2‖ := by
    rw [norm_pos_iff]
    intro hz
    have hv0 : p₀.2 = 0 := (injective_iff_map_eq_zero _).mp (hψ_inj p₀.1) p₀.2 hz
    have : ‖p₀.2‖ = 1 := hp₀.2
    rw [hv0, norm_zero] at this
    norm_num at this
  refine ⟨‖fderiv ℝ ψ p₀.1 p₀.2‖ / 2, half_pos hc_pos, fun X y _ hcl => ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hv_ne
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let w : R n := ‖v‖⁻¹ • v
  have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hvn_pos.ne']
  let z : Fin n → ℤ := fun i => ⌊y i⌋
  let y₀ : R n := fun i => y i - (z i : ℝ)
  have hy₀_mem : y₀ ∈ Set.pi Set.univ fun _ : Fin n => Icc (0 : ℝ) 1 := fun i _ =>
    ⟨by dsimp [y₀, z]; linarith [Int.floor_le (y i)],
     by dsimp [y₀, z]; linarith [Int.lt_floor_add_one (y i)]⟩
  have hfd_per : fderiv ℝ ψ y₀ = fderiv ℝ ψ y := by
    have h1 : (fun u => ψ (u + fun i => (z i : ℝ))) = ψ := funext fun u => hψ_per.add_int u z
    have h2 : HasFDerivAt (fun u : R n => u + fun i => (z i : ℝ)) (ContinuousLinearMap.id ℝ (R n)) y₀ :=
      (hasFDerivAt_id y₀).add_const _
    have hy_eq : y₀ + (fun i => (z i : ℝ)) = y := funext fun i => by simp [y₀]
    have hcomp := ((hψ_cd.differentiable (by simp) (y₀ + fun i => (z i : ℝ))).hasFDerivAt).comp y₀ h2
    rw [h1] at hcomp
    have := hcomp.fderiv
    rw [ContinuousLinearMap.comp_id, hy_eq] at this
    exact this
  have hlb : ‖fderiv ℝ ψ p₀.1 p₀.2‖ ≤ ‖fderiv ℝ ψ y w‖ := by
    rw [← hfd_per]
    exact hmin ⟨hy₀_mem, hw_norm⟩
  have hXw : fderiv ℝ X y w = 0 := by simp [w, hv]
  have hdiff : ‖fderiv ℝ ψ y w‖ ≤ ‖fderiv ℝ X y - fderiv ℝ ψ y‖ := by
    calc ‖fderiv ℝ ψ y w‖ = ‖(fderiv ℝ X y - fderiv ℝ ψ y) w‖ := by simp [hXw]
      _ ≤ ‖fderiv ℝ X y - fderiv ℝ ψ y‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ X y - fderiv ℝ ψ y‖ := by rw [hw_norm, mul_one]
  linarith

lemma equal_pairs_torus_of_isotropic {n q k : ℕ} (hn : 0 < n)
    (S : GenMachine (pseudoOp n q q) k)
    {ψ : R n → R (q + q)} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_per : IsPeriodicZ ψ)
    (hψ_dom : ∀ y, jet k ψ y ∈ S.domain)
    (hψ_iso : ∀ y, pseudoPhi q q ψ y = 0)
    (hψ_inj₁ : ∀ y, Function.Injective (fderiv ℝ (fstComp ψ) y))
    (hψ_inj₂ : ∀ y, Function.Injective (fderiv ℝ (sndComp ψ) y))
    (f₁₀ f₂₀ : R n → R q) (ε : ℝ)
    (hc₁ : Continuous f₁₀) (hc₂ : Continuous f₂₀)
    (hp₁ : IsPeriodicZ f₁₀) (hp₂ : IsPeriodicZ f₂₀) (hε : 0 < ε) :
    ∃ f₁ f₂ : R n → R q, SmoothMap n f₁ ∧ SmoothMap n f₂ ∧
      IsPeriodicZ f₁ ∧ IsPeriodicZ f₂ ∧
      Immersion n f₁ ∧ Immersion n f₂ ∧
      EqualMetric (n := n) f₁ f₂ ∧
      ∀ x, ‖f₁ x - f₁₀ x‖ < ε ∧ ‖f₂ x - f₂₀ x‖ < ε := by
  have hψ1_cd : ContDiff ℝ ∞ (fstComp ψ) := (contDiff_fst_snd_comp hψ_cd).1
  have hψ2_cd : ContDiff ℝ ∞ (sndComp ψ) := (contDiff_fst_snd_comp hψ_cd).2
  have hψ1_per : IsPeriodicZ (fstComp ψ) := fun x i => by
    simp only [fstComp, hψ_per x i]
  have hψ2_per : IsPeriodicZ (sndComp ψ) := fun x i => by
    simp only [sndComp, hψ_per x i]
  obtain ⟨r₁, hr₁, hopen₁⟩ := injective_fderiv_open_uniform hn hψ1_cd hψ1_per hψ_inj₁
  obtain ⟨r₂, hr₂, hopen₂⟩ := injective_fderiv_open_uniform hn hψ2_cd hψ2_per hψ_inj₂
  obtain ⟨f₁s, hf₁s_cd, hf₁s_per, hf₁s_cl⟩ := periodic_mollify hc₁ hp₁ (by linarith : 0 < ε / 4)
  obtain ⟨f₂s, hf₂s_cd, hf₂s_per, hf₂s_cl⟩ := periodic_mollify hc₂ hp₂ (by linarith : 0 < ε / 4)
  let f_sm : R n → R (q + q) := pairMap f₁s f₂s
  have hf_sm_cd : ContDiff ℝ ∞ f_sm := contDiff_pi.mpr fun r => by
    change ContDiff ℝ ∞ (fun x => if h : r.val < q then f₁s x ⟨r.val, h⟩ else f₂s x ⟨r.val - q, by omega⟩)
    split_ifs with h
    · exact (contDiff_pi.mp hf₁s_cd) _
    · exact (contDiff_pi.mp hf₂s_cd) _
  have hf_sm_per : IsPeriodicZ f_sm := fun x i => by
    funext r
    change (if h : r.val < q then f₁s (x + basisVector i) ⟨r.val, h⟩ else f₂s (x + basisVector i) ⟨r.val - q, by omega⟩) =
      if h : r.val < q then f₁s x ⟨r.val, h⟩ else f₂s x ⟨r.val - q, by omega⟩
    rw [hf₁s_per x i, hf₂s_per x i]
  let r_sol : ℝ := min (min r₁ r₂) 1 / 2
  have hr_sol_pos : 0 < r_sol := by dsimp [r_sol]; positivity
  obtain ⟨L_ord, δ, hδ_pos, hsolver⟩ := pseudo_periodic_full_solver S hψ_cd hψ_dom hr_sol_pos
  obtain ⟨B_ψ, hB_ψ1, hB_ψ⟩ :=
    periodic_tuple_control_bound (m := 1) (L_ord + 1) (fun _ => ψ) (fun _ => hψ_cd) (fun _ => hψ_per)
  have hψ_sm : Small (L_ord + 1) ψ B_ψ := hB_ψ 0
  obtain ⟨B_f, hB_f1, hB_f⟩ :=
    periodic_tuple_control_bound (m := 1) (L_ord + 1) (fun _ => f_sm) (fun _ => hf_sm_cd) (fun _ => hf_sm_per)
  have hf_sm_bd : Small (L_ord + 1) f_sm B_f := hB_f 0
  let C_loc : ℝ := 2 * B_f
  let C_e : ℝ := 6 * ‖pseudoGram n q q‖ * 2 ^ L_ord * (B_ψ + B_f) * B_f
  let C_im : ℝ := B_f / min r₁ r₂
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt
    (max (max (C_loc / δ) (C_e / δ)) (max (max (4 * B_ψ / ε) (4 * r_sol / ε)) C_im))
  let N : ℕ := max 1 N₀
  have hN_ge1 : 1 ≤ N := le_max_left 1 N₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hN_gt : max (max (C_loc / δ) (C_e / δ)) (max (max (4 * B_ψ / ε) (4 * r_sol / ε)) C_im) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right 1 N₀))
  let M : ℕ := N ^ 2
  have hM_pos : 0 < M := pow_pos (by omega) 2
  let Λ : ℝ := ((2 * M : ℕ) : ℝ)
  have hΛ_eq : Λ = 2 * (N : ℝ) ^ 2 := by dsimp [Λ, M]; push_cast; ring
  have hΛ_pos : 0 < Λ := by rw [hΛ_eq]; positivity
  have hΛ_ge1 : 1 ≤ Λ := by rw [hΛ_eq]; nlinarith
  have hN_inv_Λ : (N : ℝ) * Λ⁻¹ = (2 * (N : ℝ))⁻¹ := by
    rw [hΛ_eq]; field_simp [hN_pos.ne']
  let V : R n → R (q + q) := fun y => (N : ℝ) • f_sm (Λ⁻¹ • y)
  let X : R n → R (q + q) := ψ + V
  have hV_cd : ContDiff ℝ ∞ V := (hf_sm_cd.comp (contDiff_id.const_smul Λ⁻¹)).const_smul (N : ℝ)
  have hX_cd : ContDiff ℝ ∞ X := hψ_cd.add hV_cd
  have hψ_perΛ : IsPeriodicN (2 * M) ψ := fun y i => by
    simpa using hψ_per.add_int_single i (2 * M : ℤ) y
  have hV_perΛ : IsPeriodicN (2 * M) V := fun y i => by
    dsimp only [V]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hΛ_pos.ne', one_smul, hf_sm_per _ i]
  have hX_perΛ : IsPeriodicN (2 * M) X := fun y i => by
    simp only [X, Pi.add_apply, hψ_perΛ y i, hV_perΛ y i]
  have hV_deriv (y : R n) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ L_ord + 1) :
      ‖iteratedFDeriv ℝ i V y‖ ≤ B_f / (2 * (N : ℝ)) := by
    have hsm : iteratedFDeriv ℝ i V y =
        (N : ℝ) • iteratedFDeriv ℝ i (fun w : R n => f_sm (Λ⁻¹ • w)) y :=
      iteratedFDeriv_const_smul_apply (a := (N : ℝ))
        ((hf_sm_cd.comp (contDiff_id.const_smul Λ⁻¹)).contDiffAt.of_le (by simp))
    rw [hsm, norm_smul, Real.norm_of_nonneg hN_pos.le]
    have hcomp := norm_iteratedFDeriv_comp_smul_le hf_sm_cd Λ⁻¹ i y
    rw [abs_of_nonneg (inv_nonneg.mpr hΛ_pos.le)] at hcomp
    have hpow : (Λ⁻¹) ^ i ≤ Λ⁻¹ :=
      (pow_le_pow_of_le_one (inv_nonneg.mpr hΛ_pos.le) (inv_le_one_of_one_le₀ hΛ_ge1) hi1).trans (by simp)
    have hbf : ‖iteratedFDeriv ℝ i f_sm (Λ⁻¹ • y)‖ ≤ B_f := hf_sm_bd (Λ⁻¹ • y) i hi2
    calc (N : ℝ) * ‖iteratedFDeriv ℝ i (fun w => f_sm (Λ⁻¹ • w)) y‖
        ≤ (N : ℝ) * (B_f * Λ⁻¹) := mul_le_mul_of_nonneg_left
          (hcomp.trans (mul_le_mul hbf hpow (pow_nonneg (inv_nonneg.mpr hΛ_pos.le) i) (by linarith))) hN_pos.le
      _ = B_f * ((N : ℝ) * Λ⁻¹) := by ring
      _ = B_f / (2 * (N : ℝ)) := by rw [hN_inv_Λ, div_eq_mul_inv]
  have hX_close : LocalCloseToPsi ψ L_ord δ X := by
    intro z
    let s : R n := fun i => (z i : ℝ)
    refine ⟨V s, fun y hy i hi => ?_⟩
    have heq : (fun w => X (w + s) - V s - ψ w) = fun w => V (w + s) - V s := by
      funext w; have hψ_sh : ψ (w + s) = ψ w := hψ_per.add_int w z
      simp only [X, Pi.add_apply, hψ_sh]; abel
    rw [heq]
    have hC_loc_lt : C_loc / (N : ℝ) < δ := by
      have hlt : C_loc / δ < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN_gt
      rw [div_lt_iff₀ hN_pos]; linarith [(div_lt_iff₀ hδ_pos).mp hlt]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [norm_iteratedFDeriv_zero]
      have hy_ball : y ∈ closedBall (0 : R n) 1 := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro j; have hj := hy j trivial
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      have hlip : ∀ w ∈ closedBall (0 : R n) 1, ‖fderiv ℝ (fun u => V (u + s)) w‖ ≤ B_f / (2 * (N : ℝ)) := by
        intro w _
        have hfd : fderiv ℝ (fun u => V (u + s)) w = fderiv ℝ V (w + s) := by
          have ha : HasFDerivAt (fun u : R n => u + s) (ContinuousLinearMap.id ℝ (R n)) w :=
            (hasFDerivAt_id w).add_const s
          exact ((hV_cd.differentiable (by simp) (w + s)).hasFDerivAt.comp w ha).fderiv
        rw [hfd, ← norm_iteratedFDeriv_one]; exact hV_deriv (w + s) 1 le_rfl (by omega)
      have hmv := (convex_closedBall (0 : R n) 1).norm_image_sub_le_of_norm_fderiv_le
        (f := fun u => V (u + s)) (C := B_f / (2 * (N : ℝ)))
        (fun w _ => (hV_cd.comp (contDiff_id.add contDiff_const)).differentiable (by simp) w)
        hlip (mem_closedBall_self zero_le_one) hy_ball
      have hsub : ‖V (y + s) - V s‖ ≤ B_f / (2 * (N : ℝ)) * ‖y - 0‖ := by simpa using hmv
      calc ‖V (y + s) - V s‖
          ≤ B_f / (2 * (N : ℝ)) * 1 := hsub.trans (mul_le_mul_of_nonneg_left
            (by simpa [mem_closedBall_zero_iff] using hy_ball) (by positivity))
        _ = B_f / (2 * (N : ℝ)) := mul_one _
        _ ≤ C_loc / (N : ℝ) := by dsimp [C_loc]; rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
        _ ≤ δ := hC_loc_lt.le
    · have hconst : iteratedFDeriv ℝ i (fun _ : R n => V s) y = 0 :=
        congrFun (iteratedFDeriv_const_of_ne hi_pos.ne' (V s)) y
      have hVs_cd : ContDiff ℝ ∞ (fun w : R n => V (w + s)) := hV_cd.comp (contDiff_id.add contDiff_const)
      have hsub : iteratedFDeriv ℝ i (fun w => V (w + s) - V s) y =
          iteratedFDeriv ℝ i (fun w => V (w + s)) y := by
        change iteratedFDeriv ℝ i ((fun w => V (w + s)) - fun _ => V s) y = _
        rw [iteratedFDeriv_sub_apply (hVs_cd.contDiffAt.of_le (by simp))
          (contDiffAt_const.of_le (by simp)), hconst, sub_zero]
      rw [hsub, iteratedFDeriv_comp_add_right i s y]
      exact (hV_deriv (y + s) i hi_pos (by omega)).trans
        ((by dsimp [C_loc]; rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith :
          B_f / (2 * (N : ℝ)) ≤ C_loc / (N : ℝ)).trans hC_loc_lt.le)
  let e : R n → Mat n := -pseudoPhi q q X
  have hphi_X_cd : ContDiff ℝ ∞ (pseudoPhi q q X) :=
    contDiff_iff_contDiffAt.mpr fun y => ((pseudoOp n q q).reg (Reg.of_global hX_cd (x := y))).atPt
  have he_cd : ContDiff ℝ ∞ e := hphi_X_cd.neg
  have he_per : IsPeriodicN (2 * M) e := fun y i => by
    have hfd_p : fderiv ℝ X (y + Λ • basisVector i) = fderiv ℝ X y := by
      have hfn : X = fun w => X (w + Λ • basisVector i) := funext fun w => (hX_perΛ w i).symm
      conv_rhs => rw [hfn]
      have ha : HasFDerivAt (fun w : R n => w + Λ • basisVector i) (ContinuousLinearMap.id ℝ (R n)) y :=
        (hasFDerivAt_id y).add_const _
      exact ((hX_cd.differentiable (by simp) (y + Λ • basisVector i)).hasFDerivAt.comp y ha).fderiv.symm
    simp only [e, Pi.neg_apply, pseudoPhi_eq_pair, pseudoPair, show ((2 * M : ℕ) : ℝ) = Λ from rfl, hfd_p]
  have he_sym (y : R n) (i j : Fin n) : e y i j = e y j i := by
    simp only [e, Pi.neg_apply, pseudoPhi_symm]
  have he_sm : Small L_ord e δ := by
    have hC_e_lt : C_e / (N : ℝ) < δ := by
      have hlt : C_e / δ < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN_gt
      rw [div_lt_iff₀ hN_pos]; linarith [(div_lt_iff₀ hδ_pos).mp hlt]
    intro y
    have hneg_eq : e = fun w => -(pseudoPhi q q X w - pseudoPhi q q ψ w) := by
      funext w; simp [e, hψ_iso w]
    rw [show e = -(pseudoPhi q q X - pseudoPhi q q ψ) from hneg_eq]
    have hW_ctrl : Control (L_ord + 1) (fun w => V w - V y) y (B_f / (2 * (N : ℝ))) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · rw [norm_iteratedFDeriv_zero]; simp; positivity
      · have hconst : iteratedFDeriv ℝ i (fun _ : R n => V y) y = 0 :=
          congrFun (iteratedFDeriv_const_of_ne hi_pos.ne' (V y)) y
        have hsub : iteratedFDeriv ℝ i (fun w => V w - V y) y = iteratedFDeriv ℝ i V y := by
          change iteratedFDeriv ℝ i (V - fun _ => V y) y = _
          rw [iteratedFDeriv_sub_apply (hV_cd.contDiffAt.of_le (by simp))
            (contDiffAt_const.of_le (by simp)), hconst, sub_zero]
        rw [hsub]; exact hV_deriv y i hi_pos hi
    let W : R n → R (q + q) := fun w => V w - V y
    have hW_cd : ContDiff ℝ ∞ W := hV_cd.sub contDiff_const
    have hident : pseudoPhi q q X - pseudoPhi q q ψ =
        pseudoPair q q ψ W + pseudoPair q q W ψ + pseudoPair q q W W := by
      funext w i l
      have hfd_W : fderiv ℝ W w = fderiv ℝ V w :=
        ((hV_cd.differentiable (by simp) w).hasFDerivAt.sub_const (V y)).fderiv
      have hfd_X : fderiv ℝ X w = fderiv ℝ ψ w + fderiv ℝ W w := by
        rw [hfd_W]
        exact fderiv_add (hψ_cd.differentiable (by simp) w) (hV_cd.differentiable (by simp) w)
      have hval (a : Fin n) (r : Fin (q + q)) :
          fderiv ℝ X w (basisVector a) r =
            fderiv ℝ ψ w (basisVector a) r + fderiv ℝ W w (basisVector a) r := by
        rw [hfd_X]; rfl
      change (∑ r, signature q q r * fderiv ℝ X w (basisVector i) r * fderiv ℝ X w (basisVector l) r) -
        (∑ r, signature q q r * fderiv ℝ ψ w (basisVector i) r * fderiv ℝ ψ w (basisVector l) r) =
        (∑ r, signature q q r * fderiv ℝ ψ w (basisVector i) r * fderiv ℝ W w (basisVector l) r) +
        (∑ r, signature q q r * fderiv ℝ W w (basisVector i) r * fderiv ℝ ψ w (basisVector l) r) +
        (∑ r, signature q q r * fderiv ℝ W w (basisVector i) r * fderiv ℝ W w (basisVector l) r)
      simp_rw [hval]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hbp {U₁ U₂ : R n → R (q + q)} {B₁ B₂ : ℝ} (hU₁ : ContDiff ℝ ∞ U₁) (hU₂ : ContDiff ℝ ∞ U₂)
        (hc₁ : Control (L_ord + 1) U₁ y B₁) (hc₂ : Control (L_ord + 1) U₂ y B₂) :
        Control L_ord (pseudoPair q q U₁ U₂) y (‖pseudoGram n q q‖ * 2 ^ L_ord * B₁ * B₂) :=
      ((hc₁.growth (j := 0) le_rfl).deriv.bilin (hc₂.growth (j := 0) le_rfl).deriv
        le_rfl (Reg.of_global hU₁).deriv (Reg.of_global hU₂).deriv (pseudoGram n q q)).low
    have h1 := hbp hψ_cd hW_cd (hψ_sm y) hW_ctrl
    have h2 := hbp hW_cd hψ_cd hW_ctrl (hψ_sm y)
    have h3 := hbp hW_cd hW_cd hW_ctrl hW_ctrl
    have hr1 : ContDiffAt ℝ ∞ (pseudoPair q q ψ W) y :=
      ((Reg.of_global hψ_cd).deriv.bilin (Reg.of_global hW_cd).deriv (pseudoGram n q q)).atPt
    have hr2 : ContDiffAt ℝ ∞ (pseudoPair q q W ψ) y :=
      ((Reg.of_global hW_cd).deriv.bilin (Reg.of_global hψ_cd).deriv (pseudoGram n q q)).atPt
    have hr3 : ContDiffAt ℝ ∞ (pseudoPair q q W W) y :=
      ((Reg.of_global hW_cd).deriv.bilin (Reg.of_global hW_cd).deriv (pseudoGram n q q)).atPt
    have htot := ((h1.add h2 hr1 hr2).add h3 (hr1.add hr2) hr3)
    rw [← hident] at htot
    have hneg : Control L_ord (-(pseudoPhi q q X - pseudoPhi q q ψ)) y _ := fun i hi => by
      rw [iteratedFDeriv_neg_apply, norm_neg]; exact htot i hi
    refine hneg.mono le_rfl ?_
    have hbf_le : B_f / (2 * (N : ℝ)) ≤ B_f := div_le_self (by linarith) (by linarith)
    have hC0 : 0 ≤ ‖pseudoGram n q q‖ * 2 ^ L_ord := by positivity
    have hx_nn : 0 ≤ B_f / (2 * (N : ℝ)) := by positivity
    calc ‖pseudoGram n q q‖ * 2 ^ L_ord * B_ψ * (B_f / (2 * (N : ℝ))) +
          ‖pseudoGram n q q‖ * 2 ^ L_ord * (B_f / (2 * (N : ℝ))) * B_ψ +
          ‖pseudoGram n q q‖ * 2 ^ L_ord * (B_f / (2 * (N : ℝ))) * (B_f / (2 * (N : ℝ)))
        = ‖pseudoGram n q q‖ * 2 ^ L_ord * (2 * B_ψ * (B_f / (2 * (N : ℝ))) +
            (B_f / (2 * (N : ℝ))) * (B_f / (2 * (N : ℝ)))) := by ring
      _ ≤ ‖pseudoGram n q q‖ * 2 ^ L_ord * (2 * B_ψ * (B_f / (2 * (N : ℝ))) +
            B_f * (B_f / (2 * (N : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC0; nlinarith
      _ ≤ ‖pseudoGram n q q‖ * 2 ^ L_ord * (6 * (B_ψ + B_f) * (B_f / (2 * (N : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC0; nlinarith [hB_ψ1, hB_f1, hx_nn]
      _ = C_e / (2 * (N : ℝ)) := by dsimp [C_e]; ring
      _ ≤ C_e / (N : ℝ) := by
          have : 0 ≤ C_e := by dsimp [C_e]; positivity
          exact div_le_div_of_nonneg_left this hN_pos (by linarith)
      _ ≤ δ := hC_e_lt.le
  obtain ⟨u, hu_cd, hu_per, hu_sm, hu_phi⟩ :=
    hsolver M hM_pos X e hX_cd hX_perΛ hX_close he_cd he_per he_sym he_sm
  have hu_iso : ∀ y, pseudoPhi q q (X + u) y = 0 := fun y => by
    rw [hu_phi y]; simp [e]
  let G : R n → R (q + q) := fun x => (N : ℝ)⁻¹ • ((X + u) (Λ • x))
  have hXu_cd : ContDiff ℝ ∞ (X + u) := hX_cd.add hu_cd
  have hG_cd : ContDiff ℝ ∞ G := (hXu_cd.comp (contDiff_id.const_smul Λ)).const_smul (N : ℝ)⁻¹
  have hG_per : IsPeriodicZ G := fun x i => by
    dsimp only [G]
    rw [smul_add, Pi.add_apply, Pi.add_apply,
      show Λ = ((2 * M : ℕ) : ℝ) from rfl, hX_perΛ _ i, hu_per _ i]
  have hG_iso : ∀ x, pseudoPhi q q G x = 0 := fun x => by
    rw [pseudoPhi_scale_eq hXu_cd (N : ℝ)⁻¹ Λ x, hu_iso (Λ • x), smul_zero]
  let f₁ : R n → R q := fstComp G
  let f₂ : R n → R q := sndComp G
  have hf_cd := contDiff_fst_snd_comp hG_cd
  have hf_per₁ : IsPeriodicZ f₁ := fun x i => by simp only [f₁, fstComp, hG_per x i]
  have hf_per₂ : IsPeriodicZ f₂ := fun x i => by simp only [f₂, sndComp, hG_per x i]
  have hfd_close (y : R n) : ‖fderiv ℝ (X + u) y - fderiv ℝ ψ y‖ ≤ min r₁ r₂ := by
    have hV_d : ‖fderiv ℝ V y‖ ≤ min r₁ r₂ / 2 := by
      rw [← norm_iteratedFDeriv_one]
      have h1 := hV_deriv y 1 le_rfl (by omega)
      have hN_im : C_im < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
      have hmr_pos : 0 < min r₁ r₂ := lt_min hr₁ hr₂
      have hlt : B_f / (N : ℝ) < min r₁ r₂ := by
        rw [div_lt_iff₀ hN_pos]
        have := (div_lt_iff₀ hmr_pos).mp hN_im
        linarith
      exact h1.trans (by linarith [show B_f / (2 * (N : ℝ)) = (B_f / (N : ℝ)) / 2 by ring])
    have hu_d : ‖fderiv ℝ u y‖ ≤ min r₁ r₂ / 2 := by
      rw [← norm_iteratedFDeriv_one]
      exact (hu_sm y 1 (by omega)).trans (by
        dsimp [r_sol]
        exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have heq : fderiv ℝ (X + u) y - fderiv ℝ ψ y = fderiv ℝ V y + fderiv ℝ u y := by
      have h1 : fderiv ℝ (X + u) y = fderiv ℝ X y + fderiv ℝ u y :=
        fderiv_add (hX_cd.differentiable (by simp) y) (hu_cd.differentiable (by simp) y)
      have h2 : fderiv ℝ X y = fderiv ℝ ψ y + fderiv ℝ V y :=
        fderiv_add (hψ_cd.differentiable (by simp) y) (hV_cd.differentiable (by simp) y)
      rw [h1, h2]; abel
    rw [heq]
    exact (norm_add_le _ _).trans (by linarith)
  have hnorm_comp (h : R n → R (q + q)) (y : R n) (hd : DifferentiableAt ℝ h y)
      (hψd : DifferentiableAt ℝ ψ y) :
      ‖fderiv ℝ (fstComp h) y - fderiv ℝ (fstComp ψ) y‖ ≤ ‖fderiv ℝ h y - fderiv ℝ ψ y‖ ∧
      ‖fderiv ℝ (sndComp h) y - fderiv ℝ (sndComp ψ) y‖ ≤ ‖fderiv ℝ h y - fderiv ℝ ψ y‖ := by
    constructor <;> refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun r => ?_
      change ‖fderiv ℝ (fstComp h) y v r - fderiv ℝ (fstComp ψ) y v r‖ ≤ _
      rw [(fderiv_fst_snd_comp hd v r).1, (fderiv_fst_snd_comp hψd v r).1]
      exact (norm_le_pi_norm ((fderiv ℝ h y - fderiv ℝ ψ y) v) (Fin.castAdd q r)).trans
        (ContinuousLinearMap.le_opNorm _ _)
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun r => ?_
      change ‖fderiv ℝ (sndComp h) y v r - fderiv ℝ (sndComp ψ) y v r‖ ≤ _
      rw [(fderiv_fst_snd_comp hd v r).2, (fderiv_fst_snd_comp hψd v r).2]
      exact (norm_le_pi_norm ((fderiv ℝ h y - fderiv ℝ ψ y) v) (Fin.natAdd q r)).trans
        (ContinuousLinearMap.le_opNorm _ _)
  have hf_inj (x : R n) : Function.Injective (fderiv ℝ f₁ x) ∧ Function.Injective (fderiv ℝ f₂ x) := by
    have hcl := hfd_close (Λ • x)
    have hc := hnorm_comp (X + u) (Λ • x) (hXu_cd.differentiable (by simp) _) (hψ_cd.differentiable (by simp) _)
    have hi1 : Function.Injective (fderiv ℝ (fstComp (X + u)) (Λ • x)) :=
      hopen₁ (fstComp (X + u)) (Λ • x) (contDiff_fst_snd_comp hXu_cd).1 (hc.1.trans (hcl.trans (min_le_left _ _)))
    have hi2 : Function.Injective (fderiv ℝ (sndComp (X + u)) (Λ • x)) :=
      hopen₂ (sndComp (X + u)) (Λ • x) (contDiff_fst_snd_comp hXu_cd).2 (hc.2.trans (hcl.trans (min_le_right _ _)))
    have hsc_ne : (N : ℝ)⁻¹ * Λ ≠ 0 := mul_ne_zero (inv_ne_zero hN_pos.ne') hΛ_pos.ne'
    have hfd_G (v : R n) : fderiv ℝ G x v = ((N : ℝ)⁻¹ * Λ) • fderiv ℝ (X + u) (Λ • x) v := by
      have h1 : HasFDerivAt (fun w : R n => Λ • w) (Λ • ContinuousLinearMap.id ℝ (R n)) x :=
        (hasFDerivAt_id x).const_smul Λ
      have h2 := ((hXu_cd.differentiable (by simp) (Λ • x)).hasFDerivAt.comp x h1).const_smul (N : ℝ)⁻¹
      rw [h2.fderiv]; ext r; simp [mul_assoc]
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun v hv => (injective_iff_map_eq_zero _).mp hi1 v ?_
      funext r
      have hrv := congrFun hv r
      rw [(fderiv_fst_snd_comp (hG_cd.differentiable (by simp) x) v r).1, hfd_G v, Pi.smul_apply, smul_eq_mul,
        ← (fderiv_fst_snd_comp (hXu_cd.differentiable (by simp) (Λ • x)) v r).1] at hrv
      exact (mul_eq_zero.mp hrv).resolve_left hsc_ne
    · refine (injective_iff_map_eq_zero _).mpr fun v hv => (injective_iff_map_eq_zero _).mp hi2 v ?_
      funext r
      have hrv := congrFun hv r
      rw [(fderiv_fst_snd_comp (hG_cd.differentiable (by simp) x) v r).2, hfd_G v, Pi.smul_apply, smul_eq_mul,
        ← (fderiv_fst_snd_comp (hXu_cd.differentiable (by simp) (Λ • x)) v r).2] at hrv
      exact (mul_eq_zero.mp hrv).resolve_left hsc_ne
  refine ⟨f₁, f₂, smoothMap_rn_iff.mpr hf_cd.1, smoothMap_rn_iff.mpr hf_cd.2,
    hf_per₁, hf_per₂,
    ⟨smoothMap_rn_iff.mpr hf_cd.1, fun c x _ => by rw [chart_rn_eq_refl c]; exact (hf_inj x).1⟩,
    ⟨smoothMap_rn_iff.mpr hf_cd.2, fun c x _ => by rw [chart_rn_eq_refl c]; exact (hf_inj x).2⟩,
    equal_metric_of_pseudoPhi_zero hG_cd hG_iso, ?_⟩
  have hG_close (x : R n) : ‖G x - f_sm x‖ < 3 * ε / 4 := by
    have hdecomp : G x - f_sm x = (N : ℝ)⁻¹ • ψ (Λ • x) + (N : ℝ)⁻¹ • u (Λ • x) := by
      funext r
      simp only [G, X, V, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        smul_smul, inv_mul_cancel₀ hΛ_pos.ne', one_smul]
      field_simp [hN_pos.ne']; ring
    have h2 : ‖(N : ℝ)⁻¹ • ψ (Λ • x)‖ < ε / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      have hN_ψ : 4 * B_ψ / ε < (N : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hN_gt
      have hlt : (N : ℝ)⁻¹ * B_ψ < ε / 4 := by
        rw [← div_eq_inv_mul, div_lt_iff₀ hN_pos]; linarith [(div_lt_iff₀ hε).mp hN_ψ]
      exact (mul_le_mul_of_nonneg_left (hψ_sm (Λ • x)).val (inv_nonneg.mpr hN_pos.le)).trans_lt hlt
    have h3 : ‖(N : ℝ)⁻¹ • u (Λ • x)‖ < ε / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      have hN_u : 4 * r_sol / ε < (N : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hN_gt
      have hlt : (N : ℝ)⁻¹ * r_sol < ε / 4 := by
        rw [← div_eq_inv_mul, div_lt_iff₀ hN_pos]; linarith [(div_lt_iff₀ hε).mp hN_u]
      exact (mul_le_mul_of_nonneg_left (hu_sm (Λ • x)).val (inv_nonneg.mpr hN_pos.le)).trans_lt hlt
    rw [hdecomp]; linarith [norm_add_le ((N : ℝ)⁻¹ • ψ (Λ • x)) ((N : ℝ)⁻¹ • u (Λ • x))]
  intro x
  have hc := hG_close x
  have h1 : ‖f₁ x - f₁s x‖ < 3 * ε / 4 := lt_of_le_of_lt
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r => by
      have : f₁ x r - f₁s x r = G x (Fin.castAdd q r) - f_sm x (Fin.castAdd q r) := by
        simp [f₁, fstComp, f_sm, pairMap, Fin.is_lt]
      rw [this]; exact norm_le_pi_norm (G x - f_sm x) (Fin.castAdd q r)) hc
  have h2 : ‖f₂ x - f₂s x‖ < 3 * ε / 4 := lt_of_le_of_lt
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r => by
      have : f₂ x r - f₂s x r = G x (Fin.natAdd q r) - f_sm x (Fin.natAdd q r) := by
        simp [f₂, sndComp, f_sm, pairMap]
      rw [this]; exact norm_le_pi_norm (G x - f_sm x) (Fin.natAdd q r)) hc
  constructor
  · have := norm_add_le (f₁ x - f₁s x) (f₁s x - f₁₀ x)
    rw [sub_add_sub_cancel] at this; linarith [hf₁s_cl x]
  · have := norm_add_le (f₂ x - f₂s x) (f₂s x - f₂₀ x)
    rw [sub_add_sub_cancel] at this; linarith [hf₂s_cl x]

lemma equal_pairs_rn_of_torus {n q : ℕ}
    (htorus : ∀ (f₁₀ f₂₀ : R n → R q) (ε : ℝ),
      Continuous f₁₀ → Continuous f₂₀ → IsPeriodicZ f₁₀ → IsPeriodicZ f₂₀ → 0 < ε →
      ∃ f₁ f₂ : R n → R q, SmoothMap n f₁ ∧ SmoothMap n f₂ ∧
        IsPeriodicZ f₁ ∧ IsPeriodicZ f₂ ∧
        Immersion n f₁ ∧ Immersion n f₂ ∧
        EqualMetric (n := n) f₁ f₂ ∧
        ∀ x, ‖f₁ x - f₁₀ x‖ < ε ∧ ‖f₂ x - f₂₀ x‖ < ε)
    (f₁₀ f₂₀ : R n → R q) (K : Set (R n)) (ε : ℝ)
    (hc₁ : Continuous f₁₀) (hc₂ : Continuous f₂₀) (hK : IsCompact K) (hε : 0 < ε) :
    ∃ f₁ f₂ : R n → R q, SmoothMap n f₁ ∧ SmoothMap n f₂ ∧
      Immersion n f₁ ∧ Immersion n f₂ ∧
      EqualMetric (n := n) f₁ f₂ ∧
      ∀ x ∈ K, ‖f₁ x - f₁₀ x‖ < ε ∧ ‖f₂ x - f₂₀ x‖ < ε := by
  obtain ⟨Rad, hR⟩ := hK.isBounded.subset_closedBall (0 : R n)
  let M : ℝ := max 1 Rad
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKM : ∀ x ∈ K, ‖x‖ ≤ M := fun x hx =>
    (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_right _ _)
  let χ : ContDiffBump (0 : R n) := ⟨M, 3 * M / 2, hM_pos, by linarith⟩
  let wrap : R n → R n := fun s i => (s i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M
  have hwrap_mk (f₀ : R n → R q) (hf₀ : Continuous f₀) :
      Continuous (fun s => χ (wrap s) • f₀ (wrap s)) ∧
      IsPeriodicZ (fun s => χ (wrap s) • f₀ (wrap s)) := by
    let hp : R n → R q := fun s => χ (wrap s) • f₀ (wrap s)
    refine ⟨continuous_iff_continuousAt.mpr fun s => ?_, fun s i => ?_⟩
    · by_cases hint : ∃ i : Fin n, s i = (⌊s i⌋ : ℝ)
      · rcases hint with ⟨i, hi⟩
        have hev : hp =ᶠ[𝓝 s] fun _ => 0 := by
          have hopen : IsOpen {u : R n | u i ∈ Ioo (s i - 1 / 8) (s i + 1 / 8)} :=
            isOpen_Ioo.preimage (continuous_apply i)
          filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with u hu
          have hχ0 : χ (wrap u) = 0 := by
            apply χ.zero_of_le_dist; rw [dist_zero_right]; dsimp only [χ]
            refine le_trans ?_ (by simpa using norm_le_pi_norm (wrap u) i)
            by_cases hge : s i ≤ u i
            · have hfl : ⌊u i⌋ = ⌊s i⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hu.2]⟩
              have hw : wrap u i < -(3 * M / 2) := by simp only [wrap, hfl]; nlinarith [hu.2]
              rw [abs_of_nonpos (by linarith)]; linarith
            · push Not at hge
              have hfl : ⌊u i⌋ = ⌊s i⌋ - 1 := Int.floor_eq_iff.mpr
                ⟨by push_cast; linarith [hu.1], by push_cast; linarith⟩
              have hw : 3 * M / 2 < wrap u i := by simp only [wrap, hfl]; push_cast; nlinarith [hu.1]
              rw [abs_of_nonneg (by linarith)]; linarith
          simp [hp, hχ0]
        exact continuousAt_const.congr hev.symm
      · push Not at hint
        let g_loc : R n → R q := fun u =>
          χ (fun i => (u i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M) •
            f₀ (fun i => (u i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M)
        have hw_c : Continuous (fun u : R n => fun i : Fin n => (u i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M) :=
          continuous_pi fun i => (((continuous_apply i).sub continuous_const).mul continuous_const).sub continuous_const
        have hg_cont : Continuous g_loc := (χ.continuous.comp hw_c).smul (hf₀.comp hw_c)
        have hopen : IsOpen (Set.pi Set.univ fun i : Fin n => Ioo ((⌊s i⌋ : ℝ)) ((⌊s i⌋ : ℝ) + 1)) :=
          isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
        have hs_in : s ∈ Set.pi Set.univ fun i : Fin n => Ioo ((⌊s i⌋ : ℝ)) ((⌊s i⌋ : ℝ) + 1) :=
          fun i _ => ⟨lt_of_le_of_ne (Int.floor_le (s i)) (Ne.symm (hint i)), Int.lt_floor_add_one (s i)⟩
        have hev : hp =ᶠ[𝓝 s] g_loc := by
          filter_upwards [hopen.mem_nhds hs_in] with u hu
          have hfl : ∀ i : Fin n, ⌊u i⌋ = ⌊s i⌋ := fun i =>
            Int.floor_eq_iff.mpr ⟨(hu i trivial).1.le, (hu i trivial).2⟩
          simp [hp, g_loc, wrap, hfl]
        exact hg_cont.continuousAt.congr hev.symm
    · have hw : wrap (s + basisVector i) = wrap s := funext fun j => by
        by_cases hj : j = i
        · subst hj; simp only [wrap, Pi.add_apply, basisVector, Pi.single_eq_same,
            Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
        · simp [wrap, basisVector, Pi.single_eq_of_ne hj]
      simp [hp, hw]
  obtain ⟨hc1p, hp1p⟩ := hwrap_mk f₁₀ hc₁
  obtain ⟨hc2p, hp2p⟩ := hwrap_mk f₂₀ hc₂
  obtain ⟨F₁, F₂, hF₁_sm, hF₂_sm, _, _, hF₁_imm, hF₂_imm, hF_eq, hF_cl⟩ :=
    htorus _ _ ε hc1p hc2p hp1p hp2p hε
  have hF₁_cd : ContDiff ℝ ∞ F₁ := smoothMap_rn_iff.mp hF₁_sm
  have hF₂_cd : ContDiff ℝ ∞ F₂ := smoothMap_rn_iff.mp hF₂_sm
  let aff : R n → R n := fun x i => (x i + 2 * M) / (4 * M)
  have haff_cd : ContDiff ℝ ∞ aff :=
    contDiff_pi.mpr fun i => ((coordProj i).contDiff.add contDiff_const).div_const (4 * M)
  have haff_fd (x : R n) : HasFDerivAt aff (scaleCLM n (1 / (4 * M))) x := by
    have hpi : HasFDerivAt aff (ContinuousLinearMap.pi fun i : Fin n => (1 / (4 * M)) • coordProj i) x :=
      hasFDerivAt_pi.mpr fun i => by
        have h2 := (((coordProj i).hasFDerivAt (x := x)).add_const (2 * M)).const_mul (1 / (4 * M))
        have hfn : (fun y : R n => (1 / (4 * M)) * ((coordProj i) y + 2 * M)) = fun y => aff y i :=
          funext fun y => by simp [aff, coordProj]; ring
        rwa [hfn] at h2
    have hL : (ContinuousLinearMap.pi fun i : Fin n => (1 / (4 * M)) • coordProj i) =
        scaleCLM n (1 / (4 * M)) := by ext v i; simp [scaleCLM, coordProj]
    rwa [hL] at hpi
  have hcomp_fd (F : R n → R q) (hF : ContDiff ℝ ∞ F) (x v : R n) :
      fderiv ℝ (fun y => F (aff y)) x v = (1 / (4 * M)) • fderiv ℝ F (aff x) v := by
    have hcomp := ((hF.differentiable (by simp) (aff x)).hasFDerivAt).comp x (haff_fd x)
    change fderiv ℝ (F ∘ aff) x v = _; rw [hcomp.fderiv]; simp [scaleCLM]
  refine ⟨fun x => F₁ (aff x), fun x => F₂ (aff x),
    smoothMap_rn_iff.mpr (hF₁_cd.comp haff_cd), smoothMap_rn_iff.mpr (hF₂_cd.comp haff_cd),
    ⟨smoothMap_rn_iff.mpr (hF₁_cd.comp haff_cd), fun c x _ => by
      rw [chart_rn_eq_refl c]
      have hinj : Function.Injective (fderiv ℝ F₁ (aff x)) := by
        simpa [localMap, reflChart] using hF₁_imm.2 (reflChart n) (aff x) trivial
      refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
      change fderiv ℝ (fun y => F₁ (aff y)) x v = 0 at hv
      rw [hcomp_fd F₁ hF₁_cd x v] at hv
      exact (injective_iff_map_eq_zero _).mp hinj v ((smul_eq_zero.mp hv).resolve_left (one_div_ne_zero (by linarith)))⟩,
    ⟨smoothMap_rn_iff.mpr (hF₂_cd.comp haff_cd), fun c x _ => by
      rw [chart_rn_eq_refl c]
      have hinj : Function.Injective (fderiv ℝ F₂ (aff x)) := by
        simpa [localMap, reflChart] using hF₂_imm.2 (reflChart n) (aff x) trivial
      refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
      change fderiv ℝ (fun y => F₂ (aff y)) x v = 0 at hv
      rw [hcomp_fd F₂ hF₂_cd x v] at hv
      exact (injective_iff_map_eq_zero _).mp hinj v ((smul_eq_zero.mp hv).resolve_left (one_div_ne_zero (by linarith)))⟩,
    ?_, ?_⟩
  · intro c x _
    rw [chart_rn_eq_refl c]
    have hFeq : phi F₁ (aff x) = phi F₂ (aff x) := hF_eq (reflChart n) (x := aff x) trivial
    funext i j
    change (∑ r : Fin q, fderiv ℝ (fun y => F₁ (aff y)) x (basisVector i) r *
        fderiv ℝ (fun y => F₁ (aff y)) x (basisVector j) r) =
      ∑ r : Fin q, fderiv ℝ (fun y => F₂ (aff y)) x (basisVector i) r *
        fderiv ℝ (fun y => F₂ (aff y)) x (basisVector j) r
    simp_rw [hcomp_fd F₁ hF₁_cd x, hcomp_fd F₂ hF₂_cd x, Pi.smul_apply, smul_eq_mul]
    have hpull (F : R n → R q) :
        ∑ r : Fin q, ((1 / (4 * M)) * fderiv ℝ F (aff x) (basisVector i) r) *
          ((1 / (4 * M)) * fderiv ℝ F (aff x) (basisVector j) r) =
        (1 / (4 * M)) ^ 2 * phi F (aff x) i j := by
      change _ = (1 / (4 * M)) ^ 2 * ∑ r : Fin q, fderiv ℝ F (aff x) (basisVector i) r *
        fderiv ℝ F (aff x) (basisVector j) r
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull F₁, hpull F₂, hFeq]
  · intro x hx
    have hxM : ‖x‖ ≤ M := hKM x hx
    have hfl (i : Fin n) : ⌊aff x i⌋ = 0 := by
      have hxi : |x i| ≤ M := (by simpa using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans hxM
      exact Int.floor_eq_iff.mpr
        ⟨by simpa using div_nonneg (by linarith [(abs_le.mp hxi).1]) (by linarith : 0 ≤ 4 * M),
         by simpa using (div_lt_one (by linarith : 0 < 4 * M)).mpr (by linarith [(abs_le.mp hxi).2])⟩
    have hwx : wrap (aff x) = x := funext fun i => by
      simp only [wrap, hfl i, Int.cast_zero, sub_zero, aff]; field_simp [hM_pos.ne']; ring
    have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (by simpa [χ, mem_closedBall_zero_iff] using hxM)
    simpa [hwx, hχ1] using hF_cl (aff x)

end Gromov.EqualMetrics.PseudoPeriodic
end
