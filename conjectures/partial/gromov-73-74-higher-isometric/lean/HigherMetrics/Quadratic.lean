module

public import HigherMetrics.Statement
public import HigherOrderPDE.Engine.JetEstimates
public import HigherOrderPDE.Engine.GeneralizedNash

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Gromov.Targets Gromov.Nash Filter Set Topology
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherMetrics

section DTupleTools

variable {n d k j : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma dTuple_zero (I : Fin 0 → Fin n) (f : R n → F) (x : R n) :
    dTuple I f x = f x := by
  simp [dTuple, iteratedFDeriv_zero_apply]

lemma dTuple_succ {f : R n → F} {x : R n} (hf : Reg f x) (I : Fin (d + 1) → Fin n) :
    dTuple I f x = dTuple (Fin.init I) (d1 (I (Fin.last d)) f) x := by
  unfold dTuple
  rw [iteratedFDeriv_succ_apply_right]
  have hcomp := (evalAxis n F (I (Fin.last d))).iteratedFDeriv_comp_left hf.deriv.atPt
    (i := d) (by simp)
  have hev := congrArg (fun M => M (fun k => basisVector (Fin.init I k))) hcomp
  exact hev.symm

lemma dTuple_succ_ev {f : R n → F} {x : R n} (hf : Reg f x) (I : Fin (d + 1) → Fin n) :
    dTuple I f =ᶠ[𝓝 x] dTuple (Fin.init I) (d1 (I (Fin.last d)) f) := by
  filter_upwards [eventually_eventually_nhds.mpr hf] with y hy
  exact dTuple_succ hy I

lemma reg_dTuple {f : R n → F} {x : R n} (hf : Reg f x) (I : Fin d → Fin n) :
    Reg (dTuple I f) x := by
  induction d generalizing f with
  | zero =>
    have heq : dTuple I f = f := funext fun y => dTuple_zero I f y
    rwa [heq]
  | succ d ih =>
    have hev := dTuple_succ_ev hf I
    have hreg := ih (reg_d1 hf (I (Fin.last d))) (Fin.init I)
    filter_upwards [eventually_eventuallyEq_nhds.mpr hev, hreg] with y hy hry
    exact hry.congr_of_eventuallyEq hy

lemma growth_dTuple {f : R n → F} {x : R n} {B t : ℝ} (hf : Reg f x)
    (h : Growth (k + d) j f x B t) (I : Fin d → Fin n) :
    Growth k j (dTuple I f) x B t := by
  induction d generalizing f k with
  | zero =>
    have heq : dTuple I f = f := funext fun y => dTuple_zero I f y
    rw [heq]
    simpa using h
  | succ d ih =>
    have h1 : Growth ((k + d) + 1) j f x B t := by
      simpa only [add_assoc] using h
    have hd1 : Growth (k + d) j (d1 (I (Fin.last d)) f) x B t :=
      growth_d1 hf h1 (I (Fin.last d))
    have hprev := ih (reg_d1 hf (I (Fin.last d))) hd1 (Fin.init I)
    have hev := dTuple_succ_ev hf I
    intro a ha
    rw [hev.iteratedFDeriv ℝ a |>.eq_of_nhds]
    exact hprev a ha

lemma control_dTuple {f : R n → F} {x : R n} {B : ℝ} (hf : Reg f x)
    (h : Control (k + d) f x B) (I : Fin d → Fin n) :
    Control k (dTuple I f) x B :=
  (growth_dTuple hf (h.growth (j := 0) le_rfl) I).low

lemma dTuple_congr {f g : R n → F} {x : R n} (h : f =ᶠ[𝓝 x] g) (I : Fin d → Fin n) :
    dTuple I f x = dTuple I g x := by
  unfold dTuple
  rw [(h.iteratedFDeriv ℝ d).eq_of_nhds]

lemma dTuple_add {f g : R n → F} {x : R n} (hf : Reg f x) (hg : Reg g x) (I : Fin d → Fin n) :
    dTuple I (f + g) x = dTuple I f x + dTuple I g x := by
  induction d generalizing f g with
  | zero =>
    simp [dTuple_zero]
  | succ d ih =>
    rw [dTuple_succ (hf.add hg) I, dTuple_succ hf I, dTuple_succ hg I]
    have h1 : d1 (I (Fin.last d)) (f + g) =ᶠ[𝓝 x] d1 (I (Fin.last d)) f + d1 (I (Fin.last d)) g :=
      d1_add_ev hf hg (I (Fin.last d))
    rw [dTuple_congr h1 (Fin.init I)]
    exact ih (reg_d1 hf _) (reg_d1 hg _) (Fin.init I)

lemma dTuple_sub {f g : R n → F} {x : R n} (hf : Reg f x) (hg : Reg g x) (I : Fin d → Fin n) :
    dTuple I (f - g) x = dTuple I f x - dTuple I g x := by
  induction d generalizing f g with
  | zero =>
    simp [dTuple_zero]
  | succ d ih =>
    rw [dTuple_succ (hf.sub hg) I, dTuple_succ hf I, dTuple_succ hg I]
    have h1 : d1 (I (Fin.last d)) (f - g) =ᶠ[𝓝 x] d1 (I (Fin.last d)) f - d1 (I (Fin.last d)) g :=
      d1_sub_ev hf hg (I (Fin.last d))
    rw [dTuple_congr h1 (Fin.init I)]
    exact ih (reg_d1 hf _) (reg_d1 hg _) (Fin.init I)

lemma tendsto_dTuple {u : ℕ → R n → F} {u_lim : R n → F} {x : R n} (I : Fin d → Fin n)
    (h : Tendsto (fun i => iteratedFDeriv ℝ d (u i) x) atTop (𝓝 (iteratedFDeriv ℝ d u_lim x))) :
    Tendsto (fun i => dTuple I (u i) x) atTop (𝓝 (dTuple I u_lim x)) := by
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin d => R n) F →L[ℝ] F :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => R n) F (fun k => basisVector (I k))
  exact ev.continuous.continuousAt.tendsto.comp h

end DTupleTools

section QuadraticAndOp

variable {n q m k j : ℕ}

lemma psiM_exact_quadratic_at {f u : R n → R q} {x : R n} (hf : Reg f x) (hu : Reg u x) :
    PsiM m (f + u) x = PsiM m f x + linPsiM m f u x + PsiM m u x := by
  funext s
  simp only [PsiM, linPsiM, Pi.add_apply]
  have hadd (σ : Equiv.Perm (Fin (2 * (s.1.1 + 1)))) (r : Fin q) :
      dTuple (leftHalf s.2 σ) (f + u) x r * dTuple (rightHalf s.2 σ) (f + u) x r =
      dTuple (leftHalf s.2 σ) f x r * dTuple (rightHalf s.2 σ) f x r +
      (dTuple (leftHalf s.2 σ) f x r * dTuple (rightHalf s.2 σ) u x r +
       dTuple (leftHalf s.2 σ) u x r * dTuple (rightHalf s.2 σ) f x r) +
      dTuple (leftHalf s.2 σ) u x r * dTuple (rightHalf s.2 σ) u x r := by
    rw [dTuple_add hf hu (leftHalf s.2 σ), dTuple_add hf hu (rightHalf s.2 σ)]
    simp only [Pi.add_apply]
    ring
  simp_rw [hadd, Finset.sum_add_distrib]
  ring

theorem psiM_exact_quadratic : TargetPsiMQuadratic := by
  intro n q m f u hf hu
  funext x
  exact psiM_exact_quadratic_at (Reg.of_global hf) (Reg.of_global hu)

lemma psiM_congr {X Y : R n → R q} {x : R n} (h : X =ᶠ[𝓝 x] Y) :
    PsiM m X x = PsiM m Y x := by
  funext s
  simp only [PsiM]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun r _ => ?_
  rw [dTuple_congr h (leftHalf s.2 σ), dTuple_congr h (rightHalf s.2 σ)]

lemma linPsiM_sub_right {X V Y : R n → R q} {x : R n}
    (hV : Reg V x) (hY : Reg Y x) :
    linPsiM m X (V - Y) x = linPsiM m X V x - linPsiM m X Y x := by
  funext s
  simp only [linPsiM, Pi.sub_apply]
  have hsub (σ : Equiv.Perm (Fin (2 * (s.1.1 + 1)))) (r : Fin q) :
      dTuple (leftHalf s.2 σ) X x r * dTuple (rightHalf s.2 σ) (V - Y) x r +
      dTuple (leftHalf s.2 σ) (V - Y) x r * dTuple (rightHalf s.2 σ) X x r =
      (dTuple (leftHalf s.2 σ) X x r * dTuple (rightHalf s.2 σ) V x r +
       dTuple (leftHalf s.2 σ) V x r * dTuple (rightHalf s.2 σ) X x r) -
      (dTuple (leftHalf s.2 σ) X x r * dTuple (rightHalf s.2 σ) Y x r +
       dTuple (leftHalf s.2 σ) Y x r * dTuple (rightHalf s.2 σ) X x r) := by
    rw [dTuple_sub hV hY (leftHalf s.2 σ), dTuple_sub hV hY (rightHalf s.2 σ)]
    simp only [Pi.sub_apply]
    ring
  simp_rw [hsub, Finset.sum_sub_distrib]
  ring

lemma reg_psiM {X : R n → R q} {x : R n} (hX : Reg X x) : Reg (PsiM m X) x :=
  reg_pi fun s => reg_const_smul_fun _ <|
    reg_finset_sum Finset.univ fun σ _ =>
      reg_finset_sum Finset.univ fun r _ =>
        reg_mul_real (reg_coord (reg_dTuple hX (leftHalf s.2 σ)) r)
          (reg_coord (reg_dTuple hX (rightHalf s.2 σ)) r)

lemma reg_linPsiM {X V : R n → R q} {x : R n} (hX : Reg X x) (hV : Reg V x) :
    Reg (linPsiM m X V) x :=
  reg_pi fun s => reg_const_smul_fun _ <|
    reg_finset_sum Finset.univ fun σ _ =>
      reg_finset_sum Finset.univ fun r _ =>
        (reg_mul_real (reg_coord (reg_dTuple hX (leftHalf s.2 σ)) r)
          (reg_coord (reg_dTuple hV (rightHalf s.2 σ)) r)).add
        (reg_mul_real (reg_coord (reg_dTuple hV (leftHalf s.2 σ)) r)
          (reg_coord (reg_dTuple hX (rightHalf s.2 σ)) r))

lemma growth_psiM {X : R n → R q} {x : R n} {B t : ℝ} (hX : Reg X x) (ht : 1 ≤ t)
    (hB : Growth (k + m) j X x B t) :
    Growth k j (PsiM m X) x ((q : ℝ) * (2 ^ (k + j) * B * B)) t := by
  have hB0 : 0 ≤ B := hB.low.nonneg
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  let M : ℝ := (q : ℝ) * (2 ^ (k + j) * B * B)
  have hM0 : 0 ≤ M := by positivity
  refine growth_pi (reg_psiM hX) hM0 ht0 fun s => ?_
  have hd_le : s.1.1 + 1 ≤ m := s.1.isLt
  have hBd : Growth (k + (s.1.1 + 1)) j X x B t :=
    hB.mono ht (by omega) (by omega) le_rfl
  have hterm (σ : Equiv.Perm (Fin (2 * (s.1.1 + 1)))) :
      Growth k j (fun y => ∑ r : Fin q,
        dTuple (leftHalf s.2 σ) X y r * dTuple (rightHalf s.2 σ) X y r) x M t := by
    have hs := growth_finset_sum (B := 2 ^ (k + j) * B * B) (Finset.univ : Finset (Fin q))
      (fun r _ => reg_mul_real (reg_coord (reg_dTuple hX (leftHalf s.2 σ)) r)
        (reg_coord (reg_dTuple hX (rightHalf s.2 σ)) r))
      (by positivity) ht0
      (fun r _ => growth_mul_real
        (reg_coord (reg_dTuple hX (leftHalf s.2 σ)) r)
        (reg_coord (reg_dTuple hX (rightHalf s.2 σ)) r)
        (growth_coord (reg_dTuple hX (leftHalf s.2 σ)) (growth_dTuple hX hBd (leftHalf s.2 σ)) r)
        (growth_coord (reg_dTuple hX (rightHalf s.2 σ)) (growth_dTuple hX hBd (rightHalf s.2 σ)) r) ht)
    simpa [M, Finset.card_fin] using hs
  have hsum := growth_finset_sum (B := M) (Finset.univ : Finset (Equiv.Perm (Fin (2 * (s.1.1 + 1)))))
    (fun σ _ => reg_finset_sum Finset.univ fun r _ =>
      reg_mul_real (reg_coord (reg_dTuple hX (leftHalf s.2 σ)) r)
        (reg_coord (reg_dTuple hX (rightHalf s.2 σ)) r))
    hM0 ht0 (fun σ _ => hterm σ)
  have hsc := growth_const_smul_fun ((Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹)
    (reg_finset_sum Finset.univ fun σ _ => reg_finset_sum Finset.univ fun r _ =>
      reg_mul_real (reg_coord (reg_dTuple hX (leftHalf s.2 σ)) r)
        (reg_coord (reg_dTuple hX (rightHalf s.2 σ)) r))
    hsum
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin (2 * (s.1.1 + 1))))).card : ℝ) =
      (Nat.factorial (2 * (s.1.1 + 1)) : ℝ) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * (s.1.1 + 1)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcoef : |(Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹| *
      (((Finset.univ : Finset (Equiv.Perm (Fin (2 * (s.1.1 + 1))))).card : ℝ) * M) = M := by
    rw [abs_of_pos (inv_pos.mpr hfac_pos), hcard, ← mul_assoc,
      inv_mul_cancel₀ hfac_pos.ne', one_mul]
  rw [hcoef] at hsc
  exact hsc

lemma control_psiM {X : R n → R q} {x : R n} {B : ℝ} (hX : Reg X x)
    (hB : Control (k + m) X x B) :
    Control k (PsiM m X) x ((q : ℝ) * (2 ^ k * B * B)) := by
  have hg := growth_psiM (m := m) (k := k) (j := 0) hX le_rfl (hB.growth (j := 0) le_rfl)
  simpa using hg.low

lemma control_linPsiM {X W : R n → R q} {x : R n} {B D : ℝ}
    (hX : Reg X x) (hW : Reg W x)
    (hB : Control (k + m) X x B) (hD : Control (k + m) W x D) :
    Control k (linPsiM m X W) x ((q : ℝ) * (2 * (2 ^ k * B * D))) := by
  have hB0 : 0 ≤ B := hB.nonneg
  have hD0 : 0 ≤ D := hD.nonneg
  let M : ℝ := (q : ℝ) * (2 * (2 ^ k * B * D))
  have hM0 : 0 ≤ M := by positivity
  refine control_pi (reg_linPsiM hX hW) hM0 fun s => ?_
  have hd_le : s.1.1 + 1 ≤ m := s.1.isLt
  have hBd : Control (k + (s.1.1 + 1)) X x B := hB.mono (by omega) le_rfl
  have hDd : Control (k + (s.1.1 + 1)) W x D := hD.mono (by omega) le_rfl
  have hterm (σ : Equiv.Perm (Fin (2 * (s.1.1 + 1)))) :
      Control k (fun y => ∑ r : Fin q,
        (dTuple (leftHalf s.2 σ) X y r * dTuple (rightHalf s.2 σ) W y r +
         dTuple (leftHalf s.2 σ) W y r * dTuple (rightHalf s.2 σ) X y r)) x M := by
    have hs := control_finset_sum (B := 2 * (2 ^ k * B * D)) (Finset.univ : Finset (Fin q))
      (fun r _ =>
        (reg_mul_real (reg_coord (reg_dTuple hX (leftHalf s.2 σ)) r)
          (reg_coord (reg_dTuple hW (rightHalf s.2 σ)) r)).add
        (reg_mul_real (reg_coord (reg_dTuple hW (leftHalf s.2 σ)) r)
          (reg_coord (reg_dTuple hX (rightHalf s.2 σ)) r)))
      (by positivity)
      (fun r _ => by
        have h1 := control_mul_real
          (reg_coord (reg_dTuple hX (leftHalf s.2 σ)) r)
          (reg_coord (reg_dTuple hW (rightHalf s.2 σ)) r)
          (control_coord (reg_dTuple hX (leftHalf s.2 σ)) (control_dTuple hX hBd (leftHalf s.2 σ)) r)
          (control_coord (reg_dTuple hW (rightHalf s.2 σ)) (control_dTuple hW hDd (rightHalf s.2 σ)) r)
        have h2 := control_mul_real
          (reg_coord (reg_dTuple hW (leftHalf s.2 σ)) r)
          (reg_coord (reg_dTuple hX (rightHalf s.2 σ)) r)
          (control_coord (reg_dTuple hW (leftHalf s.2 σ)) (control_dTuple hW hDd (leftHalf s.2 σ)) r)
          (control_coord (reg_dTuple hX (rightHalf s.2 σ)) (control_dTuple hX hBd (rightHalf s.2 σ)) r)
        have h2' : Control k (fun y => dTuple (leftHalf s.2 σ) W y r * dTuple (rightHalf s.2 σ) X y r)
            x (2 ^ k * B * D) := by
          convert h2 using 1; ring
        have hadd := h1.add h2'
          (reg_mul_real (reg_coord (reg_dTuple hX (leftHalf s.2 σ)) r)
            (reg_coord (reg_dTuple hW (rightHalf s.2 σ)) r)).atPt
          (reg_mul_real (reg_coord (reg_dTuple hW (leftHalf s.2 σ)) r)
            (reg_coord (reg_dTuple hX (rightHalf s.2 σ)) r)).atPt
        exact hadd.mono le_rfl (by linarith))
    simpa [M, Finset.card_fin] using hs
  have hsum := control_finset_sum (B := M) (Finset.univ : Finset (Equiv.Perm (Fin (2 * (s.1.1 + 1)))))
    (fun σ _ => reg_finset_sum Finset.univ fun r _ =>
      (reg_mul_real (reg_coord (reg_dTuple hX (leftHalf s.2 σ)) r)
        (reg_coord (reg_dTuple hW (rightHalf s.2 σ)) r)).add
      (reg_mul_real (reg_coord (reg_dTuple hW (leftHalf s.2 σ)) r)
        (reg_coord (reg_dTuple hX (rightHalf s.2 σ)) r)))
    hM0 (fun σ _ => hterm σ)
  have hsc := control_const_smul_fun ((Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹)
    (reg_finset_sum Finset.univ fun σ _ => reg_finset_sum Finset.univ fun r _ =>
      (reg_mul_real (reg_coord (reg_dTuple hX (leftHalf s.2 σ)) r)
        (reg_coord (reg_dTuple hW (rightHalf s.2 σ)) r)).add
      (reg_mul_real (reg_coord (reg_dTuple hW (leftHalf s.2 σ)) r)
        (reg_coord (reg_dTuple hX (rightHalf s.2 σ)) r)))
    hsum
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin (2 * (s.1.1 + 1))))).card : ℝ) =
      (Nat.factorial (2 * (s.1.1 + 1)) : ℝ) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * (s.1.1 + 1)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcoef : |(Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹| *
      (((Finset.univ : Finset (Equiv.Perm (Fin (2 * (s.1.1 + 1))))).card : ℝ) * M) = M := by
    rw [abs_of_pos (inv_pos.mpr hfac_pos), hcard, ← mul_assoc,
      inv_mul_cancel₀ hfac_pos.ne', one_mul]
  rw [hcoef] at hsc
  exact hsc

def psiMOp (m n q : ℕ) : NonlinearOp n q m (TargetM n m) where
  phi := PsiM m
  variation := linPsiM m
  Valid _ := True
  valid_sub _ _ := trivial
  valid_add _ _ := trivial
  valid_phi _ := trivial
  reg_phi hX := reg_psiM hX
  local_phi h := psiM_congr h
  growth_phi k j B hB := by
    refine ⟨(q : ℝ) * (2 ^ (k + j) * B * B), by positivity, fun hX ht hG => ?_⟩
    exact growth_psiM hX ht hG
  step_bound k B hB := by
    let M : ℝ := (q : ℝ) * (2 * (2 ^ k * B) + 2 ^ k)
    refine ⟨M, by positivity, ?_⟩
    intro X Y V h x C D hX hY hV hvar hBX hCY _ hDVY
    have heq : h - PsiM m (X + Y) =ᶠ[𝓝 x] linPsiM m X (V - Y) - PsiM m Y := by
      filter_upwards [hvar, eventually_eventually_nhds.mpr hX,
        eventually_eventually_nhds.mpr hY, eventually_eventually_nhds.mpr hV]
        with z hz hXz hYz hVz
      have hquad := psiM_exact_quadratic_at (m := m) hXz hYz
      have hsub := linPsiM_sub_right (m := m) (X := X) hVz hYz
      change h z - PsiM m (X + Y) z = linPsiM m X (V - Y) z - PsiM m Y z
      have hz' : linPsiM m X V z = h z - PsiM m X z := hz
      rw [hquad, hsub]
      funext s
      have hzs := congrFun hz' s
      simp only [Pi.add_apply, Pi.sub_apply] at hzs ⊢
      linarith
    have h1 := control_linPsiM hX (hV.sub hY) hBX hDVY
    have h2 := control_psiM hY hCY
    have hdiff := h1.sub h2 (reg_linPsiM hX (hV.sub hY)).atPt (reg_psiM hY).atPt
    have hle : (q : ℝ) * (2 * (2 ^ k * B * D)) + (q : ℝ) * (2 ^ k * C * C) ≤ M * (D + C ^ 2) := by
      have hD0 : 0 ≤ D := hDVY.nonneg
      have hC0 : 0 ≤ C := hCY.nonneg
      have hgap : M * (D + C ^ 2) - ((q : ℝ) * (2 * (2 ^ k * B * D)) + (q : ℝ) * (2 ^ k * C * C)) =
          (q : ℝ) * 2 ^ k * (2 * B * C ^ 2 + D) := by
        dsimp only [M]
        ring
      have hnn : 0 ≤ (q : ℝ) * 2 ^ k * (2 * B * C ^ 2 + D) := by positivity
      linarith
    intro a ha
    rw [(heq.iteratedFDeriv ℝ a).eq_of_nhds]
    exact (hdiff a ha).trans hle
  limit_phi {X u u_lim x} hX hu hulim htend := by
    rw [tendsto_pi_nhds]
    intro s
    have hd_le : s.1.1 + 1 ≤ m := s.1.isLt
    have hdt (I : Fin (s.1.1 + 1) → Fin n) (r : Fin q) :
        Tendsto (fun i => dTuple I (X + u i) x r) atTop (𝓝 (dTuple I (X + u_lim) x r)) := by
      have h1 : (fun i => dTuple I (X + u i) x r) =
          fun i => dTuple I X x r + dTuple I (u i) x r := by
        funext i
        rw [dTuple_add hX (Reg.of_global (hu i)) I]
        rfl
      have h2 : dTuple I (X + u_lim) x r = dTuple I X x r + dTuple I u_lim x r := by
        rw [dTuple_add hX (Reg.of_global hulim) I]
        rfl
      rw [h1, h2]
      exact tendsto_const_nhds.add ((continuous_apply r).continuousAt.tendsto.comp
        (tendsto_dTuple I (htend (s.1.1 + 1) hd_le)))
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun r _ => ?_)
    exact (hdt (leftHalf s.2 σ) r).mul (hdt (rightHalf s.2 σ) r)

end QuadraticAndOp

end HigherMetrics
end
