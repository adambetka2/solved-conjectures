module

public import MassGap.QuantumRigidity.PacketCost

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.VolumeGap
open scoped Classical

namespace YMMassGap.VacuumBlock

structure Pairs (E : Type) (k : ℕ) where
  first : Fin k → E
  second : Fin k → E
  inj₁ : Function.Injective first
  inj₂ : Function.Injective second
  sep : ∀ i j, first i ≠ second j

variable {E : Type} {k : ℕ}

def shift (f : Fin k → E) (u : Fin k → SU2) (e : E) :=
  if h : ∃ i, f i = e then u h.choose else 1

def rotate (P : Pairs E k) (u : Fin k → SU2) (x : E → SU2) (e : E) :=
  (shift P.second u e)⁻¹ * x e * shift P.first u e

private theorem shift_val {f : Fin k → E} (hf : Function.Injective f) (u : Fin k → SU2)
    (i : Fin k) : shift f u (f i) = u i := by
  have h : ∃ j, f j = f i := ⟨i,rfl⟩
  rw [shift, dite_eq_left h, hf h.choose_spec]

theorem path_product (P : Pairs E k) (u : Fin k → SU2) (x : E → SU2) (i : Fin k) :
    rotate P u x (P.first i) * rotate P u x (P.second i) = x (P.first i) * x (P.second i) := by
  have h₁ : shift P.first u (P.second i) = 1 :=
    dite_eq_right (by rintro ⟨j,h⟩; exact P.sep j i h)
  have h₂ : shift P.second u (P.first i) = 1 :=
    dite_eq_right (by rintro ⟨j,h⟩; exact P.sep i j h.symm)
  simp only [rotate,h₁,h₂,shift_val P.inj₁,shift_val P.inj₂]
  group

private theorem shift_cont (f : Fin k → E) (e : E) :
    Continuous (fun u => shift f u e) := by
  by_cases h : ∃ i, f i = e
  · simp only [shift,dite_eq_left h]
    exact continuous_apply _
  · simp only [shift,dite_eq_right h]
    exact continuous_const

theorem rotate_sampling [Fintype E] (P : Pairs E k) (m : ℕ) :
    Sampling (piHaar E) (piHaar (Fin k)) (rotate P) (weight m) where
  rot := continuous_pi fun e =>
    (((shift_cont P.second e).comp continuous_snd).inv.mul
      ((continuous_apply e).comp continuous_fst)).mul ((shift_cont P.first e).comp continuous_snd)
  inv u := measurePreserving_piHaar_mul (fun e => (shift P.second u e)⁻¹) (shift P.first u)
  weight := continuous_weight _
  nonneg _ := Finset.prod_nonneg fun _ _ => sq_nonneg _
  mass := weight_mass _ _

private theorem chord_shift_sum [Fintype E] {f : Fin k → E} (hf : Function.Injective f)
    (u : Fin k → SU2) : ∑ e, chord (shift f u e) = ∑ i, chord (u i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (by
    intro e _ he
    have h : ¬∃ i, f i = e := by simpa using he
    simp [shift,h,chord,SU2.normTrace_one]),Finset.sum_image hf.injOn]
  simp_rw [shift_val hf]

private theorem trace_move (u x : SU2) :
    |SU2.normTrace (u*x) - SU2.normTrace x| ≤ chord u := by
  have a : |SU2.normTrace (u*x) - SU2.normTrace x|^2 ≤ chord u ^ 2 := by
    rw [sq_abs,chord_sq]
    have i : SU2.inner (u*x) x = SU2.normTrace u := by rw [← SU2.normTrace_mul_inv,mul_inv_cancel_right]
    change ((u*x).1 0 - x.1 0)^2 ≤ 2 * (1-SU2.normTrace u)
    unfold SU2.inner at i
    linarith only [i,(u*x).2,x.2, sq_nonneg ((u*x).1 1-x.1 1),
      sq_nonneg ((u*x).1 2-x.1 2),sq_nonneg ((u*x).1 3-x.1 3)]
  exact le_of_sq_le_sq a (Real.sqrt_nonneg _)

private theorem inner_move (v u x y : SU2) :
    |SU2.inner (v⁻¹*x*u) y - SU2.inner x y| ≤ chord v + chord u := by
  simp only [← SU2.normTrace_mul_inv]
  refine (abs_sub_le _ (SU2.normTrace (x*u*y⁻¹)) _).trans (add_le_add ?_ ?_)
  · rw [show v⁻¹*x*u*y⁻¹ = v⁻¹*(x*u*y⁻¹) by group]
    exact trace_move v⁻¹ _
  · rw [mul_assoc, SU2.normTrace_mul_comm x (u*y⁻¹),mul_assoc, SU2.normTrace_mul_comm x y⁻¹]
    exact trace_move u _

private theorem movement [Fintype E] (P : Pairs E k) (u : Fin k → SU2) (x y : E → SU2) :
    |(∑ e, SU2.inner (rotate P u x e) (y e)) - ∑ e, SU2.inner (x e) (y e)| ≤
      2 * ∑ i, chord (u i) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun e _ =>
    inner_move (shift P.second u e) (shift P.first u e) (x e) (y e))).trans_eq ?_
  rw [Finset.sum_add_distrib, chord_shift_sum P.inj₁, chord_shift_sum P.inj₂,two_mul]

variable {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (P : Pairs (EdgeRect a b c) k)

def loss (m : ℕ) (β : ℝ) (ψ : SpaceRect a b c → ℝ) :=
  variance (spaceHaar a b c) (piHaar (Fin k)) (rotate P) (weight m) (wilsonVacFn a b c β) ψ

theorem ground (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    Ground (spaceHaar a b c) (wilsonKernel a b c β) (wilsonVacFn a b c β)
      (wilsonTopEig a b c β) :=
  ⟨continuous_wilsonKernel _ _ _ _,wilsonKernel_pos _ _ _ _,wilsonKernel_symm _ _ _ _,
    continuous_wilsonVacFn _ _ _ _,wilsonVacFn_pos _ _ _ _,wilsonTopEig_pos _ _ _ _,
    wilsonVacFn_eig _ _ _ _⟩

private theorem kernel_ratio {β : ℝ} (hb : 0 ≤ β) (x z : SpaceRect a b c) (D : ℝ)
    (diff : ∀ t : SpaceRect a b c,
      (∑ e, SU2.inner (x e) (t e)) - ∑ e, SU2.inner (z e) (t e) ≤ D) (y : SpaceRect a b c) :
    wilsonKernel a b c β x y ≤
      exp (β * ((spAction x - spAction z)/2 + D)) * wilsonKernel a b c β z y := by
  have h (r : SpaceRect a b c) :
      Integrable (fun g => exp (β * stepAction r y g)) (gaugeHaar a b c) :=
    ci (continuous_const.mul (continuous_stepAction.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).rexp
  unfold wilsonKernel
  rw [← integral_const_mul]
  refine integral_mono (h x) ((h z).const_mul _) fun g => ?_
  dsimp only
  rw [← exp_add,exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hb
  simp only [stepAction,tempAction_eq_sum_inner]
  linarith only [diff (gaugeAct g y)]

theorem row_bound {β : ℝ} (hb : 0 ≤ β) (u : Fin k → SU2) (x y : SpaceRect a b c) :
    wilsonKernel a b c β x y / wilsonVacFn a b c β x ≤
      factor β u * (wilsonKernel a b c β (rotate P u x) y / wilsonVacFn a b c β (rotate P u x)) := by
  let z := rotate P u x
  let D := 2 * ∑ i, chord (u i)
  let A := exp (β * ((spAction x - spAction z)/2 + D))
  let B := exp (β * ((spAction z - spAction x)/2 + D))
  let K := wilsonKernel a b c β
  let Ω := wilsonVacFn a b c β
  have H := ground a b c β
  have p : K x y ≤ A * K z y := kernel_ratio hb x z D
    (fun t => by rw [← neg_sub]; exact (neg_le_abs _).trans (movement P u x t)) y
  have q : ∀ t, K z t ≤ B * K x t := kernel_ratio hb z x D
    (fun t => (le_abs_self _).trans (movement P u x t))
  have v : Ω z ≤ B * Ω x := by
    apply le_of_mul_le_mul_left _ H.top
    rw [mul_left_comm _ B,← H.eig,← H.eig,← integral_const_mul]
    have h (r : SpaceRect a b c) : Integrable (fun t => K r t * Ω t) (spaceHaar a b c) :=
      ci ((H.kernel.comp (continuous_const.prodMk continuous_id)).mul H.vac)
    refine integral_mono (h z) ((h x).const_mul _) fun t => ?_
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (q t) (H.pos t).le
  have e : factor β u = A * B := by
    unfold A B factor D
    rw [← exp_add]
    congr 1
    ring
  change K x y / Ω x ≤ factor β u * (K z y / Ω z)
  rw [e,← mul_div_assoc,div_le_div_iff₀ (H.pos x) (H.pos z)]
  have h := mul_le_mul p v (H.pos z).le (mul_pos (exp_pos _) (H.positive z y)).le
  linarith only [h]

theorem wilson_blocking {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {ψ g : SpaceRect a b c → ℝ}
    (hp : Continuous ψ) (hg : Continuous g) :
    let l := wilsonTopEig a b c β
    let v : LatticeL2 a b c := toLpCont ψ hp
    let z : LatticeL2 a b c := toLpCont g hg
    l * loss P m β ψ ≤ penalty k m β *
      (l * (‖v‖^2 + ‖z‖^2) - 2 * inner ℝ v (wilsonTransferCLM a b c β z)) := by
  have s : Sampling (spaceHaar a b c) (piHaar (Fin k)) (rotate P) (weight m) := rotate_sampling P m
  have H := comparison (ground a b c β) s (continuous_factor β) (fun u => (exp_pos _).le)
    (row_bound P hβ) hp hg
  dsimp only
  rw [norm_sq_toLpCont,norm_sq_toLpCont,wilsonTransferCLM,kernelCLM_apply,inner_toLpCont_toLpCont]
  simp_rw [kernelApply_toLpCont]
  exact H

theorem loss_nonneg (m : ℕ) (β : ℝ) {ψ : SpaceRect a b c → ℝ} (hp : Continuous ψ) :
    0 ≤ loss P m β ψ := by
  let Ω := wilsonVacFn a b c β
  let A := avg (piHaar (Fin k)) (rotate P) (weight m)
  have s := rotate_sampling P m
  have H := ground a b c β
  apply integral_nonneg
  intro x
  let t := A (fun z => Ω z * ψ z) x / A (fun z => Ω z ^ 2) x
  have e := least_squares H s hp x t
  unfold t A Ω at e
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at e
  exact e ▸ (integral_nonneg (fun u => mul_nonneg (s.nonneg u) (sq_nonneg _)))

def energy (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) (v : LatticeL2 a b c) :=
  ‖v‖^2 - inner ℝ v (wilsonTransferCLM a b c β v) / wilsonTopEig a b c β

theorem excitation_cost {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {ψ : SpaceRect a b c → ℝ}
    (hp : Continuous ψ) :
    loss P m β ψ ≤ 2 * penalty k m β * energy a b c β (toLpCont ψ hp) := by
  apply le_of_mul_le_mul_left _ (wilsonTopEig_pos a b c β)
  refine (wilson_blocking P hβ m hp hp).trans_eq ?_
  dsimp only [energy]
  field_simp [(wilsonTopEig_pos a b c β).ne']
  ring

theorem contraction {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {ψ : SpaceRect a b c → ℝ}
    (hp : Continuous ψ) :
    let l := wilsonTopEig a b c β
    let v : LatticeL2 a b c := toLpCont ψ hp
    loss P m β ψ ≤ penalty k m β *
      (‖v‖^2 - ‖wilsonTransferCLM a b c β v‖^2 / l^2) := by
  let l := wilsonTopEig a b c β
  let v : LatticeL2 a b c := toLpCont ψ hp
  let T := wilsonTransferCLM a b c β
  let h := kernelApply (wilsonKernel a b c β) (continuous_wilsonKernel a b c β) v
  have ch : Continuous h := continuous_kernelApply _ _ _
  have g : Continuous (fun x => l⁻¹ * h x) := continuous_const.mul ch
  have d := wilson_blocking P hβ m hp g
  dsimp only at d ⊢
  have e : toLpCont (μ := spaceHaar a b c) _ g = l⁻¹ • T v := toLpCont_smul l⁻¹ h ch
  have hl : 0 < l := wilsonTopEig_pos _ _ _ _
  rw [e, ← wilsonTransferCLM_symm, real_inner_smul_right, norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hl)] at d
  change l * loss P m β ψ ≤ penalty k m β *
    (l * (‖v‖^2 + (l⁻¹ * ‖T v‖)^2) - 2 * (l⁻¹ * inner ℝ (T v) (T v))) at d
  rw [real_inner_self_eq_norm_sq] at d
  apply le_of_mul_le_mul_left _ hl
  refine d.trans_eq ?_
  change _ = l * (penalty k m β * (‖v‖^2 - ‖T v‖^2 / l^2))
  field_simp
  ring

theorem packet_cost {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m)
    (cut : (4 * β * k)^2 ≤ (m : ℝ)) {ψ : SpaceRect a b c → ℝ} (hp : Continuous ψ) :
    loss P m β ψ ≤ 8 * exp 1 * energy a b c β (toLpCont ψ hp) := by
  have h := excitation_cost P hβ m hp
  have p := penalty_pos k m hβ
  have nn := nonneg_of_mul_nonneg_right ((loss_nonneg P m β hp).trans h)
    (by positivity : 0 < 2 * penalty k m β)
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [penalty_bound hm cut]) nn)

theorem haar_cost {β : ℝ} (hβ : 0 ≤ β) {ψ : SpaceRect a b c → ℝ} (hp : Continuous ψ) :
    loss P 0 β ψ ≤ 2 * exp (8 * β * k) * energy a b c β (toLpCont ψ hp) := by
  have h := excitation_cost P hβ 0 hp
  have p := penalty_pos k 0 hβ
  have nn := nonneg_of_mul_nonneg_right ((loss_nonneg P 0 β hp).trans h)
    (by positivity : 0 < 2 * penalty k 0 β)
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [penalty_haar k hβ]) nn)

def Discarded (m : ℕ) (β : ℝ) (ψ : SpaceRect a b c → ℝ) :=
  ∀ x, avg (piHaar (Fin k)) (rotate P) (weight m)
    (fun z => wilsonVacFn a b c β z * ψ z) x = 0

theorem discarded_cost {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m)
    (cut : (4 * β * k)^2 ≤ (m : ℝ)) {ψ : SpaceRect a b c → ℝ} (hp : Continuous ψ)
    (hd : Discarded P m β ψ) :
    let v : LatticeL2 a b c := toLpCont ψ hp
    let l := wilsonTopEig a b c β
    inner ℝ (wilsonVac a b c β) v = 0 ∧
    ‖v‖^2 ≤ 8 * exp 1 * energy a b c β v ∧
    ‖v‖^2 ≤ 4 * exp 1 * (‖v‖^2 - ‖wilsonTransferCLM a b c β v‖^2 / l^2) := by
  let v : LatticeL2 a b c := toLpCont ψ hp
  have S := rotate_sampling P m
  have e : loss P m β ψ = ‖v‖^2 := by
    unfold loss variance lost
    unfold Discarded at hd
    simp_rw [hd,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero]
    rw [show ‖v‖^2 = _ from norm_sq_toLpCont ψ hp]
    exact S.total (hp.pow 2)
  dsimp only
  constructor
  · rw [wilsonVac,inner_toLpCont_toLpCont]
    have t := S.total (show Continuous (fun x => wilsonVacFn a b c β x * ψ x) from
      (continuous_wilsonVacFn a b c β).mul hp)
    unfold Discarded at hd
    simp_rw [hd,integral_zero] at t
    exact t.symm
  · have h := contraction P hβ m hp
    dsimp only at h
    rw [e] at h
    have d := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) (penalty_pos k m hβ)
    exact ⟨e.symm.le.trans (packet_cost P hβ hm cut hp),
      h.trans (mul_le_mul_of_nonneg_right (penalty_bound hm cut) d)⟩

end YMMassGap.VacuumBlock
