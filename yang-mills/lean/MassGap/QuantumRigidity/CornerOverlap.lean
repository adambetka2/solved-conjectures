module

public import MassGap.QuantumRigidity.BlockStates

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.VolumeGap YMMassGap.QuantumRigidity.SU2ElectricPacket
open scoped Classical

namespace YMMassGap.VacuumBlock

variable {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]

def turn (e : EdgeRect a b c) (d : Fin 3) (hd : d ≠ e.2) : Pairs (EdgeRect a b c) 1 where
  first _ := e
  second _ := (stepVertexRect e.1 e.2,d)
  inj₁ := Function.injective_of_subsingleton _
  inj₂ := Function.injective_of_subsingleton _
  sep _ _ h := hd (congrArg Prod.snd h).symm

private theorem root (u : SU2) : ∃ v : SU2, v * v = u := by
  by_cases h : 0 < 1 + u.1 0
  · let r := √(2 * (1 + u.1 0))
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have rr : r^2 = 2 * (1 + u.1 0) := Real.sq_sqrt (by positivity)
    let v : SU2 := ⟨![(1+u.1 0)/r,u.1 1/r,u.1 2/r,u.1 3/r], by
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
      field_simp
      linarith only [rr,u.2]⟩
    refine ⟨v,Subtype.ext ?_⟩
    funext i
    change SU2.qmul v.1 v.1 i = _
    fin_cases i <;> simp [SU2.qmul,v] <;> field_simp <;>
      linarith only [rr,u.2,congrArg (fun z : ℝ => z * u.1 0) rr,
        congrArg (fun z : ℝ => z * u.1 1) rr,congrArg (fun z : ℝ => z * u.1 2) rr,
        congrArg (fun z : ℝ => z * u.1 3) rr]
  · have h₀ : u.1 0 = -1 := by
      have q := (abs_le.mp (SU2.abs_normTrace_le_one u)).1
      unfold SU2.normTrace at q
      linarith
    have d := u.2
    rw [h₀] at d
    have h₁ : u.1 1 = 0 := by nlinarith [sq_nonneg (u.1 2),sq_nonneg (u.1 3)]
    have h₂ : u.1 2 = 0 := by nlinarith [sq_nonneg (u.1 3)]
    have h₃ : u.1 3 = 0 := by nlinarith
    let v : SU2 := ⟨![0,1,0,0],by simp⟩
    refine ⟨v,Subtype.ext ?_⟩
    funext i
    change SU2.qmul v.1 v.1 i = _
    fin_cases i <;> simp [SU2.qmul,v,h₀,h₁,h₂,h₃]

private theorem split_pure (v : SU2) :
    ∃ p q : SU2, p.1 0 = 0 ∧ q.1 0 = 0 ∧ p*q = v := by
  suffices ∃ p : SU2, p.1 0 = 0 ∧ SU2.inner v p = 0 by
    obtain ⟨p,hp,h⟩ := this
    refine ⟨p,p⁻¹*v,hp,?_,mul_inv_cancel_left _ _⟩
    change SU2.normTrace (p⁻¹*v) = 0
    rw [SU2.normTrace_mul_comm,SU2.normTrace_mul_inv,h]
  by_cases h : 0 < v.1 1 ^ 2 + v.1 2 ^ 2
  · let r := √(v.1 1 ^ 2 + v.1 2 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr h
    have rr : r^2 = v.1 1 ^ 2 + v.1 2 ^ 2 := Real.sq_sqrt h.le
    let p : SU2 := ⟨![0,v.1 2/r,-v.1 1/r,0],by
      simp
      field_simp
      linarith⟩
    refine ⟨p,rfl,?_⟩
    simp [p,SU2.inner]
    ring
  · have he : v.1 1 = 0 := by nlinarith [sq_nonneg (v.1 2)]
    exact ⟨⟨![0,1,0,0],by simp⟩,rfl,by simp [SU2.inner, he]⟩

private theorem inv_pure (p : SU2) (hp : p.1 0 = 0) : p⁻¹ = SU2.negOne * p := by
  apply Subtype.ext
  funext i
  rw [SU2.negOne_mul_coord]
  change SU2.qconj p.1 i = _
  fin_cases i <;> simp [SU2.qconj,hp]

private theorem pure_commutator (u : SU2) :
    ∃ p q : SU2, p.1 0 = 0 ∧ q.1 0 = 0 ∧ p*q*p⁻¹*q⁻¹ = u := by
  obtain ⟨v,hv⟩ := root u
  obtain ⟨p,q,hp,hq,e⟩ := split_pure v
  refine ⟨p,q,hp,hq,?_⟩
  have e' : p⁻¹*q⁻¹ = p*q := by
    rw [inv_pure p hp,inv_pure q hq,SU2.negOne_mul_comm p,← mul_assoc,
      mul_assoc p SU2.negOne, SU2.negOne_mul_negOne,mul_one]
  rw [mul_assoc (p*q), e', e,hv]

private theorem ratio_eq {X U : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {ν : Measure U} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    {K : X → X → ℝ} {Ω ψ : X → ℝ} {l : ℝ} {R : U → X → X} {w : U → ℝ}
    (H : Ground μ K Ω l) (S : Sampling μ ν R w) (hp : Continuous ψ)
    (hz : variance μ ν R w Ω ψ ≤ 0) (x : X) (p : U) (h : 0 < w p) :
    ψ (R p x) / Ω (R p x) =
      avg ν R w (fun z => Ω z * ψ z) x / avg ν R w (fun z => Ω z ^ 2) x := by
  let L := lost ν R w Ω ψ
  let t (z : X) := avg ν R w (fun y => Ω y * ψ y) z / avg ν R w (fun y => Ω y ^ 2) z
  have hl : Continuous L :=
    (S.cont_avg (hp.pow 2)).sub (((S.cont_avg (H.vac.mul hp)).pow 2).div
      (S.cont_avg (H.vac.pow 2)) fun z => (mass_pos H S z).ne')
  let B (z : X) (r : U) := w r * (ψ (R r z) - Ω (R r z) * t z)^2
  have he (z : X) : (∫ r, B z r ∂ν) = L z := by
    have d := least_squares H S hp z (t z)
    unfold t at d
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at d
    exact d
  have hn (z : X) (r : U) : 0 ≤ B z r :=
    mul_nonneg (S.nonneg r) (sq_nonneg _)
  have nn (z : X) : 0 ≤ L z := (integral_nonneg (μ := ν) (hn z)).trans_eq (he z)
  have hzero : L x ≤ 0 := by
    by_contra! h₁
    exact (not_lt.mpr hz) (cp_pos (μ := μ) hl nn h₁)
  have hv : Continuous (fun r => R r x) := S.rot.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (B x) := S.weight.mul (((hp.comp hv).sub
    ((H.vac.comp hv).mul continuous_const)).pow 2)
  have h₁ : B x p ≤ 0 := by
    by_contra! hh
    exact (not_lt.mpr ((he x).le.trans hzero)) (cp_pos (μ := ν) hc (hn x) hh)
  have h₃ : (ψ (R p x) - Ω (R p x) * t x)^2 ≤ 0 := nonpos_of_mul_nonpos_right h₁ h
  have h₄ := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h₃ (sq_nonneg _)))
  exact (div_eq_iff (H.pos _).ne').mpr (h₄.trans (mul_comm _ _))

private theorem vanishing (P : Pairs (EdgeRect a b c) 1) (β : ℝ) (m : ℕ)
    {ψ : SpaceRect a b c → ℝ} (hp : Continuous ψ) (hz : loss P m β ψ ≤ 0)
    (u : SU2) (hu : 0 ≤ u.1 0) (x : SpaceRect a b c) :
    ψ (rotate P (fun _ => u) x) / wilsonVacFn a b c β (rotate P (fun _ => u) x) =
      ψ x / wilsonVacFn a b c β x := by
  have hν : (piHaar (Fin 1)).IsOpenPosMeasure := by unfold piHaar; infer_instance
  have h (p : SU2) (h : 0 ≤ p.1 0) : 0 < weight m (fun _ : Fin 1 => p) := by
    have hh := packetMoment_pos (2*m)
    simp only [weight, Fin.prod_univ_one,packet]
    positivity
  have eq := ratio_eq (ground a b c β) (rotate_sampling P m) hp hz x
  have r : rotate P (fun _ => 1) x = x := by
    funext j
    simp [rotate,shift]
  have e := (eq _ (h u hu)).trans (eq _ (h 1 zero_le_one)).symm
  rw [r] at e
  exact e

private theorem moves (e : EdgeRect a b c) (d : Fin 3) (hd : d ≠ e.2)
    (u : SU2) (x : SpaceRect a b c) (j : EdgeRect a b c) :
    rotate (turn e d hd) (fun _ => u) x j =
      (if (stepVertexRect e.1 e.2,d) = j then u else 1)⁻¹ *
        x j * (if e = j then u else 1) := by
  have e₁ (f : Fin 1 → EdgeRect a b c) :
      shift f (fun _ => u) j = if f 0 = j then u else 1 := by
    by_cases h : f 0 = j
    · rw [shift, dite_eq_left (show ∃ i, f i = j from ⟨0,h⟩), ite_eq_left h]
    · have h' : ¬∃ i, f i = j := by simpa [Fin.exists_fin_one] using h
      rw [shift,dite_eq_right h', ite_eq_right h]
  rw [rotate,e₁,e₁]
  rfl

private theorem can_change {f : SpaceRect a b c → ℝ}
    (h : ∀ (e : EdgeRect a b c) (d : Fin 3) (hd : d ≠ e.2) (u : SU2), u.1 0 = 0 →
      ∀ x, f (rotate (turn e d hd) (fun _ => u) x) = f x)
    (x : SpaceRect a b c) (e : EdgeRect a b c) (y : SU2) :
    f (Function.update x e y) = f x := by
  have hh (i : Fin 3) : ∃ d r : Fin 3, d ≠ i ∧ r ≠ i ∧ d ≠ r := by decide +revert
  obtain ⟨d,r,hd,hr,ne⟩ := hh e.2
  obtain ⟨p,q,hp,hq,eq⟩ := pure_commutator ((x e)⁻¹ * y)
  let A (p : SU2) := rotate (turn e d hd) (fun _ => p)
  let B (q : SU2) := rotate (turn e r hr) (fun _ => q)
  let t := stepVertexRect e.1 e.2
  have de : (t,d) ≠ e := fun g => hd (congrArg Prod.snd g)
  have re : (t,r) ≠ e := fun g => hr (congrArg Prod.snd g)
  have dr : (t,d) ≠ (t,r) := fun g => ne (congrArg Prod.snd g)
  have hf : B q⁻¹ (A p⁻¹ (B q (A p x))) = Function.update x e y := by
    funext j
    unfold B A
    simp only [moves, show stepVertexRect e.1 e.2 = t from rfl]
    by_cases hj : e = j
    · subst j
      simp only [ite_eq_right de,ite_eq_right re, ite_true,inv_one,one_mul,Function.update_self]
      rw [← mul_inv_cancel_left (x e) y, ← eq]
      group
    rw [Function.update_of_ne (Ne.symm hj)]
    by_cases hjd : (t,d) = j
    · subst j
      simp [hj,dr.symm]
    · by_cases hjr : (t,r) = j
      · subst j
        simp [hj,hjd]
      · simp [hj,hjd,hjr]
  rw [← hf]
  unfold A B
  rw [h e r hr q⁻¹ (show (q⁻¹).1 0 = 0 from hq),
    h e d hd p⁻¹ (show (p⁻¹).1 0 = 0 from hp), h e r hr q hq,h e d hd p hp]

theorem overlap (β : ℝ) (m : ℕ) {ψ : SpaceRect a b c → ℝ} (hp : Continuous ψ)
    (hne : toLpCont (μ := spaceHaar a b c) ψ hp ≠ 0)
    (orth : inner ℝ (wilsonVac a b c β) (toLpCont ψ hp) = 0) :
    ∃ (e : EdgeRect a b c) (d : Fin 3) (hd : d ≠ e.2), 0 < loss (turn e d hd) m β ψ := by
  by_contra! hz
  let Ω := wilsonVacFn a b c β
  let f (x : SpaceRect a b c) := ψ x / Ω x
  have inv (e : EdgeRect a b c) (d : Fin 3) (hd : d ≠ e.2) (u : SU2) (hu : u.1 0 = 0)
      (x : SpaceRect a b c) : f (rotate (turn e d hd) (fun _ => u) x) = f x :=
    vanishing _ β m hp (hz e d hd) u hu.ge x
  have same (s : Finset (EdgeRect a b c)) (x y : SpaceRect a b c)
      (eq : ∀ i, i ∉ s → x i = y i) : f x = f y := by
    induction s using Finset.induction_on generalizing x with
    | empty => rw [show x = y from funext fun i => eq i (by simp)]
    | @insert e s _ ih =>
      rw [← can_change inv x e (y e)]
      refine ih _ fun i hi => ?_
      by_cases h : i = e
      · subst i
        simp
      · rw [Function.update_of_ne h,eq i (by simp [h,hi])]
  let t := f (fun _ => 1)
  have he (x : SpaceRect a b c) : ψ x = t * Ω x :=
    (div_eq_iff (wilsonVacFn_pos a b c β x).ne').mp
      (same Finset.univ x (fun _ => 1) (by simp))
  have vv : toLpCont (μ := spaceHaar a b c) ψ hp = t • wilsonVac a b c β := by
    rw [wilsonVac,← toLpCont_smul]
    exact toLpCont_congr _ _ he
  rw [vv,real_inner_smul_right,real_inner_self_eq_norm_sq,wilsonVac_norm,one_pow,mul_one] at orth
  exact hne (by rw [vv,orth,zero_smul])

end YMMassGap.VacuumBlock
