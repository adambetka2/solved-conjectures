module

public import MassGap.VolumeGap.TransferOperator

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.VolumeGap

namespace YMMassGap.VacuumBlock

variable {X U : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [CompactSpace U]
  [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure U} [IsProbabilityMeasure ν]

structure Ground (μ : Measure X) (K : X → X → ℝ) (Ω : X → ℝ) (l : ℝ) : Prop where
  kernel : Continuous (fun p : X × X => K p.1 p.2)
  positive : ∀ x y, 0 < K x y
  symm : ∀ x y, K x y = K y x
  vac : Continuous Ω
  pos : ∀ x, 0 < Ω x
  top : 0 < l
  eig : ∀ x, (∫ y, K x y * Ω y ∂μ) = l * Ω x

structure Sampling (μ : Measure X) (ν : Measure U) (R : U → X → X)
    (w : U → ℝ) : Prop where
  rot : Continuous (fun p : X × U => R p.2 p.1)
  inv : ∀ u, MeasurePreserving (R u) μ μ
  weight : Continuous w
  nonneg : ∀ u, 0 ≤ w u
  mass : (∫ u, w u ∂ν) = 1

def avg (ν : Measure U) (R : U → X → X) (w : U → ℝ) (f : X → ℝ) (x : X) :=
  ∫ u, w u * f (R u x) ∂ν

def lost (ν : Measure U) (R : U → X → X) (w : U → ℝ) (Ω ψ : X → ℝ) (x : X) :=
  avg ν R w (fun z => ψ z ^ 2) x -
    (avg ν R w (fun z => Ω z * ψ z) x)^2 / avg ν R w (fun z => Ω z ^ 2) x

def variance (μ : Measure X) (ν : Measure U) (R : U → X → X) (w : U → ℝ) (Ω ψ : X → ℝ) :=
  ∫ x, lost ν R w Ω ψ x ∂μ

def price (K : X → X → ℝ) (Ω ψ g : X → ℝ) (x y : X) :=
  (K x y / Ω x) * Ω y * (ψ x - Ω x * (g y / Ω y))^2

variable {R : U → X → X} {w C : U → ℝ} {K : X → X → ℝ} {Ω ψ g : X → ℝ} {l : ℝ}

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [SecondCountableTopology X] [SecondCountableTopology U] in
theorem Sampling.cont_avg (S : Sampling μ ν R w) {f : X → ℝ} (hf : Continuous f) :
    Continuous (avg ν R w f) :=
  cp (f := fun x u => w u * f (R u x)) ((S.weight.comp continuous_snd).mul (hf.comp S.rot))

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [SecondCountableTopology X] [SecondCountableTopology U] in
theorem mass_pos (H : Ground μ K Ω l) (S : Sampling μ ν R w) (x : X) :
    0 < avg ν R w (fun z => Ω z ^ 2) x := by
  have hc : Continuous (fun u => Ω (R u x)) :=
    H.vac.comp (S.rot.comp (continuous_const.prodMk continuous_id))
  have := nonempty_of_isProbabilityMeasure ν
  obtain ⟨u,_,h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hc.pow 2).continuousOn
  have low : (Ω (R u x))^2 ≤ avg ν R w (fun z => Ω z ^ 2) x := by
    calc
      _ = ∫ v, w v * (Ω (R u x))^2 ∂ν := by rw [integral_mul_const,S.mass,one_mul]
      _ ≤ _ := integral_mono (ci (S.weight.mul continuous_const)) (ci (S.weight.mul (hc.pow 2)))
        fun v => mul_le_mul_of_nonneg_left (h (Set.mem_univ v)) (S.nonneg v)
  exact lt_of_lt_of_le (pow_pos (H.pos _) _) low

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [SecondCountableTopology X] [SecondCountableTopology U] in
theorem least_squares (H : Ground μ K Ω l) (S : Sampling μ ν R w) (hp : Continuous ψ)
    (x : X) (t : ℝ) :
    (∫ u, w u * (ψ (R u x) - Ω (R u x) * t)^2 ∂ν) =
      lost ν R w Ω ψ x + avg ν R w (fun z => Ω z ^ 2) x *
        (t - avg ν R w (fun z => Ω z * ψ z) x / avg ν R w (fun z => Ω z ^ 2) x)^2 := by
  have hu : Continuous (fun u => R u x) := S.rot.comp (continuous_const.prodMk continuous_id)
  have f := hp.comp hu
  have o := H.vac.comp hu
  have e (u : U) : w u * (ψ (R u x) - Ω (R u x) * t)^2 =
      w u * ψ (R u x)^2 - 2*t*(w u * (Ω (R u x)*ψ (R u x))) +
        t^2*(w u * Ω (R u x)^2) := by ring
  have i₁ := ci (μ := ν) (S.weight.mul (f.pow 2))
  have i₂ := (ci (μ := ν) (S.weight.mul (o.mul f))).const_mul (2*t)
  have i₃ := (ci (μ := ν) (S.weight.mul (o.pow 2))).const_mul (t^2)
  simp_rw [e]
  erw [integral_add (i₁.sub i₂) i₃,integral_sub i₁ i₂, integral_const_mul, integral_const_mul]
  have h := (mass_pos H S x).ne'
  unfold lost
  unfold avg at h ⊢
  simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
  field_simp
  ring

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [SecondCountableTopology X] [SecondCountableTopology U] in
private theorem cont_lost (H : Ground μ K Ω l) (S : Sampling μ ν R w) (hp : Continuous ψ) :
    Continuous (lost ν R w Ω ψ) :=
  (S.cont_avg (hp.pow 2)).sub (((S.cont_avg (H.vac.mul hp)).pow 2).div
    (S.cont_avg (H.vac.pow 2)) fun x => (mass_pos H S x).ne')

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [SecondCountableTopology X] in
private theorem cont_price (H : Ground μ K Ω l) (hp : Continuous ψ) (hg : Continuous g) :
    Continuous (fun p : X × X => price K Ω ψ g p.1 p.2) :=
  ((H.kernel.div (H.vac.comp continuous_fst) fun _ => (H.pos _).ne').mul
    (H.vac.comp continuous_snd)).mul (((hp.comp continuous_fst).sub
      ((H.vac.comp continuous_fst).mul ((hg.comp continuous_snd).div (H.vac.comp continuous_snd)
        fun _ => (H.pos _).ne'))).pow 2)

private theorem total_price (H : Ground μ K Ω l) (hp : Continuous ψ) (hg : Continuous g) :
    (∫ x, ∫ y, price K Ω ψ g x y ∂μ ∂μ) =
      l * ((∫ x, ψ x ^ 2 ∂μ) + ∫ x, g x ^ 2 ∂μ) -
        2 * ∫ x, ψ x * (∫ y, K x y * g y ∂μ) ∂μ := by
  let A (f : X → ℝ) (x y : X) := (f x ^ 2 / Ω x) * (K x y * Ω y)
  let B (x y : X) := ψ x * (K x y * g y)
  have ac (f : X → ℝ) (hf : Continuous f) :
      Continuous (fun p : X × X => A f p.1 p.2) :=
    (((hf.comp continuous_fst).pow 2).div (H.vac.comp continuous_fst)
      fun p => (H.pos _).ne').mul (H.kernel.mul (H.vac.comp continuous_snd))
  have bc : Continuous (fun p : X × X => B p.1 p.2) :=
    (hp.comp continuous_fst).mul (H.kernel.mul (hg.comp continuous_snd))
  have ae (f : X → ℝ) (x : X) : (∫ y, A f x y ∂μ) = l * f x^2 := by
    unfold A
    rw [integral_const_mul,H.eig]
    field_simp [(H.pos x).ne']
  have be (x : X) : (∫ y, B x y ∂μ) = ψ x * ∫ y, K x y * g y ∂μ :=
    integral_const_mul _ _
  have e (x y : X) : price K Ω ψ g x y = A ψ x y + A g y x - 2 * B x y := by
    unfold price A B
    rw [H.symm y x]
    field_simp [(H.pos x).ne',(H.pos y).ne']
    ring
  have d (x : X) : (∫ y, price K Ω ψ g x y ∂μ) =
      (∫ y, A ψ x y ∂μ) + (∫ y, A g y x ∂μ) - 2 * ∫ y, B x y ∂μ := by
    have h₁ := ci (μ := μ) ((ac ψ hp).comp (continuous_const (y := x) |>.prodMk continuous_id))
    have h₂ := ci (μ := μ) ((ac g hg).comp (continuous_id.prodMk (continuous_const (y := x))))
    have h₃ := ci (μ := μ) (bc.comp ((continuous_const (y := x)).prodMk continuous_id))
    simp_rw [e]
    erw [integral_sub (h₁.add h₂) (h₃.const_mul 2),integral_add h₁ h₂,integral_const_mul]
    rfl
  have h₁ := ci (μ := μ) (cp (μ := μ) (f := A ψ) (ac ψ hp))
  have h₂ := ci (μ := μ) (cp (μ := μ) (f := fun x y => A g y x) ((ac g hg).comp continuous_swap))
  have h₃ := ci (μ := μ) (cp (μ := μ) (f := B) bc)
  simp_rw [d]
  erw [integral_sub (h₁.add h₂) (h₃.const_mul 2),integral_add h₁ h₂,integral_const_mul,
    ← integral_integral_swap (μ := μ) (ν := μ) (f := A g) (ci (ac g hg))]
  simp_rw [ae,be,integral_const_mul]
  ring

theorem comparison (H : Ground μ K Ω l) (S : Sampling μ ν R w)
    (hc : Continuous C) (_hC : ∀ u, 0 ≤ C u)
    (row : ∀ u x y, K x y / Ω x ≤ C u * (K (R u x) y / Ω (R u x)))
    (hp : Continuous ψ) (hg : Continuous g) :
    l * variance μ ν R w Ω ψ ≤
      (∫ u, w u * C u ∂ν) * (l * ((∫ x, ψ x ^ 2 ∂μ) + ∫ x, g x ^ 2 ∂μ) -
        2 * ∫ x, ψ x * (∫ y, K x y * g y ∂μ) ∂μ) := by
  have pr := cont_price H hp hg
  have prx : Continuous (fun x => ∫ y, price K Ω ψ g x y ∂μ) :=
    cp (f := price K Ω ψ g) pr
  let F (x : X) (u : U) := w u * C u * ∫ y, price K Ω ψ g (R u x) y ∂μ
  have cf : Continuous (fun p : X × U => F p.1 p.2) :=
    ((S.weight.mul hc).comp continuous_snd).mul (prx.comp S.rot)
  have bound (x : X) : l * lost ν R w Ω ψ x ≤ ∫ u, F x u ∂ν := by
    let Q (y : X) := K x y / Ω x * Ω y
    have cq : Continuous Q := ((H.kernel.comp (continuous_const.prodMk continuous_id)).div_const _).mul H.vac
    have qpos (y : X) : 0 ≤ Q y := (mul_pos (div_pos (H.positive x y) (H.pos x)) (H.pos y)).le
    have qsum : (∫ y, Q y ∂μ) = l := by
      unfold Q
      simp_rw [div_mul_eq_mul_div]
      rw [integral_div,H.eig,mul_div_cancel_right₀ _ (H.pos x).ne']
    let A (y : X) (u : U) := w u * C u * price K Ω ψ g (R u x) y
    have hu : Continuous (fun u => R u x) := S.rot.comp (continuous_const.prodMk continuous_id)
    have ca : Continuous (fun p : X × U => A p.1 p.2) :=
      ((S.weight.mul hc).comp continuous_snd).mul
        (pr.comp ((hu.comp continuous_snd).prodMk continuous_fst))
    have ea (u : U) : F x u = ∫ y, A y u ∂μ := (integral_const_mul _ _).symm
    simp_rw [ea]
    rw [← integral_integral_swap (μ := μ) (ν := ν) (f := A) (ci ca),← qsum,← integral_mul_const]
    apply integral_mono (ci (cq.mul continuous_const)) (ci (cp (f := A) ca))
    intro y
    let t := g y / Ω y
    have he := least_squares H S hp x t
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans
      (le_add_of_nonneg_right (mul_nonneg (mass_pos H S x).le (sq_nonneg _))) he.symm.le) (qpos y)) ?_
    rw [← integral_const_mul]
    have hb : Continuous (fun u => Q y * (w u * (ψ (R u x) - Ω (R u x) * t)^2)) :=
      continuous_const.mul (S.weight.mul (((hp.comp hu).sub ((H.vac.comp hu).mul continuous_const)).pow 2))
    refine integral_mono (ci hb) (ci (ca.comp (continuous_const.prodMk continuous_id))) ?_
    intro u
    change Q y * (w u * (ψ (R u x) - Ω (R u x) * t)^2) ≤ A y u
    unfold A Q price t
    have h := mul_le_mul_of_nonneg_right (row u x y)
      (mul_nonneg (mul_nonneg (S.nonneg u) (H.pos y).le)
        (sq_nonneg (ψ (R u x) - Ω (R u x) * (g y / Ω y))))
    linarith only [h]
  rw [← total_price H hp hg,variance,← integral_const_mul]
  refine (integral_mono (ci (continuous_const.mul (cont_lost H S hp)))
    (ci (cp (f := F) cf)) bound).trans_eq ?_
  rw [integral_integral_swap (f := F) (ci cf), ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only [F]
  rw [integral_const_mul, subst_integral (S.inv u) prx]

theorem Sampling.total (S : Sampling μ ν R w) {f : X → ℝ} (hf : Continuous f) :
    (∫ x, avg ν R w f x ∂μ) = ∫ x, f x ∂μ := by
  unfold avg
  have hc : Continuous (fun p : X × U => w p.2 * f (R p.2 p.1)) :=
    (S.weight.comp continuous_snd).mul (hf.comp S.rot)
  rw [integral_integral_swap (μ := μ) (ν := ν) (f := fun x u => w u * f (R u x)) (ci hc)]
  have he (u : U) : (∫ x, w u * f (R u x) ∂μ) = w u * ∫ x, f x ∂μ := by
    rw [integral_const_mul, subst_integral (S.inv u) hf]
  simp_rw [he,integral_mul_const,S.mass,one_mul]

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [SecondCountableTopology X]
  [SecondCountableTopology U] in
theorem retained (H : Ground μ K Ω l) (S : Sampling μ ν R w)
    {f : X → ℝ} (hf : ∀ u x, f (R u x) = f x) :
    variance μ ν R w Ω (fun x => Ω x * f x) = 0 := by
  have z (x : X) : lost ν R w Ω (fun y => Ω y * f y) x = 0 := by
    have e (u : U) : w u * (Ω (R u x) * (Ω (R u x) * f (R u x))) =
        w u * Ω (R u x) ^ 2 * f x := by rw [hf]; ring
    have e' (u : U) : w u * (Ω (R u x) * f (R u x)) ^ 2 =
        w u * Ω (R u x) ^ 2 * (f x)^2 := by rw [hf]; ring
    have hn := (mass_pos H S x).ne'
    unfold lost avg
    simp_rw [e, e', integral_mul_const]
    unfold avg at hn
    field_simp
    ring
  unfold variance
  simp_rw [z,integral_zero]

end YMMassGap.VacuumBlock
