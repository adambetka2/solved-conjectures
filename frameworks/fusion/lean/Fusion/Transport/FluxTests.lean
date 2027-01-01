module

public import Fusion.Transport.Radial

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open CellTest

variable {S : Cell} {K : Coefficients S} {F : Flux S} {u v : Test}

theorem trace_integrable {r : ℝ} (P : FiniteMeasure (Segment r)) {f : ℝ → ℝ}
    (hf : Continuous f) :
    Integrable (fun y : Segment r => f y) (P : Measure (Segment r)) :=
  (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem trace_add {r : ℝ} (P : FiniteMeasure (Segment r)) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    trace P (fun t => f t + g t) = trace P f + trace P g :=
  integral_add (trace_integrable P hf) (trace_integrable P hg)

theorem trace_scale {r : ℝ} (P : FiniteMeasure (Segment r)) (c : ℝ) (f : ℝ → ℝ) :
    trace P (fun t => c * f t) = c * trace P f :=
  integral_const_mul _ _

theorem trace_mono {r : ℝ} (P : FiniteMeasure (Segment r)) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ t, |t| ≤ r → f t ≤ g t) :
    trace P f ≤ trace P g :=
  integral_mono (trace_integrable P hf) (trace_integrable P hg)
    fun t => h t (abs_le.mpr t.property)

namespace Flux

def net (F : Flux S) (u : Test) : ℝ := F.output u - input S u

structure Tests (F : Flux S) (u : Test) (op : Rect S → ℝ) : Prop where
  cont : Continuous u
  int : Integrable op (F.heat : Measure (Rect S))
  law : F.net u = ∫ z, op z ∂(F.heat : Measure (Rect S))

theorem output_add (F : Flux S) (hu : Continuous u) (hv : Continuous v) :
    F.output (u + v) = F.output u + F.output v := by
  have hx (x : ℝ) : Continuous fun y : ℝ => (x,y) := continuous_const.prodMk continuous_id
  have hy (y : ℝ) : Continuous fun x : ℝ => (x,y) := continuous_id.prodMk continuous_const
  have he (P : FiniteMeasure (Segment S.Q)) (x : ℝ) :
      trace P (fun y => (u + v) (x,y)) = trace P (fun y => u (x,y)) + trace P (fun y => v (x,y)) :=
    trace_add P (hu.comp (hx x)) (hv.comp (hx x))
  have hd (P : FiniteMeasure (Segment S.R)) (y : ℝ) :
      trace P (fun x => (u + v) (x,y)) = trace P (fun x => u (x,y)) + trace P (fun x => v (x,y)) :=
    trace_add P (hu.comp (hy y)) (hv.comp (hy y))
  simp only [output, he, hd]
  ring

theorem output_scale (F : Flux S) (c : ℝ) (u : Test) : F.output (c • u) = c * F.output u := by
  simp only [output, Pi.smul_apply, smul_eq_mul, trace_scale]
  ring

theorem output_compare (F : Flux S) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x y, |x| ≤ S.R → |y| ≤ S.Q → u (x,y) ≤ v (x,y)) :
    F.output u ≤ F.output v := by
  have hx (x : ℝ) : Continuous fun y : ℝ => (x,y) := continuous_const.prodMk continuous_id
  have hy (y : ℝ) : Continuous fun x : ℝ => (x,y) := continuous_id.prodMk continuous_const
  have hr := abs_of_pos S.span
  have hq := abs_of_pos S.depth
  exact add_le_add (add_le_add (add_le_add
    (trace_mono F.plus (hu.comp (hx _)) (hv.comp (hx _)) (fun y => h _ y hr.le))
    (trace_mono F.minus (hu.comp (hx _)) (hv.comp (hx _)) (fun y => h _ y (by rw [abs_neg, hr]))))
    (trace_mono F.high (hu.comp (hy _)) (hv.comp (hy _)) (fun x h' => h x _ h' hq.le)))
    (trace_mono F.low (hu.comp (hy _)) (hv.comp (hy _)) (fun x h' => h x _ h' (by rw [abs_neg,hq])))

theorem output_const (hs : F.steady K) (c : ℝ) : F.output (fun _ => c) = c := by
  simp only [output, trace_const]
  have hb := congrArg (· * c) (balance hs)
  unfold total escape at hb
  linarith only [hb]

theorem net_add (F : Flux S) (hu : Continuous u) (hv : Continuous v) :
    F.net (u + v) = F.net u + F.net v := by
  have hc := continuous_id.prodMk S.source_continuous
  have he : input S (u + v) = input S u + input S v := S.incident_add (hu.comp hc) (hv.comp hc)
  rw [net, output_add F hu hv, he, net, net]
  ring

theorem net_scale (F : Flux S) (c : ℝ) (u : Test) : F.net (c • u) = c * F.net u := by
  simp only [net, output_scale, input, Pi.smul_apply, smul_eq_mul, Cell.incident_scale, mul_sub]

variable {m n : Rect S → ℝ}

theorem Tests.add (h : F.Tests u m) (k : F.Tests v n) : F.Tests (u+v) (m+n) := by
  refine ⟨h.cont.add k.cont, h.int.add k.int, ?_⟩
  rw [net_add F h.cont k.cont, h.law, k.law]
  exact (integral_add h.int k.int).symm

theorem Tests.scale (h : F.Tests u m) (c : ℝ) : F.Tests (c • u) (c • m) := by
  refine ⟨continuous_const.mul h.cont, h.int.const_mul c, ?_⟩
  rw [net_scale, h.law]
  exact (integral_const_mul c m).symm

theorem Tests.multiply {f g : ℝ → ℝ} (hs : F.steady K)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    F.Tests (tensor f g) (K.operate f g) := by
  obtain ⟨hi, h⟩ := hs f g hf hg
  refine ⟨(tensor_smooth hf hg).continuous, hi, ?_⟩
  rw [net, output_tensor, h]
  exact add_sub_cancel_left _ _

theorem net_sub (F : Flux S) (hu : Continuous u) (hv : Continuous v) :
    F.net (u - v) = F.net u - F.net v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, F.net_add hu (show Continuous ((-1 : ℝ) • v) from continuous_const.mul hv),
    net_scale, neg_one_mul, sub_eq_add_neg]

theorem net_small (hs : F.steady K) (hu : Continuous u) {ε : ℝ}
    (h : ∀ z : Rect S, |u (point z)| ≤ ε) : |F.net u| ≤ 2 * ε := by
  have he (x y : ℝ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) : -ε ≤ u (x,y) ∧ u (x,y) ≤ ε :=
    abs_le.mp (h (⟨x, abs_le.mp hx⟩, ⟨y, abs_le.mp hy⟩))
  have hl := F.output_compare (continuous_const (y := -ε)) hu fun x y hx hy => (he x y hx hy).1
  have hr := F.output_compare hu (continuous_const (y := ε)) fun x y hx hy => (he x y hx hy).2
  rw [output_const hs] at hl hr
  have hc : Continuous (fun x => u (x,S.sourceY x)) :=
    hu.comp (continuous_id.prodMk S.source_continuous)
  have he' (x : ℝ) (hx : |x - S.d| ≤ S.w + S.b) := he x _ (S.in_cell hx).1 (S.in_cell hx).2
  have hi := S.incident_floor hc fun x hx => (he' x hx).1
  have hj := S.incident_compare hc (continuous_const (y := ε)) fun x hx => (he' x hx).2
  rw [Cell.incident_const] at hj
  rw [net, input, abs_le]
  constructor <;> linarith

theorem Tests.close (hs : F.steady K) (hu : Continuous u)
    (hi : Integrable m (F.heat : Measure (Rect S)))
    (B : ℝ) {k : Rect S → ℝ} (hk : Integrable k (F.heat : Measure (Rect S)))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ v n, F.Tests v n ∧
      ∀ z, |u (point z) - v (point z)| ≤ ε * B ∧ |m z - n z| ≤ ε * k z) :
    F.Tests u m := by
  refine ⟨hu, hi, ?_⟩
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨ε, hε, he⟩ := exists_pos_mul_lt hp (2 * B + ∫ z, k z ∂(F.heat : Measure (Rect S)))
  obtain ⟨w, d, hw, hwd⟩ := ha ε hε
  have hb := net_small hs (hu.sub hw.cont) (ε := ε * B) (fun z => (hwd z).1)
  rw [net_sub F hu hw.cont, hw.law] at hb
  have hd : |∫ z, m z - d z ∂(F.heat : Measure (Rect S))| ≤
      ∫ z, ε * k z ∂(F.heat : Measure (Rect S)) := by
    refine abs_integral_le_integral_abs.trans
      (integral_mono (hi.sub hw.int).abs (hk.const_mul ε) ?_)
    exact fun z => (hwd z).2
  rw [integral_sub hi hw.int, integral_const_mul] at hd
  have ht := abs_sub_le (F.net u) (∫ z, d z ∂(F.heat : Measure (Rect S)))
    (∫ z, m z ∂(F.heat : Measure (Rect S)))
  rw [abs_sub_comm (∫ z, d z ∂(F.heat : Measure (Rect S)))] at ht
  linarith only [ht, hd, he, hb]

end Flux

end Fusion.Transport
