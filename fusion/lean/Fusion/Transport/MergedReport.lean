module

public import Fusion.Transport.FastRange
public import Fusion.Geometry.ChannelPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Set Classical Geometry

variable {S : Cell} {F G : Flux S} {k θ β e ω β' e' ω' Ω Θ K d : ℝ} {E : Set ℝ}

theorem uniform_cuts (R Q Θ Ω K m₀ w₀ ε : ℝ) (hr : 0 < R) (hq : 0 < Q)
    (ht : 0 ≤ Θ) (ho : 0 ≤ Ω) (hK : 0 < K) (hm : 0 < m₀) (hw : 0 < w₀) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (S : Cell) (F G : Flux S) (k θ e β ω e' β' ω' : ℝ),
      S.R = R → S.Q = Q → S.a ≤ K → Island.admissible S k θ → θ ≤ Θ →
      m₀ ≤ S.m → S.m ≤ 1 → w₀ ≤ S.w →
      F.turns k θ e β ω Ω → G.turns k θ e' β' ω' Ω → B ≤ β → B ≤ β' →
      ∀ E : Set ℝ, MeasurableSet E → OrdConnected E → |F.onLabels E-G.onLabels E| ≤ ε := by
  obtain ⟨C,hc,h⟩ := fast_range R Q Θ Ω K hr hq ht ho hK
  let q := max 1 (√(1/m₀))
  have hl : 1 ≤ q := le_max_left _ _
  have hp := zero_lt_one.trans_le hl
  have hh : 1 ≤ m₀*q^2 := by
    have hu := pow_le_pow_left₀ (sqrt_nonneg (1/m₀)) (show √(1/m₀) ≤ q from le_max_right _ _) 2
    rw [sq_sqrt (by positivity)] at hu
    exact (div_le_iff₀' hm).mp hu
  let u := ε/(768*q)
  have hu : 0 < u := by unfold u; positivity
  let r := min (R*Q) ((w₀*u)^2)
  have hd : 0 < r := by unfold r; positivity
  have h₁ : r ≤ R*Q := min_le_left _ _
  have h₂ : √r ≤ w₀*u := (sqrt_le_left (by positivity)).mpr (min_le_right _ _)
  refine ⟨C/r^2,by positivity,?_⟩
  intro S F G k θ e β ω e' β' ω' hs hs' ha hk hc' h₃ h₄ h₅ hf hg hb hb' E he' ho'
  have ht' := (h S F G k θ r e β ω e' β' ω' hs hs' ha hk hc' hd h₁ hf hg
    ((div_le_iff₀ (by positivity)).mp hb) ((div_le_iff₀ (by positivity)).mp hb') E he' ho').1
  refine (ht' (hm.trans_le h₃) h₄ q u hl
    (hh.trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))) hu
    (Or.inl (h₂.trans (mul_le_mul_of_nonneg_right h₅ hu.le)))).trans_eq ?_
  unfold u
  field_simp

theorem Flux.on_channel (F : Flux S) (J : Detector) (i : J.Channel) :
    F.onLabels (J.index ⁻¹' {i}) = F.idealBins J i := by
  unfold onLabels idealBins
  congr 1
  funext z
  simp

theorem Flux.counts_partition (J : Detector) {v : Flow S} (hs : F.movingSteady k θ v) :
    (∀ i, 0 ≤ F.idealBins J i) ∧ (∑ i, F.idealBins J i) = 1 := by
  have h {r : ℝ} (P : FiniteMeasure (Segment r)) {f : ℝ → ℝ} (hf : Continuous f) :
      (∑ i, trace P (fun z => if J.index (f z) = i then 1 else 0)) = load P := by
    have hi (i : J.Channel) (_ : i ∈ Finset.univ) :
        Integrable (fun z : Segment r => if J.index (f z) = i then (1:ℝ) else 0)
          (P : Measure (Segment r)) := by
      exact (J.bin_integral P (t := fun z : Segment r => f z)
        (hf.comp continuous_subtypeVal).measurable (fun j => if j = i then 1 else 0)).1
    unfold trace
    rw [← integral_finsetSum _ hi]
    simp [load]
  constructor
  · intro i
    unfold idealBins output
    repeat' first | apply add_nonneg | apply trace_nonneg
    all_goals intro t; dsimp only; split <;> norm_num
  simp only [idealBins,output,Finset.sum_add_distrib]
  rw [h F.plus (f := fun z => S.R*z) (continuous_const.mul continuous_id),
    h F.minus (f := fun z => -S.R*z) (continuous_const.mul continuous_id),
    h F.high (f := fun z => z*S.Q) (continuous_id.mul continuous_const),
    h F.low (f := fun z => z*(-S.Q)) (continuous_id.mul continuous_const)]
  simpa only [total,escape,← add_assoc] using F.moving_total hs

theorem common_report : CommonReportTarget := by
  intro S k θ Ω J ha hm hu hw ho _ he
  let N := (J.n:ℝ)+1
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨B,hb,h⟩ := uniform_cuts S.R S.Q θ Ω S.a S.m S.w (J.ε/N) S.span S.depth ha.2.2.1
    ho S.layer hm hw (div_pos he hn)
  have he' : |(1:ℝ)| = 1 := abs_one
  obtain ⟨F,hF⟩ := (fast_flow S k θ 1 B 0 ha he' hb.le).2.2
  obtain ⟨hl,hh⟩ := Flux.counts_partition J hF
  refine ⟨B,hb,F.idealBins J,hl,hh,?_⟩
  intro e β ω hp hb' hw' G hG
  have hf : F.turns k θ 1 B 0 Ω := ⟨he',hb.le,by rwa [abs_zero],hF⟩
  have hg : G.turns k θ e β ω Ω := ⟨hp,hb.le.trans hb',hw',hG⟩
  have hc := h S F G k θ 1 B 0 e β ω rfl rfl le_rfl ha le_rfl le_rfl hu le_rfl hf hg le_rfl hb'
  have hd (i : J.Channel) : |F.idealBins J i-G.idealBins J i| ≤ J.ε/N := by
    rw [← Flux.on_channel,← Flux.on_channel]
    exact hc _ ((measurableSet_singleton i).preimage J.index_measurable)
      (ordConnected_singleton.preimage_mono J.index_mono)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  change N*(J.ε/N) = J.ε
  field_simp

end Fusion.Transport
