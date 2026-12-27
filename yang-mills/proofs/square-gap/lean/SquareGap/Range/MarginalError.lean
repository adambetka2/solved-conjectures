module

public import SquareGap.Range.QuarticError
public import SquareGap.Range.CurvatureGrid
public import SquareGap.FieldTable

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

namespace Results.YMSquareBound.Range
namespace Direction

variable {b r l n H α θ : ℝ} {h : Fin 4 → Fin 4 → ℝ} {k : Fin 4}
  {ι : Fin 2 ↪ Fin 4}

def width (b r : ℝ) : ℝ := averageCurve (r^2+b^2) ((r-b)^2) * (b*r)^2

lemma width_nn (b r : ℝ) : 0 ≤ width b r := by
  have := upperCurve_pos (sq_nonneg (r-b))
  have := upperCurve_pos (show 0 ≤ r^2+b^2 by positivity)
  unfold width averageCurve
  positivity

lemma fitted {B l : ℚ} (h : ∀ i, Grid.localCurve B l i)
    (hb : 0 ≤ b) (hbB : b ≤ B) (hB : (B : ℝ) ≤ 1) (hl : 0 ≤ (l : ℝ))
    (hr : 0 ≤ r) (hR : r ≤ 13/4) :
    QuadraticBounds b r ((l : ℝ) * width b r) (width b r) := by
  refine ⟨hb,by linarith,mul_nonneg hl (width_nn b r),width_nn b r,?_,le_rfl⟩
  unfold width
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Grid.curve_bound h hb hbB hB hl hr hR) (sq_nonneg _)

lemma first_fit (hb : 0 ≤ b) (hbB : b ≤ 13/20) (hr : 0 ≤ r) (hR : r ≤ 13/4) :
    QuadraticBounds b r (77/100 * width b r) (width b r) ∧
    width b r ≤ 1/100 ∧ drop b r ≤ 2/5 := by
  refine ⟨?_,?_,?_⟩
  · have f := fitted Grid.local_first hb (by push_cast; exact hbB) (by norm_num) (by norm_num) hr hR
    push_cast at f
    exact f
  · refine (peak_product hb hbB (by norm_num) hr hR (by norm_num)).trans ?_
    norm_num [peakCurve, averageCurve, upperCurve, max_def]
  · exact (drop_max hb hr hbB hR).trans (by norm_num [highMean])

lemma second_fit (hb : 0 ≤ b) (hbB : b ≤ 2/5) (hr : 0 ≤ r) (hR : r ≤ 13/4) :
    QuadraticBounds b r (21/25 * width b r) (width b r) ∧
    width b r ≤ 1/250 ∧ drop b r ≤ 1/4 := by
  refine ⟨?_,?_,?_⟩
  · have f := fitted Grid.local_second hb (by push_cast; exact hbB) (by norm_num) (by norm_num) hr hR
    push_cast at f
    exact f
  · refine (peak_product hb hbB (by norm_num) hr hR (by norm_num)).trans ?_
    norm_num [peakCurve, averageCurve, upperCurve, max_def]
  · exact (drop_max hb hr hbB hR).trans (by norm_num [highMean])

lemma fibre_estimate (V : Fin 4 → SU2) (T : Fun (Fin 2)) (c : ℝ)
    (ht : 0 ≤ θ) (ht' : θ ≤ 2/5) (hs : ∀ i, size h i ≤ 13/4)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (hH : 0 ≤ H) (hH' : H ≤ 1/100)
    (hn : (101/100 : ℝ)^2 * ((5/16 + margin l) + 1/4 * (5/24)) ≤ n^2)
    (approx : ∀ v, let W := Function.extend ι v V
      let z := SU2.normTrace (square W)
      2 * (l*H)*z^2 ≤ squareAction θ h W + c - T v ∧
      squareAction θ h W + c - T v ≤ 2*H*z^2) :
    Small (fibre (squareAction θ h) ι V) T (c-3/4*H) (n*H) := by
  intro i w
  let S := fibre (squareAction θ h) ι V
  let U := Function.extend ι w V
  let m := staple (ι i) U
  let A := h (ι i) + θ • m.1
  have e : √(qnormSq A) ≤ 73/20 := by
    calc qnorm A ≤ qnorm (h (ι i)) + qnorm (θ • m.1) := qnorm_add_le _ _
      _ = size h (ι i) + θ := by rw [qnorm_smul,qnorm_su2,mul_one,abs_of_nonneg ht]; rfl
      _ ≤ _ := by linarith [hs (ι i)]
  let f := fun u => T (Function.update w i u) - S (Function.update w i u) - (c-3/4*H)
  have cf : Continuous f := ((continuous_slice T i w).sub (continuous_slice S i w)).sub continuous_const
  have lin := links_fibre (square_links ht h) ι V
  change singleLinkCond S i _ w ≤ _
  rw [cond_eq (S := ⟨S, S.continuous⟩) lin]
  refine square_mean m f cf e hl hl1 hH hH' hn ?_
  intro u
  have p := approx (Function.update w i u)
  dsimp only at p
  have a : SU2.normTrace (square (Function.extend ι (Function.update w i u) V)) = qdot u.1 m.1 := by
    rw [← extend_update, square_staple]
  rw [a] at p
  change 2 * (l*H) * qdot u.1 m.1 ^ 2 ≤ S (Function.update w i u) + c - T (Function.update w i u) ∧
    S (Function.update w i u) + c - T (Function.update w i u) ≤ _ at p
  unfold f
  constructor <;> linarith only [p.1,p.2]

lemma mono {S : Fun (Fin 2)} {t : ℝ} (h : Linked S r) (hr : 0 ≤ r) (ht : r ≤ t) :
    Linked S t := by
  intro f g
  obtain ⟨_,_,p,q,_⟩ := centered S f g
  refine (h f g).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr ht 2) ?_)
  rw [← p,← q]
  exact mul_nonneg ((heatBath S).nonneg _) ((heatBath S).nonneg _)

lemma reach_le (s : Fin 2 → ℝ) (hs : ∀ i, 0 ≤ s i) (h : 0 ≤ θ) : reach θ s ≤ θ/4 := by
  have p := mul_le_mul (root_half (hs 0)) (root_half (hs 1)) (root_pos _).le (by norm_num)
  unfold reach
  linarith only [mul_le_mul_of_nonneg_left p h]

theorem pair_of_fit (V : Fin 4 → SU2)
    (p : QuadraticBounds b (size h k) (l*H) H)
    (hθ : drop b (size h k) ≤ 2/5) (hs : ∀ i, size h i ≤ 13/4) (hk : ∀ i, ι i ≠ k)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (hH' : H ≤ 1/100)
    (hn : (101/100 : ℝ)^2 * ((5/16 + margin l) + 1/4 * (5/24)) ≤ n^2)
    (hn0 : 0 ≤ n) (hn1 : n * H < 1)
    (hα : n * (1 + drop b (size h k)/4 + n * H) ≤ α * (1 - n*H))
    (s : Fin 2 → ℝ) (hz : ∀ i, 0 ≤ s i)
    (strong : ∀ i, s i = 0 ∨ s i + drop b (size h k) ≤ size h (ι i)) :
    Linked (fibre (marg (squareAction b h) k) ι V)
      (reach (drop b (size h k)) s + α*H) := by
  let θ := drop b (size h k)
  let r := reach θ s
  have θ0 : 0 ≤ θ := drop_nonneg p.coupling (Real.sqrt_nonneg _)
  have r0 := reach_nonneg θ0 s
  have rl := reach_le s hz θ0
  have rt : r < 1 := by unfold r; unfold θ at rl; linarith
  obtain ⟨x,c,base⟩ := p.integral
  have link := linked_square θ0 hz rt ι strong (Function.update V k x)
  have sm := fibre_estimate (ι := ι) (Function.update V k x) (fibre (marg (squareAction b h) k) ι V)
    c θ0 hθ hs hl hl1 p.high hH' hn (fun v => by
      have h := base (Function.extend ι v V)
      dsimp only at h
      rw [extend_off hk] at h
      exact h)
  have t := mul_nonneg hn0 p.high
  refine mono (sm.link link r0 t hn1) (by have := sub_pos.mpr hn1; positivity) ?_
  rw [div_le_iff₀ (sub_pos.mpr hn1)]
  have g : n * (1 + r + n*H) ≤ α * (1-n*H) := by
    exact (mul_le_mul_of_nonneg_left (by linarith only [rl]) hn0).trans hα
  change (r + n*H + (n*H)^2) ≤ (r + α*H) * _
  linarith only [mul_le_mul_of_nonneg_right g p.high]

theorem pair_error : PairError := by
  intro b h k ι V hb hB hs hk
  obtain ⟨p,hH,ht⟩ := first_fit (r := size h k) hb hB (Real.sqrt_nonneg _) (hs k)
  exact pair_of_fit (n := 67/100) (H := width b (size h k)) V p ht hs hk (by norm_num) (by norm_num) hH
    (by norm_num [margin]) (by norm_num) (by linarith) (by linarith)

theorem second_error (k : Fin 4) (ι : Fin 2 ↪ Fin 4) (V : Fin 4 → SU2)
    (hb : 0 ≤ b) (hB : b ≤ 2/5) (hs : ∀ i, size h i ≤ 13/4) (hk : ∀ i, ι i ≠ k)
    (s : Fin 2 → ℝ) (hz : ∀ i, 0 ≤ s i)
    (strong : ∀ i, s i = 0 ∨ s i + drop b (size h k) ≤ size h (ι i)) :
    Linked (fibre (marg (squareAction b h) k) ι V)
      (reach (drop b (size h k)) s + 7/10 * width b (size h k)) := by
  obtain ⟨p,hH,ht⟩ := second_fit (r := size h k) hb hB (Real.sqrt_nonneg _) (hs k)
  exact pair_of_fit (n := 13/20) V p (by linarith) hs hk (by norm_num) (by norm_num) (by linarith)
    (by norm_num [margin]) (by norm_num) (by linarith) (by linarith) s hz strong

end Direction

end Results.YMSquareBound.Range
