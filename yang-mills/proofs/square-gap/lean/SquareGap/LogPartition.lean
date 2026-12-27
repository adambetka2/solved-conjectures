module

public import MassGap.QuantumRigidity.Decimation4D
public import SquareGap.FieldTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology Asymptotics
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.NonabelianRigidity
open Results.YMLiteral4DSU2

namespace Results.YMSquareBound

lemma mean_le {r : ℝ} (hr : 0 < r) : su2Mean r ≤ r * cap r := by
  rw [su2Mean_eq_su2MeanCos]
  refine (su2MeanCos_enclosure hr).2.trans (le_of_eq ?_)
  unfold cap; ring

lemma mean_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ su2Mean r := by
  rw [su2Mean_eq_su2MeanCos]; exact (su2MeanCos_pos hr).le

def bend (s : ℝ) : ℝ := 1 / (2 * (√(9 + s) + 3) * (1 + √(9 + s)) ^ 2)

lemma bend_nonneg (s : ℝ) : 0 ≤ bend s := by unfold bend; positivity

lemma bend_anti {s t : ℝ} (h : s ≤ t) : bend t ≤ bend s := by
  unfold bend
  have := Real.sqrt_le_sqrt (by linarith : 9 + s ≤ 9 + t)
  have h0 := Real.sqrt_nonneg (9 + s)
  gcongr

lemma bend_convex : ConvexOn ℝ (Ici 0) bend := by
  have inv : ∀ c : ℝ, 0 < c → ConvexOn ℝ (Ici 0) fun q : ℝ => (q + c)⁻¹ := fun c hc => by
    have h := (convexOn_zpow (-1)).translate_left c
    refine (h.subset (fun q hq => ?_) (convex_Ici 0)).congr fun q _ => ?_
    · change c + q ∈ Ioi 0; exact add_pos_of_pos_of_nonneg hc hq
    · change (q + c) ^ (-1 : ℤ) = _; exact zpow_neg_one _
  have anti : ∀ c : ℝ, 0 < c → AntitoneOn (fun q : ℝ => (q + c)⁻¹) (Ici 0) := fun c hc x hx y _ hxy =>
    inv_anti₀ (add_pos_of_nonneg_of_pos hx hc) (by linarith)
  have pos : ∀ c : ℝ, 0 < c → ∀ ⦃q : ℝ⦄, q ∈ Ici (0 : ℝ) → 0 ≤ (q + c)⁻¹ := fun c hc q hq =>
    inv_nonneg.mpr (add_pos_of_nonneg_of_pos hq hc).le
  have sq := (inv 1 one_pos).mul (inv 1 one_pos) (pos 1 one_pos) (pos 1 one_pos) ((anti 1 one_pos).monovaryOn (anti 1 one_pos))
  have anti2 : AntitoneOn (fun q : ℝ => (q + 1)⁻¹ * (q + 1)⁻¹) (Ici 0) := fun x hx y hy hxy =>
    mul_le_mul (anti 1 one_pos hx hy hxy) (anti 1 one_pos hx hy hxy) (pos 1 one_pos hy) (pos 1 one_pos hx)
  have cube := (inv 3 (by norm_num)).mul sq (pos 3 (by norm_num)) (fun q hq => mul_self_nonneg _)
    ((anti 3 (by norm_num)).monovaryOn anti2)
  have anti3 : AntitoneOn (fun q : ℝ => (q + 3)⁻¹ * ((q + 1)⁻¹ * (q + 1)⁻¹)) (Ici 0) := fun x hx y hy hxy =>
    mul_le_mul (anti 3 (by norm_num) hx hy hxy) (anti2 hx hy hxy) (mul_self_nonneg _) (pos 3 (by norm_num) hx)
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  have root : a * √(9 + x) + b * √(9 + y) ≤ √(9 + (a * x + b * y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := Real.sq_sqrt (by linarith : 0 ≤ 9 + x)
    have h2 := Real.sq_sqrt (by linarith : 0 ≤ 9 + y)
    have h3 : (a * √(9 + x) + b * √(9 + y)) ^ 2 = a * (9 + x) + b * (9 + y) - a * b * (√(9 + x) - √(9 + y)) ^ 2 := by
      calc _ = a * √(9 + x) ^ 2 * (a + b) + b * √(9 + y) ^ 2 * (a + b) - a * b * (√(9 + x) - √(9 + y)) ^ 2 := by ring
        _ = _ := by rw [hab, h1, h2]; ring
    have h4 : a * (9 + x) + b * (9 + y) = 9 + (a * x + b * y) := by
      calc _ = 9 * (a + b) + (a * x + b * y) := by ring
        _ = _ := by rw [hab]; ring
    rw [h3, h4]
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (√(9 + x) - √(9 + y)))]
  have e : ∀ s : ℝ, bend s = 1 / 2 * ((√(9 + s) + 3)⁻¹ * ((√(9 + s) + 1)⁻¹ * (√(9 + s) + 1)⁻¹)) := fun s => by
    unfold bend
    have := Real.sqrt_nonneg (9 + s)
    field_simp; ring
  simp only [smul_eq_mul]
  have q0 : 0 ≤ a * √(9 + x) + b * √(9 + y) := by positivity
  have h1 := anti3 (show _ ∈ Ici (0 : ℝ) from q0) (show _ ∈ Ici (0 : ℝ) from Real.sqrt_nonneg _) root
  have h2 := cube.2 (show √(9 + x) ∈ Ici (0 : ℝ) from Real.sqrt_nonneg _) (show √(9 + y) ∈ Ici (0 : ℝ) from Real.sqrt_nonneg _) ha hb hab
  simp only [smul_eq_mul, Pi.mul_apply] at h1 h2
  rw [e, e, e]
  linarith

lemma continuous_psi : Continuous psiSU2 := by
  unfold psiSU2
  exact (continuous_su2Z_of_continuous fun k => Real.continuous_sqrt.mul continuous_const).log
    fun x => (su2Z_pos_local _).ne'

lemma deriv_psi {s : ℝ} (hs : 0 < s) : HasDerivAt psiSU2 (psiSU2' s) s := by
  rw [hasDerivAt_iff_isLittleO]
  have big : (fun x => psiSU2 x - psiSU2 s - (x - s) • psiSU2' s) =O[𝓝 s] fun x => (x - s) ^ 2 := by
    refine IsBigO.of_bound (1 / 128) ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    have h := psiSU2_tangent_sandwich hs (le_of_lt hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (x - s)), abs_le, smul_eq_mul]
    constructor <;> nlinarith [sq_nonneg (x - s)]
  refine big.trans_isLittleO ?_
  have cont : Continuous fun x : ℝ => x - s := continuous_id.sub continuous_const
  have lim : Tendsto (fun x : ℝ => x - s) (𝓝 s) (𝓝 0) := by simpa only [sub_self] using cont.tendsto s
  exact (isLittleO_pow_id (𝕜 := ℝ) one_lt_two).comp_tendsto lim

lemma deriv_slope {s : ℝ} (hs : 0 < s) : ∃ d : ℝ, HasDerivAt psiSU2' d s ∧ -bend s ≤ d := by
  set r := √s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have r2 : r ^ 2 = s := Real.sq_sqrt hs.le
  have ric := su2Mean_hasDerivAt_riccati hr
  have hm : HasDerivAt su2Mean (1 - su2Mean r ^ 2 - 3 * su2Mean r / r) r := by have h := ric.1; rwa [ric.2] at h
  have hq : HasDerivAt (fun x => su2Mean x / (2 * x)) ((1 - su2Mean r ^ 2 - 4 * su2Mean r / r) / (2 * r)) r := by
    have hd : HasDerivAt (fun x : ℝ => 2 * x) 2 r := by simpa using (hasDerivAt_id r).const_mul 2
    convert hm.div hd (by positivity) using 1
    field_simp; ring
  have hc := hq.comp s (Real.hasDerivAt_sqrt hs.ne')
  refine ⟨_, hc, ?_⟩
  set m := su2Mean r
  set w := √(9 + s)
  have w2 : w ^ 2 = 9 + s := Real.sq_sqrt (by positivity)
  have w3 : 3 < w := by
    rw [show (3 : ℝ) = √(3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hle : m ≤ r / (1 + w) := by
    have := mean_le hr
    unfold cap at this
    rw [r2] at this
    exact this.trans (le_of_eq (by ring))
  have m0 : 0 ≤ m := mean_nonneg hr
  have h1 : m ^ 2 ≤ s / (1 + w) ^ 2 := by
    calc m ^ 2 ≤ (r / (1 + w)) ^ 2 := pow_le_pow_left₀ m0 hle 2
      _ = s / (1 + w) ^ 2 := by rw [div_pow, r2]
  have h2 : 4 * m / r ≤ 4 / (1 + w) := by
    rw [div_le_iff₀ hr]
    calc 4 * m ≤ 4 * (r / (1 + w)) := by linarith
      _ = _ := by ring
  have h3 : -(2 * (w - 3)) / (1 + w) ^ 2 ≤ 1 - m ^ 2 - 4 * m / r := by
    have e : -(2 * (w - 3)) / (1 + w) ^ 2 = 1 - s / (1 + w) ^ 2 - 4 / (1 + w) := by
      rw [show s = w ^ 2 - 9 by linarith]; field_simp; ring
    rw [e]; linarith
  have e1 : (1 - m ^ 2 - 4 * m / r) / (2 * r) * (1 / (2 * √s)) = (1 - m ^ 2 - 4 * m / r) / (4 * s) := by
    change (1 - m ^ 2 - 4 * m / r) / (2 * r) * (1 / (2 * r)) = _
    rw [← r2]; field_simp; ring
  rw [e1]
  calc -bend s = -(2 * (w - 3)) / (1 + w) ^ 2 / (4 * s) := by
        unfold bend
        change -(1 / (2 * (w + 3) * (1 + w) ^ 2)) = _
        have : s = (w - 3) * (w + 3) := by linarith
        rw [this]
        have : w - 3 ≠ 0 := by linarith
        field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right h3 (by positivity)

lemma slope_grows {κ K : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (dK : ∀ s, HasDerivAt K (κ s) s)
    (hκ : ∀ s, a ≤ s → s ≤ b → bend s ≤ κ s) : psiSU2' a - psiSU2' b ≤ K b - K a := by
  have h : ∀ s ∈ Icc a b, ∃ d : ℝ, HasDerivAt (fun x => psiSU2' x + K x) d s ∧ 0 ≤ d := fun s hs => by
    obtain ⟨d, hd, low⟩ := deriv_slope (ha.trans_le hs.1)
    exact ⟨d + κ s, hd.add (dK s), by linarith [hκ s hs.1 hs.2]⟩
  have mono : MonotoneOn (fun x => psiSU2' x + K x) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun s hs => ?_) (fun s hs => ?_) fun s hs => ?_
    · obtain ⟨d, hd, _⟩ := h s hs; exact hd.continuousAt.continuousWithinAt
    · obtain ⟨d, hd, _⟩ := h s (interior_subset hs); exact hd.differentiableAt.differentiableWithinAt
    · obtain ⟨d, hd, hd0⟩ := h s (interior_subset hs); rw [hd.deriv]; exact hd0
  have := mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only at this
  linarith

lemma chord {lo s x : ℝ} (h0 : 0 ≤ lo) (h1 : lo ≤ x) (h2 : x ≤ s) :
    bend x * (s - lo) ≤ bend s * (s - lo) + (bend lo - bend s) * (s - x) := by
  rcases (h1.trans h2).eq_or_lt with e | lt
  · have : x = s := le_antisymm h2 (by rw [← e]; exact h1)
    rw [this, e]; simp
  · have d : 0 < s - lo := by linarith
    have h := bend_convex.2 (show lo ∈ Ici (0 : ℝ) from h0) (show s ∈ Ici (0 : ℝ) from h0.trans lt.le)
      (div_nonneg (by linarith) d.le : 0 ≤ (s - x) / (s - lo)) (div_nonneg (by linarith) d.le : 0 ≤ (x - lo) / (s - lo))
      (by field_simp; ring)
    have e : (s - x) / (s - lo) * lo + (x - lo) / (s - lo) * s = x := by field_simp; ring
    simp only [smul_eq_mul] at h
    rw [e] at h
    calc _ ≤ ((s - x) / (s - lo) * bend lo + (x - lo) / (s - lo) * bend s) * (s - lo) := mul_le_mul_of_nonneg_right h d.le
      _ = _ := by field_simp; ring

lemma tangent_pos {lo s t : ℝ} (h0 : 0 ≤ lo) (ht : 0 < t) (lt : lo ≤ t) (ls : lo < s) :
    -((2 / 3 * bend s + 1 / 3 * bend lo) / 2) * (t - s) ^ 2 ≤ psiSU2 t - psiSU2 s - psiSU2' s * (t - s) := by
  have hs : 0 < s := h0.trans_lt ls
  have d : 0 < s - lo := by linarith
  set m := (bend lo - bend s) / (s - lo)
  have m0 : 0 ≤ m := div_nonneg (sub_nonneg.mpr (bend_anti ls.le)) d.le
  have md : m * (s - lo) = bend lo - bend s := div_mul_cancel₀ _ d.ne'
  set κ : ℝ → ℝ := fun x => bend s + m * (s - x)
  set K : ℝ → ℝ := fun x => bend s * x - m / 2 * (s - x) ^ 2
  set J : ℝ → ℝ := fun x => bend s / 2 * (x - s) ^ 2 + m / 6 * (s - x) ^ 3
  have dK : ∀ x, HasDerivAt K (κ x) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => s - y) (-1) x := by simpa using (hasDerivAt_id' x).const_sub s
    have h2 := ((hasDerivAt_id' x).const_mul (bend s)).sub ((h1.pow 2).const_mul (m / 2))
    refine h2.congr_deriv ?_
    simp only [κ]; norm_num; ring
  have dJ : ∀ x, HasDerivAt J (K x - K s) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => s - y) (-1) x := by simpa using (hasDerivAt_id' x).const_sub s
    have h2 : HasDerivAt (fun y : ℝ => y - s) 1 x := (hasDerivAt_id' x).sub_const s
    have h3 := ((h2.pow 2).const_mul (bend s / 2)).add ((h1.pow 3).const_mul (m / 6))
    refine h3.congr_deriv ?_
    simp only [K]; norm_num; ring
  have curve : ∀ x, lo ≤ x → x ≤ s → bend x ≤ κ x := fun x h1 h2 => by
    have h := chord h0 h1 h2
    have e : bend s * (s - lo) + (bend lo - bend s) * (s - x) = κ x * (s - lo) := by simp only [κ]; rw [← md]; ring
    rw [e] at h
    exact le_of_mul_le_mul_right h d
  set G : ℝ → ℝ := fun x => psiSU2 x - psiSU2' s * x + J x
  have dG : ∀ x, 0 < x → HasDerivAt G (psiSU2' x - psiSU2' s + (K x - K s)) x := fun x hx => by
    have h1 : HasDerivAt (fun y => psiSU2 y - psiSU2' s * y) (psiSU2' x - psiSU2' s * 1) x :=
      (deriv_psi hx).sub ((hasDerivAt_id' x).const_mul (psiSU2' s))
    exact (h1.add (dJ x)).congr_deriv (by ring)
  rcases le_total s t with h | h
  · have flat : ∀ x, s ≤ x → psiSU2' s - psiSU2' x ≤ bend s * x - bend s * s := fun x hx =>
      slope_grows (K := fun y => bend s * y) (κ := fun _ => bend s) hs hx
        (fun y => by simpa using (hasDerivAt_id' y).const_mul (bend s)) fun y hy _ => bend_anti hy
    set g : ℝ → ℝ := fun x => psiSU2 x - psiSU2' s * x + bend s / 2 * (x - s) ^ 2
    have dg : ∀ x, 0 < x → HasDerivAt g (psiSU2' x - psiSU2' s + bend s * (x - s)) x := fun x hx => by
      have h1 : HasDerivAt (fun y => psiSU2 y - psiSU2' s * y) (psiSU2' x - psiSU2' s * 1) x :=
        (deriv_psi hx).sub ((hasDerivAt_id' x).const_mul (psiSU2' s))
      have h2 : HasDerivAt (fun y : ℝ => y - s) 1 x := (hasDerivAt_id' x).sub_const s
      refine (h1.add ((h2.pow 2).const_mul (bend s / 2))).congr_deriv ?_
      norm_num; ring
    have key : g s ≤ g t := by
      refine (monotoneOn_of_deriv_nonneg (convex_Icc s t) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_)
        (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
      · exact (dg x (hs.trans_le hx.1)).continuousAt.continuousWithinAt
      · exact (dg x (hs.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt
      · have hx' := interior_subset hx
        rw [(dg x (hs.trans_le hx'.1)).deriv]
        linarith [flat x hx'.1]
    simp only [g, sub_self] at key
    have b0 : bend s ≤ bend lo := bend_anti ls.le
    nlinarith [mul_nonneg (sub_nonneg.mpr b0) (sq_nonneg (t - s))]
  · have key : G s ≤ G t := by
      refine (antitoneOn_of_deriv_nonpos (convex_Icc t s) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_)
        (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
      · exact (dG x (ht.trans_le hx.1)).continuousAt.continuousWithinAt
      · exact (dG x (ht.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt
      · have hx' := interior_subset hx
        rw [(dG x (ht.trans_le hx'.1)).deriv]
        have := slope_grows (ht.trans_le hx'.1) hx'.2 dK fun y h1 h2 => curve y ((lt.trans hx'.1).trans h1) h2
        linarith
    have end_ : J t ≤ (2 / 3 * bend s + 1 / 3 * bend lo) / 2 * (t - s) ^ 2 := by
      have h1 : m * (s - t) ≤ bend lo - bend s := by
        rw [← md]; exact mul_le_mul_of_nonneg_left (by linarith) m0
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (t - s))
      have e : J t = bend s / 2 * (t - s) ^ 2 + m * (s - t) * (t - s) ^ 2 / 6 := by simp only [J]; ring
      rw [e]; linarith
    have e : J s = 0 := by simp [J]
    simp only [G, e] at key
    linarith

theorem tangent {lo s t B : ℝ} (h0 : 0 ≤ lo) (ht : 0 ≤ t) (ls : lo < s) (lt : lo ≤ t)
    (hB : 2 / 3 * bend s + 1 / 3 * bend lo ≤ B) :
    -(B / 2) * (t - s) ^ 2 ≤ psiSU2 t - psiSU2 s - psiSU2' s * (t - s) ∧
      psiSU2 t - psiSU2 s - psiSU2' s * (t - s) ≤ 0 := by
  refine ⟨?_, (psiSU2_tangent_sandwich (h0.trans_lt ls) ht).2⟩
  set C := 2 / 3 * bend s + 1 / 3 * bend lo
  have weak : -(B / 2) * (t - s) ^ 2 ≤ -(C / 2) * (t - s) ^ 2 := by nlinarith [sq_nonneg (t - s)]
  refine weak.trans ?_
  rcases ht.eq_or_lt with rfl | ht
  · obtain rfl : lo = 0 := le_antisymm lt h0
    have closed : IsClosed {x : ℝ | -(C / 2) * (x - s) ^ 2 ≤ psiSU2 x - psiSU2 s - psiSU2' s * (x - s)} := by
      refine isClosed_le ?_ ?_
      · exact continuous_const.mul ((continuous_id.sub continuous_const).pow 2)
      · exact (continuous_psi.sub continuous_const).sub (continuous_const.mul (continuous_id.sub continuous_const))
    have sub : Ioi (0 : ℝ) ⊆ {x : ℝ | -(C / 2) * (x - s) ^ 2 ≤ psiSU2 x - psiSU2 s - psiSU2' s * (x - s)} :=
      fun x hx => tangent_pos h0 hx (le_of_lt hx) ls
    have mem : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact le_refl (0 : ℝ)
    exact closure_minimal sub closed mem
  · exact tangent_pos h0 ht lt ls

end Results.YMSquareBound
