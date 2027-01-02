module

public import WeakMitter.Family
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


open Set Filter Topology

theorem point_in_box {x : Point n} {r : ℝ} (h : lengthSq x ≤ r) :
    x ∈ Icc (fun _ => -(r + 1)) (fun _ => r + 1) := by
  constructor
  · intro i
    change -(r + 1) ≤ x i
    nlinarith [coord_sq_le x i, sq_nonneg (x i + 1)]
  · intro i
    change x i ≤ r + 1
    nlinarith [coord_sq_le x i, sq_nonneg (x i - 1)]

theorem compact_of_length {s : Set (Point n)} (hs : IsClosed s) (r : ℝ)
    (h : ∀ x ∈ s, lengthSq x ≤ r) : IsCompact s :=
  isCompact_Icc.of_isClosed_subset hs fun _ hx => point_in_box (h _ hx)

theorem compact_phase {s : Set (Point n × Point n)} (hs : IsClosed s) (r : ℝ)
    (h : ∀ u ∈ s, lengthSq u.1 + lengthSq u.2 ≤ r) : IsCompact s := by
  have hc : IsCompact (Icc (fun _ : Fin n => -(r + 1)) (fun _ => r + 1)) := isCompact_Icc
  refine (hc.prod hc).of_isClosed_subset hs ?_
  intro u hu
  exact ⟨point_in_box ((le_add_of_nonneg_right (lengthSq_nonneg _)).trans (h u hu)),
    point_in_box ((le_add_of_nonneg_left (lengthSq_nonneg _)).trans (h u hu))⟩

theorem peak {G : Phase n} (hg : Regular G) (hn : G ≠ 0) :
    ∃ (r : ℝ) (x p : Point n), G x p ≠ 0 ∧
      IsLocalMax (fun u : Point n × Point n =>
        (G u.1 u.2)^2 * (r - (lengthSq u.1 + lengthSq u.2))) (x, p) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hn
  obtain ⟨b, hb⟩ := Function.ne_iff.mp ha
  change G a b ≠ 0 at hb
  let r := lengthSq a + lengthSq b + 1
  let T := fun u : Point n × Point n => lengthSq u.1 + lengthSq u.2
  let K := {u | T u ≤ r}
  let F := fun u : Point n × Point n => (G u.1 u.2)^2 * (r - T u)
  have hc : Continuous T := (sq_smooth.continuous.comp continuous_fst).add
    (sq_smooth.continuous.comp continuous_snd)
  have hk : IsCompact K :=
    compact_phase (isClosed_le hc continuous_const) r fun _ h => h
  have ha' : (a, b) ∈ K := le_add_of_nonneg_right zero_le_one
  have hf : Continuous F := (hg.cont.pow 2).mul (continuous_const.sub hc)
  obtain ⟨⟨x, p⟩, _, hm⟩ := hk.exists_isMaxOn ⟨_, ha'⟩ hf.continuousOn
  have hp : 0 < F (x, p) := by
    refine lt_of_lt_of_le ?_ (hm ha')
    simp only [F, r, T, add_sub_cancel_left, mul_one]
    exact sq_pos_of_ne_zero hb
  refine ⟨r, x, p, ?_, hm.isLocalMax ?_⟩
  · intro h
    simp [F, h] at hp
  · have ht : T (x, p) < r := by
      by_contra! h
      exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h))
    exact Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds ht)
      (fun _ h => (show _ < _ from h).le)

variable {A B C : Phase n} {x p : Point n}

theorem bracket_at_max (s : Block n) (A : Phase n)
    (h : IsLocalMax (fun u : Point n × Point n => B u.1 u.2) (x, p)) :
    bracketOn s B A x p = 0 := by
  have hx : IsLocalMax (fun y => B y p) x :=
    h.comp_continuous (g := fun y => (y, p)) (continuous_id.prodMk continuous_const).continuousAt
  have hp : IsLocalMax (B x) p :=
    h.comp_continuous (g := fun y => (x, y)) (continuous_const.prodMk continuous_id).continuousAt
  unfold bracketOn
  apply Finset.sum_eq_zero
  intro i _
  simp [dx, dp, partialDeriv, hx.fderiv_eq_zero, hp.fderiv_eq_zero]

theorem bracket_product (s : Block n) (hb : Regular B) (hc : Regular C) (A : Phase n)
    (x p : Point n) :
    bracketOn s (fun y q => B y q * C y q) A x p =
    bracketOn s B A x p * C x p + B x p * bracketOn s C A x p := by
  simp only [bracketOn, dx, dp, partialDeriv_mul _ (hb.x p) (hc.x p),
    partialDeriv_mul _ (hb.p x) (hc.p x), Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def cutoff (r : ℝ) : Phase n := fun x p => r - (lengthSq x + lengthSq p)

theorem cutoff_regular (r : ℝ) : Regular (cutoff (n := n) r) :=
  contDiff_const.sub ((sq_smooth.comp contDiff_fst).add (sq_smooth.comp contDiff_snd))

theorem deriv_sum (i : Fin n) {g k : Field n} (hg : Smooth g) (hk : Smooth k) (x : Point n) :
    partialDeriv i (fun y => g y + k y) x = partialDeriv i g x + partialDeriv i k x :=
  partialDeriv_add i hg hk x

theorem cutoff_bracket (r : ℝ) (s : Block n) (A : Phase n) (x p : Point n) :
    bracketOn s (cutoff r) A x p = -2 * (transport s A x p - shear s A x p) := by
  have hx (i : Fin n) : dx i (cutoff r) x p = -(2 * x i) := by
    change partialDeriv i (fun y => r - (lengthSq y + lengthSq p)) x = _
    rw [partialDeriv_sub i contDiff_const (sq_smooth.add contDiff_const),
      partialDeriv_const, deriv_sum i sq_smooth contDiff_const, deriv_sq, partialDeriv_const]
    ring
  have hp (i : Fin n) : dp i (cutoff r) x p = -(2 * p i) := by
    change partialDeriv i (fun q => r - (lengthSq x + lengthSq q)) p = _
    rw [partialDeriv_sub i contDiff_const (contDiff_const.add sq_smooth),
      partialDeriv_const, deriv_sum i contDiff_const sq_smooth, deriv_sq, partialDeriv_const]
    ring
  simp only [bracketOn, hx, hp, transport, shear, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem transport_zero (s : Block n) (ha : Regular A) (hs : shear s A = 0)
    (hd : bracketOn s (transport s A) A = 0) : transport s A = 0 := by
  by_contra hn
  let G := transport s A
  have hg : Regular G := ha.transport' s
  obtain ⟨r, x, p, hne, hmax⟩ := peak hg hn
  have hgg : Regular (fun y q => G y q * G y q) := ContDiff.mul hg hg
  have H := bracket_at_max s A (B := fun y q => G y q * G y q * cutoff r y q)
    (x := x) (p := p) (by simpa only [sq, cutoff] using hmax)
  rw [bracket_product s hgg (cutoff_regular r), bracket_product s hg hg,
    cutoff_bracket, show bracketOn s G A = 0 from hd, hs] at H
  change (0 * G x p + G x p * 0) * _ + G x p * G x p * (-2 * (G x p - 0)) = 0 at H
  simp [hne] at H

end WeakMitter
