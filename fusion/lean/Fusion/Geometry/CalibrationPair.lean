module

public import Fusion.Geometry.CalibrationSpots

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Detector

open Set

variable {J : Detector} {D : Hardware} {K V : ℝ} {B : Magnet}

theorem count_simplex (J : Detector) (p : J.Encoder) (f : Flash) :
    (∀ i, 0 ≤ J.idealCounts p f i) ∧ (∑ i, J.idealCounts p f i) = 1 := by
  constructor
  · intro i
    unfold idealCounts
    exact add_nonneg (ite_nonneg (sub_nonneg.mpr J.noise.2) le_rfl)
      (ite_nonneg J.noise.1 le_rfl)
  · simp [idealCounts,Finset.sum_add_distrib]

theorem shared_report (p : J.Encoder) (f g : Flash)
    (hp : p f.1.seen = p g.1.seen) :
    ∃ q : J.Counts, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      J.distance q (J.idealCounts p f) ≤ J.ε ∧ J.distance q (J.idealCounts p g) ≤ J.ε := by
  let a := J.idealCounts p f
  let b := J.idealCounts p g
  let q (i : J.Channel) := (a i + b i)/2
  let u (i : J.Channel) := if p f.2.seen = i then J.ε else 0
  let v (i : J.Channel) := if p g.2.seen = i then J.ε else 0
  have ha := J.count_simplex p f
  have hb := J.count_simplex p g
  have h₁ (i : J.Channel) : a i - b i = u i - v i := by
    simp [a,b,u,v,idealCounts,hp]
  have h₂ : (∑ i, (u i + v i)/2) = J.ε := by
    rw [←Finset.sum_div,Finset.sum_add_distrib]
    simp [u,v]
  have h₃ (i : J.Channel) : |q i - a i| ≤ (u i + v i)/2 ∧ |q i-b i| ≤ (u i + v i)/2 := by
    have hu : 0 ≤ u i := ite_nonneg J.noise.1 le_rfl
    have hv : 0 ≤ v i := ite_nonneg J.noise.1 le_rfl
    unfold q
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith [h₁ i]
  refine ⟨q,fun i => div_nonneg (add_nonneg (ha.1 i) (hb.1 i)) (by norm_num),?_,?_,?_⟩
  · unfold q a b
    rw [← Finset.sum_div, Finset.sum_add_distrib,ha.2,hb.2]
    norm_num
  · exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => (h₃ i).1).trans_eq h₂
  · exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => (h₃ i).2).trans_eq h₂

theorem indistinguishable (hr : D.receives K V B 1) (ha : J.A = D.P.R * D.C.Q) (p : J.Encoder) :
    ∃ f g q, J.certified D V B p f q ∧ J.certified D V B p g q ∧
      2 * J.allowance ≤ J.light D g - J.light D f := by
  obtain ⟨s,t,hs,ht,hp,hb⟩ := aliases hr ha p
  obtain ⟨a,ha',h₁⟩ := extremes hr ha (x := -J.A) (by rw [abs_neg,abs_of_pos J.size])
  obtain ⟨b,hb',h₂⟩ := extremes hr ha (x := J.A) (by rw [abs_of_pos J.size])
  obtain ⟨q,hq,hq',hu,hv⟩ := shared_report p (s,a) (t,b) hp
  refine ⟨(s,a),(t,b),q,⟨hs,ha',hq,hq',hu⟩,⟨ht,hb',hq,hq',hv⟩,?_⟩
  simp only [light,h₁,h₂,allowance]
  unfold bias at hb
  linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr J.noise.2)]

theorem calibration_floor (hr : D.receives K V B 1) (ha : J.A = D.P.R * D.C.Q)
    (p : J.Encoder) (t : J.Counts → J.Encoder) (d : J.Counts → J.Counts → ℝ) :
    ∃ f g q r, J.certified D V B p f q ∧ J.certified D V B (t q) g r ∧
      J.allowance ≤ |d q r - J.truth D f g| := by
  obtain ⟨f,g,q,hf,hg,h₁⟩ := indistinguishable hr ha p
  obtain ⟨i,j,r,hi,hj,h₂⟩ := indistinguishable hr ha (t q)
  rcases le_total J.allowance (d q r - J.truth D f j) with hh|hh
  · exact ⟨f,j,q,r,hf,hj,hh.trans (le_abs_self _)⟩
  refine ⟨g,i,q,r,hg,hi,le_trans ?_ (neg_le_abs _)⟩
  unfold truth at *
  linarith

end Fusion.Geometry.Detector
