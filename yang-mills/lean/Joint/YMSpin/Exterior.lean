import Gap

noncomputable section
set_option autoImplicit false
open Finset
namespace YM.Exterior

def cas (N k : ℝ) := k*(N-k)*(N+1)/N
def g (N : ℝ) := N^2-1
def K (N : ℝ) := (N+2)/(2*N*g N)
def cutoff (N : ℝ) := g N/(2*N*(N+2))

variable {N k j : ℝ}

theorem conjugate (N k : ℝ) : cas N (N-k) = cas N k := by
  unfold cas
  rw [sub_sub_cancel,mul_comm (N-k)]

theorem positive (hn : 2 ≤ N) (hk : 1 ≤ k) (hu : k ≤ N-1) :
    0 < cas N k := by
  unfold cas
  have hh : 0 < N-k := by linarith
  have hl : 0 < k := by linarith
  have ht : 0 < N := by linarith
  positivity

theorem lightest (hn : 2 ≤ N) (hk : 1 ≤ k) (hu : k ≤ N-1) :
    cas N 1 ≤ cas N k := by
  unfold cas
  have hh : 0 < N := by linarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith)
    (by positivity)) hh.le

theorem subadd (hn : 2 ≤ N) (hk : 0 ≤ k) (hj : 0 ≤ j) :
    cas N (k+j) ≤ cas N k + cas N j := by
  unfold cas
  rw [← add_div]
  have hh : 0 < N := by linarith
  apply div_le_div_of_nonneg_right _ hh.le
  linarith only [mul_nonneg (mul_nonneg hk hj) (show 0 ≤ N+1 by linarith)]

theorem wrapped (hn : 2 ≤ N) (hk : k ≤ N) (hj : j ≤ N) :
    cas N (k+j-N) ≤ cas N k + cas N j := by
  have h := subadd hn (sub_nonneg.mpr hk) (sub_nonneg.mpr hj)
  rw [conjugate N k,conjugate N j,show N-k+(N-j) = N-(k+j-N) by ring,conjugate] at h
  exact h

theorem fundamental (hn : 2 ≤ N) (hk : 1 ≤ k) (hu : k ≤ N-1) :
    let p := (N-k)/(N*(k+1))
    p*|k*(N+1)/N| + (1-p)*|k/N-1| = 2*cas N k/(N*(k+1)) := by
  have hn0 : 0 < N := by linarith
  have hk0 : 0 < k := by linarith
  have ha : k/N-1 ≤ 0 := by
    apply sub_nonpos.mpr
    rw [div_le_iff₀ hn0]
    linarith
  dsimp
  rw [abs_of_nonneg (by positivity : 0 ≤ k*(N+1)/N),abs_of_nonpos ha]
  unfold cas
  field_simp
  ring

theorem orientations (hn : 2 ≤ N) (hk : 1 ≤ k) (hu : k ≤ N-1) :
    (2*cas N k/(N*(k+1)) + 2*cas N k/(N*(N-k+1)))/2 ≤
      K N * cas N 1 * cas N k := by
  have hn0 : 0 < N := by linarith
  have hk0 : 0 < k := by linarith
  have hj0 : 0 < N-k := by linarith
  have h : K N * cas N 1 = (N+2)/(2*N^2) := by
    unfold K cas g
    have hg : 0 < N^2-1 := by nlinarith
    field_simp
    ring
  rw [h]
  have he : (2*cas N k/(N*(k+1)) + 2*cas N k/(N*(N-k+1)))/2 =
      (N+2)/(N*((k+1)*(N-k+1)))*cas N k := by field_simp; ring
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (positive hn hk hu).le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hh : 2*N ≤ (k+1)*(N-k+1) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hh hn0.le]

theorem heavy (hn : 5 ≤ N) (hk : 2 ≤ k) (hu : k ≤ N-2) :
    2*N^2 ≤ (N+2)*cas N k := by
  have hp : 0 < N := by linarith
  have he : 2*(N-2) ≤ k*(N-k) := by nlinarith
  have hl : 0 ≤ (N+2)*(N+1) := by positivity
  unfold cas
  rw [← mul_div_assoc,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right he hl,
    mul_nonneg (show 0 ≤ N-5 by linarith) hp.le,hn]

theorem two_heavy (hn : 5 ≤ N) (hk : 2 ≤ k) (hu : k ≤ N-2)
    (hj : 2 ≤ j) (hv : j ≤ N-2) :
    cas N k * cas N j / g N ≤ (K N * cas N k * cas N j)^2 := by
  have hp : 0 < N := by linarith
  have hg : 0 < g N := by unfold g;nlinarith
  have hk0 := positive (N:=N) (k:=k) (by linarith) (by linarith) (by linarith)
  have hj0 := positive (N:=N) (k:=j) (by linarith) (by linarith) (by linarith)
  have h := mul_le_mul (heavy hn hk hu) (heavy hn hj hv) (by positivity) (by positivity)
  have he : 4*N^2*g N ≤ (N+2)^2*cas N k*cas N j := by
    unfold g
    linarith only [h,sq_nonneg N]
  unfold K
  field_simp
  linarith only [he]

theorem four :
    ((1*5+15*1+20*1)/36:ℝ) ≤ K 4*cas 4 2*cas 4 2 := by norm_num [K,g,cas]

theorem average_moment {ι : Type} [Fintype ι] (w m : ι → ℝ) {a : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (ha : 0 < a)
    (variance : ∑ i, w i*m i^2 ≤ a^2) : ∑ i, w i*|m i| ≤ a := by
  have hh (i : ι) : 2*a*(w i*|m i|) ≤ w i*m i^2 + w i*a^2 := by
    have h := mul_nonneg (hw i) (sq_nonneg (|m i|-a))
    rw [sub_sq,sq_abs] at h
    linarith only [h]
  have h := sum_le_sum (s:=univ) fun i _ => hh i
  rw [← mul_sum,sum_add_distrib,← sum_mul,hw1] at h
  nlinarith

end YM.Exterior

#print axioms YM.Exterior.conjugate
#print axioms YM.Exterior.positive
#print axioms YM.Exterior.lightest
#print axioms YM.Exterior.subadd
#print axioms YM.Exterior.wrapped
#print axioms YM.Exterior.fundamental
#print axioms YM.Exterior.orientations
#print axioms YM.Exterior.heavy
#print axioms YM.Exterior.two_heavy
#print axioms YM.Exterior.four
#print axioms YM.Exterior.average_moment
