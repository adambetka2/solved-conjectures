module

public import CoverEntropy.BandScore

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff

variable {d : ℕ}

def Envelope.scale {t : ℝ} (A : Envelope d t) {L : ℝ} (hl : 0 ≤ L) : Envelope d t where
  level k n := L * A.level k n
  price := L * A.price
  boundary k := mul_le_mul_of_nonneg_left (A.boundary k) hl
  step k n := by linarith [mul_le_mul_of_nonneg_left (A.step k n) hl]
  poisson := (A.poisson.mul_left L).congr_fun fun k => by ring

theorem Cover.band_transfer (G : Cover d) (hd : 3 ≤ d) {t δ : ℝ} (ht : 0 ≤ t)
    (r m : ℕ) (A : Envelope d t) (ha : ∀ n, 0 ≤ A.level 0 n)
    (hb : ∀ n, n < r ∨ r+m < n → 1 ≤ A.level 0 n)
    (hm : ∀ x, G.up.distance t x ≤ δ) :
    deficit G.proj (G.up.endpoint r) ≤ cost d m + (m+1 : ℝ) +
      (2*δ+A.price)*log G.up.size := by
  have : Nonempty (Fin G.up.size) := G.up.connected.nonempty
  apply mean_bound
  intro x
  let L := log G.up.size
  let f := G.witness r m x
  let p := G.up.endpoint r x
  let D := kl p (liftLaw G.proj p)
  have hn : 1 ≤ (G.up.size : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt x.isLt)
  have hl : 0 ≤ L := log_nonneg hn
  have hD : D ≤ L := by
    simpa only [Fintype.card_fin] using relative_bound G.proj
      (G.up.endpoint_nonneg hd r x) (G.up.endpoint_sum hd r x)
  have hf (y) : 0 ≤ f y ∧ f y ≤ L := by
    have hh := score_estimate hn
      (G.up.spread_nonneg hd (G.up.endpoint_nonneg hd r x) m y)
    exact ⟨hh.1,hh.2.1⟩
  have he := G.up.envelope hd ht ((Envelope.constant hd t (cost d m-D)).add
    (A.scale hl)) (fun y => -f y) x (by
      intro n
      change _ ≤ cost d m-D + L*A.level 0 n
      simp only [mul_neg, sum_neg_distrib]
      by_cases h : n < r ∨ r+m < n
      · have hh := sum_nonneg (s := univ) (fun y _ => mul_nonneg
          (G.up.endpoint_nonneg hd n x y) (hf y).1)
        linarith [cost_nonneg hd m,mul_le_mul_of_nonneg_left (hb n h) hl]
      push Not at h
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h.1
      have hh : D ≤ (∑ y, G.up.endpoint (r+s) x y * f y) + cost d m :=
        G.band_score hd r m s (by omega) x
      linarith [mul_nonneg hl (ha (r+s))])
  simp only [mul_neg,sum_neg_distrib,Envelope.add,Envelope.constant,Envelope.scale] at he
  have htv := (abs_le.mp (test_distance f _ _ L δ
    (fun y => by rw [abs_of_nonneg (hf y).1]; exact (hf y).2) hl (hm x))).2
  have hs : ∑ y, 1 / (G.up.size : ℝ) * f y ≤ (m : ℝ)+1 := G.witness_sum hd r m x
  change D ≤ cost d m + (m+1 : ℝ) + (2*δ+A.price)*L
  linarith

end CoverEntropy
end
