module

public import CoverEntropy.WorstStart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy.Walk

open Finset Filter Topology ExpanderCutoff

variable {d : ℕ} (G : Walk d)

def distance (t : ℝ) (x : Fin G.size) :=
  tvDist (G.kernel.heatKernel t x) (fun _ => 1 / (G.size : ℝ))

theorem uniform_sum : ∑ _x : Fin G.size, 1 / (G.size : ℝ) = 1 := by
  have : Nonempty (Fin G.size) := G.connected.nonempty
  have h : (0 : ℝ) < G.size := by exact_mod_cast (Fintype.card_fin G.size ▸
    (Fintype.card_pos (α := Fin G.size)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div_cancel h.ne']

theorem contract (t s c : ℝ) (hc : ∀ i j, c ≤ G.kernel.heatKernel s i j)
    (x : Fin G.size) :
    G.distance (t+s) x ≤ G.distance t x * (1 - G.size * c) := by
  let p := G.kernel.heatKernel t x
  let u := 1 / (G.size : ℝ)
  let M := G.kernel.heatKernel s
  have he (y) : G.kernel.heatKernel (t+s) x y - u = ∑ z, (p z - u) * (M z y - c) := by
    rw [G.kernel.heatKernel_add,Matrix.mul_apply]
    have hp : ∑ z, (p z - u) = 0 := by
      rw [sum_sub_distrib,G.uniform_sum,G.kernel.heatKernel_row_sum,sub_self]
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hp,zero_mul,sub_zero]
    simp only [sub_mul,sum_sub_distrib,← mul_sum,M,G.kernel.heatKernel_col_sum,mul_one,p]
  have hsum : ∑ y, |G.kernel.heatKernel (t+s) x y - u| ≤
      (∑ z, |p z - u|) * (1 - G.size * c) := by
    calc
      _ ≤ ∑ y, ∑ z, |p z - u| * (M z y - c) := by
        refine sum_le_sum fun y _ => ?_
        rw [he]
        apply (abs_sum_le_sum_abs _ _).trans
        exact sum_le_sum fun z _ => by rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hc z y))]
      _ = _ := by
        rw [sum_comm]
        simp only [← mul_sum,sum_sub_distrib,M,G.kernel.heatKernel_row_sum,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul,← sum_mul]
  unfold distance tvDist
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

theorem antitone (x : Fin G.size) : Antitone (fun t => G.distance t x) := by
  intro t u h
  have he := G.contract t (u-t) 0 (G.kernel.heatKernel_nonneg (sub_nonneg.mpr h)) x
  simpa only [add_sub_cancel,mul_zero,sub_zero,mul_one] using he

theorem mixes (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 ≤ t ∧ ∀ x, G.distance t x ≤ ε := by
  have : Nonempty (Fin G.size) := G.connected.nonempty
  obtain ⟨⟨a,b⟩,_,hh⟩ := exists_min_image (univ : Finset (Fin G.size × Fin G.size))
    (fun z => G.kernel.heatKernel 1 z.1 z.2) univ_nonempty
  let c := G.kernel.heatKernel 1 a b
  have hc : ∀ i j, c ≤ G.kernel.heatKernel 1 i j := fun i j => hh (i,j) (mem_univ _)
  have hc0 : 0 < c := G.heat_pos hd zero_lt_one _ _
  have hn : (0 : ℝ) < G.size := by
    simpa using (show (0 : ℝ) < Fintype.card (Fin G.size) by positivity)
  have hl : 0 ≤ 1 - G.size * c := by
    have h := sum_le_sum (s := univ) (fun j _ => hc a j)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,G.kernel.heatKernel_row_sum] at h
    exact sub_nonneg.mpr h
  have hu : 1 - G.size * c < 1 := sub_lt_self _ (mul_pos hn hc0)
  have hpow (k : ℕ) (x : Fin G.size) : G.distance k x ≤ (1 - G.size * c)^k := by
    induction k with
    | zero =>
      rw [pow_zero,Nat.cast_zero]
      have h := G.kernel.heatKernel_nonneg (show (0 : ℝ) ≤ 0 from le_rfl) x
      unfold distance tvDist
      have hh := sum_le_sum (s := univ) (fun y _ => abs_sub_le (G.kernel.heatKernel 0 x y) 0
        (1 / (G.size : ℝ)))
      simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (h _),
        abs_of_nonneg (by positivity : 0 ≤ 1 / (G.size : ℝ)),sum_add_distrib,
        G.uniform_sum,G.kernel.heatKernel_row_sum] at hh
      linarith
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ]
      exact (G.contract k 1 c hc x).trans (mul_le_mul_of_nonneg_right ih hl)
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hl hu).eventually_lt_const hε).exists
  exact ⟨k,by positivity,fun x => (hpow k x).trans hk.le⟩

theorem after_mix (hd : 3 ≤ d) {t ε : ℝ} (hε : 0 < ε) (h : G.kernel.mixingTime ε < t) :
    ∀ x, G.distance t x ≤ ε := by
  rw [RevKernel.mixingTime,Fintype.card_fin] at h
  have hn : {u : ℝ | 0 ≤ u ∧ ∀ x, G.distance u x ≤ ε}.Nonempty := G.mixes hd hε
  obtain ⟨s,⟨_,hs⟩,hst⟩ := exists_lt_of_csInf_lt hn h
  exact fun x => (G.antitone x hst.le).trans (hs x)

theorem mixing_le {t ε : ℝ} (ht : 0 ≤ t) (h : ∀ x, G.distance t x ≤ ε) :
    G.kernel.mixingTime ε ≤ t := by
  rw [RevKernel.mixingTime,Fintype.card_fin]
  exact csInf_le ⟨0,fun _ ha => ha.1⟩ ⟨ht,h⟩

end CoverEntropy.Walk
end
