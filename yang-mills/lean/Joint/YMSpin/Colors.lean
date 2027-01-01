import Exterior

noncomputable section
set_option autoImplicit false
open Finset
namespace YM.Colors
open Exterior Gap

variable {N : ℝ}

theorem scale (hn : 2 ≤ N) :
    0 < K N ∧ 0 < cutoff N ∧ 4*K N*N^2*cutoff N = 1 := by
  have hn0 : 0 < N := by linarith
  have hg : 0 < g N := by unfold g;nlinarith
  unfold K cutoff
  exact ⟨by positivity,by positivity,by field_simp; norm_num⟩

theorem compression {ι κ : Type} [Fintype ι] [Fintype κ]
    (hn : 2 ≤ N) (u : ι → ℝ) (v : κ → ℝ) (m : ι → κ → ℝ)
    {C D h : ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hc : ∑ i, u i ≤ C) (hd : ∑ j, v j ≤ D)
    (decomp : h ≤ ∑ i, ∑ j, m i j)
    (exterior : ∀ i j, m i j ≤ K N * u i * v j) : h ≤ K N*C*D := by
  have hk := (scale hn).1
  refine decomp.trans ?_
  have h₀ : 0 ≤ C := (sum_nonneg (fun i _ => hu i)).trans hc
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hc hk.le) hd
    (sum_nonneg (fun j _ => hv j)) (by positivity))
  rw [mul_sum _ _ (K N),sum_mul]
  exact sum_le_sum fun i _ => by
    rw [mul_sum]
    exact sum_le_sum fun j _ => exterior _ _

def root (N b : ℝ) := Real.sqrt (1-b/cutoff N)
def radius (N b : ℝ) := (1-root N b)/(2*K N)

theorem ball {b : ℝ} (hn : 2 ≤ N) (hb : 0 ≤ b) (hu : b < cutoff N) :
    0 ≤ radius N b ∧ N^2*b+K N*radius N b^2 = radius N b ∧
    2*K N*radius N b = 1-root N b ∧ 0 < root N b := by
  have ⟨hk,hp,he⟩ := scale hn
  have ha : 0 < 1-b/cutoff N := sub_pos.mpr ((div_lt_one hp).mpr hu)
  have hr : 0 < root N b := Real.sqrt_pos.mpr ha
  have hh : root N b^2 = 1-b/cutoff N := Real.sq_sqrt ha.le
  have hv : 0 ≤ 1-root N b := by nlinarith [div_nonneg hb hp.le]
  have hs : b/cutoff N = 4*K N*N^2*b := by
    apply (div_eq_iff hp.ne').mpr
    linarith only [congrArg (fun x : ℝ => x*b) he]
  unfold radius
  refine ⟨by positivity,?_,by field_simp,hr⟩
  rw [hs] at hh
  field_simp
  linarith only [hh]

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem sectors (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (v : X) {b : ℝ} (hn : 2 ≤ N) (hb : 0 ≤ b) (hu : b < cutoff N)
    (hv : ‖v‖ ≤ N^2*b) (quad : ∀ x y, ‖B x y‖ ≤ K N*‖x‖*‖y‖)
    (mix : ∀ x y, ‖C x y‖ ≤ K N*‖x‖*‖y‖) :
    ∃ z, ‖z‖ ≤ radius N b ∧ v+B z z = z ∧ ∀ (lam G : ℝ) (f y : Y), 0 ≤ lam →
      0 < G → y ≠ 0 → G*‖f‖ ≤ ‖y‖ → drift C z y = lam • f →
      G*root N b ≤ lam := by
  have hk := (scale hn).1
  have ⟨h0,h1,h2,h3⟩ := ball hn hb hu
  obtain ⟨z,hz,hf⟩ := start B v hk.le h0 hv quad h1.le (by linarith only [h2,h3])
  refine ⟨z,hz,hf,?_⟩
  intro lam G f y hlam hG hy hg he
  have h := direct C z hk.le hlam hG mix hz hy hg he
  rw [h2] at h
  linarith only [h]

theorem binding {k d s V₁ Vk : ℝ} (hn : 2 ≤ N) (hk : 0 < k) (hd : 0 < d)
    (hs : (N-k)/(N-1) < s) (h1 : cas N 1*d*s ≤ V₁) (hv : Vk ≤ cas N k*d) :
    Vk < k*V₁ := by
  have hp : 0 < N := by linarith
  have hh := (div_lt_iff₀ (show 0 < N-1 by linarith)).mp hs
  refine hv.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h1 hk.le))
  unfold cas
  field_simp
  nlinarith only [hh,mul_lt_mul_of_pos_right hh (show 0 < N+1 by linarith)]

theorem examples : cutoff 2 = 3/16 ∧ cutoff 3 = 4/15 ∧ cutoff 4 = 5/16 ∧
    cutoff 7 = 8/21 ∧ cutoff 11 = 60/143 := by
  norm_num [cutoff,g]

end YM.Colors

#print axioms YM.Colors.scale
#print axioms YM.Colors.compression
#print axioms YM.Colors.ball
#print axioms YM.Colors.sectors
#print axioms YM.Colors.binding
#print axioms YM.Colors.examples
