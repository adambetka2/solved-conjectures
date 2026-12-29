module

public import CoverEntropy.EntropyLimit
public import ExpanderCutoff.Subadditive

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset ExpanderCutoff Real

variable {V : Type} [Fintype V]

theorem test_distance (f p q : V → ℝ) (L δ : ℝ) (hf : ∀ x, |f x| ≤ L)
    (hL : 0 ≤ L) (h : tvDist p q ≤ δ) :
    |(∑ y, p y * f y) - ∑ y, q y * f y| ≤ 2 * δ * L := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y, |p y - q y| * L := by
      refine sum_le_sum fun y _ => ?_
      rw [← sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by unfold tvDist at h; linarith) hL

namespace Cover

variable {d : ℕ} (G : Cover d)

theorem project_heat (t : ℝ) (x : Fin G.up.size) (f : Fin G.base.size → ℝ) :
    ∑ y, G.up.kernel.heatKernel t x y * f (G.proj y) =
      ∑ z, G.base.kernel.heatKernel t (G.proj x) z * f z := by
  have hp (n : ℕ) (u : Fin G.base.size → ℝ) :
      ∑ y, (G.up.kernel.P ^ n) x y * u (G.proj y) =
        ∑ z, (G.base.kernel.P ^ n) (G.proj x) z * u z := by
    induction n generalizing u with
    | zero => simp [Matrix.one_apply,ite_mul]
    | succ n ih =>
      simp only [pow_succ, Matrix.mul_apply,sum_mul,mul_assoc]
      rw [sum_comm, sum_comm (f := fun z b => (G.base.kernel.P ^ n) (G.proj x) b *
        (G.base.kernel.P b z * u z))]
      simp only [← mul_sum]
      have he (a) : ∑ y, G.up.kernel.P a y * u (G.proj y) =
          ∑ z, G.base.kernel.P (G.proj a) z * u z := by
        simpa only [G.up.kernel.symm _ a,G.base.kernel.symm _ (G.proj a),
          mul_comm (u _)] using G.projected u a
      simp only [he]
      exact ih (fun b => ∑ z, G.base.kernel.P b z * u z)
  let w (n : ℕ) := Real.exp (-t) * (t ^ n / n.factorial)
  have he : HasSum (fun n => ∑ y, w n * (G.up.kernel.P ^ n) x y * f (G.proj y))
      (∑ y, G.up.kernel.heatKernel t x y * f (G.proj y)) :=
    hasSum_sum (f := fun y n => w n * (G.up.kernel.P ^ n) x y * f (G.proj y))
      fun y _ => (G.up.kernel.heatKernel_poisson_hasSum t x y).mul_right _
  have hb : HasSum (fun n => ∑ z, w n * (G.base.kernel.P ^ n) (G.proj x) z * f z)
      (∑ z, G.base.kernel.heatKernel t (G.proj x) z * f z) :=
    hasSum_sum (f := fun z n => w n * (G.base.kernel.P ^ n) (G.proj x) z * f z)
      fun z _ => (G.base.kernel.heatKernel_poisson_hasSum t (G.proj x) z).mul_right _
  exact he.unique (hb.congr_fun fun n => by simp only [mul_assoc, ← mul_sum,hp])

theorem compare_starts {t L δ : ℝ}
    (hbase : ∀ z, tvDist (G.base.kernel.heatKernel t z) (fun _ => 1 / (G.base.size : ℝ)) ≤ δ)
    (f : Fin G.up.size → ℝ) (hc : ConstantOn G.proj f)
    (hf : ∀ x, |f x| ≤ L) (hL : 0 ≤ L) (x y : Fin G.up.size) :
    ∑ z, G.up.kernel.heatKernel t x z * f z ≤
      (∑ z, G.up.kernel.heatKernel t y z * f z) + 4 * δ * L := by
  choose v hv using G.onto
  let g := f ∘ v
  have he : f = fun z => g (G.proj z) := funext fun z => hc _ _ (hv (G.proj z)).symm
  have hh (a) := abs_le.mp (test_distance g _ _ L δ (fun z => hf (v z)) hL (hbase (G.proj a)))
  rw [he,G.project_heat t x g,G.project_heat t y g]
  linarith [(hh x).2,(hh y).1]

theorem heat_symmetry (t : ℝ) (σ : G.up.graph ≃g G.up.graph) (x y : Fin G.up.size) :
    G.up.kernel.heatKernel t (σ x) (σ y) = G.up.kernel.heatKernel t x y := by
  let _ := G.up.dec
  have hp (n : ℕ) (z : Fin G.up.size) :
      (G.up.kernel.P ^ n) (σ x) (σ z) = (G.up.kernel.P ^ n) x z := by
    induction n generalizing z with
    | zero => simp [Matrix.one_apply,σ.injective.eq_iff]
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply,
        ← Equiv.sum_comp σ.toEquiv (fun j => (G.up.kernel.P ^ n) (σ x) j * G.up.kernel.P j (σ z))]
      refine sum_congr rfl fun a _ => ?_
      change (G.up.kernel.P ^ n) (σ x) (σ a) * G.up.kernel.P (σ a) (σ z) = _
      rw [ih,G.up.transition,G.up.transition]
      simp only [σ.map_adj_iff]
  exact (G.up.kernel.heatKernel_poisson_hasSum t _ _).unique
    ((G.up.kernel.heatKernel_poisson_hasSum t x y).congr_fun fun n => by rw [hp])

theorem kl_to_base (hd : 3 ≤ d) {t δ : ℝ} (ht : 0 < t)
    (hbase : ∀ z, tvDist (G.base.kernel.heatKernel t z) (fun _ => 1 / (G.base.size : ℝ)) ≤ δ)
    (x : Fin G.up.size) :
    kl (G.up.kernel.heatKernel t x) (fun _ => 1 / (G.up.size : ℝ)) ≤
      kl (G.up.kernel.heatKernel t x) (liftLaw G.proj (G.up.kernel.heatKernel t x)) +
        1 + 4 * δ * Real.log G.up.size := by
  let N := (G.up.size : ℝ)
  let p := G.up.kernel.heatKernel t x
  let w := liftLaw G.proj p
  let f (z) := max (Real.log (N * w z)) 0
  have hn : 1 ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ G.up.size from Nat.succ_le_of_lt (Nat.zero_lt_of_lt x.isLt))
  have hn0 := zero_lt_one.trans_le hn
  have hp : ∀ z, 0 < p z := G.up.heat_pos hd ht x
  have hw (z) : 0 < w z := lift_pos _ (fun i => (hp i).le) (hp z)
  have hw1 : ∑ z, w z = 1 := (lift_sum _ _).trans (G.up.kernel.heatKernel_row_sum t x)
  have hf (z) : |f z| ≤ log N := by
    have hu : w z ≤ 1 := (single_le_sum (fun i _ => (hw i).le) (mem_univ z)).trans_eq hw1
    rw [abs_of_nonneg (show 0 ≤ f z from le_max_right _ _)]
    exact max_le (Real.log_le_log (mul_pos hn0 (hw z)) (mul_le_of_le_one_right hn0.le hu))
      (Real.log_nonneg hn)
  have hc : ConstantOn G.proj f := by
    intro i j hij
    exact congrArg (fun a => max (log (N * a)) 0) (lift_constant G.proj p i j hij)
  have hs : ∑ z, f z ≤ N := by
    calc
      _ ≤ ∑ z, N * w z := sum_le_sum fun z _ => max_le
        (Real.log_le_sub_one_of_pos (mul_pos hn0 (hw z)) |>.trans (by linarith)) (mul_pos hn0 (hw z)).le
      _ = _ := by rw [← mul_sum,hw1,mul_one]
  have hmean : ∑ z, p z * f z ≤ 1 + 4 * δ * log N := by
    have hall := sum_le_sum (s := univ) (fun y _ =>
      G.compare_starts hbase f hc hf (Real.log_nonneg hn) x y)
    rw [sum_const,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,
      sum_comm] at hall
    simp only [← sum_mul,G.up.kernel.heatKernel_col_sum,one_mul] at hall
    apply le_of_mul_le_mul_left _ hn0
    exact hall.trans (by rw [mul_add,mul_one]; exact add_le_add_left hs _)
  have he (z) : p z * log (p z / (1 / N)) ≤
      p z * log (p z / w z) + p z * f z := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp z).le
    apply le_trans _ (add_le_add_right (le_max_left _ _) _)
    rw [log_div (hp z).ne' (one_div_ne_zero hn0.ne'),log_div (hp z).ne' (hw z).ne',
        log_mul hn0.ne' (hw z).ne',one_div,log_inv]
    exact le_of_eq (by ring)
  have hh := sum_le_sum (s := univ) fun z _ => he z
  rw [sum_add_distrib] at hh
  change _ ≤ kl p w + 1 + 4 * δ * log N
  rw [add_assoc]
  exact hh.trans (add_le_add_right hmean _)

theorem uniform_deficit (hd : 3 ≤ d) {t δ : ℝ} (ht : 0 < t)
    (hbase : ∀ z, tvDist (G.base.kernel.heatKernel t z) (fun _ => 1 / (G.base.size : ℝ)) ≤ δ)
    (x : Fin G.up.size) :
    kl (G.up.kernel.heatKernel t x) (fun _ => 1 / (G.up.size : ℝ)) ≤
      deficit G.proj (G.up.kernel.heatKernel t) + 1 + 4 * δ * Real.log G.up.size := by
  let u := fun _ : Fin G.up.size => 1 / (G.up.size : ℝ)
  have he (y) : kl (G.up.kernel.heatKernel t x) u = kl (G.up.kernel.heatKernel t y) u := by
    obtain ⟨σ,rfl⟩ := G.transitive x y
    unfold kl
    conv_rhs => rw [← Equiv.sum_comp σ.toEquiv]
    refine sum_congr rfl fun z _ => ?_
    change _ = G.up.kernel.heatKernel t (σ x) (σ z) *
      Real.log (G.up.kernel.heatKernel t (σ x) (σ z) / u z)
    rw [G.heat_symmetry]
  have : Nonempty (Fin G.up.size) := ⟨x⟩
  have hn : (0 : ℝ) < Fintype.card (Fin G.up.size) := by positivity
  have h := sum_le_sum (s := univ) (fun y _ => (he y).trans_le (G.kl_to_base hd ht hbase y))
  rw [sum_const, sum_add_distrib, sum_add_distrib,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at h
  have hh := div_le_div_of_nonneg_right h hn.le
  rw [mul_div_cancel_left₀ _ hn.ne',add_div,add_div,
    mul_div_cancel_left₀ _ hn.ne',mul_div_cancel_left₀ _ hn.ne'] at hh
  exact hh

end Cover
end CoverEntropy
end
