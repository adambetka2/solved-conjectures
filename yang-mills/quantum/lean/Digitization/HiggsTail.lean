module

public import Digitization.ConcreteShellSystem

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace
open Finset
open Digitization.AgmonWeight Digitization.ChargedMatter

namespace Digitization.ConcreteShellSystem

variable {N V M P B : ℕ} [Fact (2 ≤ N)] {g γ J C : ℝ}

def higgsRate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (sys : HiggsShellSystem H M P) : ℝ :=
  min (1 / (2 * ((sys.Jstep : ℝ) + 1)))
    (1 / (8 * ((sys.Jstep : ℝ) + 1) *
      Real.sqrt ((sys.C_coup * ((sys.kMax : ℝ) + 1) * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ)) *
        (1 + sys.kUpper * ((sys.Jstep : ℝ) + 1) ^ 2) + 1)))

def HiggsKineticBounds : Prop :=
  ∀ {N V M P B : ℕ} [Fact (2 ≤ N)] {g γ J C : ℝ}
    {G : HiggsLattice N V M P}
    {sys : HiggsShellSystem (MultiPolySpace N (V + M) B) (V + M) (P + M)},
    HiggsGalerkin G g γ J C sys →
    ∀ (Win : Submodule ℂ (MultiPolySpace N (V + M) B)) (E : ℝ), 0 ≤ E →
    (∀ ψ ∈ Win, higgsHamiltonian G B g γ J ψ ∈ Win) →
    (∀ ψ ∈ Win, ‖higgsHamiltonian G B g γ J ψ‖ ≤ E * ‖ψ‖) →
    ∀ (e : Fin (V + M)) (R : ℝ), 0 ≤ R → ∀ φ ∈ Win,
      let a := higgsRate sys
      let k := G.energyCoeff g γ J e
      let r := Real.sqrt k
      let K := 2 * k + 12 / a + 576 * k / a ^ 2
      let L := Real.sqrt 2 * K * Real.exp (2 * a * (E + (sys.C0 + 1))) * ‖φ‖
      let Q := ∑ j ∈ sys.shells.filter (fun j => R < r * ((j e : ℝ) + 1)), sys.Q j
      let T : MultiPolySpace N (V + M) B →L[ℂ] _ := multiKinOp k e
      0 < a ∧ ‖T φ‖ ≤ L ∧
        ‖(T - (R ^ 2 : ℂ) • 1) (Q φ)‖ ≤
          L * Real.exp (-(a / 2) * k⁻¹ * agmonF (r * max (R - r) 0))

private lemma norm_diag {x y : MultiPolySpace N M B} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b, ‖x.ofLp b‖ ≤ c * ‖y.ofLp b‖) : ‖x‖ ≤ c * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h b) 2

private lemma higgs_multiplier {a k μ R : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hμ : 0 ≤ μ) (j : ℕ) (hj : Real.sqrt μ ≤ (j : ℝ) + 1)
    (hR : 0 ≤ R) (hex : R < Real.sqrt k * ((j : ℝ) + 1)) :
    |k * μ - R ^ 2| ≤ (2 * k + 12 / a + 576 * k / a ^ 2) *
      Real.exp (-(a / 2) * k⁻¹ * agmonF (Real.sqrt k * max (R - Real.sqrt k) 0)) *
      Real.exp (agmonPhi a (Real.sqrt k) j) := by
  have hr := Real.sqrt_pos.mpr hk
  have hb : |k * μ - R ^ 2| ≤ k * ((j : ℝ) + 1) ^ 2 := by
    have hu := pow_le_pow_left₀ (Real.sqrt_nonneg μ) hj 2
    rw [Real.sq_sqrt hμ] at hu
    have ht := pow_le_pow_left₀ hR hex.le 2
    rw [mul_pow, Real.sq_sqrt hk.le] at ht
    exact abs_le.mpr ⟨by linarith [mul_nonneg hk.le hμ], by linarith [mul_le_mul_of_nonneg_left hu hk.le, sq_nonneg R]⟩
  have he := shell_energy_le_exp_half_variable ha hr j
  rw [Real.sq_sqrt hk.le] at he
  refine (hb.trans he).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have ht : max (R - Real.sqrt k) 0 ≤ Real.sqrt k * (j : ℝ) :=
    max_le (by linarith) (by positivity)
  have heq : Real.sqrt k * max (R - Real.sqrt k) 0 ≤ k * (j : ℝ) := by
    simpa only [← mul_assoc, Real.mul_self_sqrt hk.le] using mul_le_mul_of_nonneg_left ht hr.le
  have hm := agmonF_mono (show 0 ≤ Real.sqrt k * max (R - Real.sqrt k) 0 by positivity)
    (show 0 ≤ k * (j : ℝ) by positivity) heq
  unfold agmonPhi
  rw [Real.sq_sqrt hk.le]
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ a * k⁻¹ by positivity)]

theorem higgs_kinetic_bounds : HiggsKineticBounds := by
  intro N V M P B _ g γ J C G sys hgal Win E hE hinv hnorm e R hR φ hφ
    a k r K L Q T
  have ha : 0 < a := by
    have := sys.hC_coup
    have := sys.hkUpper
    unfold a higgsRate
    apply lt_min <;> positivity
  have hk : 0 < k := by
    have h := sys.hk0 e
    rw [hgal.coefficients] at h
    exact h
  have hr : 0 < r := Real.sqrt_pos.mpr hk
  have hK : 0 ≤ K := by unfold K; positivity
  rw [← hgal.hamiltonian] at hinv hnorm
  let b := ∑ j ∈ sys.shells, agmonPhi a r (j e)
  let W := sys.diagWeight (sys.agmonWeight {e} a b)
  have hw : ‖W φ‖ ≤ Real.sqrt 2 * Real.exp (2 * a * (E + (sys.C0 + 1))) * ‖φ‖ := by
    have h := sys.agmon_uniform_bound Win E hE hinv hnorm {e} b φ hφ
    simp only [card_singleton, Nat.cast_one, mul_one] at h
    exact h
  have hs (c : Fin (V + M) → Fin (polyDim N B)) : multiShellOf c ∈ sys.shells := by
    rw [hgal.shells]
    exact mem_image_of_mem _ (mem_univ c)
  have hW (c : Fin (V + M) → Fin (polyDim N B)) :
      ‖(W φ).ofLp c‖ = Real.exp (agmonPhi a r (multiShellOf c e)) * ‖φ.ofLp c‖ := by
    have hcap : agmonPhi a r (multiShellOf c e) ≤ b := by
      refine single_le_sum (f := fun j => agmonPhi a r (j e)) ?_ (hs c)
      intro j _
      unfold agmonPhi
      exact mul_nonneg (by positivity) (agmonF_nonneg (by positivity))
    have hwj : sys.agmonWeight {e} a b (multiShellOf c) =
        Real.exp (agmonPhi a r (multiShellOf c e)) := by
      unfold HiggsShellSystem.agmonWeight
      rw [sum_singleton, hgal.coefficients]
      exact congrArg Real.exp (min_eq_right hcap)
    unfold W HiggsShellSystem.diagWeight
    rw [hgal.projections, weighted_shell_apply, ite_eq_left (hs c), hwj, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  let Q' (s : ℝ) : MultiPolySpace N (V + M) B →L[ℂ] _ :=
    ∑ j ∈ sys.shells.filter (fun j => s < r * ((j e : ℝ) + 1)), sys.Q j
  have hQ (s : ℝ) (c : Fin (V + M) → Fin (polyDim N B)) :
      (Q' s φ).ofLp c = if s < r * ((multiShellOf c e : ℝ) + 1) then φ.ofLp c else 0 := by
    have h := weighted_shell_apply (sys.shells.filter (fun j => s < r * ((j e : ℝ) + 1)))
      (fun _ => 1) φ c
    unfold Q'
    rw [hgal.projections]
    simpa only [Complex.ofReal_one, one_smul, one_mul, mem_filter, hs c, true_and] using h
  have htail (s : ℝ) (hs0 : 0 ≤ s) :
      ‖(T - (s ^ 2 : ℂ) • 1) (Q' s φ)‖ ≤
        L * Real.exp (-(a / 2) * k⁻¹ * agmonF (r * max (s - r) 0)) := by
    let decay := Real.exp (-(a / 2) * k⁻¹ * agmonF (r * max (s - r) 0))
    have hd : 0 ≤ decay := (Real.exp_pos _).le
    calc
      _ ≤ K * decay * ‖W φ‖ := by
        apply norm_diag (mul_nonneg hK hd)
        intro c
        change ‖((k * polyEigVal N B (c e) : ℝ) : ℂ) * (Q' s φ).ofLp c -
          (s : ℂ) ^ 2 * (Q' s φ).ofLp c‖ ≤ _
        rw [← sub_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, hQ, hW]
        split
        · rename_i hex
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (higgs_multiplier ha hk (polyEigVal_nonneg B (c e)) (multiShellOf c e)
              (Nat.lt_floor_add_one _).le hs0 hex) (norm_nonneg _)
        · rw [norm_zero, mul_zero]; positivity
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left hw (mul_nonneg hK hd)).trans ?_
        change _ ≤ L * decay
        unfold L
        exact le_of_eq (by ring)
  refine ⟨ha, ?_, htail R hR⟩
  have hQ0 : Q' 0 φ = φ := by
    ext c
    rw [hQ, ite_eq_left (by positivity)]
  have h := htail 0 le_rfl
  simpa [hQ0, max_eq_right (show -r ≤ 0 by linarith), agmonF_zero] using h

end Digitization.ConcreteShellSystem
