module

public import MassGap.QuantumRigidity.WilsonBlocking

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.QuantumRigidity.SU2ElectricPacket
open scoped Classical

namespace YMMassGap.VacuumBlock

private def coordinate (i : Fin 5) (g : SU2) : ℝ :=
  ![1,g.1 0,g.1 1,g.1 2,g.1 3] i

private def word {n : ℕ} (i : Fin n → Fin 5) (g : SU2) :=
  ∏ j, coordinate (i j) g

private theorem cont_word {n : ℕ} (i : Fin n → Fin 5) : Continuous (word i) := by
  apply continuous_finsetProd
  intro j _
  generalize i j = k
  change Continuous (fun g => coordinate k g)
  have h (i : Fin 4) : Continuous (fun g : SU2 => g.1 i) :=
    (continuous_apply i).comp continuous_subtypeVal
  fin_cases k <;> simp [coordinate] <;> first | exact continuous_const | exact h _

private theorem packet_expansion (m : ℕ) (u a : SU2) :
    packet m (u * a⁻¹)^2 =
      (∑ i : Fin (2*m) → Fin 5, word i u * word i a) / packetMoment (2*m) := by
  have h : 1 + (u * a⁻¹).1 0 = ∑ j : Fin 5, coordinate j u * coordinate j a := by
    change 1 + SU2.normTrace (u*a⁻¹) = _
    rw [SU2.normTrace_mul_inv]
    simp [Fin.sum_univ_succ, coordinate, SU2.inner]
    ring
  unfold packet
  rw [div_pow, Real.sq_sqrt (packetMoment_pos (2*m)).le, ← pow_mul, Nat.mul_comm m 2,h]
  have e := Fintype.prod_sum (κ := fun _ : Fin (2*m) => Fin 5)
    (fun _ j => coordinate j u * coordinate j a)
  simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin,Finset.prod_mul_distrib] at e
  rw [e]
  rfl

private theorem annihilator {I : Type} [Fintype I] (v : I → SU2 → ℝ)
    (cv : ∀ i, Continuous (v i)) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∃ h : SU2, F (SU2.normTrace h) ≠ 0) ∧
      ∀ i, (∫ u, v i u * F (SU2.normTrace u) ∂su2Haar) = 0 := by
  let J := Fin (Fintype.card I + 1)
  let r (i : J) : ℝ := ((i.val : ℝ) + 1)⁻¹
  have inj : Function.Injective r := by
    intro i j h
    unfold r at h
    exact Fin.ext (by exact_mod_cast add_right_cancel (inv_injective h))
  let L (i : J) (t : ℝ) := ∏ j ∈ Finset.univ.erase i, (t - r j)
  have cl (i : J) : Continuous (L i) :=
    continuous_finsetProd _ (fun j _ => continuous_id.sub continuous_const)
  let W (j : J) (i : I) := ∫ u, v i u * L j (SU2.normTrace u) ∂su2Haar
  have dep : ¬ LinearIndependent ℝ W := by
    intro h
    have d := h.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at d
    omega
  obtain ⟨b,hb,j,hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨fun t => ∑ i, b i * L i t, continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (cl i)), ?_, ?_⟩
  · have hh : r j ^ 2 ≤ 1 := by
      have h : r j ≤ 1 := inv_le_one_of_one_le₀ (by simp)
      have hr : 0 ≤ r j := by unfold r; positivity
      nlinarith
    let u : SU2 := ⟨![r j, √(1 - r j^2),0,0], by
      simp [Real.sq_sqrt (sub_nonneg.mpr hh)]⟩
    refine ⟨u, ?_⟩
    change ∑ i, b i * L i (r j) ≠ 0
    rw [Finset.sum_eq_single j]
    · refine mul_ne_zero hj (Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr ?_)
      exact fun he => (Finset.mem_erase.mp hi).1 (inj he).symm
    · intro i _ hi
      have h : L i (r j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm,Finset.mem_univ _⟩) (sub_self _)
      rw [h,mul_zero]
    · simp
  · intro i
    have h := congrFun hb i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
    have e (u : SU2) : v i u * ∑ j, b j * L j (SU2.normTrace u) =
        ∑ j, b j * (v i u * L j (SU2.normTrace u)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    simp_rw [e]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
      exact h
    · exact fun j _ => (ci ((cv i).mul ((cl j).comp SU2.continuous_normTrace))).const_mul _

theorem packet_null (m : ℕ) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∃ h : SU2, F (SU2.normTrace h) ≠ 0) ∧
      ∀ a : SU2, (∫ u, packet m u^2 * F (SU2.normTrace (u*a)) ∂su2Haar) = 0 := by
  obtain ⟨F,hF,hne,h⟩ := annihilator (word (n := 2*m)) cont_word
  refine ⟨F,hF,hne,fun a => ?_⟩
  have move := integral_su2Haar_mul_right a
    (fun u => packet m (u * a⁻¹)^2 * F (SU2.normTrace u))
  simp only [mul_inv_cancel_right] at move
  rw [move]
  have e (u : SU2) : packet m (u * a⁻¹)^2 * F (SU2.normTrace u) =
      (∑ i : Fin (2*m) → Fin 5, word i a * (word i u * F (SU2.normTrace u))) /
        packetMoment (2*m) := by
    rw [packet_expansion,div_mul_eq_mul_div,Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  simp_rw [e, integral_div]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, h]
    simp
  · exact fun i _ => (ci ((cont_word i).mul (hF.comp SU2.continuous_normTrace))).const_mul _

end YMMassGap.VacuumBlock
