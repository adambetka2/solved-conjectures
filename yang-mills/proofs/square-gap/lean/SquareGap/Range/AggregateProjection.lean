module

public import SquareGap.Range.StapleProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Gromov.Quantum.ThermalScale (ci cp)
open YMMassGap.Opposite.Field YMMassGap.ScaleAnomaly YMMassGap.Strings

namespace Results.YMSquareBound.Range.Ball
open scoped RealInnerProductSpace
open Layers
open Sheet (dot density)

variable {S : Fun (Fin 4)} {i j k l : Fin 4} {b : ℝ} {h : Fin 4 → Fin 4 → ℝ}

lemma lift_sq (F : State S) :
    ‖liftMap S F‖^2 = gibbsExpect S (fun U => F.un U ^ 2) := by
  rw [← real_inner_self_eq_norm_sq,inner_lift,form_apply]
  simp only [sq]

lemma lift_one (F : State S) :
    ⟪liftMap S F,(layers S).one⟫ = gibbsExpect S F.un := by
  change ⟪liftMap S F,liftMap S (show State S from (1 : Fun (Fin 4)))⟫ = _
  rw [inner_lift,form_apply]
  change gibbsExpect S (fun U => F.un U * 1) = _
  simp only [mul_one]

lemma lift_shift (F G : State S) (hg : (layers S).P (others i) (liftMap S F) = liftMap S G)
    (z : ℝ) :
    ‖(layers S).P (others i) (liftMap S F)‖^2 - ⟪liftMap S F,(layers S).one⟫^2 ≤
      gibbsExpect S (fun U => (G.un U-z)^2) := by
  have he : ⟪(layers S).P (others i) (liftMap S F),(layers S).one⟫ =
      ⟪liftMap S F,(layers S).one⟫ := by
    rw [inner_P,P_of_mem _ (one_mem _ _)]
  rw [← he,hg,lift_sq,lift_one]
  exact shift_min _ G.un.continuous _

lemma aggregate_dense (hb : 0 ≤ b) (hu : b ≤ 13/20) (hh : ∀ i, √(qnormSq (h i)) ≤ 13/4)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (F : State (squareAction b h)) (hF : F ∈ free _ {i}) :
    let S := squareAction b h
    ‖(layers S).P (others i) (liftMap S F)‖^2 - ⟪liftMap S F,(layers S).one⟫^2 ≤
      aggregateRate b (√(qnormSq (h i))) (amplitude h i) * ‖liftMap S F‖^2 := by
  intro S
  let r (a : Fin 4) := √(qnormSq (h a))
  have hr (a) : PinSize (r a) := ⟨Real.sqrt_nonneg _,hh a⟩
  choose d hd using (fun a => exists_dir (h a))
  have ht := square_interacts b i hd
  have law := square_law ij ik il jk jl kl b hd
  obtain ⟨f,hf⟩ := single_obs hF
  let g := regression (r i) b (d i) f
  let G : State S := (⟨fun U => g (staple i U),g.continuous.comp (staple_cont i)⟩ : Fun (Fin 4))
  have hg := regression_project (G := G) ht f hf (fun _ => rfl)
  obtain ⟨z,hz⟩ := three_pin_bound (hr i).1 (d i) (staple i d) f (hr j) (hr k) (hr l) hb hu
  refine (lift_shift F G hg z).trans ?_
  rw [lift_sq]
  have hm : amplitude h i = averageSize (r j) (r k) (r l) := by
    rw [amplitude,erase_three ij ik il jk jl kl,prod_insert (by simp [jk,jl]),
      prod_insert (by simp [kl]),prod_singleton,← mul_assoc]
    rfl
  change gibbsExpect (squareAction b h) (fun U => (g (staple i U)-z)^2) ≤ _
  simp_rw [hf,hm]
  rw [law (fun _ y => (g y-z)^2) (((g.continuous.sub continuous_const).pow 2).comp continuous_snd),
    law (fun x _ => f x ^2) ((f.continuous.pow 2).comp continuous_fst), mul_left_comm (aggregateRate _ _ _)]
  exact mul_le_mul_of_nonneg_left hz (scaleFactor_pos _ _ _).le

theorem aggregate_bound : AggregateBound := by
  intro b hb hu h hh i F hF h0
  let S := squareAction b h
  let L := layers S
  let w := aggregateRate b (√(qnormSq (h i))) (amplitude h i)
  have he : ‖L.P (others i) F‖^2 - ⟪F,L.one⟫^2 ≤ w * ‖F‖^2 := by
    refine closure_minimal
      (t := {x : Space S | ‖L.P (others i) x‖^2 - ⟪x,L.one⟫^2 ≤ w * ‖x‖^2}) ?_ ?_ hF
    · rintro _ ⟨G,hG,rfl⟩
      obtain ⟨j,ji⟩ := exists_ne i
      obtain ⟨kl,ki,kj,li,lj,_⟩ := rest_spec i j ji.symm
      exact aggregate_dense hb hu hh ji.symm ki.symm li.symm kj.symm lj.symm kl G hG
    exact isClosed_le (((L.P (others i)).continuous.norm.pow 2).sub
      ((continuous_id.inner continuous_const).pow 2)) (continuous_const.mul (continuous_id.norm.pow 2))
  change ⟪F,L.one⟫ = 0 at h0
  rw [h0,zero_pow (by decide : 2 ≠ 0),sub_zero] at he
  exact he

end Results.YMSquareBound.Range.Ball
