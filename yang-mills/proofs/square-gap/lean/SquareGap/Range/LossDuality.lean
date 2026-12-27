module

public import SquareGap.Range.PinnedSquare

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

namespace Results.YMSquareBound.Range

namespace Pin

lemma downhill {V : Type*} [Nonempty V] (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    {k d : ℝ} (hk : 0 ≤ k) (s : ∀ x, ∃ y, d ≤ k * (f x - f y)) : d ≤ 0 := by
  by_contra! h
  have b : BddBelow (Set.range fun x => k * f x) := ⟨0, by
    rintro z ⟨x, rfl⟩
    exact mul_nonneg hk (hf _)⟩
  obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt (f := fun x => k * f x) (lt_add_of_pos_right _ h)
  obtain ⟨y, hy⟩ := s x
  linarith only [hx, hy, ciInf_le b y]

variable {E : Type*} [Fintype E] [DecidableEq E] {S : Fun E}

lemma total_lower {l : E → ℝ} (loss : HasLoss S l) (G : Fun E) :
    ∑ i, (1 - l i) * (heatBath S).energy i G ≤ (heatBath S).form ((heatBath S).gen G) ((heatBath S).gen G) := by
  simp only [sub_mul, one_mul, sum_sub_distrib, HeatBath.form_gen_gen]
  linarith only [loss G]

lemma dual_step (F G : Fun E) (i : E) {a : ℝ} (ha : 0 < a) :
    2 * (heatBath S).form ((heatBath S).rest i G) ((heatBath S).rest i F) ≤
      a * (heatBath S).energy i G + (heatBath S).energy i F / a := by
  set B := heatBath S
  have p := B.nonneg (a • (B.rest i G) - B.rest i F)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    B.symm (B.rest i F) (B.rest i G)] at p
  rw [← sub_le_iff_le_add', le_div_iff₀ ha]
  unfold HeatBath.energy
  linarith only [p]

lemma residual {l : E → ℝ} (loss : HasLoss S l) (cost : ∀ i, l i < 1) (F G : Fun E) :
    (heatBath S).form F F - (∑ i, (heatBath S).energy i F / (1 - l i)) ≤
      (heatBath S).form (F - (heatBath S).gen G) (F - (heatBath S).gen G) := by
  set B := heatBath S
  have h := sum_le_sum (s := univ) (fun i _ => dual_step (S := S) F G i (sub_pos.mpr (cost i)))
  rw [← mul_sum, ← B.form_gen, sum_add_distrib] at h
  simp only [map_sub, LinearMap.sub_apply, B.symm F (B.gen G)]
  linarith only [h, total_lower loss G]

lemma dense (S : Fun E) (F : Fun E) (hF : (heatBath S).form F (heatBath S).one = 0)
    {d : ℝ} (hd : ∀ G, d ≤ (heatBath S).form (F - (heatBath S).gen G) (F - (heatBath S).gen G)) :
    d ≤ 0 := by
  set B := heatBath S
  obtain ⟨M, hM, erg⟩ := ergodic S
  let k := (Fintype.card E : ℝ) + 1
  have hk : 0 < k := by unfold k; positivity
  apply downhill (fun G => B.form (F - B.gen G) (F - B.gen G)) (fun _ => B.nonneg _) (mul_nonneg hM hk.le)
  intro G
  let U := F - B.gen G
  have u0 : B.form U B.one = 0 := by
    unfold U
    rw [map_sub, LinearMap.sub_apply, hF, B.form_gen_one, sub_self]
  refine ⟨G + k⁻¹ • U, ?_⟩
  have eq : F - B.gen (G + k⁻¹ • U) = U - k⁻¹ • B.gen U := by
    rw [map_add, map_smul, ← sub_sub]
  rw [eq]
  change d ≤ M * k * (B.form U U - _)
  apply (hd G).trans
  apply (erg U u0).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hM
  have rough : B.form (B.gen U) (B.gen U) ≤ k * B.form (B.gen U) U := by
    rw [B.form_gen U U, B.gen_apply]
    apply (B.form_sum_le (fun i => B.rest i U)).trans
    exact mul_le_mul_of_nonneg_right (by unfold k; linarith) (sum_nonneg fun _ _ => B.nonneg _)
  rw [← show B.form (B.gen U) U = ∑ i, B.energy i U from B.form_gen U U]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    B.symm U (B.gen U)]
  field_simp
  linarith only [rough]

theorem variance_bound {l : E → ℝ} (loss : HasLoss S l) (cost : ∀ i, l i < 1)
    (F : Fun E) (hF : (heatBath S).form F (heatBath S).one = 0) :
    (heatBath S).form F F ≤ ∑ i, (heatBath S).energy i F / (1 - l i) :=
  sub_nonpos.mp (dense S F hF (residual loss cost F))

end Pin

end Results.YMSquareBound.Range
