module

public import SquareGap.Range.CharacterScale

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
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [SecondCountableTopology X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {U : X → SU2} {w : X → ℝ}
variable {K : X × X → ℝ}

lemma projector_eq (n : ℕ) (x y : SU2) :
    chebyshevU n (Sheet.dot x y) = ((n : ℝ)+1) *
      ∫ g, chebyshevU n (Sheet.dot g x) * chebyshevU n (Sheet.dot g y) ∂su2Haar := by
  rw [char_projector n n,ite_eq_left rfl,mul_div_cancel₀ _ (show (n : ℝ)+1 ≠ 0 by positivity)]

lemma Positive.char (hK : Positive μ K) (ck : Continuous K) (hU : Continuous U) (n : ℕ) :
    Positive μ (fun p => K p * chebyshevU n (pair U p)) := by
  intro f hf
  let G (g : SU2) (x : X) := chebyshevU n (Sheet.dot g (U x))
  let H (p : X × X) (g : SU2) := f p.1 * f p.2 * (K p * (G g p.1 * G g p.2))
  have gf (g) : Continuous (G g) := (chebyshevU_continuous n).comp
    (Sheet.dot_cont.comp (continuous_const.prodMk hU))
  have gh (g) : 0 ≤ ∫ p, H p g ∂μ.prod μ := hK.sq (gf g) f hf
  have cg : Continuous (Function.uncurry H) := by
    have hg (V : X × X → X) (hV : Continuous V) :
        Continuous (fun p : (X × X) × SU2 => G p.2 (V p.1)) :=
      (chebyshevU_continuous n).comp (Sheet.dot_cont.comp
        (continuous_snd.prodMk (hU.comp (hV.comp continuous_fst))))
    exact ((((hf.comp continuous_fst).mul (hf.comp continuous_snd)).comp continuous_fst).mul
      ((ck.comp continuous_fst).mul ((hg _ continuous_fst).mul (hg _ continuous_snd))))
  have h : 0 ≤ ∫ g, ∫ p, H p g ∂μ.prod μ ∂su2Haar := integral_nonneg gh
  rw [← integral_integral_swap (fin_int cg)] at h
  refine (mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) h).trans_eq ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [H,G,integral_const_mul,pair]
  rw [projector_eq n (U p.1) (U p.2)]
  ring

lemma Positive.series (hK : Positive μ K) (ck : Continuous K) (hU : Continuous U)
    {N : ℕ} {a : ℕ → ℝ} {F : SU2 → SU2 → ℝ}
    (hn : ∀ i, 0 ≤ a i) (hs : ∀ x y, HasSum
      (fun i => a i * chebyshevU (i+N) (Sheet.dot x y)) (F x y)) :
    Positive μ (fun p => K p * F (U p.1) (U p.2)) := by
  intro f hf
  let z (p : X × X) := f p.1 * f p.2 * K p
  have cz : Continuous z := ((hf.comp continuous_fst).mul (hf.comp continuous_snd)).mul ck
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn cz.continuousOn
  have sm := (hs 1 1).summable
  simp only [dot_refl,chebyshevU_one] at sm
  let T (i : ℕ) (p : X × X) := z p * (a i * chebyshevU (i+N) (pair U p))
  let L (i : ℕ) := B * (a i * (((i+N : ℕ) : ℝ)+1))
  have b (i : ℕ) (p : X × X) : ‖T i p‖ ≤ L i := by
    have q : |pair U p| ≤ 1 := by rw [pair,Sheet.dot_trace]; exact SU2.abs_normTrace_le_one _
    unfold T
    rw [norm_mul]
    refine mul_le_mul (hB _ (Set.mem_univ _)) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans (hB p (Set.mem_univ _)))
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn i)]
    exact mul_le_mul_of_nonneg_left (abs_chebyshevU_le_of_abs_le_one _ q) (hn _)
  simp_rw [← mul_assoc]
  have s : HasSum (fun i => ∫ p, T i p ∂μ.prod μ)
      (∫ p, z p * F (U p.1) (U p.2) ∂μ.prod μ) := by
    apply hasSum_integral_of_dominated_convergence (fun i _ => L i)
    · exact fun i => (cz.mul (continuous_const.mul
        ((chebyshevU_continuous _).comp (pair_cont hU)))).aestronglyMeasurable
    · exact fun i => ae_of_all _ (b i)
    · exact ae_of_all _ (fun _ => sm.mul_left B)
    · exact integrable_const _
    exact ae_of_all _ (fun p => (hs _ _).mul_left (z p))
  refine HasSum.nonneg ?_ s
  intro i
  refine (mul_nonneg (hn i) (hK.char ck hU (i+N) _ hf)).trans_eq ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold T z
  ring

variable {a b : ℝ}

lemma remainder_series (hb : 0 ≤ b) (N : ℕ) (x y : SU2) :
    HasSum (fun k : ℕ => (((k+N : ℕ) : ℝ)+1) * su2WilsonRatio b (k+N) *
      chebyshevU (k+N) (Sheet.dot x y)) (tailKernel N b x y) :=
  (hasSum_nat_add_iff' N).mpr (char_series hb x y)

lemma Positive.tail (hK : Positive μ K) (ck : Continuous K) (hU : Continuous U)
    (hb : 0 ≤ b) (N : ℕ) :
    Positive μ (fun p => K p * tailKernel N b (U p.1) (U p.2)) :=
  hK.series ck hU (fun _ => mul_nonneg (by positivity) (ratio_nn hb _)) (remainder_series hb N)

lemma Positive.tail_order (hK : Positive μ K) (ck : Continuous K) (hU : Continuous U)
    (ha : 0 ≤ a) (hb : a ≤ b) (N : ℕ) :
    Positive μ (fun p => K p * (su2Mean a ^ N * tailKernel N b (U p.1) (U p.2) -
      su2Mean b ^ N * tailKernel N a (U p.1) (U p.2))) := by
  let c (k : ℕ) := (((k+N : ℕ) : ℝ)+1) * (su2Mean a ^ N * su2WilsonRatio b (k+N) -
    su2Mean b ^ N * su2WilsonRatio a (k+N))
  have p (k) : 0 ≤ c k :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (filtered_scale ha hb N k))
  refine hK.series (F := fun x y =>
    su2Mean a ^ N * tailKernel N b x y - su2Mean b ^ N * tailKernel N a x y)
      (N := N) ck hU p ?_
  intro x y
  refine (((remainder_series (ha.trans hb) N x y).mul_left (su2Mean a ^ N)).sub
    ((remainder_series ha N x y).mul_left (su2Mean b ^ N))).congr_fun ?_
  intro k
  unfold c
  ring

lemma tail_one (b : ℝ) (x y : SU2) : tailKernel 1 b x y = Sheet.kernel b x y := by
  simp [tailKernel,su2WilsonRatio_zero,chebyshevU,Sheet.kernel]

lemma Positive.excess_order (hK : Positive μ K) (ck : Continuous K) (hU : Continuous U)
    (ha : 0 ≤ a) (hb : a ≤ b) :
    Positive μ (fun p => K p * (su2Mean a * Sheet.kernel b (U p.1) (U p.2) -
      su2Mean b * Sheet.kernel a (U p.1) (U p.2))) := by
  simpa only [tail_one,pow_one] using hK.tail_order ck hU ha hb 1

theorem tail_order : TailOrder := by
  intro a b ha hb N n u c
  have h := (unit_pos (μ := (Measure.count : Measure (Fin n)))).tail_order
    continuous_const (continuous_of_discreteTopology (f := u))
    ha hb N c continuous_of_discreteTopology
  rw [integral_prod] at h
  · simpa only [integral_count,one_mul] using h
  exact fin_int continuous_of_discreteTopology

end Results.YMSquareBound.Range.Ball
