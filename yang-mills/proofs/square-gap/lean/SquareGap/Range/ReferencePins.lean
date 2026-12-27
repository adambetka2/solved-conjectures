module

public import SquareGap.Range.JointPins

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

variable {T : Fun (Fin 2)} {a b p : ℝ} {u c : SU2}

lemma pair_law (ht : ∀ w, T w =
    b * dot (w 0) (w 1) + a * dot (w 0) u + p * dot (w 1) c) :
    JointLaw T (fun w => w 0) (fun w => w 1) (scaleFactor T ![a,p] b) a b u
      (fun y => density p y c) := by
  let r := ![a,p]
  let d := ![u,c]
  have h : Interacts T r d b (fun w => w 0) (fun w => w 1) := by
    intro w
    simp [ht,r,d,Fin.sum_univ_two,add_assoc]
  intro F hf
  rw [h.row (continuous_apply _) (by intros; simp) hf]
  have hc : Continuous (fun w : Fin 2 → SU2 => linkRow a b u F (w 1)) :=
    (linkRow_cont _ _ _ hf).comp (continuous_apply 1)
  change scaleFactor T r b * pinAvg r d (fun w => linkRow a b u F (w 1)) = _
  rw [pinAvg_step r d 1 hc]
  simp only [Function.update_self,pinAvg_const]
  change scaleFactor T r b * (∫ y, linkRow a b u F y * density p c y ∂su2Haar) = _
  simp_rw [Sheet.density_symm p c]
  rfl

lemma reference_pair (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b ≤ 1) (p : ℝ) (u c : SU2) :
    ∃ (T : Fun (Fin 2)) (C q : ℝ), 0 < C ∧
      JointLaw T (fun w => w 0) (fun w => w 1) C a b u (fun y => density p y c) ∧
      Linked T q ∧ q^2 = b^2/4 * cap (max (a-b) 0) := by
  let h : Fin 4 → Fin 4 → ℝ := ![a • u.1,0,0,p • c.1]
  let ι := pairing 0 3 (by decide)
  let k : Fin 2 → ℝ := ![max (a-b) 0,0]
  let T := fibre (squareAction b h) ι 1
  have ht (w) : T w = b * dot (w 0) (w 1) + a * dot (w 0) u + p * dot (w 1) c := by
    change b * SU2.normTrace (square (Function.extend (pairing 0 3 (by decide)) w 1)) +
      ∑ i, qdot (Function.extend (pairing 0 3 (by decide)) w (1 : Fin 4 → SU2) i).1 (h i) = _
    rw [extend_pair]
    simp [square,Fin.sum_univ_succ,Function.update,h,← Sheet.dot_trace]
    unfold dot qdot
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring
  have hp : ∀ m, k m = 0 ∨ k m + b ≤ √(qnormSq (h (ι m))) := by
    intro m
    fin_cases m
    · change max (a-b) 0 = 0 ∨ max (a-b) 0 + b ≤ qnorm (a • u.1)
      rw [qnorm_smul, qnorm_su2, abs_of_nonneg ha]
      rcases le_total a b with h'|h'
      · left; exact max_eq_right (by linarith)
      · right; rw [max_eq_left (by linarith : 0 ≤ a-b)]; linarith
    · exact Or.inl rfl
  have hk : ∀ m, 0 ≤ k m := by intro m; fin_cases m <;> simp [k]
  have hlt : reach b k < 1 := by
    simpa [k,reach] using root_lt (x := a-b) (y := 0) hb hb1
  refine ⟨T,_,_,scaleFactor_pos T ![a,p] b,pair_law ht,linked_square hb hk hlt ι hp 1,?_⟩
  change (b * (root (max (a-b) 0) * root 0))^2 = _
  rw [mul_pow,mul_pow, sq (root _),sq (root _),root_sq,root_sq,cap_zero]
  ring

end Results.YMSquareBound.Range.Ball
