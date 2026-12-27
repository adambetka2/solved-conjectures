module

public import SquareGap.Range.StapleLaw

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

variable {E : Type} [Fintype E] {S : Fun E} {r : E → ℝ} {d : E → SU2}
variable {b a : ℝ} {u : SU2} {x y : (E → SU2) → SU2}

def Interacts (S : Fun E) (r : E → ℝ) (d : E → SU2) (b : ℝ)
    (x y : (E → SU2) → SU2) : Prop :=
  ∀ U, S U = b * dot (x U) (y U) + ∑ j, r j * dot (U j) (d j)

def scaleFactor (S : Fun E) (r : E → ℝ) (b : ℝ) :=
  (Sheet.single b * ∏ j, Sheet.single (r j)) / gibbsPartition S

lemma scaleFactor_pos [DecidableEq E] (S : Fun E) (r : E → ℝ) (b : ℝ) : 0 < scaleFactor S r b :=
  div_pos (mul_pos (Sheet.single_pos _) (prod_pos fun _ _ => Sheet.single_pos _))
    (gibbsPartition_pos (measurable _) (bounded _))

lemma Interacts.expect (h : Interacts S r d b x y) (F : (E → SU2) → ℝ) :
    gibbsExpect S F = scaleFactor S r b *
      pinAvg r d (fun U => F U * density b (y U) (x U)) := by
  rw [gibbsExpect,scaleFactor,div_eq_inv_mul, mul_assoc,pinAvg]
  apply congrArg ((gibbsPartition S)⁻¹ * ·)
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only [gibbsWeight,pinField,density]
  rw [h,Real.exp_add,Real.exp_sum,prod_div_distrib]
  have p := Sheet.single_pos b
  have q : 0 < ∏ j, Sheet.single (r j) := prod_pos fun _ _ => Sheet.single_pos _
  field_simp

def linkRow (a b : ℝ) (u : SU2) (F : SU2 → SU2 → ℝ) (y : SU2) :=
  ∫ x, F x y * density b y x * density a u x ∂su2Haar

def jointTest (a b : ℝ) (u : SU2) (K : SU2 → ℝ) (F : SU2 → SU2 → ℝ) :=
  ∫ y, linkRow a b u F y * K y ∂su2Haar

abbrev Smooth (F : SU2 → SU2 → ℝ) := Continuous (fun p : SU2 × SU2 => F p.1 p.2)

variable {F : SU2 → SU2 → ℝ}

lemma linkRow_cont (a b : ℝ) (u : SU2) (hf : Smooth F) :
    Continuous (linkRow a b u F) :=
  cp (((hf.comp continuous_swap).mul (Sheet.density_cont b)).mul
    ((Sheet.density_fixed a u).comp continuous_snd))

variable [DecidableEq E]

lemma Interacts.row {i : E} (h : Interacts S r d b (fun U => U i) y)
    (hc : Continuous y) (hy : ∀ U u, y (Function.update U i u) = y U) (hf : Smooth F) :
    gibbsExpect S (fun U => F (U i) (y U)) =
      scaleFactor S r b * pinAvg r d (fun U => linkRow (r i) b (d i) F (y U)) := by
  have c : Continuous (fun U => F (U i) (y U) * density b (y U) (U i)) :=
    (hf.comp ((continuous_apply (A := fun _ : E => SU2) i).prodMk hc)).mul
      ((Sheet.density_cont b).comp (hc.prodMk (continuous_apply (A := fun _ : E => SU2) i)))
  rw [h.expect,pinAvg_step r d i c]
  simp only [Function.update_self,hy]
  rfl

def JointLaw (S : Fun E) (x y : (E → SU2) → SU2) (C a b : ℝ) (u : SU2) (K : SU2 → ℝ) :=
  ∀ F, Smooth F → gibbsExpect S (fun U => F (x U) (y U)) = C * jointTest a b u K F

lemma square_interacts {h : Fin 4 → Fin 4 → ℝ} {r : Fin 4 → ℝ} {d : Fin 4 → SU2}
    (b : ℝ) (i : Fin 4) (hd : ∀ j, h j = fun x => r j * (d j).1 x) :
    Interacts (squareAction b h) r d b (fun U => U i) (staple i) := by
  intro U
  have hs := square_staple U i (U i)
  rw [Function.update_eq_self] at hs
  change b * SU2.normTrace (square U) + ∑ j, qdot (U j).1 (h j) = _
  rw [hs]
  congr 1
  exact sum_congr rfl fun j _ => by rw [hd]; unfold dot qdot; ring

lemma square_law {h : Fin 4 → Fin 4 → ℝ} {r : Fin 4 → ℝ} {d : Fin 4 → SU2}
    {i j k l : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (b : ℝ)
    (hd : ∀ j, h j = fun x => r j * (d j).1 x) :
    JointLaw (squareAction b h) (fun U => U i) (staple i)
      (scaleFactor (squareAction b h) r b) (r i) b (d i)
      (fun y => tripleDensity (r j) (r k) (r l) y (staple i d)) := by
  intro F hf
  rw [(square_interacts b i hd).row (staple_cont i) (staple_off i) hf]
  unfold jointTest
  rw [pin_staple r d ij ik il jk jl kl (linkRow_cont (r i) b (d i) hf)]

end Results.YMSquareBound.Range.Ball
