module

public import MassGap.ScaleAnomaly.PlaquetteChessboard
public import Mathlib.Data.Sym.Sym2
public import MassGap.ScaleAnomaly.ClassKernel

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Filter MeasureTheory Topology
open YMMassGap YMMassGap.Strings

namespace YMMassGap.ScaleAnomaly

section PlaquetteIndex

abbrev PlaneIdx : Type := { e : Sym2 (Fin 4) // ¬e.IsDiag }

abbrev Plaq4 (L T : ℕ) : Type := Site4 L T × PlaneIdx

def plane (μ ν : Fin 4) (h : μ ≠ ν) : PlaneIdx := ⟨s(μ, ν), by simpa using h⟩

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma normTrace_plaquette_swap (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    SU2.normTrace (plaquetteHol4 U x μ ν) = SU2.normTrace (plaquetteHol4 U x ν μ) := by
  rw [← SU2.normTrace_inv]
  congr 1
  simp only [plaquetteHol4]
  group

def planeTraces (U : Config4 L T) (x : Site4 L T) : Sym2 (Fin 4) → ℝ :=
  Sym2.lift ⟨fun μ ν => SU2.normTrace (plaquetteHol4 U x μ ν), fun μ ν => normTrace_plaquette_swap U x μ ν⟩

def plaqTrace (a : Plaq4 L T) (U : Config4 L T) : ℝ := planeTraces U a.1 a.2.1

lemma plaqTrace_plane (x : Site4 L T) {μ ν : Fin 4} (h : μ ≠ ν) (U : Config4 L T) :
    plaqTrace (x, plane μ ν h) U = SU2.normTrace (plaquetteHol4 U x μ ν) := rfl

omit [NeZero L] [NeZero T] in
lemma planeIdx_cases {motive : PlaneIdx → Prop} (h : ∀ μ ν (hμν : μ ≠ ν), motive (plane μ ν hμν))
    (e : PlaneIdx) : motive e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ μ ν => exact h μ ν (by simpa using he)

lemma continuous_plaqTrace (a : Plaq4 L T) : Continuous (plaqTrace (L := L) (T := T) a) := by
  obtain ⟨x, e⟩ := a
  induction e using planeIdx_cases with
  | _ μ ν h => exact SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x μ ν)

lemma abs_plaqTrace_le_one (a : Plaq4 L T) (U : Config4 L T) : |plaqTrace a U| ≤ 1 := by
  obtain ⟨x, e⟩ := a
  induction e using planeIdx_cases with
  | _ μ ν h => rw [plaqTrace_plane]; exact SU2.abs_normTrace_le_one _

lemma plaqTrace_gauge (a : Plaq4 L T) (g : Site4 L T → SU2) (U : Config4 L T) :
    plaqTrace a (gaugeTransform4 g U) = plaqTrace a U := by
  obtain ⟨x, e⟩ := a
  induction e using planeIdx_cases with
  | _ μ ν h => rw [plaqTrace_plane, plaqTrace_plane, plaquetteHol4_gaugeTransform, SU2.normTrace_conj]

omit [NeZero L] [NeZero T] in
lemma sum_planeIdx (f : Sym2 (Fin 4) → ℝ) :
    ∑ p ∈ plaqPairs4, f s(p.1, p.2) = ∑ e : PlaneIdx, f e.1 := by
  have h1 : ∑ e : PlaneIdx, f e.1 = ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin 4) => ¬e.IsDiag), f e :=
    (Finset.sum_subtype _ (fun e => by simp) f).symm
  rw [h1]
  refine Finset.sum_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ fun _ _ => rfl
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hp).2.ne⟩
  · intro p hp q hq h
    have h1 : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have h2 : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    rcases Sym2.eq_iff.mp h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Prod.ext h3 h4
    · rw [h3, h4] at h1; exact absurd h1 h2.asymm
  · intro e he
    have hd := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ μ ν =>
      have hne : μ ≠ ν := by simpa using hd
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨(μ, ν), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      · exact ⟨(ν, μ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Sym2.eq_swap⟩

def angleWeight (β : ℝ) (α : Plaq4 L T → ℝ) (U : Config4 L T) : ℝ :=
  ∏ a, classFn β (α a) (plaqTrace a U)

def anglePartition (β : ℝ) (α : Plaq4 L T → ℝ) : ℝ :=
  ∫ U, angleWeight β α U ∂configHaar4 L T

lemma wilsonWeight4_eq_angle (β : ℝ) (U : Config4 L T) :
    wilsonWeight4 β U = angleWeight β (fun _ => 0) U := by
  unfold wilsonWeight4 angleWeight wilsonAction4
  simp_rw [classFn_zero]
  rw [← Real.exp_sum, ← Finset.mul_sum, Fintype.sum_prod_type (f := fun a : Plaq4 L T => plaqTrace a U)]
  exact congrArg (fun y => Real.exp (β * y)) (Finset.sum_congr rfl fun x _ => sum_planeIdx (planeTraces U x))

lemma continuous_angleWeight (β : ℝ) (α : Plaq4 L T → ℝ) : Continuous (angleWeight (L := L) (T := T) β α) :=
  continuous_finsetProd _ fun a _ => (continuous_classFn β (α a)).comp (continuous_plaqTrace a)

lemma angleWeight_pos (β : ℝ) (α : Plaq4 L T → ℝ) (U : Config4 L T) : 0 < angleWeight β α U :=
  Finset.prod_pos fun _ _ => classFn_pos _ _ _

omit [NeZero L] [NeZero T] in
lemma integrable_config {f : Config4 L T → ℝ} (hf : Continuous f) : Integrable f (configHaar4 L T) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [NeZero L] [NeZero T] in
lemma integral_config_pos {f : Config4 L T → ℝ} (hf : Continuous f) (h : ∀ U, 0 < f U) :
    0 < ∫ U, f U ∂configHaar4 L T := by
  refine (integral_pos_iff_support_of_nonneg (fun U => (h U).le) (integrable_config hf)).mpr ?_
  rw [show Function.support f = Set.univ from Set.eq_univ_of_forall fun U => (h U).ne']
  simp

lemma anglePartition_pos (β : ℝ) (α : Plaq4 L T → ℝ) : 0 < anglePartition β α :=
  integral_config_pos (continuous_angleWeight β α) (angleWeight_pos β α)

lemma anglePartition_zero (β : ℝ) :
    anglePartition (L := L) (T := T) β (fun _ => 0) = wilsonPartition4 L T β := by
  unfold anglePartition wilsonPartition4
  simp_rw [wilsonWeight4_eq_angle]

lemma anglePartition_transport (β : ℝ) (φ : Config4 L T ≃ᵐ Config4 L T)
    (hφ : MeasurePreserving φ (configHaar4 L T) (configHaar4 L T)) (E : Plaq4 L T ≃ Plaq4 L T)
    (hE : ∀ a U, plaqTrace a (φ U) = plaqTrace (E a) U) (α : Plaq4 L T → ℝ) :
    anglePartition β (α ∘ E) = anglePartition β α := by
  unfold anglePartition
  rw [← hφ.integral_comp' (fun U => angleWeight β (α ∘ E) U)]
  congr 1; funext U
  unfold angleWeight
  simp_rw [hE]
  exact E.prod_comp (fun a => classFn β (α a) (plaqTrace a U))

omit [NeZero L] [NeZero T] in
lemma planeMap_not_diag (perm : Equiv.Perm (Fin 4)) (e : Sym2 (Fin 4)) :
    ¬(Sym2.map perm e).IsDiag ↔ ¬e.IsDiag := by
  induction e using Sym2.ind with
  | _ μ ν => simp [perm.injective.eq_iff]

def permPlane (perm : Equiv.Perm (Fin 4)) : PlaneIdx ≃ PlaneIdx where
  toFun e := ⟨Sym2.map perm e.1, (planeMap_not_diag perm e.1).mpr e.2⟩
  invFun e := ⟨Sym2.map perm.symm e.1, (planeMap_not_diag perm.symm e.1).mpr e.2⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e := Subtype.ext (by simp [Sym2.map_map])

def permPlaq4 {N : ℕ} (perm : Equiv.Perm (Fin 4)) : Plaq4 N N ≃ Plaq4 N N :=
  (permSite4Equiv perm).prodCongr (permPlane perm)

lemma plaqTrace_perm {N : ℕ} [NeZero N] (perm : Equiv.Perm (Fin 4)) (a : Plaq4 N N) (U : Config4 N N) :
    plaqTrace a (piPermEquiv (permLink4 perm) U) = plaqTrace (permPlaq4 perm a) U := by
  obtain ⟨x, e⟩ := a
  induction e using planeIdx_cases with
  | _ μ ν h => exact congrArg SU2.normTrace (plaquetteHol4_permConfig4 perm U x μ ν)

def shiftPlaq4 (k : ℕ) : Plaq4 L T ≃ Plaq4 L T where
  toFun a := (timeShiftSite4 k a.1, a.2)
  invFun a := (timeShiftSite4 (T - k % T) a.1, a.2)
  left_inv := fun ⟨⟨_, _, _, t⟩, _⟩ =>
    Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext (timeShiftFin_left_inv k t))))) rfl
  right_inv := fun ⟨⟨_, _, _, t⟩, _⟩ =>
    Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext (timeShiftFin_right_inv k t))))) rfl

lemma plaqTrace_shift (k : ℕ) (a : Plaq4 L T) (U : Config4 L T) :
    plaqTrace a (piPermEquiv (timeShiftLink4 k) U) = plaqTrace (shiftPlaq4 k a) U := by
  obtain ⟨x, e⟩ := a
  induction e using planeIdx_cases with
  | _ μ ν h => exact congrArg SU2.normTrace (plaquetteHol4_timeShiftConfig4 k U x μ ν)

end PlaquetteIndex

end YMMassGap.ScaleAnomaly
