module

public import HigherMetrics.AllPoints
public import HigherOrderPDE.Engine.Composition

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric

namespace HigherMetrics

section MixedAndPsiJets

variable {n q m : ℕ}

def mixedJet (z : Jet n (Fin q) ℝ) (a b c : MI n) : ℝ :=
  ∑ r : Fin q, times (deltaMI a (z r)) (deltaMI b (z r)) c

def psiJet (m : ℕ) (z : Jet n (Fin q) ℝ) (s : SlotM n m) (c : MI n) : ℝ :=
  let d := s.1.1 + 1
  ((Nat.factorial (2 * d) : ℝ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin (2 * d)),
      mixedJet z (miOfTuple (leftHalf s.2 σ)) (miOfTuple (rightHalf s.2 σ)) c

lemma mixedJet_zero (z : Jet n (Fin q) ℝ) (a b : MI n) :
    mixedJet z a b 0 = ∑ r : Fin q, z r a * z r b := by
  unfold mixedJet deltaMI
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [times_zero, zero_add, zero_add]

lemma mixedJet_symm (z : Jet n (Fin q) ℝ) (a b c : MI n) :
    mixedJet z b a c = mixedJet z a b c := by
  unfold mixedJet
  exact Finset.sum_congr rfl fun r _ => times_symm _ _ _

lemma mixedJet_shift (z : Jet n (Fin q) ℝ) (a b c : MI n) (i : Fin n) :
    mixedJet z a b (c + unitMI i) =
      mixedJet z (a + unitMI i) b c + mixedJet z a (b + unitMI i) c := by
  unfold mixedJet
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [times_next]
  have h1 : delta i (deltaMI a (z r)) = deltaMI (a + unitMI i) (z r) := by
    funext α; unfold delta deltaMI; congr 1; abel
  have h2 : delta i (deltaMI b (z r)) = deltaMI (b + unitMI i) (z r) := by
    funext α; unfold delta deltaMI; congr 1; abel
  rw [h1, h2]

private lemma lift_add_chart {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    {u v : O → ℝ} (hu : Smooth pt u) (hv : Smooth pt v) (x : O) (c : MI n) :
    RealChart.lift pt (fun y => u y + v y) x c =
      RealChart.lift pt u x c + RealChart.lift pt v x c := by
  have hiter : ∀ (l : List (Fin n)) (y : O),
      iterD pt l (fun w => u w + v w) y = iterD pt l u y + iterD pt l v y := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j l ihl =>
      intro y
      change partialD pt j (iterD pt l (fun w => u w + v w)) y =
        partialD pt j (iterD pt l u) y + partialD pt j (iterD pt l v) y
      have hfun : iterD pt l (fun w => u w + v w) = fun w => iterD pt l u w + iterD pt l v w :=
        funext ihl
      rw [hfun]
      unfold partialD
      have hfd := fderiv_fun_add ((hu.iter hO l y).differentiableAt (by simp))
        ((hv.iter hO l y).differentiableAt (by simp))
      exact congrArg (fun L : Space n →L[ℝ] ℝ => L (Pi.single j 1)) hfd
  exact hiter (word_exists c).choose x

private lemma lift_const_mul_chart {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    (k : ℝ) {f : O → ℝ} (hf : Smooth pt f) (x : O) (c : MI n) :
    RealChart.lift pt (fun y => k * f y) x c = k * RealChart.lift pt f x c := by
  have hiter : ∀ (l : List (Fin n)) (y : O),
      iterD pt l (fun w => k * f w) y = k * iterD pt l f y := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j l ihl =>
      intro y
      have hfn : iterD pt l (fun w => k * f w) = fun w => k * iterD pt l f w := funext ihl
      change partialD pt j (iterD pt l (fun w => k * f w)) y = k * partialD pt j (iterD pt l f) y
      rw [hfn]
      unfold partialD
      have hfd := (((hf.iter hO l y).differentiableAt (by simp)).hasFDerivAt.const_mul k).fderiv
      have hact := congrArg (fun L : Space n →L[ℝ] ℝ => L (Pi.single j 1)) hfd
      simpa [smul_eq_mul] using hact
  exact hiter (word_exists c).choose x

private lemma lift_sum_chart {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    {ι : Type} (S : Finset ι) (F : ι → O → ℝ) (hF : ∀ i ∈ S, Smooth pt (F i))
    (x : O) (c : MI n) :
    RealChart.lift pt (fun y => ∑ i ∈ S, F i y) x c =
      ∑ i ∈ S, RealChart.lift pt (F i) x c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hiter : ∀ (l : List (Fin n)) (y : O), iterD pt l (fun _ => (0 : ℝ)) y = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons j l ihl =>
        intro y
        have hfun : iterD pt l (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := funext ihl
        change partialD pt j (iterD pt l (fun _ => (0 : ℝ))) y = 0
        rw [hfun]
        exact congrFun ((calculus pt).d_const j 0) y
    exact hiter (word_exists c).choose x
  | insert a S ha ih =>
    have hfun : (fun y => ∑ i ∈ insert a S, F i y) = fun y => F a y + ∑ i ∈ S, F i y :=
      funext fun y => Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, ← ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]
    exact lift_add_chart hO pt (hF a (Finset.mem_insert_self a S))
      (fun y => ContDiffAt.sum fun i hi => hF i (Finset.mem_insert_of_mem hi) y) x c

lemma lift_mul_eq_times {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    {f g : O → ℝ} (hf : Smooth pt f) (hg : Smooth pt g) (x : O) (c : MI n) :
    RealChart.lift pt (fun y => f y * g y) x c =
      times (RealChart.lift pt f x) (RealChart.lift pt g x) c := by
  induction c using mi_induction generalizing f g with
  | base =>
    rw [times_zero, lift_zero (fun y => (hf y).mul (hg y)) hO, lift_zero hf hO, lift_zero hg hO]
  | step c i ih =>
    have hmul : Smooth pt (fun y => f y * g y) := fun y => (hf y).mul (hg y)
    have hder : RealChart.lift pt (fun y => f y * g y) x (c + unitMI i) =
        RealChart.lift pt (partialD pt i (fun y => f y * g y)) x c := by
      have h1 := (lift_regular hmul hO).deriv i c x
      have h2 : lift pt (partialD pt i (fun y => f y * g y)) x c =
          partialD pt i (fun y => lift pt (fun w => f w * g w) y c) x := by
        have hperm := hmul.perm hO (List.perm_append_singleton i (word_exists c).choose).symm
        have hiter1 : iterD pt ((word_exists c).choose ++ [i]) (fun y => f y * g y) x =
            iterD pt (word_exists c).choose (partialD pt i (fun y => f y * g y)) x := by
          rw [iterD_append]; rfl
        have hiter2 : iterD pt (i :: (word_exists c).choose) (fun y => f y * g y) x =
            partialD pt i (iterD pt (word_exists c).choose (fun y => f y * g y)) x := rfl
        change iterD pt (word_exists c).choose (partialD pt i (fun y => f y * g y)) x =
          partialD pt i (iterD pt (word_exists c).choose (fun y => f y * g y)) x
        rw [← hiter1, ← hiter2]
        exact (congrFun hperm x).symm
      exact h1.symm.trans h2.symm
    have hprod_d : partialD pt i (fun y => f y * g y) =
        fun y => partialD pt i f y * g y + f y * partialD pt i g y := by
      funext y
      unfold partialD
      have hfd := fderiv_fun_mul ((hf y).differentiableAt (by simp)) ((hg y).differentiableAt (by simp))
      have hact := congrArg (fun L : Space n →L[ℝ] ℝ => L (Pi.single i 1)) hfd
      simpa [retract_val, smul_eq_mul, mul_comm, add_comm] using hact
    rw [hder, hprod_d,
      lift_add_chart hO pt (fun y => (hf.partial hO i y).mul (hg y))
        (fun y => (hf y).mul (hg.partial hO i y)),
      ih (hf.partial hO i) hg, ih hf (hg.partial hO i), times_next]
    have hshift (h : O → ℝ) (hh : Smooth pt h) :
        RealChart.lift pt (partialD pt i h) x = delta i (RealChart.lift pt h x) := by
      funext a
      unfold delta
      have h1 := lift_word hh hO ((word_exists a).choose ++ [i]) x
      have hord : RealChart.order ((word_exists a).choose ++ [i]) = a + unitMI i := by
        funext j
        rw [RealChart.order, List.count_append, (word_exists a).choose_spec j]
        by_cases hji : i = j <;> simp [unitMI, hji, Ne.symm]
      rw [hord, iterD_append] at h1
      exact h1.symm
    rw [hshift f hf, hshift g hg]

lemma lift_psiMChart_eq_psiJet {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    {X : Fin q → O → ℝ} (hX : ∀ r, Smooth pt (X r)) (x : O) (s : SlotM n m) (c : MI n) :
    RealChart.lift pt (fun y => psiMChart pt m X y s) x c =
      psiJet m (liftAll pt X x) s c := by
  unfold psiMChart psiJet mixedJet
  rw [lift_const_mul_chart hO pt _ (fun y => ContDiffAt.sum fun σ _ => ContDiffAt.sum fun r _ =>
    ((lift_regular (hX r) hO).good _ y).mul ((lift_regular (hX r) hO).good _ y))]
  congr 1
  rw [lift_sum_chart hO pt _ _ (fun σ _ y => ContDiffAt.sum fun r _ =>
    ((lift_regular (hX r) hO).good _ y).mul ((lift_regular (hX r) hO).good _ y))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [lift_sum_chart hO pt _ _ (fun r _ y =>
    ((lift_regular (hX r) hO).good _ y).mul ((lift_regular (hX r) hO).good _ y))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lift_mul_eq_times hO pt
    (f := fun y => RealChart.lift pt (X r) y (miOfTuple (leftHalf s.2 σ)))
    (g := fun y => RealChart.lift pt (X r) y (miOfTuple (rightHalf s.2 σ)))
    (fun y => (lift_regular (hX r) hO).good _ y)
    (fun y => (lift_regular (hX r) hO).good _ y)]
  have hshift (a : MI n) :
      RealChart.lift pt (fun y => RealChart.lift pt (X r) y a) x =
        deltaMI a (RealChart.lift pt (X r) x) := by
    funext b
    unfold deltaMI
    have h1 := lift_word (hX r) hO ((word_exists b).choose ++ (word_exists a).choose) x
    have hord : RealChart.order ((word_exists b).choose ++ (word_exists a).choose) = b + a := by
      funext j
      rw [RealChart.order, List.count_append, (word_exists b).choose_spec j, (word_exists a).choose_spec j]
      rfl
    rw [hord, iterD_append] at h1
    exact h1.symm
  rw [hshift, hshift]
  rfl

def dMI {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : MI n) (f : R n → F) (x : R n) : F :=
  dTuple (word_exists c).choose.get f x

private lemma dTuple_const_pi {O : Set (R n)} (hO : IsOpen O) (x : O)
    {d : ℕ} (I : Fin d → Fin n) {f : R n → ℝ} (hf : OnPatch O f) :
    dTuple I (fun y (_ : Fin 1) => f y) x.val 0 = dTuple I f x.val := by
  induction d generalizing f with
  | zero => simp [dTuple_zero]
  | succ d ih =>
    let X : R n → R 1 := fun y _ => f y
    have hX : OnPatch O X := fun y => contDiffAt_pi.mpr fun _ => hf y
    have hregf : Reg f x.val := by
      filter_upwards [hO.eventually_mem x.property] with y hy; exact hf ⟨y, hy⟩
    have hregX : Reg X x.val := by
      filter_upwards [hO.eventually_mem x.property] with y hy; exact hX ⟨y, hy⟩
    rw [dTuple_succ hregX I, dTuple_succ hregf I]
    have hd1_ev : d1 (I (Fin.last d)) X =ᶠ[𝓝 x.val] fun y _ => d1 (I (Fin.last d)) f y := by
      filter_upwards [hO.eventually_mem x.property] with y hy
      funext r
      unfold d1
      have hfd := fderiv_pi (φ := fun (_ : Fin 1) (w : R n) => f w)
        (fun _ => (hf ⟨y, hy⟩).differentiableAt (by simp))
      have hact := congrArg (fun L : R n →L[ℝ] R 1 => L (basisVector (I (Fin.last d))) r) hfd
      simpa [X] using hact
    rw [dTuple_congr hd1_ev (Fin.init I)]
    have hdf : OnPatch O (d1 (I (Fin.last d)) f) := fun y =>
      ((hf y).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact ih (Fin.init I) hdf

lemma lift_patch_eq_dTuple_real {O : Set (R n)} (hO : IsOpen O) (pt x : O)
    {f : R n → ℝ} (hf : OnPatch O f) {d : ℕ} (I : Fin d → Fin n) :
    RealChart.lift pt (fun y => f y.val) x (miOfTuple I) = dTuple I f x.val := by
  let X : R n → R 1 := fun y _ => f y
  have hX : OnPatch O X := fun y => contDiffAt_pi.mpr fun _ => hf y
  have h1 := lift_miOfTuple_eq_dTuple hO pt x hX I 0
  exact h1.trans (dTuple_const_pi hO x I hf)

lemma lift_patch_eq_dMI_real {O : Set (R n)} (hO : IsOpen O) (pt x : O)
    {f : R n → ℝ} (hf : OnPatch O f) (c : MI n) :
    RealChart.lift pt (fun y => f y.val) x c = dMI c f x.val := by
  have hmi : miOfTuple (word_exists c).choose.get = c := by
    funext i
    have h1 := congrFun (order_wordOfTuple (word_exists c).choose.get) i
    have h2 : wordOfTuple (word_exists c).choose.get = (word_exists c).choose := List.ofFn_get _
    rw [h2] at h1
    exact h1.symm.trans ((word_exists c).choose_spec i)
  conv_lhs => rw [← hmi]
  exact lift_patch_eq_dTuple_real hO pt x hf _

lemma dMI_psiM_eq_psiJet {O : Set (R n)} (hO : IsOpen O) (pt x : O)
    {f : R n → R q} (hf : OnPatch O f) (s : SlotM n m) (c : MI n) :
    dMI c (fun y => PsiM m f y s) x.val =
      psiJet m (liftAll pt (fun r y => f y.val r) x) s c := by
  have hpsi_sm : OnPatch O (fun y => PsiM m f y s) := fun y => by
    change ContDiffAt ℝ ∞ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SlotM n m => ℝ) s) ∘
      PsiM m f) y.val
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SlotM n m => ℝ) s).contDiff.contDiffAt.comp
      y.val (reg_psiM (by filter_upwards [hO.eventually_mem y.property] with w hw; exact hf ⟨w, hw⟩)).atPt
  rw [← lift_patch_eq_dMI_real hO pt x hpsi_sm c]
  have hfun : (fun y : O => PsiM m f y.val s) =
      fun y => psiMChart pt m (fun r w => f w.val r) y s := by
    funext y
    unfold PsiM psiMChart
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun r _ => ?_
    rw [lift_miOfTuple_eq_dTuple hO pt y hf, lift_miOfTuple_eq_dTuple hO pt y hf]
  rw [hfun]
  exact lift_psiMChart_eq_psiJet hO pt (fun r => (fields hO pt hf r).property) x s c

end MixedAndPsiJets

section PsiFormulaType

variable {n m : ℕ}

inductive PsiFormula (n m : ℕ) where
  | num (r : ℝ)
  | entry (s : SlotM n m) (c : MI n)
  | add (f g : PsiFormula n m)
  | sub (f g : PsiFormula n m)
  | mul (f g : PsiFormula n m)
  | inv (f : PsiFormula n m)

namespace PsiFormula

def scale (r : ℝ) (e : PsiFormula n m) : PsiFormula n m :=
  .mul (.num r) e

def sumList {α : Type*} : List α → (α → PsiFormula n m) → PsiFormula n m
  | [], _ => .num 0
  | x :: xs, f => .add (f x) (sumList xs f)

def eval (G : SlotM n m → MI n → ℝ) : PsiFormula n m → ℝ
  | .num r => r
  | .entry s c => G s c
  | .add f g => eval G f + eval G g
  | .sub f g => eval G f - eval G g
  | .mul f g => eval G f * eval G g
  | .inv f => (eval G f)⁻¹

def Good (G : SlotM n m → MI n → ℝ) : PsiFormula n m → Prop
  | .num _ | .entry _ _ => True
  | .add f g | .sub f g | .mul f g => Good G f ∧ Good G g
  | .inv f => Good G f ∧ eval G f ≠ 0

def Uses (P : SlotM n m → MI n → Prop) : PsiFormula n m → Prop
  | .num _ => True
  | .entry s c => P s c
  | .add f g | .sub f g | .mul f g => Uses P f ∧ Uses P g
  | .inv f => Uses P f

@[simp] lemma eval_scale (G : SlotM n m → MI n → ℝ) (r : ℝ) (e : PsiFormula n m) :
    (scale r e).eval G = r * e.eval G := rfl

lemma eval_sumList {α : Type*} (G : SlotM n m → MI n → ℝ) (L : List α) (f : α → PsiFormula n m) :
    (sumList L f).eval G = (L.map fun x => (f x).eval G).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sumList, eval, ih]

lemma good_scale {G : SlotM n m → MI n → ℝ} (r : ℝ) {e : PsiFormula n m} (h : e.Good G) :
    (scale r e).Good G := ⟨trivial, h⟩

lemma good_sumList {α : Type*} {G : SlotM n m → MI n → ℝ} (L : List α) (f : α → PsiFormula n m)
    (h : ∀ x ∈ L, (f x).Good G) : (sumList L f).Good G := by
  induction L with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

lemma uses_scale {P : SlotM n m → MI n → Prop} (r : ℝ) {e : PsiFormula n m} (h : e.Uses P) :
    (scale r e).Uses P := ⟨trivial, h⟩

lemma uses_sumList {α : Type*} {P : SlotM n m → MI n → Prop} (L : List α) (f : α → PsiFormula n m)
    (h : ∀ x ∈ L, (f x).Uses P) : (sumList L f).Uses P := by
  induction L with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

lemma uses_mono {P Q : SlotM n m → MI n → Prop} {e : PsiFormula n m}
    (h : e.Uses P) (hm : ∀ s c, P s c → Q s c) : e.Uses Q := by
  induction e with
  | num => trivial
  | entry s c => exact hm s c h
  | add f g hf hg | sub f g hf hg | mul f g hf hg => exact ⟨hf h.1, hg h.2⟩
  | inv f hf => exact hf h

lemma uses_congr {P : SlotM n m → MI n → Prop} {G₁ G₂ : SlotM n m → MI n → ℝ}
    {e : PsiFormula n m} (h : e.Uses P) (heq : ∀ s c, P s c → G₁ s c = G₂ s c) :
    e.eval G₁ = e.eval G₂ := by
  induction e with
  | num => rfl
  | entry s c => exact heq s c h
  | add f g hf hg | sub f g hf hg | mul f g hf hg => simp only [eval, hf h.1, hg h.2]
  | inv f hf => simp only [eval, hf h]

lemma uses_good_congr {P : SlotM n m → MI n → Prop} {G₁ G₂ : SlotM n m → MI n → ℝ}
    {e : PsiFormula n m} (h : e.Uses P) (heq : ∀ s c, P s c → G₁ s c = G₂ s c) :
    e.Good G₁ ↔ e.Good G₂ := by
  induction e with
  | num | entry => exact Iff.rfl
  | add f g hf hg | sub f g hf hg | mul f g hf hg => exact and_congr (hf h.1) (hg h.2)
  | inv f hf =>
    have h' : f.Uses P := h
    exact and_congr (hf h') (by rw [uses_congr h' heq])

lemma eval_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → SlotM n m → MI n → ℝ} {y : E} {e : PsiFormula n m}
    (hG : ∀ s c, ContDiffAt ℝ ∞ (fun z => G z s c) y) (hgood : e.Good (G y)) :
    ContDiffAt ℝ ∞ (fun z => e.eval (G z)) y := by
  induction e with
  | num => exact contDiffAt_const
  | entry s c => exact hG s c
  | add f g hf hg => exact (hf hgood.1).add (hg hgood.2)
  | sub f g hf hg => exact (hf hgood.1).sub (hg hgood.2)
  | mul f g hf hg => exact (hf hgood.1).mul (hg hgood.2)
  | inv f hf => exact (hf hgood.1).inv hgood.2

lemma good_isOpen {E : Type*} [TopologicalSpace E]
    {G : E → SlotM n m → MI n → ℝ} (hG : ∀ s c, Continuous (fun z => G z s c))
    (e : PsiFormula n m) : IsOpen {z : E | e.Good (G z)} := by
  induction e with
  | num | entry => exact isOpen_univ
  | add f g hf hg | sub f g hf hg | mul f g hf hg => exact hf.inter hg
  | inv f hf =>
    have hcont : ContinuousOn (fun z => f.eval (G z)) {z | f.Good (G z)} := by
      clear hf
      induction f with
      | num => exact continuousOn_const
      | entry s c => exact (hG s c).continuousOn
      | add a b ha hb =>
        exact (ha.mono fun _ => And.left).add (hb.mono fun _ => And.right)
      | sub a b ha hb =>
        exact (ha.mono fun _ => And.left).sub (hb.mono fun _ => And.right)
      | mul a b ha hb =>
        exact (ha.mono fun _ => And.left).mul (hb.mono fun _ => And.right)
      | inv a ha =>
        exact (ha.mono fun _ => And.left).inv₀ fun _ => And.right
    exact isOpen_iff_mem_nhds.mpr fun z hz => by
      have h1 : {w | f.Good (G w)} ∈ 𝓝 z := hf.mem_nhds hz.1
      have h2 : ContinuousAt (fun w => f.eval (G w)) z := hcont.continuousAt h1
      exact Filter.inter_mem h1 (h2.eventually_ne hz.2)

def scaleFormula {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    (a : O → ℝ) (ha : Smooth pt a) : Formula (calculus pt) (SlotM n m) → Formula (calculus pt) (SlotM n m)
  | .zero => .zero
  | .term s c b hb =>
    .term s c (lift pt (fun y => a y * b y 0))
      (lift_regular (fun y => (ha y).mul (hb.good 0 y)) hO)
  | .add f g => .add (scaleFormula hO pt a ha f) (scaleFormula hO pt a ha g)

lemma scaleFormula_value {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    (a : O → ℝ) (ha : Smooth pt a) (F : Formula (calculus pt) (SlotM n m))
    (x : O) (z : Jet n (SlotM n m) ℝ) :
    (scaleFormula hO pt a ha F).value x z = a x * F.value x z := by
  induction F with
  | zero => simp [scaleFormula, Formula.value]
  | term s c b hb =>
    have h0 := lift_zero (f := fun y => a y * b y 0) (fun y => (ha y).mul (hb.good 0 y)) hO x
    simp only [scaleFormula, Formula.value, h0]
    ring
  | add f g hf hg =>
    simp only [scaleFormula, Formula.value, hf, hg]
    ring

lemma scaleFormula_bound {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    (a : O → ℝ) (ha : Smooth pt a) (F : Formula (calculus pt) (SlotM n m)) :
    (scaleFormula hO pt a ha F).bound = F.bound := by
  induction F with
  | zero => rfl
  | term _ _ _ _ => rfl
  | add f g hf hg => simp [scaleFormula, Formula.bound, hf, hg]

def linFormula {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    (G : O → SlotM n m → MI n → ℝ) (hG : ∀ s c, Smooth pt (fun y => G y s c)) :
    (e : PsiFormula n m) → (∀ y, e.Good (G y)) → Formula (calculus pt) (SlotM n m)
  | .num _, _ => .zero
  | .entry s c, _ =>
    .term s c (lift pt (fun _ => 1)) (lift_regular (show Smooth pt (fun _ => (1 : ℝ)) from fun _ => contDiffAt_const) hO)
  | .add f g, h =>
    .add (linFormula hO pt G hG f fun y => (h y).1)
      (linFormula hO pt G hG g fun y => (h y).2)
  | .sub f g, h =>
    .add (linFormula hO pt G hG f fun y => (h y).1)
      (scaleFormula hO pt (fun _ => -1) (show Smooth pt (fun _ => (-1 : ℝ)) from fun _ => contDiffAt_const)
        (linFormula hO pt G hG g fun y => (h y).2))
  | .mul f g, h =>
    .add
      (scaleFormula hO pt (fun y => g.eval (G y))
        (show Smooth pt (fun y => g.eval (G y)) from fun y =>
          eval_contDiffAt (G := fun u => G (retract pt u)) (fun s c => hG s c y)
            (by simpa [retract_val] using (h y).2))
        (linFormula hO pt G hG f fun y => (h y).1))
      (scaleFormula hO pt (fun y => f.eval (G y))
        (show Smooth pt (fun y => f.eval (G y)) from fun y =>
          eval_contDiffAt (G := fun u => G (retract pt u)) (fun s c => hG s c y)
            (by simpa [retract_val] using (h y).1))
        (linFormula hO pt G hG g fun y => (h y).2))
  | .inv f, h =>
    scaleFormula hO pt (fun y => -((f.eval (G y)) ^ 2)⁻¹)
      (show Smooth pt (fun y => -((f.eval (G y)) ^ 2)⁻¹) from fun y => by
        have hf : ContDiffAt ℝ ∞ (fun u => f.eval (G (retract pt u))) y.val :=
          eval_contDiffAt (G := fun u => G (retract pt u)) (fun s c => hG s c y)
            (by simpa [retract_val] using (h y).1)
        have hne : (f.eval (G (retract pt y.val))) ^ 2 ≠ 0 := by
          rw [retract_val]; exact pow_ne_zero 2 (h y).2
        exact ((hf.pow 2).inv hne).neg)
      (linFormula hO pt G hG f fun y => (h y).1)

lemma linFormula_bound {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    (G : O → SlotM n m → MI n → ℝ) (hG : ∀ s c, Smooth pt (fun y => G y s c))
    (e : PsiFormula n m) (hgood : ∀ y, e.Good (G y)) {N : ℕ}
    (huses : e.Uses fun _ c => deg c ≤ N) :
    (linFormula hO pt G hG e hgood).bound ≤ N := by
  induction e with
  | num => exact Nat.zero_le _
  | entry s c => exact huses
  | add f g hf hg =>
    exact max_le (hf _ huses.1) (hg _ huses.2)
  | sub f g hf hg =>
    exact max_le (hf _ huses.1) (by rw [scaleFormula_bound]; exact hg _ huses.2)
  | mul f g hf hg =>
    exact max_le (by rw [scaleFormula_bound]; exact hf _ huses.1)
      (by rw [scaleFormula_bound]; exact hg _ huses.2)
  | inv f hf =>
    change (scaleFormula hO pt _ _ _).bound ≤ N
    rw [scaleFormula_bound]
    exact hf _ huses

lemma linFormula_hasDerivAt {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    (G : O → SlotM n m → MI n → ℝ) (hG : ∀ s c, Smooth pt (fun y => G y s c))
    (e : PsiFormula n m) (hgood : ∀ y, e.Good (G y))
    (x : O) (Gτ : ℝ → SlotM n m → MI n → ℝ) (dG : Jet n (SlotM n m) ℝ)
    (h0 : Gτ 0 = G x)
    (hderiv : ∀ s c, HasDerivAt (fun τ => Gτ τ s c) (dG s c) 0) :
    HasDerivAt (fun τ => e.eval (Gτ τ))
      ((linFormula hO pt G hG e hgood).value x dG) 0 := by
  induction e with
  | num r =>
    simpa [eval, linFormula, Formula.value] using hasDerivAt_const (0 : ℝ) r
  | entry s c =>
    have h1 := lift_zero (p := pt) (f := fun _ : O => (1 : ℝ)) (fun _ => contDiffAt_const) hO x
    have hval : (linFormula hO pt G hG (.entry s c) hgood).value x dG = dG s c := by
      simp only [linFormula, Formula.value, h1, one_mul]
    rw [hval]
    exact hderiv s c
  | add f g hf hg =>
    exact (hf _).add (hg _)
  | sub f g hf hg =>
    have h := (hf (fun y => (hgood y).1)).sub (hg (fun y => (hgood y).2))
    convert h using 1
    · rfl
    · change (linFormula hO pt G hG f _).value x dG +
        (scaleFormula hO pt (fun _ => -1) _ (linFormula hO pt G hG g _)).value x dG = _
      rw [scaleFormula_value]
      ring
  | mul f g hf hg =>
    have h := (hf (fun y => (hgood y).1)).mul (hg (fun y => (hgood y).2))
    convert h using 1
    · rfl
    · change (scaleFormula hO pt (fun y => g.eval (G y)) _ (linFormula hO pt G hG f _)).value x dG +
        (scaleFormula hO pt (fun y => f.eval (G y)) _ (linFormula hO pt G hG g _)).value x dG = _
      rw [scaleFormula_value, scaleFormula_value, h0]
      ring
  | inv f hf =>
    have h := (hf (fun y => (hgood y).1)).inv (by rw [h0]; exact (hgood x).2)
    convert h using 1
    · rfl
    · change (scaleFormula hO pt (fun y => -((f.eval (G y)) ^ 2)⁻¹) _ (linFormula hO pt G hG f _)).value x dG = _
      rw [scaleFormula_value, h0]
      ring

end PsiFormula

end PsiFormulaType

section ConstructiveMixedRecovery

variable {n q m : ℕ}

def findPosMI (a : MI n) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (0 < a i)

private lemma findPosMI_some {a : MI n} (ha : 0 < deg a) :
    ∃ i : Fin n, findPosMI a = some i ∧ 0 < a i := by
  cases h : findPosMI a with
  | none =>
    exfalso
    have h0 : ∀ i : Fin n, a i = 0 := by
      intro i
      have hnot := List.find?_eq_none.mp h i (List.mem_finRange i)
      simp only [decide_eq_true_eq, not_lt] at hnot
      exact Nat.eq_zero_of_le_zero hnot
    have hd : deg a = 0 := Finset.sum_eq_zero fun i _ => h0 i
    omega
  | some i =>
    have hi := List.find?_some h
    simp only [decide_eq_true_eq] at hi
    exact ⟨i, rfl, hi⟩

private lemma deg_sub_unitMI {a : MI n} {i : Fin n} (hi : 0 < a i) :
    deg (a - unitMI i) + 1 = deg a ∧ (a - unitMI i) + unitMI i = a := by
  have hadd : (a - unitMI i) + unitMI i = a := funext fun j => by
    simp only [Pi.add_apply, Pi.sub_apply, unitMI]
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte]; omega
    · simp [hj]
  refine ⟨?_, hadd⟩
  have hdeg := congrArg deg hadd
  rw [deg_step] at hdeg
  exact hdeg

private lemma eq_zero_of_deg_zero {a : MI n} (h0 : deg a = 0) : a = 0 := by
  funext j
  have hle : a j ≤ deg a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact Nat.eq_zero_of_le_zero (h0 ▸ hle)

private lemma eq_unitMI_of_deg_one {a : MI n} {i : Fin n} (hd : deg a = 1) (hi : 0 < a i) :
    a = unitMI i := by
  obtain ⟨hd', hadd⟩ := deg_sub_unitMI hi
  have h0 : deg (a - unitMI i) = 0 := by omega
  have hsub0 : a - unitMI i = 0 := eq_zero_of_deg_zero h0
  rw [hsub0, zero_add] at hadd
  exact hadd.symm

def toUnitSteps : ℕ → MI n → MI n → MI n → (Option (Fin n) × MI n) × List (ℝ × MI n × MI n × MI n)
  | 0, _, b, _ => ((none, b), [])
  | 1, a, b, _ => ((findPosMI a, b), [])
  | k + 2, a, b, c =>
    match findPosMI a with
    | some i =>
      let a' := a - unitMI i
      let res := toUnitSteps (k + 1) a' (b + unitMI i) c
      (res.1, ((-1 : ℝ) ^ (k + 2), a', b, c + unitMI i) :: res.2)
    | none => ((none, b), [])

def signedM (z : Jet n (Fin q) ℝ) (a b c : MI n) : ℝ :=
  (-1 : ℝ) ^ deg a * mixedJet z a b c

lemma toUnitSteps_spec (k : ℕ) (a b c : MI n) (hk : deg a = k) (ha : 0 < k) (hb : 0 < deg b) :
    let res := toUnitSteps k a b c
    ∃ i : Fin n, res.1.1 = some i ∧
      unitMI i + res.1.2 = a + b ∧
      0 < deg res.1.2 ∧
      (∀ t ∈ res.2, 0 < deg t.2.1 ∧ 0 < deg t.2.2.1 ∧
        deg t.2.1 + deg t.2.2.1 + 1 = deg a + deg b ∧ deg t.2.2.2 = deg c + 1) ∧
      ∀ z : Jet n (Fin q) ℝ,
        signedM z a b c - signedM z (unitMI i) res.1.2 c =
          (res.2.map fun t => t.1 * mixedJet z t.2.1 t.2.2.1 t.2.2.2).sum := by
  induction k generalizing a b with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨i, hfind, hi⟩ := findPosMI_some (a := a) (by omega)
      have ha_eq : a = unitMI i := eq_unitMI_of_deg_one hk hi
      refine ⟨i, ?_, ?_, hb, ?_, ?_⟩
      · simp [toUnitSteps, hfind]
      · simp [toUnitSteps, ha_eq]
      · simp [toUnitSteps]
      · intro z; simp [toUnitSteps, ha_eq]
    | succ k =>
      obtain ⟨i, hfind, hi⟩ := findPosMI_some (a := a) (by omega)
      obtain ⟨hd', hadd⟩ := deg_sub_unitMI hi
      have hdeg_a' : deg (a - unitMI i) = k + 1 := by omega
      have hdeg_b' : 0 < deg (b + unitMI i) := by rw [deg_step]; omega
      obtain ⟨i', hi', hsum, hpos, hmem, heq⟩ := ih (a - unitMI i) (b + unitMI i) hdeg_a' (Nat.succ_pos k) hdeg_b'
      dsimp only [toUnitSteps]
      rw [hfind]
      dsimp only
      refine ⟨i', hi', ?_, hpos, ?_, fun z => ?_⟩
      · rw [hsum]
        have : a - unitMI i + (b + unitMI i) = (a - unitMI i + unitMI i) + b := by
          rw [add_comm b (unitMI i), ← add_assoc]
        rw [this, hadd]
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · refine ⟨by dsimp only; omega, hb, by dsimp only; omega, by dsimp only; rw [deg_step]⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hmem t ht'
          refine ⟨h1, h2, ?_, h4⟩
          rw [deg_step] at h3; omega
      · rw [List.map_cons, List.sum_cons, ← heq z]
        have hsh := mixedJet_shift z (a - unitMI i) b c i
        rw [hadd] at hsh
        unfold signedM
        rw [hk, hdeg_a', hsh]
        rw [pow_succ (-1 : ℝ) (k + 1)]
        ring

def swapUnitSteps (i : Fin n) (u : MI n) (j : Fin n) (_v : MI n) (c : MI n) :
    List (ℝ × MI n × MI n × MI n) :=
  if i = j then []
  else
    let w := u - unitMI j
    if deg w = 0 then []
    else [(-1, unitMI i, w, c + unitMI j), (1, unitMI j, w, c + unitMI i)]

lemma swapUnitSteps_spec (i j : Fin n) (u v c : MI n)
    (heq : unitMI i + u = unitMI j + v) :
    (∀ t ∈ swapUnitSteps i u j v c,
      0 < deg t.2.1 ∧ 0 < deg t.2.2.1 ∧
      deg t.2.1 + deg t.2.2.1 = deg u ∧ deg t.2.2.2 = deg c + 1) ∧
    ∀ z : Jet n (Fin q) ℝ,
      signedM z (unitMI i) u c - signedM z (unitMI j) v c =
        ((swapUnitSteps i u j v c).map fun t => t.1 * mixedJet z t.2.1 t.2.2.1 t.2.2.2).sum := by
  unfold swapUnitSteps
  by_cases hij : i = j
  · subst hij
    have huv : u = v := add_left_cancel heq
    subst huv
    simp
  · simp only [hij, ↓reduceIte]
    have hjle : unitMI j ≤ u := fun l => by
      by_cases hlj : l = j
      · have h := congrFun heq j
        simp only [Pi.add_apply, unitMI, Ne.symm hij, ↓reduceIte, zero_add] at h
        subst hlj
        simp only [unitMI, ↓reduceIte]; omega
      · simp [unitMI, hlj]
    let w := u - unitMI j
    have hw_u : w + unitMI j = u := funext fun l => Nat.sub_add_cancel (hjle l)
    have hw_v : w + unitMI i = v := by
      apply add_left_cancel (a := unitMI j)
      rw [← heq, add_comm w, ← hw_u, add_comm (unitMI i), ← add_assoc, add_comm (unitMI j),
        add_comm (w + unitMI j)]
    by_cases hw0 : deg w = 0
    · dsimp only [w] at hw0 ⊢
      simp only [hw0, ↓reduceIte, List.not_mem_nil, false_implies, implies_true, List.map_nil,
        List.sum_nil, true_and]
      intro z
      have hwe : w = 0 := eq_zero_of_deg_zero hw0
      rw [hwe, zero_add] at hw_u hw_v
      rw [← hw_u, ← hw_v]
      unfold signedM
      rw [deg_unitMI, deg_unitMI, mixedJet_symm z (unitMI i) (unitMI j) c, sub_self]
    · dsimp only [w] at hw0 ⊢
      simp only [hw0, ↓reduceIte]
      have hdw : deg w + 1 = deg u := by rw [← hw_u, deg_step]
      dsimp only [w] at hdw
      refine ⟨fun t ht => ?_, fun z => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨by dsimp only; rw [deg_unitMI]; omega, by dsimp only; omega, by dsimp only; rw [deg_unitMI]; omega, by dsimp only; rw [deg_step]⟩
        · exact ⟨by dsimp only; rw [deg_unitMI]; omega, by dsimp only; omega, by dsimp only; rw [deg_unitMI]; omega, by dsimp only; rw [deg_step]⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h1 := mixedJet_shift z (unitMI i) w c j
        have h2 := mixedJet_shift z (unitMI j) w c i
        rw [hw_u] at h1
        rw [hw_v, add_comm (unitMI j) (unitMI i)] at h2
        unfold signedM
        rw [deg_unitMI, deg_unitMI]
        linarith

def pairDiffSteps (a b x y c : MI n) : List (ℝ × MI n × MI n × MI n) :=
  let r1 := toUnitSteps (deg a) a b c
  let r2 := toUnitSteps (deg x) x y c
  match r1.1.1, r2.1.1 with
  | some i, some j => r1.2 ++ swapUnitSteps i r1.1.2 j r2.1.2 c ++ r2.2.map fun t => (-t.1, t.2)
  | _, _ => []

lemma pairDiffSteps_spec (hn : 0 < n) (a b x y c : MI n)
    (ha : 0 < deg a) (hb : 0 < deg b) (hx : 0 < deg x) (hy : 0 < deg y)
    (heq : a + b = x + y) :
    (∀ t ∈ pairDiffSteps a b x y c,
      0 < deg t.2.1 ∧ 0 < deg t.2.2.1 ∧
      deg t.2.1 + deg t.2.2.1 + 1 = deg a + deg b ∧ deg t.2.2.2 = deg c + 1) ∧
    ∀ z : Jet n (Fin q) ℝ,
      signedM z a b c - signedM z x y c =
        ((pairDiffSteps a b x y c).map fun t => t.1 * mixedJet z t.2.1 t.2.2.1 t.2.2.2).sum := by
  have _ := hn
  obtain ⟨i1, hi1, h1sum, _, h1mem, h1eq⟩ := toUnitSteps_spec (q := q) (deg a) a b c rfl ha hb
  obtain ⟨i2, hi2, h2sum, _, h2mem, h2eq⟩ := toUnitSteps_spec (q := q) (deg x) x y c rfl hx hy
  set r1 := toUnitSteps (deg a) a b c
  set r2 := toUnitSteps (deg x) x y c
  have hsum : unitMI i1 + r1.1.2 = unitMI i2 + r2.1.2 := h1sum.trans (heq.trans h2sum.symm)
  have hsw := swapUnitSteps_spec (q := q) i1 i2 r1.1.2 r2.1.2 c hsum
  have hdeg_r1 : 1 + deg r1.1.2 = deg a + deg b := by
    have := congrArg deg h1sum
    rw [deg_add, deg_add, deg_unitMI] at this; exact this
  have hdeg_xy : deg x + deg y = deg a + deg b := by
    have := congrArg deg heq
    rw [deg_add, deg_add] at this; exact this.symm
  have hpd : pairDiffSteps a b x y c =
      r1.2 ++ swapUnitSteps i1 r1.1.2 i2 r2.1.2 c ++ r2.2.map fun t => (-t.1, t.2) := by
    unfold pairDiffSteps
    dsimp only
    rw [hi1, hi2]
  refine ⟨fun t ht => ?_, fun z => ?_⟩
  · rw [hpd] at ht
    simp only [List.mem_append, List.mem_map] at ht
    rcases ht with (ht | ht) | ⟨t', ht', rfl⟩
    · exact h1mem t ht
    · obtain ⟨p1, p2, p3, p4⟩ := hsw.1 t ht
      exact ⟨p1, p2, by omega, p4⟩
    · obtain ⟨p1, p2, p3, p4⟩ := h2mem t' ht'
      exact ⟨p1, p2, by dsimp only; omega, p4⟩
  · rw [hpd]
    simp only [List.map_append, List.sum_append, List.map_map]
    have hneg : ((r2.2.map ((fun t : ℝ × MI n × MI n × MI n => t.1 * mixedJet z t.2.1 t.2.2.1 t.2.2.2) ∘
        fun t => (-t.1, t.2))).sum) =
        -((r2.2.map fun t => t.1 * mixedJet z t.2.1 t.2.2.1 t.2.2.2).sum) := by
      induction r2.2 with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.sum_cons, Function.comp_apply, neg_mul, ih]; ring
    rw [hneg, ← h1eq z, ← h2eq z, ← hsw.2 z]
    ring

def slotOfMI (d : ℕ) (a : MI n) (h : deg a = d) : SymSlotP n d :=
  (miOfSlot_surjective a h).choose

lemma miOfSlot_slotOfMI (d : ℕ) (a : MI n) (h : deg a = d) :
    miOfSlot (slotOfMI d a h) = a :=
  (miOfSlot_surjective a h).choose_spec

def reconMixed (m : ℕ) : ℕ → MI n → MI n → MI n → PsiFormula n m
  | 0, _, _, _ => .num 0
  | s + 1, a, b, c =>
    if hs : s + 1 < 2 then .num 0
    else if Odd (s + 1) then
      PsiFormula.scale ((-1 : ℝ) ^ deg a / 2)
        (PsiFormula.sumList (pairDiffSteps a b b a c) fun t =>
          PsiFormula.scale t.1 (reconMixed m s t.2.1 t.2.2.1 t.2.2.2))
    else
      let d := (s + 1) / 2
      if hdm : d - 1 < m ∧ deg (a + b) = 2 * d then
        let t := slotOfMI (2 * d) (a + b) hdm.2
        let j : Fin m := ⟨d - 1, hdm.1⟩
        let t' : SymSlotP n (2 * (j.1 + 1)) := symCast (by dsimp only [j, d]; omega) t
        .add
          (PsiFormula.scale ((-1 : ℝ) ^ (deg a + d)) (.entry ⟨j, t'⟩ c))
          (PsiFormula.scale ((-1 : ℝ) ^ deg a / (Nat.factorial (2 * d) : ℝ))
            (PsiFormula.sumList (Finset.univ : Finset (Equiv.Perm (Fin (2 * d)))).toList fun σ =>
              PsiFormula.sumList
                (pairDiffSteps a b (miOfTuple (leftHalf t σ)) (miOfTuple (rightHalf t σ)) c) fun p =>
                  PsiFormula.scale p.1 (reconMixed m s p.2.1 p.2.2.1 p.2.2.2)))
      else .num 0

lemma reconMixed_spec (hn : 0 < n) (s : ℕ) (hs : s ≤ 2 * m) (a b c : MI n)
    (ha : 0 < deg a) (hb : 0 < deg b) (hab : deg a + deg b = s) :
    (∀ G, (reconMixed m s a b c).Good G) ∧
    (reconMixed m s a b c).Uses
      (fun slot γ => 2 * (slot.1.1 + 1) ≤ s ∧ 2 * (slot.1.1 + 1) + deg γ = s + deg c) ∧
    ∀ z : Jet n (Fin q) ℝ, (reconMixed m s a b c).eval (psiJet m z) = mixedJet z a b c := by
  induction s generalizing a b c with
  | zero => omega
  | succ s ih =>
    have hs2 : ¬ s + 1 < 2 := by omega
    unfold reconMixed
    simp only [hs2, ↓reduceDIte]
    by_cases hodd : Odd (s + 1)
    · simp only [hodd, ↓reduceIte]
      have hdiff := pairDiffSteps_spec (q := q) hn a b b a c ha hb hb ha (add_comm a b)
      refine ⟨fun G => PsiFormula.good_scale _ (PsiFormula.good_sumList _ _ fun t ht =>
        PsiFormula.good_scale _ ((ih (by omega) t.2.1 t.2.2.1 t.2.2.2 (hdiff.1 t ht).1
          (hdiff.1 t ht).2.1 (by have := (hdiff.1 t ht).2.2.1; omega)).1 G)), ?_, fun z => ?_⟩
      · refine PsiFormula.uses_scale _ (PsiFormula.uses_sumList _ _ fun t ht =>
          PsiFormula.uses_scale _ ?_)
        have ht' := hdiff.1 t ht
        refine PsiFormula.uses_mono (ih (by omega) t.2.1 t.2.2.1 t.2.2.2 ht'.1 ht'.2.1
          (by omega)).2.1 fun slot γ hγ => ?_
        exact ⟨by omega, by omega⟩
      · rw [PsiFormula.eval_scale, PsiFormula.eval_sumList]
        have hmap : ((pairDiffSteps a b b a c).map fun t =>
            (PsiFormula.scale t.1 (reconMixed m s t.2.1 t.2.2.1 t.2.2.2)).eval (psiJet m z)).sum =
            signedM z a b c - signedM z b a c := by
          rw [hdiff.2 z]
          congr 1
          refine List.map_congr_left fun t ht => ?_
          have ht' := hdiff.1 t ht
          rw [PsiFormula.eval_scale,
            (ih (by omega) t.2.1 t.2.2.1 t.2.2.2 ht'.1 ht'.2.1 (by omega)).2.2 z]
        rw [hmap]
        unfold signedM
        rw [mixedJet_symm z a b c]
        have hpow : (-1 : ℝ) ^ deg a * (-1 : ℝ) ^ deg b = -1 := by
          rw [← pow_add, hab, hodd.neg_one_pow]
        have hsq : (-1 : ℝ) ^ deg a * (-1 : ℝ) ^ deg a = 1 := by
          rw [← mul_pow]; norm_num
        linear_combination (mixedJet z a b c / 2) * hsq - (mixedJet z a b c / 2) * hpow
    · simp only [hodd, ↓reduceIte]
      have heven : Even (s + 1) := Nat.not_odd_iff_even.mp hodd
      let d := (s + 1) / 2
      have h2d : 2 * d = s + 1 := by obtain ⟨k, hk⟩ := heven; dsimp only [d]; omega
      have hd1 : 1 ≤ d := by omega
      have hdm : d - 1 < m ∧ deg (a + b) = 2 * d := ⟨by omega, by rw [deg_add, hab, h2d]⟩
      rw [dite_eq_left hdm]
      let t := slotOfMI (2 * d) (a + b) hdm.2
      let j : Fin m := ⟨d - 1, hdm.1⟩
      have hj_eq : 2 * d = 2 * (j.1 + 1) := by dsimp only [j]; omega
      let t' : SymSlotP n (2 * (j.1 + 1)) := symCast hj_eq t
      have hdiff_σ (σ : Equiv.Perm (Fin (2 * d))) :=
        pairDiffSteps_spec (q := q) hn a b (miOfTuple (leftHalf t σ)) (miOfTuple (rightHalf t σ)) c
          ha hb (by rw [deg_miOfTuple]; omega) (by rw [deg_miOfTuple]; omega)
          (by rw [leftHalf_add_rightHalf, miOfSlot_slotOfMI])
      refine ⟨fun G => ⟨PsiFormula.good_scale _ trivial,
        PsiFormula.good_scale _ (PsiFormula.good_sumList _ _ fun σ _ =>
          PsiFormula.good_sumList _ _ fun p hp =>
            PsiFormula.good_scale _ ((ih (by omega) p.2.1 p.2.2.1 p.2.2.2
              ((hdiff_σ σ).1 p hp).1 ((hdiff_σ σ).1 p hp).2.1
              (by have := ((hdiff_σ σ).1 p hp).2.2.1; omega)).1 G))⟩, ?_, fun z => ?_⟩
      · refine ⟨PsiFormula.uses_scale _ ⟨by dsimp only; omega, by dsimp only; omega⟩,
          PsiFormula.uses_scale _ (PsiFormula.uses_sumList _ _ fun σ _ =>
            PsiFormula.uses_sumList _ _ fun p hp =>
              PsiFormula.uses_scale _ ?_)⟩
        have hp' := (hdiff_σ σ).1 p hp
        refine PsiFormula.uses_mono (ih (by omega) p.2.1 p.2.2.1 p.2.2.2 hp'.1 hp'.2.1
          (by omega)).2.1 fun slot γ hγ => ⟨by omega, by omega⟩
      · simp only [PsiFormula.eval, PsiFormula.eval_scale, PsiFormula.eval_sumList]
        have hinner (σ : Equiv.Perm (Fin (2 * d))) :
            ((pairDiffSteps a b (miOfTuple (leftHalf t σ)) (miOfTuple (rightHalf t σ)) c).map
              fun p => p.1 * (reconMixed m s p.2.1 p.2.2.1 p.2.2.2).eval (psiJet m z)).sum =
            signedM z a b c - signedM z (miOfTuple (leftHalf t σ)) (miOfTuple (rightHalf t σ)) c := by
          rw [(hdiff_σ σ).2 z]
          congr 1
          refine List.map_congr_left fun p hp => ?_
          have hp' := (hdiff_σ σ).1 p hp
          rw [(ih (by omega) p.2.1 p.2.2.1 p.2.2.2 hp'.1 hp'.2.1 (by omega)).2.2 z]
        have hsum_σ :
            (((Finset.univ : Finset (Equiv.Perm (Fin (2 * d)))).toList.map fun σ =>
              ((pairDiffSteps a b (miOfTuple (leftHalf t σ)) (miOfTuple (rightHalf t σ)) c).map
                fun p => p.1 * (reconMixed m s p.2.1 p.2.2.1 p.2.2.2).eval (psiJet m z)).sum)).sum =
            (Nat.factorial (2 * d) : ℝ) * signedM z a b c -
              (-1 : ℝ) ^ d * ∑ σ : Equiv.Perm (Fin (2 * d)),
                mixedJet z (miOfTuple (leftHalf t σ)) (miOfTuple (rightHalf t σ)) c := by
          trans ((Finset.univ : Finset (Equiv.Perm (Fin (2 * d)))).toList.map fun σ =>
              signedM z a b c - signedM z (miOfTuple (leftHalf t σ)) (miOfTuple (rightHalf t σ)) c).sum
          · congr 1; exact List.map_congr_left fun σ _ => hinner σ
          · rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
            change ∑ σ : Equiv.Perm (Fin (2 * d)), (signedM z a b c - signedM z (miOfTuple (leftHalf t σ)) (miOfTuple (rightHalf t σ)) c) = _
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            unfold signedM
            rw [deg_miOfTuple]
        change (-1 : ℝ) ^ (deg a + d) * psiJet m z ⟨j, t'⟩ c +
          (-1 : ℝ) ^ deg a / (Nat.factorial (2 * d) : ℝ) *
            (((Finset.univ : Finset (Equiv.Perm (Fin (2 * d)))).toList.map fun σ =>
              ((pairDiffSteps a b (miOfTuple (leftHalf t σ)) (miOfTuple (rightHalf t σ)) c).map
                fun p => p.1 * (reconMixed m s p.2.1 p.2.2.1 p.2.2.2).eval (psiJet m z)).sum)).sum =
          mixedJet z a b c
        rw [hsum_σ]
        have hpsi_eq : psiJet m z ⟨j, t'⟩ c =
            ((Nat.factorial (2 * d) : ℝ)⁻¹) *
              ∑ σ : Equiv.Perm (Fin (2 * d)),
                mixedJet z (miOfTuple (leftHalf t σ)) (miOfTuple (rightHalf t σ)) c := by
          unfold psiJet
          have hgen : ∀ {a b : ℕ} (hab : a = b) (s₀ : SymSlotP n (2 * b)),
              ((Nat.factorial (2 * a) : ℝ)⁻¹) *
                ∑ σ : Equiv.Perm (Fin (2 * a)),
                  mixedJet z (miOfTuple (leftHalf (symCast (congrArg (2 * ·) hab.symm) s₀) σ))
                    (miOfTuple (rightHalf (symCast (congrArg (2 * ·) hab.symm) s₀) σ)) c =
              ((Nat.factorial (2 * b) : ℝ)⁻¹) *
                ∑ σ : Equiv.Perm (Fin (2 * b)),
                  mixedJet z (miOfTuple (leftHalf s₀ σ)) (miOfTuple (rightHalf s₀ σ)) c := by
            rintro a _ rfl s₀; rfl
          exact hgen (by dsimp only [j]; omega) t
        rw [hpsi_eq]
        unfold signedM
        have hfac : (Nat.factorial (2 * d) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hsqa : (-1 : ℝ) ^ deg a * (-1 : ℝ) ^ deg a = 1 := by rw [← mul_pow]; norm_num
        rw [pow_add]
        field_simp [hfac]
        linear_combination ((Nat.factorial (2 * d) : ℝ) * mixedJet z a b c) * hsqa

end ConstructiveMixedRecovery

section OrthogonalProjectionFormula

variable {n q m : ℕ}

def perpSub (K : Submodule ℝ (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  v - K.starProjection v

private lemma perpSub_mem_ortho (K : Submodule ℝ (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) : perpSub K v ∈ Kᗮ := by
  unfold perpSub
  exact Submodule.sub_starProjection_mem_orthogonal v

private lemma perpSub_inner_left (K : Submodule ℝ (EuclideanSpace ℝ (Fin q)))
    (u v : EuclideanSpace ℝ (Fin q)) :
    inner ℝ (perpSub K u) (perpSub K v) = inner ℝ u (perpSub K v) := by
  have ho : inner ℝ (K.starProjection u) (perpSub K v) = 0 :=
    perpSub_mem_ortho K v (K.starProjection u) (Submodule.starProjection_apply_mem K u)
  conv_lhs => rw [perpSub]
  rw [inner_sub_left, ho, sub_zero]

private lemma perpSub_add_span (K : Submodule ℝ (EuclideanSpace ℝ (Fin q)))
    (x u v : EuclideanSpace ℝ (Fin q)) (hx : x ∉ K) :
    inner ℝ (perpSub (K ⊔ Submodule.span ℝ {x}) u) (perpSub (K ⊔ Submodule.span ℝ {x}) v) =
      inner ℝ (perpSub K u) (perpSub K v) -
        (inner ℝ (perpSub K u) (perpSub K x) * inner ℝ (perpSub K x) (perpSub K v)) *
          (inner ℝ (perpSub K x) (perpSub K x))⁻¹ := by
  let w := perpSub K x
  have hw0 : w ≠ 0 := by
    intro h0
    have hxeq : x = K.starProjection x := sub_eq_zero.mp h0
    rw [hxeq] at hx
    exact hx (Submodule.starProjection_apply_mem K x)
  have hwnorm : inner ℝ w w ≠ 0 := by
    intro h0; exact hw0 (inner_self_eq_zero.mp h0)
  let c (y : EuclideanSpace ℝ (Fin q)) : ℝ := inner ℝ y w * (inner ℝ w w)⁻¹
  have hdecomp (y : EuclideanSpace ℝ (Fin q)) :
      perpSub (K ⊔ Submodule.span ℝ {x}) y = perpSub K y - c y • w := by
    have hproj_mem : K.starProjection y + c y • w ∈ K ⊔ Submodule.span ℝ {x} := by
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.starProjection_apply_mem K y)) ?_
      refine Submodule.smul_mem _ _ ?_
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
        (Submodule.mem_sup_left (Submodule.starProjection_apply_mem K x))
    have horth : perpSub K y - c y • w ∈ (K ⊔ Submodule.span ℝ {x})ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      rcases Submodule.mem_sup.mp hz with ⟨k, hk, u', hu', rfl⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu'
      have horthK : perpSub K y - c y • w ∈ Kᗮ :=
        Submodule.sub_mem _ (perpSub_mem_ortho K y) (Submodule.smul_mem _ _ (perpSub_mem_ortho K x))
      have hk0 : inner ℝ k (perpSub K y - c y • w) = 0 := horthK k hk
      have hkx : inner ℝ (K.starProjection x) (perpSub K y - c y • w) = 0 :=
        horthK (K.starProjection x) (Submodule.starProjection_apply_mem K x)
      have hx0 : inner ℝ x (perpSub K y - c y • w) = 0 := by
        have hxsplit : x = w + K.starProjection x := (sub_add_cancel x _).symm
        rw [hxsplit, inner_add_left, hkx, add_zero, inner_sub_right, inner_smul_right]
        rw [← real_inner_comm w (perpSub K y), perpSub_inner_left]
        dsimp only [c]
        rw [mul_assoc, inv_mul_cancel₀ hwnorm, mul_one, sub_self]
      rw [inner_add_left, hk0, zero_add, inner_smul_left, hx0, mul_zero]
    have hproj_eq : (K ⊔ Submodule.span ℝ {x}).starProjection y =
        K.starProjection y + c y • w := by
      refine Submodule.eq_starProjection_of_mem_orthogonal hproj_mem ?_
      have hsub : y - (K.starProjection y + c y • w) = perpSub K y - c y • w := by
        unfold perpSub; abel
      rw [hsub]
      exact horth
    unfold perpSub
    rw [hproj_eq]
    abel
  rw [hdecomp u, hdecomp v, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have h1 : inner ℝ (perpSub K u) w = inner ℝ u w := perpSub_inner_left K u x
  have h2 : inner ℝ w (perpSub K v) = inner ℝ w v := by
    rw [real_inner_comm, perpSub_inner_left, real_inner_comm]
  have h3 : inner ℝ w v = inner ℝ v w := real_inner_comm _ _
  dsimp only [c, w]
  rw [h1, h2, h3]
  field_simp [hwnorm]
  ring

def keysList (n k : ℕ) : List (MI n) :=
  (Finset.univ : Finset (OscIndex n k)).toList.map oscIndexMI

def gsCorr (m : ℕ) : List (MI n) → MI n → MI n → PsiFormula n m
  | [], _, _ => .num 0
  | x :: L, a, b =>
    let R (u v : MI n) := PsiFormula.sub (reconMixed m (deg u + deg v) u v 0) (gsCorr m L u v)
    .add (gsCorr m L a b) (.mul (.mul (R a x) (R x b)) (.inv (R x x)))

lemma gsCorr_spec (hn : 0 < n) {d : ℕ} (hdm : d ≤ m)
    {L : List (MI n)} (hL_deg : ∀ x ∈ L, 0 < deg x ∧ deg x < d)
    {z : Jet n (Fin q) ℝ}
    (hL_li : LinearIndependent ℝ (fun i : Fin L.length => WithLp.toLp 2 (fun r => z r (L.get i))))
    {a b : MI n} (ha : 0 < deg a ∧ deg a ≤ d) (hb : 0 < deg b ∧ deg b ≤ d) :
    (gsCorr m L a b).Good (psiJet m z) ∧
    (gsCorr m L a b).Uses (fun slot γ => slot.1.1 + 1 < d ∧ deg γ ≤ 2 * m) ∧
    (gsCorr m L a b).eval (psiJet m z) =
      inner ℝ (WithLp.toLp 2 (fun r => z r a)) (WithLp.toLp 2 (fun r => z r b)) -
      inner ℝ
        (perpSub (Submodule.span ℝ ((fun α => WithLp.toLp 2 (fun r => z r α)) '' {x | x ∈ L}))
          (WithLp.toLp 2 (fun r => z r a)))
        (perpSub (Submodule.span ℝ ((fun α => WithLp.toLp 2 (fun r => z r α)) '' {x | x ∈ L}))
          (WithLp.toLp 2 (fun r => z r b))) := by
  let vec (α : MI n) : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun r => z r α)
  have hinner_eq (u v : MI n) : mixedJet z u v 0 = inner ℝ (vec u) (vec v) := by
    rw [mixedJet_zero, EuclideanSpace.inner_eq_star_dotProduct]
    simp [vec, dotProduct, mul_comm]
  induction L generalizing a b with
  | nil =>
    refine ⟨trivial, trivial, ?_⟩
    simp [gsCorr, PsiFormula.eval, perpSub]
  | cons x L ih =>
    have hx := hL_deg x List.mem_cons_self
    have hL_deg' : ∀ y ∈ L, 0 < deg y ∧ deg y < d := fun y hy => hL_deg y (List.mem_cons_of_mem _ hy)
    have hL_li' : LinearIndependent ℝ (fun i : Fin L.length => vec (L.get i)) :=
      hL_li.comp Fin.succ (Fin.succ_injective _)
    have hx_not_mem : vec x ∉ Submodule.span ℝ (vec '' {y | y ∈ L}) := by
      intro hmem
      have hspan_eq : Submodule.span ℝ (vec '' {y | y ∈ L}) =
          Submodule.span ℝ (Set.range fun i : Fin L.length => vec (L.get i)) := by
        congr 1; ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨L.get i, List.get_mem L i, rfl⟩
      rw [hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      let c' : Fin (x :: L).length → ℝ := Fin.cons (-1) c
      have hsum0 : ∑ i : Fin (x :: L).length, c' i • vec ((x :: L).get i) = 0 := by
        change ∑ i : Fin (L.length + 1), c' i • vec ((x :: L).get i) = 0
        rw [Fin.sum_univ_succ]
        have h0 : (x :: L).get (0 : Fin (L.length + 1)) = x := rfl
        have hs : ∀ i : Fin L.length, (x :: L).get i.succ = L.get i := fun _ => rfl
        simp only [c', Fin.cons_zero, Fin.cons_succ, h0, hs, neg_one_smul, hc]
        exact neg_add_cancel (vec x)
      have hc0 := Fintype.linearIndependent_iff.mp hL_li c' hsum0 0
      simp [c'] at hc0
    have hR (u v : MI n) (hu : 0 < deg u ∧ deg u ≤ d) (hv : 0 < deg v ∧ deg v ≤ d)
        (hlt : deg u + deg v < 2 * d) :
        let R := PsiFormula.sub (reconMixed m (deg u + deg v) u v 0) (gsCorr m L u v)
        R.Good (psiJet m z) ∧
        R.Uses (fun slot γ => slot.1.1 + 1 < d ∧ deg γ ≤ 2 * m) ∧
        R.eval (psiJet m z) =
          inner ℝ (perpSub (Submodule.span ℝ (vec '' {y | y ∈ L})) (vec u))
            (perpSub (Submodule.span ℝ (vec '' {y | y ∈ L})) (vec v)) := by
      have hrec := reconMixed_spec (q := q) (m := m) hn (deg u + deg v) (by omega) u v 0 hu.1 hv.1 rfl
      have hih := ih hL_deg' hL_li' hu hv
      refine ⟨⟨hrec.1 _, hih.1⟩, ⟨PsiFormula.uses_mono hrec.2.1 fun slot γ hγ => ?_, hih.2.1⟩, ?_⟩
      · refine ⟨by omega, ?_⟩
        simp only [show deg (0 : MI n) = 0 by simp [deg], add_zero] at hγ
        omega
      · simp only [PsiFormula.eval, hrec.2.2 z, hinner_eq, hih.2.2]
        ring
    have hab_ih := ih hL_deg' hL_li' ha hb
    have hax := hR a x ha ⟨hx.1, hx.2.le⟩ (by omega)
    have hxb := hR x b ⟨hx.1, hx.2.le⟩ hb (by omega)
    have hxx := hR x x ⟨hx.1, hx.2.le⟩ ⟨hx.1, hx.2.le⟩ (by omega)
    have hxx_ne : (PsiFormula.sub (reconMixed m (deg x + deg x) x x 0) (gsCorr m L x x)).eval (psiJet m z) ≠ 0 := by
      rw [hxx.2.2]
      intro h0
      have hw0 : perpSub (Submodule.span ℝ (vec '' {y | y ∈ L})) (vec x) = 0 :=
        inner_self_eq_zero.mp h0
      have hmem : vec x = (Submodule.span ℝ (vec '' {y | y ∈ L})).starProjection (vec x) :=
        sub_eq_zero.mp hw0
      rw [hmem] at hx_not_mem
      exact hx_not_mem (Submodule.starProjection_apply_mem _ (vec x))
    refine ⟨⟨hab_ih.1, ⟨⟨hax.1, hxb.1⟩, ⟨hxx.1, hxx_ne⟩⟩⟩,
      ⟨hab_ih.2.1, ⟨⟨hax.2.1, hxb.2.1⟩, hxx.2.1⟩⟩, ?_⟩
    have hspan_cons : Submodule.span ℝ (vec '' {y | y ∈ x :: L}) =
        Submodule.span ℝ (vec '' {y | y ∈ L}) ⊔ Submodule.span ℝ {vec x} := by
      have hset : vec '' {y | y ∈ x :: L} = vec '' {y | y ∈ L} ∪ {vec x} := by
        ext v; simp [eq_comm]
      rw [hset, Submodule.span_union]
    rw [hspan_cons, perpSub_add_span _ _ _ _ hx_not_mem]
    change (gsCorr m L a b).eval (psiJet m z) +
      ((PsiFormula.sub (reconMixed m (deg a + deg x) a x 0) (gsCorr m L a x)).eval (psiJet m z) *
        (PsiFormula.sub (reconMixed m (deg x + deg b) x b 0) (gsCorr m L x b)).eval (psiJet m z)) *
      ((PsiFormula.sub (reconMixed m (deg x + deg x) x x 0) (gsCorr m L x x)).eval (psiJet m z))⁻¹ = _
    rw [hab_ih.2.2, hax.2.2, hxb.2.2, hxx.2.2]
    ring

def omegaCorr (m : ℕ) (s : SlotM n m) : PsiFormula n m :=
  let d := s.1.1 + 1
  PsiFormula.scale ((Nat.factorial (2 * d) : ℝ)⁻¹)
    (PsiFormula.sumList (Finset.univ : Finset (Equiv.Perm (Fin (2 * d)))).toList fun σ =>
      gsCorr m (keysList n s.1.1) (miOfTuple (leftHalf s.2 σ)) (miOfTuple (rightHalf s.2 σ)))

lemma omegaCorr_uses (hn : 0 < n) (s : SlotM n m) :
    (omegaCorr m s).Uses (fun slot γ => slot.1.1 < s.1.1 ∧ deg γ ≤ 2 * m) := by
  have hgs_uses : ∀ (M : List (MI n)), (∀ x ∈ M, 0 < deg x ∧ deg x < s.1.1 + 1) →
      ∀ (a b : MI n), (0 < deg a ∧ deg a ≤ s.1.1 + 1) → (0 < deg b ∧ deg b ≤ s.1.1 + 1) →
      (gsCorr m M a b).Uses (fun slot γ => slot.1.1 < s.1.1 ∧ deg γ ≤ 2 * m) := by
    intro M
    induction M with
    | nil => intro _ _ _ _ _; trivial
    | cons x L' ih =>
      intro hM_deg a b ha hb
      have hx := hM_deg x List.mem_cons_self
      have hL' : ∀ y ∈ L', 0 < deg y ∧ deg y < s.1.1 + 1 :=
        fun y hy => hM_deg y (List.mem_cons_of_mem _ hy)
      have hR (u v : MI n) (hu : 0 < deg u ∧ deg u ≤ s.1.1 + 1)
          (hv : 0 < deg v ∧ deg v ≤ s.1.1 + 1) (hlt : deg u + deg v < 2 * (s.1.1 + 1)) :
          (PsiFormula.sub (reconMixed m (deg u + deg v) u v 0) (gsCorr m L' u v)).Uses
            (fun slot γ => slot.1.1 < s.1.1 ∧ deg γ ≤ 2 * m) := by
        have hrec := (reconMixed_spec (q := 1) (m := m) hn (deg u + deg v)
          (by have := s.1.isLt; omega) u v 0 hu.1 hv.1 rfl).2.1
        refine ⟨PsiFormula.uses_mono hrec fun slot γ hγ => ?_, ih hL' u v hu hv⟩
        simp only [show deg (0 : MI n) = 0 by simp [deg], add_zero] at hγ
        have := s.1.isLt
        exact ⟨by omega, by omega⟩
      exact ⟨ih hL' a b ha hb, ⟨⟨hR a x ha ⟨hx.1, hx.2.le⟩ (by omega),
        hR x b ⟨hx.1, hx.2.le⟩ hb (by omega)⟩,
        hR x x ⟨hx.1, hx.2.le⟩ ⟨hx.1, hx.2.le⟩ (by omega)⟩⟩
  have hL_deg : ∀ x ∈ keysList n s.1.1, 0 < deg x ∧ deg x < s.1.1 + 1 := by
    intro x hx
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
    rw [oscIndexMI_deg]
    exact ⟨Nat.succ_pos _, Nat.succ_lt_succ idx.1.isLt⟩
  unfold omegaCorr
  refine PsiFormula.uses_scale _ (PsiFormula.uses_sumList _ _ fun σ _ => ?_)
  exact hgs_uses (keysList n s.1.1) hL_deg _ _ ⟨by rw [deg_miOfTuple]; omega, by rw [deg_miOfTuple]⟩
    ⟨by rw [deg_miOfTuple]; omega, by rw [deg_miOfTuple]⟩

private lemma keysList_li_of_oscFree {v : MI n → EuclideanSpace ℝ (Fin q)} {k : ℕ}
    (hfree : LinearIndependent ℝ (fun idx : OscIndex n k => v (oscIndexMI idx))) :
    LinearIndependent ℝ (fun i : Fin (keysList n k).length => v ((keysList n k).get i)) := by
  let L₀ := (Finset.univ : Finset (OscIndex n k)).toList
  have hnodup : L₀.Nodup := Finset.nodup_toList _
  have hlen : (keysList n k).length = L₀.length := List.length_map _
  have hcomp : (fun i : Fin (keysList n k).length => v ((keysList n k).get i)) =
      (fun idx : OscIndex n k => v (oscIndexMI idx)) ∘ (fun i => L₀.get (Fin.cast hlen i)) := by
    funext i
    have hi : i.1 < (L₀.map oscIndexMI).length := i.isLt
    have hi' : i.1 < L₀.length := hlen ▸ i.isLt
    change v ((L₀.map oscIndexMI)[i.1]'hi) = v (oscIndexMI (L₀[i.1]'hi'))
    rw [List.getElem_map]
  rw [hcomp]
  refine hfree.comp _ fun i j h => ?_
  have hget := (List.Nodup.get_inj_iff hnodup).mp h
  have hv : (Fin.cast hlen i).1 = (Fin.cast hlen j).1 := congrArg Fin.val hget
  exact Fin.ext hv

private lemma keysList_span_eq {v : MI n → EuclideanSpace ℝ (Fin q)} (k : ℕ) :
    Submodule.span ℝ (v '' {x | x ∈ keysList n k}) =
      Submodule.span ℝ (Set.range fun idx : OscIndex n k => v (oscIndexMI idx)) := by
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, keysList, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨idx, rfl⟩, rfl⟩; exact ⟨idx, rfl⟩
  · rintro ⟨idx, rfl⟩; exact ⟨oscIndexMI idx, ⟨idx, rfl⟩, rfl⟩

lemma osculatingFree_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {f : R n → R q} {x : R n}
    (hfree : OsculatingFree k₂ f x) : OsculatingFree k₁ f x := by
  let emb : OscIndex n k₁ → OscIndex n k₂ := fun idx => ⟨⟨idx.1.1, lt_of_lt_of_le idx.1.isLt h⟩, idx.2⟩
  have hinj : Function.Injective emb := by
    rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ heq
    have hi : i₁ = i₂ := Fin.ext (congrArg (fun p : OscIndex n k₂ => p.1.1) heq)
    subst hi
    exact congrArg (Sigma.mk i₁) (eq_of_heq (Sigma.mk.inj heq).2)
  exact hfree.comp emb hinj

lemma chartOscFree_mono {O : Set (Space n)} {pt : O} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    {X : Fin q → O → ℝ} {x : O}
    (hfree : ChartOscFree pt k₂ X x) : ChartOscFree pt k₁ X x := by
  let emb : OscIndex n k₁ → OscIndex n k₂ := fun idx => ⟨⟨idx.1.1, lt_of_lt_of_le idx.1.isLt h⟩, idx.2⟩
  have hinj : Function.Injective emb := by
    rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ heq
    have hi : i₁ = i₂ := Fin.ext (congrArg (fun p : OscIndex n k₂ => p.1.1) heq)
    subst hi
    exact congrArg (Sigma.mk i₁) (eq_of_heq (Sigma.mk.inj heq).2)
  exact hfree.comp emb hinj

private lemma perpSub_congr {K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin q))} (h : K₁ = K₂)
    (v : EuclideanSpace ℝ (Fin q)) : perpSub K₁ v = perpSub K₂ v := by
  subst h; rfl

theorem omegaCorr_chart (hn : 0 < n) {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    {X : Fin q → O → ℝ} (hX : ∀ r, Smooth pt (X r)) (x : O)
    (hfree : ChartOscFree pt (m - 1) X x) (s : SlotM n m) :
    (omegaCorr m s).Good (fun s' c => RealChart.lift pt (fun y => psiMChart pt m X y s') x c) ∧
    omegaMChart pt m X x s =
      psiMChart pt m X x s -
        (omegaCorr m s).eval (fun s' c => RealChart.lift pt (fun y => psiMChart pt m X y s') x c) := by
  have hG_eq : (fun s' c => RealChart.lift pt (fun y => psiMChart pt m X y s') x c) =
      psiJet m (liftAll pt X x) := funext fun s' => funext fun c =>
    lift_psiMChart_eq_psiJet hO pt hX x s' c
  rw [hG_eq]
  let vec : MI n → EuclideanSpace ℝ (Fin q) := fun α => WithLp.toLp 2 (fun r => liftAll pt X x r α)
  have hfree_s : ChartOscFree pt s.1.1 X x := chartOscFree_mono (by have := s.1.isLt; omega) hfree
  have hfree_mi : LinearIndependent ℝ (fun idx : OscIndex n s.1.1 => vec (oscIndexMI idx)) := by
    have hfn : (fun idx : OscIndex n s.1.1 => vec (oscIndexMI idx)) =
        fun idx : OscIndex n s.1.1 => chartLiftVec pt X x (miOfTuple (repT idx.2)) := by
      funext idx
      change WithLp.toLp 2 (fun r => RealChart.lift pt (X r) x (miOfSlot idx.2)) =
        WithLp.toLp 2 (fun r => RealChart.lift pt (X r) x (miOfTuple (repT idx.2)))
      rw [miOfSlot_eq_miOfTuple]
    rw [hfn]
    exact hfree_s
  have hL_deg : ∀ y ∈ keysList n s.1.1, 0 < deg y ∧ deg y < s.1.1 + 1 := by
    intro y hy
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hy
    rw [oscIndexMI_deg]; exact ⟨Nat.succ_pos _, Nat.succ_lt_succ idx.1.isLt⟩
  have hli := keysList_li_of_oscFree (v := vec) hfree_mi
  have hgs (σ : Equiv.Perm (Fin (2 * (s.1.1 + 1)))) :=
    gsCorr_spec hn s.1.isLt hL_deg hli
      (a := miOfTuple (leftHalf s.2 σ)) (b := miOfTuple (rightHalf s.2 σ))
      ⟨by rw [deg_miOfTuple]; omega, by rw [deg_miOfTuple]⟩
      ⟨by rw [deg_miOfTuple]; omega, by rw [deg_miOfTuple]⟩
  refine ⟨PsiFormula.good_scale _ (PsiFormula.good_sumList _ _ fun σ _ => (hgs σ).1), ?_⟩
  unfold omegaCorr
  rw [PsiFormula.eval_scale, PsiFormula.eval_sumList]
  have hspan : Submodule.span ℝ (vec '' {y | y ∈ keysList n s.1.1}) = chartOscSpace pt s.1.1 X x := by
    rw [keysList_span_eq (v := vec)]
    unfold chartOscSpace chartLiftVec
    congr 1; ext w; simp only [Set.mem_range]
    refine exists_congr fun idx => ?_
    change (WithLp.toLp 2 (fun r => RealChart.lift pt (X r) x (miOfSlot idx.2)) = w) ↔ _
    rw [miOfSlot_eq_miOfTuple]
  have hsum :
      (((Finset.univ : Finset (Equiv.Perm (Fin (2 * (s.1.1 + 1))))).toList.map fun σ =>
        (gsCorr m (keysList n s.1.1) (miOfTuple (leftHalf s.2 σ)) (miOfTuple (rightHalf s.2 σ))).eval
          (psiJet m (liftAll pt X x))).sum) =
      ∑ σ : Equiv.Perm (Fin (2 * (s.1.1 + 1))),
        ((∑ r : Fin q, RealChart.lift pt (X r) x (miOfTuple (leftHalf s.2 σ)) *
            RealChart.lift pt (X r) x (miOfTuple (rightHalf s.2 σ))) -
          inner ℝ (chartNormal pt s.1.1 X x (miOfTuple (leftHalf s.2 σ)))
            (chartNormal pt s.1.1 X x (miOfTuple (rightHalf s.2 σ)))) := by
    trans ((Finset.univ : Finset (Equiv.Perm (Fin (2 * (s.1.1 + 1))))).toList.map fun σ =>
        (∑ r : Fin q, RealChart.lift pt (X r) x (miOfTuple (leftHalf s.2 σ)) *
            RealChart.lift pt (X r) x (miOfTuple (rightHalf s.2 σ))) -
          inner ℝ (chartNormal pt s.1.1 X x (miOfTuple (leftHalf s.2 σ)))
            (chartNormal pt s.1.1 X x (miOfTuple (rightHalf s.2 σ)))).sum
    · congr 1
      refine List.map_congr_left fun σ _ => ?_
      rw [(hgs σ).2.2]
      have h1 : inner ℝ (WithLp.toLp 2 (fun r => liftAll pt X x r (miOfTuple (leftHalf s.2 σ))))
          (WithLp.toLp 2 (fun r => liftAll pt X x r (miOfTuple (rightHalf s.2 σ)))) =
          ∑ r : Fin q, RealChart.lift pt (X r) x (miOfTuple (leftHalf s.2 σ)) *
            RealChart.lift pt (X r) x (miOfTuple (rightHalf s.2 σ)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, liftAll, mul_comm]
      have h2 (a : MI n) :
          perpSub (Submodule.span ℝ ((fun α => WithLp.toLp 2 (fun r => liftAll pt X x r α)) ''
            {y | y ∈ keysList n s.1.1}))
            (WithLp.toLp 2 (fun r => liftAll pt X x r a)) =
          chartNormal pt s.1.1 X x a := by
        rw [perpSub_congr hspan]
        unfold perpSub chartNormal chartLiftVec liftAll
        congr 1
      rw [h1, h2, h2]
    · rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hsum, Finset.sum_sub_distrib, mul_sub]
  unfold omegaMChart psiMChart
  dsimp only
  rw [sub_sub_cancel]

theorem omegaCorr_euclid (hn : 0 < n) {f : R n → R q} {x : R n} (hf : Reg f x)
    (hfree : OsculatingFree (m - 1) f x) (s : SlotM n m) :
    (omegaCorr m s).Good (fun s' c => dMI c (fun y => PsiM m f y s') x) ∧
    OmegaM m f x s =
      PsiM m f x s -
        (omegaCorr m s).eval (fun s' c => dMI c (fun y => PsiM m f y s') x) := by
  obtain ⟨O, hOsub, hO, hxO⟩ := _root_.mem_nhds_iff.mp hf
  let pt : O := ⟨x, hxO⟩
  let X : Fin q → O → ℝ := fun r y => f y.val r
  have hXO : OnPatch O f := fun y => hOsub y.property
  have hX : ∀ r, Smooth pt (X r) := fun r => (fields hO pt hXO r).property
  have hlift_dTuple {d : ℕ} (I : Fin d → Fin n) :
      chartLiftVec pt X pt (miOfTuple I) = dTupleVec I f x := by
    apply WithLp.ofLp_injective
    funext r
    exact lift_miOfTuple_eq_dTuple hO pt pt hXO I r
  have hfree_c : ChartOscFree pt (m - 1) X pt := by
    unfold ChartOscFree
    unfold OsculatingFree at hfree
    convert hfree using 1
    funext idx
    exact hlift_dTuple (repT idx.2)
  have hchart := omegaCorr_chart hn hO pt hX pt hfree_c s
  have hpsi_eq (s' : SlotM n m) (c : MI n) :
      RealChart.lift pt (fun y => psiMChart pt m X y s') pt c = dMI c (fun y => PsiM m f y s') x := by
    rw [dMI_psiM_eq_psiJet hO pt pt hXO s' c, lift_psiMChart_eq_psiJet hO pt hX pt s' c]
  have hG : (fun s' c => RealChart.lift pt (fun y => psiMChart pt m X y s') pt c) =
      fun s' c => dMI c (fun y => PsiM m f y s') x := funext fun s' => funext fun c => hpsi_eq s' c
  have hPsi_eq : psiMChart pt m X pt s = PsiM m f x s := by
    unfold psiMChart PsiM
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun r _ => ?_
    rw [lift_miOfTuple_eq_dTuple hO pt pt hXO, lift_miOfTuple_eq_dTuple hO pt pt hXO]
  have hOsc_eq : chartOscSpace pt s.1.1 X pt = osculatingSpace s.1.1 f x := by
    unfold chartOscSpace osculatingSpace
    congr 1; ext w; simp only [Set.mem_range]
    refine exists_congr fun idx => by rw [hlift_dTuple]
  have hNorm_eq {d : ℕ} (I : Fin d → Fin n) :
      chartNormal pt s.1.1 X pt (miOfTuple I) = normalDeriv s.1.1 I f x := by
    change perpSub (chartOscSpace pt s.1.1 X pt) (chartLiftVec pt X pt (miOfTuple I)) =
      perpSub (osculatingSpace s.1.1 f x) (dTupleVec I f x)
    rw [hlift_dTuple, perpSub_congr hOsc_eq]
  have hOmega_eq : omegaMChart pt m X pt s = OmegaM m f x s := by
    unfold omegaMChart OmegaM
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun σ _ => by rw [hNorm_eq, hNorm_eq]
  rw [hG, hPsi_eq, hOmega_eq] at hchart
  exact hchart

end OrthogonalProjectionFormula

end HigherMetrics
end
