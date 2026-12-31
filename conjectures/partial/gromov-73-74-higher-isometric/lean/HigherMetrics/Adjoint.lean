module

public import HigherMetrics.Statement
public import HigherMetrics.Quadratic
public import HigherMetrics.PolynomialElimination
public import HigherOrderPDE.Engine.Bridge
public import HigherOrderPDE.HigherIsometric.Axis.Contraction

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open MvPolynomial
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Universal Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric
open HigherOrderPDE.HigherIsometric.Axis

namespace HigherMetrics

section TupleAndPerm

variable {n : ℕ}

def symCast {a b : ℕ} (h : a = b) (s : SymSlotP n a) : SymSlotP n b :=
  ⟨s.1, h ▸ s.2⟩

@[simp] lemma symCast_val {a b : ℕ} (h : a = b) (s : SymSlotP n a) :
    (symCast h s).val = s.val := rfl

@[simp] lemma symCast_refl {a : ℕ} (s : SymSlotP n a) :
    symCast rfl s = s := rfl

lemma miOfSlot_symCast {a b : ℕ} (h : a = b) (s : SymSlotP n a) :
    miOfSlot (symCast h s) = miOfSlot s := rfl

def wordOfTuple {d : ℕ} (I : Fin d → Fin n) : List (Fin n) :=
  List.ofFn I

lemma length_wordOfTuple {d : ℕ} (I : Fin d → Fin n) : (wordOfTuple I).length = d :=
  List.length_ofFn

lemma order_wordOfTuple {d : ℕ} (I : Fin d → Fin n) :
    RealChart.order (wordOfTuple I) = miOfTuple I := by
  funext i
  unfold RealChart.order wordOfTuple miOfTuple
  rw [List.count_ofFn]

lemma miOfTuple_perm {d : ℕ} (I : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    miOfTuple (I ∘ σ) = miOfTuple I := by
  funext i
  unfold miOfTuple
  refine Finset.card_bij (fun k _ => σ k) (fun k hk => ?_) (fun k₁ _ k₂ _ h => σ.injective h)
    (fun k hk => ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
    exact hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
    simpa [σ.apply_symm_apply] using hk

lemma miOfSlot_eq_miOfTuple {d : ℕ} (t : SymSlotP n d) :
    miOfSlot t = miOfTuple (repT t) := by
  funext i
  have ht := symOfTuple_repT t
  change Multiset.count i t.val = (Finset.univ.filter fun k : Fin d => repT t k = i).card
  conv_lhs => rw [← ht]
  change Multiset.count i (Multiset.ofList (List.ofFn (repT t))) = _
  rw [Multiset.coe_count, List.count_ofFn]

lemma leftHalf_add_rightHalf {d : ℕ} (t : SymSlotP n (2 * d)) (σ : Equiv.Perm (Fin (2 * d))) :
    miOfTuple (leftHalf t σ) + miOfTuple (rightHalf t σ) = miOfSlot t := by
  rw [miOfSlot_eq_miOfTuple, ← miOfTuple_perm (repT t) σ]
  funext i
  simp only [Pi.add_apply, miOfTuple, leftHalf, rightHalf, Function.comp_apply]
  let S₁ : Finset (Fin (2 * d)) := Finset.univ.filter fun k => k.1 < d ∧ repT t (σ k) = i
  let S₂ : Finset (Fin (2 * d)) := Finset.univ.filter fun k => d ≤ k.1 ∧ repT t (σ k) = i
  have h1 : (Finset.univ.filter fun k : Fin d => repT t (σ ⟨k.1, by omega⟩) = i).card = S₁.card := by
    refine Finset.card_bij (fun k _ => (⟨k.1, by omega⟩ : Fin (2 * d))) (fun k hk => ?_)
      (fun k₁ _ k₂ _ h => by have := congrArg Fin.val h; dsimp only at this; exact Fin.ext this)
      (fun k hk => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁] at hk ⊢
      exact ⟨k.isLt, hk⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁] at hk
      exact ⟨⟨k.1, hk.1⟩, by simpa using hk.2, rfl⟩
  have h2 : (Finset.univ.filter fun k : Fin d => repT t (σ ⟨d + k.1, by omega⟩) = i).card = S₂.card := by
    refine Finset.card_bij (fun k _ => (⟨d + k.1, by omega⟩ : Fin (2 * d))) (fun k hk => ?_)
      (fun k₁ _ k₂ _ h => by have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega))
      (fun k hk => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂] at hk ⊢
      exact ⟨Nat.le_add_right d k.1, hk⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂] at hk
      have hklt := k.isLt
      refine ⟨⟨k.1 - d, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hidx : (⟨d + (k.1 - d), by omega⟩ : Fin (2 * d)) = k := Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact hk.2
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun k _ h₁ h₂ => by omega
  have hunion : S₁ ∪ S₂ = Finset.univ.filter fun k : Fin (2 * d) => repT t (σ k) = i := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂]
    by_cases hlt : k.1 < d
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt, not_lt.mp hlt]
  change (Finset.univ.filter fun k : Fin d => repT t (σ ⟨k.1, by omega⟩) = i).card +
      (Finset.univ.filter fun k : Fin d => repT t (σ ⟨d + k.1, by omega⟩) = i).card =
    (Finset.univ.filter fun k : Fin (2 * d) => repT t (σ k) = i).card
  rw [h1, h2, ← Finset.card_union_of_disjoint hdisj, hunion]

def swapHalves (d : ℕ) : Equiv.Perm (Fin (2 * d)) where
  toFun k := if h : k.1 < d then ⟨d + k.1, by omega⟩ else ⟨k.1 - d, by omega⟩
  invFun k := if h : k.1 < d then ⟨d + k.1, by omega⟩ else ⟨k.1 - d, by omega⟩
  left_inv k := by
    dsimp only
    by_cases h : k.1 < d
    · simp only [h, ↓reduceDIte, show ¬ (d + k.1 < d) by omega]
      exact Fin.ext (by dsimp only; omega)
    · simp only [h, ↓reduceDIte, show k.1 - d < d by omega]
      exact Fin.ext (by dsimp only; omega)
  right_inv k := by
    dsimp only
    by_cases h : k.1 < d
    · simp only [h, ↓reduceDIte, show ¬ (d + k.1 < d) by omega]
      exact Fin.ext (by dsimp only; omega)
    · simp only [h, ↓reduceDIte, show k.1 - d < d by omega]
      exact Fin.ext (by dsimp only; omega)

lemma leftHalf_swapHalves {d : ℕ} (t : SymSlotP n (2 * d)) (σ : Equiv.Perm (Fin (2 * d))) :
    leftHalf t (σ * swapHalves d) = rightHalf t σ := by
  funext k
  simp [leftHalf, rightHalf, swapHalves, k.isLt]

lemma rightHalf_swapHalves {d : ℕ} (t : SymSlotP n (2 * d)) (σ : Equiv.Perm (Fin (2 * d))) :
    rightHalf t (σ * swapHalves d) = leftHalf t σ := by
  funext k
  have h1 : ¬ d + k.1 < d := by omega
  simp only [leftHalf, rightHalf, Equiv.Perm.mul_apply, swapHalves, Equiv.coe_fn_mk, h1, ↓reduceDIte]
  congr 2
  exact Fin.ext (by dsimp only; omega)

lemma sum_swapHalves {α : Type*} [AddCommMonoid α] {d : ℕ} (t : SymSlotP n (2 * d))
    (g : (Fin d → Fin n) → (Fin d → Fin n) → α) :
    ∑ σ : Equiv.Perm (Fin (2 * d)), g (rightHalf t σ) (leftHalf t σ) =
      ∑ σ : Equiv.Perm (Fin (2 * d)), g (leftHalf t σ) (rightHalf t σ) := by
  refine Fintype.sum_equiv (Equiv.mulRight (swapHalves d)) _ _ fun σ => ?_
  simp [leftHalf_swapHalves, rightHalf_swapHalves]

end TupleAndPerm

section WordDAndAdjoint

variable {n q : ℕ}

def wordD {S : Type} [CommRing S] [Algebra ℝ S] (P : Realization n q S) :
    List (Fin n) → S →+ S
  | [] => AddMonoidHom.id S
  | i :: l => (wordD P l).comp (P.D i).toLinearMap.toAddMonoidHom

lemma wordD_nil {S : Type} [CommRing S] [Algebra ℝ S] (P : Realization n q S) (x : S) :
    wordD P [] x = x := rfl

lemma wordD_cons {S : Type} [CommRing S] [Algebra ℝ S] (P : Realization n q S)
    (i : Fin n) (l : List (Fin n)) (x : S) :
    wordD P (i :: l) x = wordD P l (P.D i x) := rfl

lemma wordD_append {S : Type} [CommRing S] [Algebra ℝ S] (P : Realization n q S)
    (l₁ l₂ : List (Fin n)) (x : S) :
    wordD P (l₁ ++ l₂) x = wordD P l₂ (wordD P l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons i l₁ ih => exact ih (P.D i x)

lemma wordD_perm {S : Type} [CommRing S] [Algebra ℝ S] (P : Realization n q S)
    {l₁ l₂ : List (Fin n)} (h : l₁.Perm l₂) (x : S) :
    wordD P l₁ x = wordD P l₂ x := by
  induction h generalizing x with
  | nil => rfl
  | cons i _ ih => exact ih (P.D i x)
  | swap i j l =>
    change wordD P l (P.D i (P.D j x)) = wordD P l (P.D j (P.D i x))
    rw [P.commute]
  | trans _ _ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

lemma minus_eq_wordD {S : Type} [CommRing S] [Algebra ℝ S] (P : Realization n q S)
    (l : List (Fin n)) (x : S) :
    P.minus l x = ((-1 : ℝ) ^ l.length) • wordD P l x := by
  have hD_smul (i : Fin n) (c : ℝ) (y : S) : P.D i (c • y) = c • P.D i y := by
    rw [Algebra.smul_def, Derivation.leibniz, (P.D i).map_algebraMap, smul_zero, add_zero,
      smul_eq_mul, ← Algebra.smul_def]
  have hD_comm (i : Fin n) (l' : List (Fin n)) (y : S) : P.D i (wordD P l' y) = wordD P l' (P.D i y) := by
    induction l' generalizing y with
    | nil => rfl
    | cons j l' ih =>
      rw [wordD_cons, wordD_cons, ih, P.commute]
  induction l generalizing x with
  | nil => simp [Realization.minus, wordD]
  | cons i l ih =>
    rw [P.minus_cons, ih, hD_smul, hD_comm, wordD_cons, List.length_cons, pow_succ, mul_comm,
      mul_smul, neg_one_smul]

lemma wordD_smul_real {S : Type} [CommRing S] [Algebra ℝ S] (P : Realization n q S)
    (c : ℝ) (l : List (Fin n)) (x : S) :
    wordD P l (c • x) = c • wordD P l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [wordD_cons, wordD_cons]
    have hD : P.D i (c • x) = c • P.D i x := by
      rw [Algebra.smul_def, Derivation.leibniz, (P.D i).map_algebraMap, smul_zero, add_zero,
        smul_eq_mul, ← Algebra.smul_def]
    rw [hD, ih]

lemma nextT_comm {T : Type} (q : ℕ) (i j : Fin n) (w : RowT n q T) :
    nextT q i (nextT q j w) = nextT q j (nextT q i w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single s f =>
    simp only [nextT_single, map_add, total_comm_ringX, incT, add_right_comm]
    abel

lemma wordDT_perm {T : Type} (q : ℕ) {l₁ l₂ : List (Fin n)} (h : l₁.Perm l₂) (w : RowT n q T) :
    wordDT q l₁ w = wordDT q l₂ w := by
  induction h generalizing w with
  | nil => rfl
  | cons i _ ih => exact ih (nextT q i w)
  | swap i j l =>
    change wordDT q l (nextT q i (nextT q j w)) = wordDT q l (nextT q j (nextT q i w))
    rw [nextT_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ w).trans (ih₂ w)

lemma wordDT_append_list {T : Type} (q : ℕ) (l₁ l₂ : List (Fin n)) (w : RowT n q T) :
    wordDT q (l₁ ++ l₂) w = wordDT q l₂ (wordDT q l₁ w) := by
  induction l₁ generalizing w with
  | nil => rfl
  | cons i l₁ ih => exact ih (nextT q i w)

lemma wordDT_const_smul {T : Type} (q : ℕ) (c : ℝ) (l : List (Fin n)) (w : RowT n q T) :
    wordDT q l ((MvPolynomial.C c : RingX n q) • w) =
      (MvPolynomial.C c : RingX n q) • wordDT q l w := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    change wordDT q l (nextT q i ((MvPolynomial.C c : RingX n q) • w)) = _
    rw [nextT_product]
    have hC0 : rationalTotal q i (MvPolynomial.C c : RingX n q) = 0 := by
      change total q i (MvPolynomial.C c : RingX n q) = 0
      simp
    rw [hC0, zero_smul, zero_add]
    exact ih (nextT q i w)

def psiMScalar (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (2 / (Nat.factorial (2 * (j + 1)) : ℝ))

def F_PsiM (m n q : ℕ) (r : Fin q) : RowT n q (SlotM n m) :=
  ∑ j : Fin m,
    (MvPolynomial.C (psiMScalar j.1) : RingX n q) •
      ∑ t : SymSlotP n (2 * (j.1 + 1)),
        ∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
          wordDT q (wordOfTuple (rightHalf t σ))
            (Finsupp.single ((⟨j, t⟩ : SlotM n m), 0)
              (MvPolynomial.X (r, miOfTuple (leftHalf t σ))))

def idealPsiM (m n q : ℕ) : Ideal (RingX n q) :=
  idealT (F_PsiM m n q)

def linPsiM_op {S : Type} [CommRing S] [Algebra ℝ S] (m : ℕ)
    (P : Realization n q S) (s : SlotM n m) : (Fin q → S) →+ S where
  toFun u :=
    let d := s.1.1 + 1
    ((Nat.factorial (2 * d) : ℝ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin (2 * d)),
        ∑ r : Fin q,
          (P.ev (MvPolynomial.X (r, miOfTuple (leftHalf s.2 σ))) *
            wordD P (wordOfTuple (rightHalf s.2 σ)) (u r) +
           P.ev (MvPolynomial.X (r, miOfTuple (rightHalf s.2 σ))) *
            wordD P (wordOfTuple (leftHalf s.2 σ)) (u r))
  map_zero' := by simp
  map_add' u v := by
    simp only [Pi.add_apply, map_add, mul_add, ← Finset.sum_add_distrib, ← smul_add]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun r _ => by ring

theorem adjT_F_PsiM {S : Type} [CommRing S] [Algebra ℝ S] (m : ℕ)
    (P : Realization n q S) (s : SlotM n m) (h : S) (r : Fin q) :
    adjT P s h (F_PsiM m n q r) = linPsiM_op m P s (Pi.single r (-h)) := by
  unfold F_PsiM
  rw [map_sum]
  rw [Finset.sum_eq_single_of_mem s.1 (Finset.mem_univ _)]
  · rw [adjT_scale, map_sum, Finset.sum_eq_single_of_mem s.2 (Finset.mem_univ _)]
    · rw [map_sum]
      have hterm (σ : Equiv.Perm (Fin (2 * (s.1.1 + 1)))) :
          adjT P s (P.ev (MvPolynomial.C (psiMScalar s.1.1)) * h)
            (wordDT q (wordOfTuple (rightHalf s.2 σ))
              (Finsupp.single ((⟨s.1, s.2⟩ : SlotM n m), 0)
                (MvPolynomial.X (r, miOfTuple (leftHalf s.2 σ))))) =
          ((2 / (Nat.factorial (2 * (s.1.1 + 1)) : ℝ)) : ℝ) •
            (P.ev (MvPolynomial.X (r, miOfTuple (leftHalf s.2 σ))) *
              wordD P (wordOfTuple (rightHalf s.2 σ)) (-h)) := by
        rw [adjT_word, adjT_single]
        have hs_eq : (⟨s.1, s.2⟩ : SlotM n m) = s := Sigma.eta s
        simp only [hs_eq, ↓reduceIte, P.signed_zero, minus_eq_wordD, length_wordOfTuple]
        have hC : P.ev (MvPolynomial.C (psiMScalar s.1.1)) * h = psiMScalar s.1.1 • h := by
          rw [show (MvPolynomial.C (psiMScalar s.1.1) : RingX n q) = algebraMap ℝ (RingX n q) _ from rfl,
            P.ev.commutes, Algebra.smul_def]
        rw [hC, wordD_smul_real, smul_smul, mul_smul_comm, map_neg, mul_neg, smul_neg]
        have hsign : (-1 : ℝ) ^ (s.1.1 + 1) * psiMScalar s.1.1 =
            -(2 / (Nat.factorial (2 * (s.1.1 + 1)) : ℝ)) := by
          unfold psiMScalar
          rw [← mul_assoc, ← pow_add]
          have hodd : (-1 : ℝ) ^ (s.1.1 + 1 + s.1.1) = -1 := by
            rw [show s.1.1 + 1 + s.1.1 = 2 * s.1.1 + 1 by omega, pow_succ, pow_mul]
            norm_num
          rw [hodd]
          ring
        rw [hsign, neg_smul]
      simp_rw [hterm, ← Finset.smul_sum]
      change ((2 / (Nat.factorial (2 * (s.1.1 + 1)) : ℝ)) : ℝ) • _ =
        ((Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹) •
          ∑ σ : Equiv.Perm (Fin (2 * (s.1.1 + 1))),
            ∑ r' : Fin q,
              (P.ev (MvPolynomial.X (r', miOfTuple (leftHalf s.2 σ))) *
                wordD P (wordOfTuple (rightHalf s.2 σ)) ((Pi.single r (-h) : Fin q → S) r') +
               P.ev (MvPolynomial.X (r', miOfTuple (rightHalf s.2 σ))) *
                wordD P (wordOfTuple (leftHalf s.2 σ)) ((Pi.single r (-h) : Fin q → S) r'))
      have hsingle (σ : Equiv.Perm (Fin (2 * (s.1.1 + 1)))) :
          ∑ r' : Fin q,
            (P.ev (MvPolynomial.X (r', miOfTuple (leftHalf s.2 σ))) *
              wordD P (wordOfTuple (rightHalf s.2 σ)) ((Pi.single r (-h) : Fin q → S) r') +
             P.ev (MvPolynomial.X (r', miOfTuple (rightHalf s.2 σ))) *
              wordD P (wordOfTuple (leftHalf s.2 σ)) ((Pi.single r (-h) : Fin q → S) r')) =
          P.ev (MvPolynomial.X (r, miOfTuple (leftHalf s.2 σ))) *
            wordD P (wordOfTuple (rightHalf s.2 σ)) (-h) +
          P.ev (MvPolynomial.X (r, miOfTuple (rightHalf s.2 σ))) *
            wordD P (wordOfTuple (leftHalf s.2 σ)) (-h) := by
        rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
        · simp
        · intro r' _ hr'; simp [hr']
      simp_rw [hsingle, Finset.sum_add_distrib]
      rw [sum_swapHalves s.2 (fun L R =>
        P.ev (MvPolynomial.X (r, miOfTuple L)) * wordD P (wordOfTuple R) (-h))]
      rw [← two_smul ℝ, smul_smul]
      congr 1
      ring
    · intro t' _ ht'
      rw [map_sum]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [adjT_word, adjT_single]
      have hne : (⟨s.1, t'⟩ : SlotM n m) ≠ s := fun he => by
        cases s with
        | mk j t =>
          dsimp only at ht' he
          exact ht' (eq_of_heq (Sigma.mk.inj he).2)
      simp [hne]
  · intro j' _ hj'
    rw [adjT_scale, map_sum]
    refine Finset.sum_eq_zero fun t' _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [adjT_word, adjT_single]
    have hne : (⟨j', t'⟩ : SlotM n m) ≠ s := fun he => hj' (congrArg Sigma.fst he)
    simp [hne]

end WordDAndAdjoint

section MachineLink

variable {n q : ℕ}

lemma iterD_append {O : Set (Space n)} (pt : O) (l₁ l₂ : List (Fin n)) (g : O → ℝ) :
    iterD pt (l₁ ++ l₂) g = iterD pt l₁ (iterD pt l₂ g) := by
  induction l₁ with
  | nil => rfl
  | cons i l₁ ih =>
    change partialD pt i (iterD pt (l₁ ++ l₂) g) = partialD pt i (iterD pt l₁ (iterD pt l₂ g))
    rw [ih]

lemma iterD_wordOfTuple_eq_dTuple {O : Set (R n)} (hO : IsOpen O) (pt x : O)
    {d : ℕ} {X : R n → R q} (hX : OnPatch O X) (I : Fin d → Fin n) (r : Fin q) :
    iterD pt (wordOfTuple I) (fun y => X y.val r) x = dTuple I X x.val r := by
  induction d generalizing X with
  | zero =>
    change X x.val r = dTuple I X x.val r
    rw [dTuple_zero]
  | succ d ih =>
    have hof : wordOfTuple I = wordOfTuple (Fin.init I) ++ [I (Fin.last d)] := by
      unfold wordOfTuple
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [hof, iterD_append]
    have hinner : iterD pt [I (Fin.last d)] (fun y => X y.val r) =
        fun y => d1 (I (Fin.last d)) X y.val r := by
      funext y
      exact partial_eq hO pt y hX (I (Fin.last d)) r
    rw [hinner]
    have hd1X : OnPatch O (d1 (I (Fin.last d)) X) := fun y =>
      ((hX y).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    rw [ih hd1X (Fin.init I)]
    have hreg : Reg X x.val := by
      filter_upwards [hO.eventually_mem x.property] with y hy
      exact hX ⟨y, hy⟩
    rw [dTuple_succ hreg I]

lemma lift_miOfTuple_eq_dTuple {O : Set (R n)} (hO : IsOpen O) (pt x : O)
    {d : ℕ} {X : R n → R q} (hX : OnPatch O X) (I : Fin d → Fin n) (r : Fin q) :
    RealChart.lift pt (fun y => X y.val r) x (miOfTuple I) = dTuple I X x.val r := by
  have hsm : Smooth pt (fun y : O => X y.val r) := (fields hO pt hX r).property
  rw [← order_wordOfTuple I, lift_word hsm hO (wordOfTuple I) x]
  exact iterD_wordOfTuple_eq_dTuple hO pt x hX I r

lemma wordD_fieldModel_eq_dTuple {O : Set (R n)} (hO : IsOpen O) (pt : O)
    {d : ℕ} {X V : R n → R q} (hX : OnPatch O X) (hV : OnPatch O V)
    (I : Fin d → Fin n) (r : Fin q) :
    (wordD (Expr.fieldModel hO (fields hO pt hX)) (wordOfTuple I) (fields hO pt hV r)).val pt =
      dTuple I V pt.val r := by
  have hiter : ∀ (l : List (Fin n)) (g : Fn pt),
      (wordD (Expr.fieldModel hO (fields hO pt hX)) l g).val =
        iterD pt l.reverse g.val := by
    intro l
    induction l with
    | nil => intro g; rfl
    | cons i l ih =>
      intro g
      rw [wordD_cons, ih, List.reverse_cons, iterD_append]
      rfl
  rw [hiter (wordOfTuple I) (fields hO pt hV r)]
  have hperm := (fields hO pt hV r).property.perm hO (List.reverse_perm (wordOfTuple I))
  rw [congrFun hperm pt]
  exact iterD_wordOfTuple_eq_dTuple hO pt pt hV I r

def slotM (m : ℕ) (s : SlotM n m) : TargetM n m →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) s

theorem psiM_machine_of_multiplier {m : ℕ} {b : RingX n q} (hb : b ∈ idealPsiM m n q) :
    ∃ (d : ℕ) (S : GenMachine (psiMOp m n q) d),
      Expr.weight b ≤ d ∧ S.domain = {z : Tower n d (R q) | denom b d z ≠ 0} := by
  obtain ⟨A, hA⟩ := of_multiplierT hb
  let d := ExprT.budgetT A b
  refine ⟨d, machineOfPlanT (psiMOp m n q) (slotM m) (F_PsiM m n q) A b d le_rfl hA
    (fun _ _ _ _ h => funext h) (fun _ _ => trivial) ?_, le_max_left _ _, rfl⟩
  intro O hO pt X V hX hV
  let P := Expr.fieldModel hO (fields hO pt hX)
  refine ⟨linPsiM_op m P, fun s h r => adjT_F_PsiM m P s h r, fun s => ?_⟩
  have hfn_sum {ι : Type} (T : Finset ι) (g : ι → Fn pt) :
      (∑ x ∈ T, g x : Fn pt).val pt = ∑ x ∈ T, (g x).val pt := by
    induction T using Finset.cons_induction with
    | empty => rfl
    | cons x t hx ih => rw [Finset.sum_cons, Finset.sum_cons, Subalgebra.coe_add, Pi.add_apply, ih]
  have hev_X {k : ℕ} (r : Fin q) (I : Fin k → Fin n) :
      (P.ev (MvPolynomial.X (r, miOfTuple I))).val pt = dTuple I X pt.val r := by
    have h1 := model_eval hO (underlying (fields hO pt hX))
      (fun a => (fields hO pt hX a).property) (MvPolynomial.X (r, miOfTuple I)) pt
    refine h1.trans ?_
    unfold RealChart.evaluate
    rw [MvPolynomial.aeval_X]
    exact lift_miOfTuple_eq_dTuple hO pt pt hX I r
  change (((Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin (2 * (s.1.1 + 1))),
      ∑ r : Fin q,
        (P.ev (MvPolynomial.X (r, miOfTuple (leftHalf s.2 σ))) *
          wordD P (wordOfTuple (rightHalf s.2 σ)) (fields hO pt hV r) +
         P.ev (MvPolynomial.X (r, miOfTuple (rightHalf s.2 σ))) *
          wordD P (wordOfTuple (leftHalf s.2 σ)) (fields hO pt hV r)) : Fn pt).val pt) =
    linPsiM m X V pt.val s
  change (Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹ *
    (∑ σ : Equiv.Perm (Fin (2 * (s.1.1 + 1))),
      ∑ r : Fin q,
        (P.ev (MvPolynomial.X (r, miOfTuple (leftHalf s.2 σ))) *
          wordD P (wordOfTuple (rightHalf s.2 σ)) (fields hO pt hV r) +
         P.ev (MvPolynomial.X (r, miOfTuple (rightHalf s.2 σ))) *
          wordD P (wordOfTuple (leftHalf s.2 σ)) (fields hO pt hV r)) : Fn pt).val pt =
    linPsiM m X V pt.val s
  rw [hfn_sum]
  unfold linPsiM
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hfn_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Pi.add_apply, Pi.mul_apply, hev_X]
  dsimp only [P]
  rw [wordD_fieldModel_eq_dTuple, wordD_fieldModel_eq_dTuple]
  ring

end MachineLink

section LeibnizAndGrouping

variable {m n q : ℕ}

abbrev WM (m n q : ℕ) := RowT n q (SlotM n m)
abbrev BlockM (m n q d : ℕ) := SymSlotP n d → WM m n q

def divM {d : ℕ} (u : BlockM m n q (d + 1)) : BlockM m n q d :=
  fun t => ∑ i : Fin n, HigherOrderPDE.HigherIsometric.Axis.times t i • nextT q i (u (i ::ₛ t))

def divIterM : (k d : ℕ) → BlockM m n q (d + k) → BlockM m n q d
  | 0, _, u => u
  | k + 1, d, u => divIterM k d (divM u)

def pairM (r : Fin q) {d : ℕ} (u : BlockM m n q d) : WM m n q :=
  ∑ t : SymSlotP n d, (MvPolynomial.X (r, miOfSlot t) : RingX n q) • u t

lemma divM_add {d : ℕ} (u v : BlockM m n q (d + 1)) : divM (u + v) = divM u + divM v := by
  funext t
  simp [divM, smul_add, Finset.sum_add_distrib]

lemma divM_const_smul {d : ℕ} (c : ℝ) (u : BlockM m n q (d + 1)) :
    divM ((MvPolynomial.C c : RingX n q) • u) = (MvPolynomial.C c : RingX n q) • divM u := by
  funext t
  simp only [divM, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : nextT q i ((MvPolynomial.C c : RingX n q) • u (i ::ₛ t)) =
      (MvPolynomial.C c : RingX n q) • nextT q i (u (i ::ₛ t)) := by
    rw [nextT_product]
    have hC0 : rationalTotal q i (MvPolynomial.C c : RingX n q) = 0 := by
      change total q i (MvPolynomial.C c : RingX n q) = 0; simp
    rw [hC0, zero_smul, zero_add]
  rw [h1, smul_comm]

lemma divIterM_add (k d : ℕ) (u v : BlockM m n q (d + k)) :
    divIterM k d (u + v) = divIterM k d u + divIterM k d v := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg (divIterM k d) (divM_add u v)).trans (ih _ _)

lemma divIterM_const_smul (k d : ℕ) (c : ℝ) (u : BlockM m n q (d + k)) :
    divIterM k d ((MvPolynomial.C c : RingX n q) • u) =
      (MvPolynomial.C c : RingX n q) • divIterM k d u := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg (divIterM k d) (divM_const_smul c u)).trans (ih _)

lemma divIterM_zero (k d : ℕ) : divIterM k d (0 : BlockM m n q (d + k)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : divM (0 : BlockM m n q (d + k + 1)) = 0 := by funext t; simp [divM]
    exact (congrArg (divIterM k d) h0).trans ih

lemma divIterM_sum {ι : Type*} (S : Finset ι) (k d : ℕ) (u : ι → BlockM m n q (d + k)) :
    divIterM k d (∑ x ∈ S, u x) = ∑ x ∈ S, divIterM k d (u x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using divIterM_zero (m := m) (n := n) (q := q) k d
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, divIterM_add, ih, Finset.sum_insert hx]

lemma divIterM_divM (k d : ℕ) (u : BlockM m n q (d + k + 1)) :
    divIterM (k + 1) d u = divIterM k d (divM u) := rfl

lemma divM_symCast {a b : ℕ} (h : a = b) (u : BlockM m n q (b + 1)) :
    divM (fun t : SymSlotP n (a + 1) => u (symCast (congrArg (· + 1) h) t)) =
      fun t : SymSlotP n a => divM u (symCast h t) := by
  subst h
  rfl

lemma divIterM_add_steps (k₁ k₂ d : ℕ) (u : BlockM m n q (d + k₁ + k₂)) :
    divIterM k₁ d (divIterM k₂ (d + k₁) u) =
      divIterM (k₁ + k₂) d (fun t => u (symCast (Nat.add_assoc d k₁ k₂).symm t)) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
    change divIterM k₁ d (divIterM k₂ (d + k₁) (divM u)) =
      divIterM (k₁ + k₂) d (divM fun t => u (symCast (Nat.add_assoc d k₁ (k₂ + 1)).symm t))
    rw [ih (divM u), divM_symCast (Nat.add_assoc d k₁ k₂).symm u]

lemma pairM_add (r : Fin q) {d : ℕ} (u v : BlockM m n q d) :
    pairM r (u + v) = pairM r u + pairM r v := by
  simp [pairM, smul_add, Finset.sum_add_distrib]

lemma pairM_sum {ι : Type*} (S : Finset ι) (r : Fin q) {d : ℕ} (u : ι → BlockM m n q d) :
    pairM r (∑ x ∈ S, u x) = ∑ x ∈ S, pairM r (u x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pairM]
  | insert x s hx ih => rw [Finset.sum_insert hx, pairM_add, ih, Finset.sum_insert hx]

lemma pairM_const_smul (r : Fin q) {d : ℕ} (c : ℝ) (u : BlockM m n q d) :
    pairM r ((MvPolynomial.C c : RingX n q) • u) = (MvPolynomial.C c : RingX n q) • pairM r u := by
  simp only [pairM, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ => smul_comm _ _ _

lemma pairM_nsmul (r : Fin q) {d : ℕ} (c : ℕ) (u : BlockM m n q d) :
    pairM r (c • u) = c • pairM r u := by
  simp only [pairM, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ => smul_comm _ _ _

def dropIter (r : Fin q) : ℕ → MI n → WM m n q → WM m n q
  | 0, a, w => (MvPolynomial.X (r, a) : RingX n q) • w
  | k + 1, a, w => dropSum a fun b i => dropIter r k b (nextT q i w)

lemma dropIter_add (r : Fin q) (k : ℕ) (a : MI n) (u v : WM m n q) :
    dropIter r k a (u + v) = dropIter r k a u + dropIter r k a v := by
  induction k generalizing a u v with
  | zero => exact smul_add _ u v
  | succ k ih =>
    simp only [dropIter, dropSum, map_add, ih, smul_add, Finset.sum_add_distrib]

lemma dropIter_zero_w (r : Fin q) (k : ℕ) (a : MI n) :
    dropIter (m := m) r k a 0 = 0 := by
  induction k generalizing a with
  | zero => exact smul_zero _
  | succ k ih => simp [dropIter, dropSum, ih]

def dropIterHom (r : Fin q) (k : ℕ) (a : MI n) : WM m n q →+ WM m n q where
  toFun := dropIter r k a
  map_zero' := dropIter_zero_w r k a
  map_add' := dropIter_add r k a

lemma pairM_divIterM (r : Fin q) (k d : ℕ) (u : BlockM m n q (d + k)) :
    pairM r (divIterM k d u) =
      ∑ t : SymSlotP n (d + k), dropIter r k (miOfSlot t) (u t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [divIterM, ih (divM u)]
    refine Eq.trans ?_ (reindex (d := d + k) (fun b i t => dropIter r k b (nextT q i (u t))))
    refine Finset.sum_congr rfl fun t _ => ?_
    change dropIterHom r k (miOfSlot t) (divM u t) = _
    rw [divM, map_sum]
    simp only [map_nsmul]
    rfl

def permLastSymm (D : ℕ) (i : Fin (D + 1)) (τ : Equiv.Perm (Fin D)) :
    Equiv.Perm (Fin (D + 1)) :=
  Equiv.ofBijective (Fin.lastCases i (Fin.succAbove i ∘ τ)) (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun j k h => ?_, rfl⟩
    induction j using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => rfl
      | cast k =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply] at h
        exact absurd h.symm (Fin.succAbove_ne i (τ k))
    | cast j =>
      induction k using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply] at h
        exact absurd h (Fin.succAbove_ne i (τ j))
      | cast k =>
        simp only [Fin.lastCases_castSucc, Function.comp_apply] at h
        exact congrArg Fin.castSucc (τ.injective (Fin.succAbove_right_injective h)))

lemma permLastSymm_uncurry_bijective (D : ℕ) :
    Function.Bijective (Function.uncurry (permLastSymm D)) := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨fun ⟨i, τ⟩ ⟨i', τ'⟩ h => ?_, ?_⟩
  · have hi : i = i' := by
      have := congrFun (congrArg DFunLike.coe h) (Fin.last D)
      simpa [permLastSymm] using this
    subst hi
    have hτ : τ = τ' := by
      ext j
      have h1 : permLastSymm D i τ j.castSucc = permLastSymm D i τ' j.castSucc :=
        congrFun (congrArg DFunLike.coe h) j.castSucc
      unfold permLastSymm at h1
      simp only [Equiv.ofBijective_apply, Fin.lastCases_castSucc, Function.comp_apply] at h1
      exact congrArg Fin.val (Fin.succAbove_right_injective h1)
    rw [hτ]
  · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ]

def permLastEquiv (D : ℕ) : Equiv.Perm (Fin (D + 1)) ≃ Fin (D + 1) × Equiv.Perm (Fin D) :=
  (Equiv.ofBijective _ (permLastSymm_uncurry_bijective D)).symm

def prefixMI (d k : ℕ) (I : Fin (d + k) → Fin n) (σ : Equiv.Perm (Fin (d + k))) : MI n :=
  miOfTuple (fun p : Fin d => I (σ ⟨p.1, by omega⟩))

def suffixWord (d k : ℕ) (I : Fin (d + k) → Fin n) (σ : Equiv.Perm (Fin (d + k))) : List (Fin n) :=
  List.ofFn (fun p : Fin k => I (σ ⟨d + p.1, by omega⟩))

def T_tuple (r : Fin q) (d k : ℕ) (I : Fin (d + k) → Fin n) (w : WM m n q) : WM m n q :=
  ∑ σ : Equiv.Perm (Fin (d + k)),
    (MvPolynomial.X (r, prefixMI d k I σ) : RingX n q) • wordDT q (suffixWord d k I σ) w

lemma miOfTuple_succAbove {D : ℕ} (I : Fin (D + 1) → Fin n) (i : Fin (D + 1)) :
    miOfTuple (I ∘ i.succAbove) = miOfTuple I - unitMI (I i) := by
  funext a
  simp only [miOfTuple, Pi.sub_apply, unitMI, Function.comp_apply]
  have h1 : (Finset.univ.filter fun k : Fin D => I (i.succAbove k) = a).card =
      ((Finset.univ.erase i).filter fun k : Fin (D + 1) => I k = a).card := by
    refine Finset.card_bij (fun k _ => i.succAbove k) (fun k hk => ?_)
      (fun k₁ _ k₂ _ h => Fin.succAbove_right_injective h) (fun k hk => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, and_true, true_and] at hk ⊢
      exact ⟨Fin.succAbove_ne i k, hk⟩
    · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hk
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk.1
      exact ⟨j, by simpa using hk.2, rfl⟩
  rw [h1]
  by_cases ha : a = I i
  · subst ha
    simp only [↓reduceIte]
    have hmem : i ∈ Finset.univ.filter (fun k : Fin (D + 1) => I k = I i) := by simp
    have her : (Finset.univ.erase i).filter (fun k : Fin (D + 1) => I k = I i) =
        (Finset.univ.filter fun k : Fin (D + 1) => I k = I i).erase i := by
      ext k; simp [and_comm]
    rw [her, Finset.card_erase_of_mem hmem]
  · simp only [ha, ↓reduceIte, Nat.sub_zero]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun hki => ha (h.symm.trans (congrArg I hki)), h⟩⟩

lemma T_tuple_eq_dropIter (r : Fin q) (d k : ℕ) (I : Fin (d + k) → Fin n) (w : WM m n q) :
    T_tuple r d k I w = (Nat.factorial d : ℕ) • dropIter r k (miOfTuple I) w := by
  induction k generalizing d w with
  | zero =>
    unfold T_tuple dropIter
    have hterm (σ : Equiv.Perm (Fin (d + 0))) :
        (MvPolynomial.X (r, prefixMI d 0 I σ) : RingX n q) • wordDT q (suffixWord d 0 I σ) w =
          (MvPolynomial.X (r, miOfTuple I) : RingX n q) • w := by
      have hp : prefixMI d 0 I σ = miOfTuple I := miOfTuple_perm I σ
      have hs : suffixWord d 0 I σ = [] := rfl
      rw [hp, hs]; rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    simp
  | succ k ih =>
    unfold T_tuple
    have heq_sum :
        ∑ σ : Equiv.Perm (Fin (d + (k + 1))),
          (MvPolynomial.X (r, prefixMI d (k + 1) I σ) : RingX n q) •
            wordDT q (suffixWord d (k + 1) I σ) w =
        ∑ p : Fin (d + k + 1) × Equiv.Perm (Fin (d + k)),
          (MvPolynomial.X (r, prefixMI d (k + 1) I (permLastSymm (d + k) p.1 p.2)) : RingX n q) •
            wordDT q (suffixWord d (k + 1) I (permLastSymm (d + k) p.1 p.2)) w :=
      (Fintype.sum_equiv (permLastEquiv (d + k)).symm _ _ fun _ => rfl).symm
    rw [heq_sum, Fintype.sum_prod_type]
    have hinner (i : Fin (d + k + 1)) :
        ∑ τ : Equiv.Perm (Fin (d + k)),
          (MvPolynomial.X (r, prefixMI d (k + 1) I (permLastSymm (d + k) i τ)) : RingX n q) •
            wordDT q (suffixWord d (k + 1) I (permLastSymm (d + k) i τ)) w =
        (Nat.factorial d : ℕ) • dropIter r k (miOfTuple (I ∘ i.succAbove)) (nextT q (I i) w) := by
      rw [← ih d (I ∘ i.succAbove) (nextT q (I i) w)]
      unfold T_tuple
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hp : prefixMI d (k + 1) I (permLastSymm (d + k) i τ) =
          prefixMI d k (I ∘ i.succAbove) τ := by
        unfold prefixMI
        congr 1; funext p
        have harg : (⟨p.1, by omega⟩ : Fin (d + k + 1)) = (⟨p.1, by omega⟩ : Fin (d + k)).castSucc := rfl
        rw [harg]
        simp only [permLastSymm, Equiv.ofBijective_apply, Fin.lastCases_castSucc, Function.comp_apply]
      have hs : suffixWord d (k + 1) I (permLastSymm (d + k) i τ) =
          suffixWord d k (I ∘ i.succAbove) τ ++ [I i] := by
        unfold suffixWord
        rw [List.ofFn_succ', List.concat_eq_append]
        congr 1
        · congr 1; funext p
          have harg : (⟨d + p.castSucc.1, by omega⟩ : Fin (d + k + 1)) = (⟨d + p.1, by omega⟩ : Fin (d + k)).castSucc := rfl
          rw [harg]
          simp only [permLastSymm, Equiv.ofBijective_apply, Fin.lastCases_castSucc, Function.comp_apply]
        · congr 1
          have harg : (⟨d + (Fin.last k).1, by omega⟩ : Fin (d + k + 1)) = Fin.last (d + k) :=
            Fin.ext (by simp)
          rw [harg]
          simp only [permLastSymm, Equiv.ofBijective_apply, Fin.lastCases_last]
      rw [hp, hs]
      have hperm : (suffixWord d k (I ∘ i.succAbove) τ ++ [I i]).Perm
          (I i :: suffixWord d k (I ∘ i.succAbove) τ) := List.perm_append_singleton _ _
      rw [wordDT_perm q hperm w]
      rfl
    simp_rw [hinner, miOfTuple_succAbove, ← Finset.smul_sum]
    congr 1
    rw [dropIter, dropSum]
    have hpart : ∑ i : Fin (d + k + 1),
        dropIter r k (miOfTuple I - unitMI (I i)) (nextT q (I i) w) =
      ∑ a : Fin n, ∑ i ∈ Finset.univ.filter (fun j : Fin (d + k + 1) => I j = a),
        dropIter r k (miOfTuple I - unitMI (I i)) (nextT q (I i) w) := by
      exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := I) (fun _ _ => Finset.mem_univ _) _).symm
    rw [hpart]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcongr : ∑ i ∈ Finset.univ.filter (fun j : Fin (d + k + 1) => I j = a),
        dropIter r k (miOfTuple I - unitMI (I i)) (nextT q (I i) w) =
      ∑ _i ∈ Finset.univ.filter (fun j : Fin (d + k + 1) => I j = a),
        dropIter r k (miOfTuple I - unitMI a) (nextT q a w) :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const]
    rfl

lemma wordDT_X_leibniz (r : Fin q) (a : MI n) (l : List (Fin n)) (w : WM m n q) :
    wordDT q l ((MvPolynomial.X (r, a) : RingX n q) • w) =
      ∑ A : Finset (Fin l.length),
        (MvPolynomial.X (r, a + ∑ p ∈ A, unitMI (l.get p)) : RingX n q) •
          wordDT q (((List.finRange l.length).filter (fun p => decide (p ∉ A))).map l.get) w := by
  induction l generalizing a w with
  | nil =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext A
      exact iff_of_true (Finset.mem_univ A) (Finset.mem_singleton.mpr (Finset.eq_empty_of_isEmpty A))
    rw [huniv, Finset.sum_singleton]
    simp [wordDT]
  | cons i l ih =>
    change wordDT q l (nextT q i ((MvPolynomial.X (r, a) : RingX n q) • w)) = _
    rw [nextT_product, rationalTotal, Derivation.restrictScalars_apply, total_X,
      map_add, ih (a + unitMI i) w, ih a (nextT q i w)]
    let e₁ : Finset (Fin l.length) → Finset (Fin (l.length + 1)) :=
      fun A => insert 0 (A.map ⟨Fin.succ, Fin.succ_injective _⟩)
    let e₀ : Finset (Fin l.length) → Finset (Fin (l.length + 1)) :=
      fun A => A.map ⟨Fin.succ, Fin.succ_injective _⟩
    have he₁_inj : Function.Injective e₁ := by
      intro A B h
      ext p
      have hp := Finset.ext_iff.mp h p.succ
      simp [e₁, Fin.succ_ne_zero] at hp
      exact hp
    have he₀_inj : Function.Injective e₀ := by
      intro A B h
      ext p
      have hp := Finset.ext_iff.mp h p.succ
      simp [e₀] at hp
      exact hp
    let S₁ := Finset.univ.image e₁
    let S₀ := Finset.univ.image e₀
    have hdisj : Disjoint S₁ S₀ := by
      refine Finset.disjoint_left.mpr fun B hB₁ hB₀ => ?_
      obtain ⟨A₁, _, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨A₀, _, hEq⟩ := Finset.mem_image.mp hB₀
      have h0 : (0 : Fin (l.length + 1)) ∈ e₁ A₁ := Finset.mem_insert_self _ _
      rw [← hEq] at h0
      simp [e₀, Fin.succ_ne_zero] at h0
    have hunion : S₁ ∪ S₀ = Finset.univ := by
      ext B
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, S₁, S₀, Finset.mem_image, true_and]
      by_cases h0 : (0 : Fin (l.length + 1)) ∈ B
      · left
        refine ⟨Finset.univ.filter fun p : Fin l.length => p.succ ∈ B, ?_⟩
        ext x
        induction x using Fin.cases with
        | zero => simp [e₁, h0]
        | succ p => simp [e₁, Fin.succ_ne_zero]
      · right
        refine ⟨Finset.univ.filter fun p : Fin l.length => p.succ ∈ B, ?_⟩
        ext x
        induction x using Fin.cases with
        | zero => simp [e₀, h0, Fin.succ_ne_zero]
        | succ p => simp [e₀]
    change _ = ∑ A ∈ (Finset.univ : Finset (Finset (Fin (l.length + 1)))),
      (MvPolynomial.X (r, a + ∑ p ∈ A, unitMI ((i :: l).get p)) : RingX n q) •
        wordDT q (((List.finRange (l.length + 1)).filter (fun p => decide (p ∉ A))).map (i :: l).get) w
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_image he₁_inj.injOn,
      Finset.sum_image he₀_inj.injOn]
    congr 1
    · refine Finset.sum_congr rfl fun A _ => ?_
      have hsum : a + unitMI i + ∑ p ∈ A, unitMI (l.get p) =
          a + ∑ p ∈ e₁ A, unitMI ((i :: l).get p) := by
        unfold e₁
        rw [Finset.sum_insert (by simp [Fin.succ_ne_zero]), Finset.sum_map, add_assoc]
        rfl
      have hflt : (((List.finRange (l.length + 1)).filter (fun p => decide (p ∉ e₁ A))).map
          (i :: l).get) = ((List.finRange l.length).filter (fun p => decide (p ∉ A))).map l.get := by
        rw [List.finRange_succ, List.filter_cons]
        have h0 : decide ((0 : Fin (l.length + 1)) ∉ e₁ A) = false := by
          simp [e₁]
        rw [h0]
        simp only [Bool.false_eq_true, ↓reduceIte, List.filter_map, List.map_map]
        congr 1
        refine List.filter_congr fun p _ => ?_
        simp [e₁, Fin.succ_ne_zero]
      rw [hsum, hflt]
    · refine Finset.sum_congr rfl fun A _ => ?_
      have hsum : a + ∑ p ∈ A, unitMI (l.get p) =
          a + ∑ p ∈ e₀ A, unitMI ((i :: l).get p) := by
        unfold e₀
        rw [Finset.sum_map]
        rfl
      have hflt : (((List.finRange (l.length + 1)).filter (fun p => decide (p ∉ e₀ A))).map
          (i :: l).get) =
          i :: (((List.finRange l.length).filter (fun p => decide (p ∉ A))).map l.get) := by
        rw [List.finRange_succ, List.filter_cons]
        have h0 : decide ((0 : Fin (l.length + 1)) ∉ e₀ A) = true := by
          simp [e₀, Fin.succ_ne_zero]
        rw [h0]
        simp only [↓reduceIte, List.map_cons, List.get_eq_getElem,
          List.filter_map, List.map_map]
        congr 2
        refine List.filter_congr fun p _ => ?_
        simp [e₀]
      rw [hsum, hflt]
      rfl

lemma sum_perm_subset_eq {d : ℕ} (r : Fin q) (t : SymSlotP n (2 * d))
    (A : Finset (Fin d)) (w : WM m n q) :
    ∑ σ : Equiv.Perm (Fin (2 * d)),
      (MvPolynomial.X (r, miOfTuple (leftHalf t σ) +
        ∑ p ∈ A, unitMI ((wordOfTuple (rightHalf t σ)).get
          (Fin.cast (length_wordOfTuple _).symm p))) : RingX n q) •
      wordDT q (((List.finRange (wordOfTuple (rightHalf t σ)).length).filter
        (fun p => decide (Fin.cast (length_wordOfTuple _) p ∉ A))).map
          (wordOfTuple (rightHalf t σ)).get) w =
    T_tuple r (d + A.card) (d - A.card)
      (fun p => repT t (Fin.cast (by
        have : A.card ≤ d := (Finset.card_le_univ A).trans (by simp only [Fintype.card_fin]; rfl)
        omega) p)) w := by
  classical
  let c := A.card
  have hc_le : c ≤ d := (Finset.card_le_univ A).trans (by simp only [Fintype.card_fin]; rfl)
  let A_comp : Finset (Fin d) := Finset.univ \ A
  have hc_comp : A_comp.card = d - c := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  let eA : Fin c ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eC : Fin (d - c) ≃ ↥A_comp := (Fintype.equivFinOfCardEq ((Fintype.card_coe A_comp).trans hc_comp)).symm
  let f : Fin (2 * d) → Fin (2 * d) := fun k =>
    if h1 : k.1 < d then k
    else if h2 : k.1 < d + c then ⟨d + (eA ⟨k.1 - d, by omega⟩).val.1, by omega⟩
    else ⟨d + (eC ⟨k.1 - (d + c), by omega⟩).val.1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro x y h
    unfold f at h
    split_ifs at h with hx1 hy1 hy2 hx2 hy1' hy2'
    · exact h
    · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
    · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
    · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
    · have hv : (eA ⟨x.1 - d, by omega⟩).val = (eA ⟨y.1 - d, by omega⟩).val :=
        Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      have he := eA.injective (Subtype.ext hv)
      exact Fin.ext (by have := congrArg Fin.val he; dsimp only at this; omega)
    · exfalso
      have hv : (eA ⟨x.1 - d, by omega⟩).val = (eC ⟨y.1 - (d + c), by omega⟩).val :=
        Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      have hmem1 := (eA ⟨x.1 - d, by omega⟩).property
      have hmem2 := (eC ⟨y.1 - (d + c), by omega⟩).property
      rw [← hv] at hmem2
      exact (Finset.mem_sdiff.mp hmem2).2 hmem1
    · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
    · exfalso
      have hv : (eC ⟨x.1 - (d + c), by omega⟩).val = (eA ⟨y.1 - d, by omega⟩).val :=
        Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      have hmem1 := (eC ⟨x.1 - (d + c), by omega⟩).property
      have hmem2 := (eA ⟨y.1 - d, by omega⟩).property
      rw [hv] at hmem1
      exact (Finset.mem_sdiff.mp hmem1).2 hmem2
    · have hv : (eC ⟨x.1 - (d + c), by omega⟩).val = (eC ⟨y.1 - (d + c), by omega⟩).val :=
        Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      have he := eC.injective (Subtype.ext hv)
      exact Fin.ext (by have := congrArg Fin.val he; dsimp only at this; omega)
  let τ : Equiv.Perm (Fin (2 * d)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hcast : d + c + (d - c) = 2 * d := by omega
  let ePerm : Equiv.Perm (Fin (2 * d)) ≃ Equiv.Perm (Fin (d + c + (d - c))) :=
    (Equiv.permCongr (finCongr hcast.symm)).trans (Equiv.mulRight (Equiv.permCongr (finCongr hcast.symm) τ))
  unfold T_tuple
  refine Fintype.sum_equiv ePerm _ _ fun σ => ?_
  have hσ_app (k : Fin (d + c + (d - c))) :
      repT t (Fin.cast hcast (ePerm σ k)) = repT t (σ (τ (Fin.cast hcast k))) := by
    simp [ePerm, Equiv.permCongr_apply, Fin.cast]
  have hmi : miOfTuple (leftHalf t σ) +
      ∑ p ∈ A, unitMI ((wordOfTuple (rightHalf t σ)).get (Fin.cast (length_wordOfTuple _).symm p)) =
      prefixMI (d + c) (d - c) (fun p => repT t (Fin.cast hcast p)) (ePerm σ) := by
    funext a
    simp only [Pi.add_apply, Finset.sum_apply, miOfTuple, prefixMI, hσ_app, unitMI,
      wordOfTuple, List.get_eq_getElem, List.getElem_ofFn, rightHalf, leftHalf]
    have hsplit : (Finset.univ.filter fun p : Fin (d + c) =>
        repT t (σ (τ (Fin.cast hcast ⟨p.1, by omega⟩))) = a).card =
      (Finset.univ.filter fun p : Fin d => repT t (σ ⟨p.1, by omega⟩) = a).card +
      (Finset.univ.filter fun p : Fin c =>
        repT t (σ ⟨d + (eA p).val.1, by omega⟩) = a).card := by
      let U₁ : Finset (Fin (d + c)) := Finset.univ.filter fun p =>
        p.1 < d ∧ repT t (σ (τ (Fin.cast hcast ⟨p.1, by omega⟩))) = a
      let U₂ : Finset (Fin (d + c)) := Finset.univ.filter fun p =>
        d ≤ p.1 ∧ repT t (σ (τ (Fin.cast hcast ⟨p.1, by omega⟩))) = a
      have hdisj : Disjoint U₁ U₂ := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ => by omega
      have hunion : U₁ ∪ U₂ = Finset.univ.filter fun p : Fin (d + c) =>
          repT t (σ (τ (Fin.cast hcast ⟨p.1, by omega⟩))) = a := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, U₁, U₂]
        by_cases hlt : p.1 < d
        · simp [hlt, not_le.mpr hlt]
        · simp [hlt, not_lt.mp hlt]
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      · refine Finset.card_bij (fun p hp => (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩ : Fin d))
          ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U₁] at hp ⊢
          have hτ : τ (Fin.cast hcast ⟨p.1, by omega⟩) = ⟨p.1, by omega⟩ := by
            simp [τ, f, hp.1]
          rw [hτ] at hp
          exact hp.2
        · intro p₁ _ p₂ _ h; have := congrArg Fin.val h; dsimp only at this; exact Fin.ext this
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨⟨k.1, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U₁, k.isLt, true_and]
          have hτ : τ (Fin.cast hcast ⟨k.1, by omega⟩) = ⟨k.1, by omega⟩ := by
            simp [τ, f, k.isLt]
          rw [hτ]; exact hk
      · refine Finset.card_bij (fun p hp => (⟨p.1 - d, by
            have := (Finset.mem_filter.mp hp).2.1; have := p.isLt; omega⟩ : Fin c)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U₂] at hp ⊢
          have hτ : τ (Fin.cast hcast ⟨p.1, by omega⟩) =
              ⟨d + (eA ⟨p.1 - d, by omega⟩).val.1, by omega⟩ := by
            simp [τ, f, not_lt.mpr hp.1, p.isLt]
          rw [hτ] at hp
          exact hp.2
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U₂] at hp₁ hp₂
          have := congrArg Fin.val h; dsimp only at this
          exact Fin.ext (by omega)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨⟨d + k.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, U₂, Nat.le_add_right, true_and]
          have hτ : τ (Fin.cast hcast ⟨d + k.1, by omega⟩) =
              ⟨d + (eA ⟨(d + k.1) - d, by omega⟩).val.1, by omega⟩ := by
            simp [τ, f, show ¬ (d + k.1 < d) by omega, show d + k.1 < d + c by omega]
          rw [hτ]
          have hidx : (⟨(d + k.1) - d, by omega⟩ : Fin c) = k := Fin.ext (by dsimp only; omega)
          have hsub : (⟨d + (eA ⟨(d + k.1) - d, by omega⟩).val.1, by omega⟩ : Fin (2 * d)) =
              ⟨d + (eA k).val.1, by omega⟩ := by
            apply Fin.ext; dsimp only; rw [hidx]
          rw [hsub]
          exact hk
    rw [hsplit]
    congr 1
    rw [Finset.sum_boole]
    refine Finset.card_bij (fun p hp => eA.symm ⟨p, (Finset.mem_filter.mp hp).1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have heq : (eA (eA.symm ⟨p, hp.1⟩)).val = p := congrArg Subtype.val (eA.apply_symm_apply _)
      have hidx : (⟨d + (eA (eA.symm ⟨p, hp.1⟩)).val.1, by omega⟩ : Fin (2 * d)) =
          ⟨d + (Fin.cast (length_wordOfTuple (rightHalf t σ)).symm p).1, by
            simp only [Fin.val_cast]; omega⟩ := by
        apply Fin.ext; dsimp only; rw [heq]; simp
      rw [hidx]
      exact hp.2.symm
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := eA.symm.injective h
      exact congrArg Subtype.val h1
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨(eA k).val, Finset.mem_filter.mpr ⟨(eA k).property, ?_⟩, by simp⟩
      convert hk.symm using 2
      exact Fin.ext rfl
  have hword : (((List.finRange (wordOfTuple (rightHalf t σ)).length).filter
      (fun p => decide (Fin.cast (length_wordOfTuple _) p ∉ A))).map
        (wordOfTuple (rightHalf t σ)).get).Perm
      (suffixWord (d + c) (d - c) (fun p => repT t (Fin.cast hcast p)) (ePerm σ)) := by
    rw [List.perm_iff_count]
    intro a
    simp only [suffixWord, hσ_app, List.count_ofFn]
    have hcount_l : (((List.finRange (wordOfTuple (rightHalf t σ)).length).filter
        (fun p => decide (Fin.cast (length_wordOfTuple _) p ∉ A))).map
          (wordOfTuple (rightHalf t σ)).get).count a =
        (A_comp.filter fun k : Fin d => repT t (σ ⟨d + k.1, by omega⟩) = a).card := by
      rw [List.count_eq_countP, List.countP_map]
      have hlen : (wordOfTuple (rightHalf t σ)).length = d := length_wordOfTuple _
      have hget : ∀ p : Fin (wordOfTuple (rightHalf t σ)).length,
          (wordOfTuple (rightHalf t σ)).get p = repT t (σ ⟨d + (Fin.cast hlen p).1, by omega⟩) := by
        intro p
        change (List.ofFn (rightHalf t σ))[p.1]'(by simpa [wordOfTuple] using p.isLt) =
            rightHalf t σ ⟨p.1, by have := p.isLt; omega⟩
        exact List.getElem_ofFn _
      have h1 : (((List.finRange (wordOfTuple (rightHalf t σ)).length).filter
          (fun p => decide (Fin.cast hlen p ∉ A))).countP
          (fun p => (wordOfTuple (rightHalf t σ)).get p == a)) =
          (Finset.univ.filter fun k : Fin d => k ∉ A ∧ repT t (σ ⟨d + k.1, by omega⟩) = a).card := by
        rw [List.countP_filter]
        have heq : ((List.finRange (wordOfTuple (rightHalf t σ)).length).countP
            (fun p => ((wordOfTuple (rightHalf t σ)).get p == a) && decide (Fin.cast hlen p ∉ A))) =
            (Finset.univ.filter fun p : Fin (wordOfTuple (rightHalf t σ)).length =>
              Fin.cast hlen p ∉ A ∧ (wordOfTuple (rightHalf t σ)).get p = a).card := by
          rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          congr 1
          ext p
          simp [beq_iff_eq, and_comm]
        rw [heq]
        refine Finset.card_bij (fun p _ => Fin.cast hlen p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, (hget p).symm.trans hp.2⟩
        · intro p₁ _ p₂ _ h
          have hv : (Fin.cast hlen p₁).1 = (Fin.cast hlen p₂).1 := congrArg Fin.val h
          exact Fin.ext hv
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨Fin.cast hlen.symm k, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hcc : Fin.cast hlen (Fin.cast hlen.symm k) = k := Fin.ext rfl
          rw [hcc, hget]
          exact hk
      refine h1.trans ?_
      congr 1
      ext k
      simp [A_comp]
    rw [hcount_l]
    refine Finset.card_bij (fun k hk => eC.symm ⟨k, (Finset.mem_filter.mp hk).1⟩) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hτ : τ (Fin.cast hcast ⟨d + c + (eC.symm ⟨k, hk.1⟩).1, by omega⟩) =
          ⟨d + k.1, by omega⟩ := by
        have h1 : ¬ (d + c + (eC.symm ⟨k, hk.1⟩).1 < d) := by omega
        have h2 : ¬ (d + c + (eC.symm ⟨k, hk.1⟩).1 < d + c) := by omega
        simp only [τ, Equiv.ofBijective_apply, f, Fin.val_cast, h1, ↓reduceDIte, h2]
        congr 1
        have hs : (d + c + (eC.symm ⟨k, hk.1⟩).1) - (d + c) = (eC.symm ⟨k, hk.1⟩).1 := by omega
        have heq : (eC ⟨(d + c + (eC.symm ⟨k, hk.1⟩).1) - (d + c), by omega⟩).val = k := by
          have : (⟨(d + c + (eC.symm ⟨k, hk.1⟩).1) - (d + c), by omega⟩ : Fin (d - c)) =
              eC.symm ⟨k, hk.1⟩ := Fin.ext hs
          rw [this, eC.apply_symm_apply]
        rw [heq]
      rw [hτ]; exact hk.2
    · intro k₁ hk₁ k₂ hk₂ h
      exact congrArg Subtype.val (eC.symm.injective h)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hτ : τ (Fin.cast hcast ⟨d + c + p.1, by omega⟩) =
          ⟨d + (eC p).val.1, by omega⟩ := by
        have h1 : ¬ (d + c + p.1 < d) := by omega
        have h2 : ¬ (d + c + p.1 < d + c) := by omega
        simp only [τ, Equiv.ofBijective_apply, f, Fin.val_cast, h1, ↓reduceDIte, h2]
        congr 1
        have : (⟨(d + c + p.1) - (d + c), by omega⟩ : Fin (d - c)) = p := Fin.ext (by dsimp only; omega)
        rw [this]
      rw [hτ] at hp
      refine ⟨(eC p).val, Finset.mem_filter.mpr ⟨(eC p).property, hp⟩, ?_⟩
      simp
  rw [hmi, wordDT_perm q hword w]

def unitBlockM (m n q : ℕ) (j : Fin m) : BlockM m n q (2 * (j.1 + 1)) :=
  fun t => valueRowT q ⟨j, t⟩

def tildeA (m n q : ℕ) (d : ℕ) : BlockM m n q d :=
  ∑ j : Fin m,
    if h : j.1 + 1 ≤ d ∧ d ≤ 2 * (j.1 + 1) then
      (MvPolynomial.C (psiMScalar j.1 * (Nat.choose (j.1 + 1) (2 * (j.1 + 1) - d) : ℝ)) : RingX n q) •
        divIterM (2 * (j.1 + 1) - d) d
          (fun t => unitBlockM m n q j (symCast (by omega) t))
    else 0

def blockA (m n q : ℕ) (d : ℕ) : BlockM m n q d :=
  (MvPolynomial.C (Nat.factorial d : ℝ) : RingX n q) • tildeA m n q d

theorem grouped_F_PsiM (m n q : ℕ) (r : Fin q) :
    F_PsiM m n q r = ∑ d : Fin (2 * m), pairM r (blockA m n q (d.1 + 1)) := by
  unfold F_PsiM
  have hterm (j : Fin m) :
      (MvPolynomial.C (psiMScalar j.1) : RingX n q) •
        ∑ t : SymSlotP n (2 * (j.1 + 1)),
          ∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
            wordDT q (wordOfTuple (rightHalf t σ))
              (Finsupp.single ((⟨j, t⟩ : SlotM n m), 0)
                (MvPolynomial.X (r, miOfTuple (leftHalf t σ)))) =
      ∑ d : Fin (2 * m),
        if h : j.1 + 1 ≤ d.1 + 1 ∧ d.1 + 1 ≤ 2 * (j.1 + 1) then
          pairM r
            ((MvPolynomial.C ((Nat.factorial (d.1 + 1) : ℝ) *
                (psiMScalar j.1 * (Nat.choose (j.1 + 1) (2 * (j.1 + 1) - (d.1 + 1)) : ℝ))) : RingX n q) •
              divIterM (2 * (j.1 + 1) - (d.1 + 1)) (d.1 + 1)
                (fun t => unitBlockM m n q j (symCast (by omega) t)))
        else 0 := by
    let N := j.1 + 1
    have hleib (t : SymSlotP n (2 * (j.1 + 1))) :
        ∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
          wordDT q (wordOfTuple (rightHalf t σ))
            (Finsupp.single ((⟨j, t⟩ : SlotM n m), 0)
              (MvPolynomial.X (r, miOfTuple (leftHalf t σ)))) =
        ∑ c ∈ Finset.range (N + 1),
          (Nat.choose N c : ℕ) •
            ((Nat.factorial (N + c) : ℕ) •
              dropIter r (N - c) (miOfSlot t) (unitBlockM m n q j t)) := by
      have h1 (σ : Equiv.Perm (Fin (2 * N))) :
          wordDT q (wordOfTuple (rightHalf t σ))
            (Finsupp.single ((⟨j, t⟩ : SlotM n m), 0)
              (MvPolynomial.X (r, miOfTuple (leftHalf t σ)))) =
          ∑ A : Finset (Fin N),
            (MvPolynomial.X (r, miOfTuple (leftHalf t σ) +
              ∑ p ∈ A, unitMI ((wordOfTuple (rightHalf t σ)).get
                (Fin.cast (length_wordOfTuple _).symm p))) : RingX n q) •
            wordDT q (((List.finRange (wordOfTuple (rightHalf t σ)).length).filter
              (fun p => decide (Fin.cast (length_wordOfTuple _) p ∉ A))).map
                (wordOfTuple (rightHalf t σ)).get) (unitBlockM m n q j t) := by
        have hsingle : Finsupp.single ((⟨j, t⟩ : SlotM n m), (0 : MI n))
            (MvPolynomial.X (r, miOfTuple (leftHalf t σ))) =
            (MvPolynomial.X (r, miOfTuple (leftHalf t σ)) : RingX n q) • unitBlockM m n q j t := by
          simp [unitBlockM, valueRowT, Finsupp.smul_single]
        rw [hsingle, wordDT_X_leibniz]
        let eFin : Fin (wordOfTuple (rightHalf t σ)).length ≃ Fin N :=
          finCongr (length_wordOfTuple (rightHalf t σ))
        refine Fintype.sum_equiv (Equiv.finsetCongr eFin) _ _ fun A => ?_
        have hsum_eq : ∑ p ∈ A, unitMI ((wordOfTuple (rightHalf t σ)).get p) =
            ∑ p ∈ Equiv.finsetCongr eFin A,
              unitMI ((wordOfTuple (rightHalf t σ)).get (Fin.cast (length_wordOfTuple _).symm p)) := by
          rw [Equiv.finsetCongr_apply, Finset.sum_map]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hcast_eq : Fin.cast (length_wordOfTuple (rightHalf t σ)).symm (eFin.toEmbedding p) = p :=
            Fin.ext rfl
          rw [hcast_eq]
        have hflt_eq : (List.finRange (wordOfTuple (rightHalf t σ)).length).filter (fun p => decide (p ∉ A)) =
            (List.finRange (wordOfTuple (rightHalf t σ)).length).filter
              (fun p => decide (Fin.cast (length_wordOfTuple _) p ∉ Equiv.finsetCongr eFin A)) := by
          refine List.filter_congr fun p _ => ?_
          have hback : eFin.symm (Fin.cast (length_wordOfTuple (rightHalf t σ)) p) = p := Fin.ext rfl
          simp [Equiv.finsetCongr_apply, Finset.mem_map_equiv, hback]
        rw [hsum_eq, hflt_eq]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hsub (A : Finset (Fin N)) :
          ∑ σ : Equiv.Perm (Fin (2 * N)),
            (MvPolynomial.X (r, miOfTuple (leftHalf t σ) +
              ∑ p ∈ A, unitMI ((wordOfTuple (rightHalf t σ)).get
                (Fin.cast (length_wordOfTuple _).symm p))) : RingX n q) •
            wordDT q (((List.finRange (wordOfTuple (rightHalf t σ)).length).filter
              (fun p => decide (Fin.cast (length_wordOfTuple _) p ∉ A))).map
                (wordOfTuple (rightHalf t σ)).get) (unitBlockM m n q j t) =
          (Nat.factorial (N + A.card) : ℕ) •
            dropIter r (N - A.card) (miOfSlot t) (unitBlockM m n q j t) := by
        rw [sum_perm_subset_eq r t A (unitBlockM m n q j t), T_tuple_eq_dropIter]
        congr 2
        have hmi : miOfTuple (fun p : Fin (N + A.card + (N - A.card)) =>
            repT t (Fin.cast (by
              have : A.card ≤ N := (Finset.card_le_univ A).trans (by simp only [Fintype.card_fin]; rfl)
              omega) p)) = miOfSlot t := by
          rw [miOfSlot_eq_miOfTuple]
          funext a
          unfold miOfTuple
          refine Finset.card_bij (fun p _ => Fin.cast (by
            have : A.card ≤ N := (Finset.card_le_univ A).trans (by simp only [Fintype.card_fin]; rfl); omega) p)
            (fun p hp => by simpa using hp)
            (fun p₁ _ p₂ _ h => by have := congrArg Fin.val h; simp only [Fin.val_cast] at this; exact Fin.ext this)
            (fun k hk => ⟨Fin.cast (by
              have : A.card ≤ N := (Finset.card_le_univ A).trans (by simp only [Fintype.card_fin]; rfl); omega) k,
              by simpa using hk, by simp⟩)
        rw [hmi]
      have hsub_sum : ∑ A : Finset (Fin N),
          ∑ σ : Equiv.Perm (Fin (2 * N)),
            (MvPolynomial.X (r, miOfTuple (leftHalf t σ) +
              ∑ p ∈ A, unitMI ((wordOfTuple (rightHalf t σ)).get
                (Fin.cast (length_wordOfTuple _).symm p))) : RingX n q) •
            wordDT q (((List.finRange (wordOfTuple (rightHalf t σ)).length).filter
              (fun p => decide (Fin.cast (length_wordOfTuple _) p ∉ A))).map
                (wordOfTuple (rightHalf t σ)).get) (unitBlockM m n q j t) =
          ∑ A : Finset (Fin N),
            (Nat.factorial (N + A.card) : ℕ) •
              dropIter r (N - A.card) (miOfSlot t) (unitBlockM m n q j t) :=
        Finset.sum_congr rfl fun A _ => hsub A
      rw [hsub_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (N + 1))
        (g := Finset.card) (fun A _ => Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Finset.card_le_univ A).trans (by simp))))]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hconst : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => A.card = c),
          (Nat.factorial (N + A.card) : ℕ) •
            dropIter r (N - A.card) (miOfSlot t) (unitBlockM m n q j t) =
        ∑ _A ∈ Finset.univ.filter (fun A : Finset (Fin N) => A.card = c),
          (Nat.factorial (N + c) : ℕ) •
            dropIter r (N - c) (miOfSlot t) (unitBlockM m n q j t) :=
        Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
      rw [hconst, Finset.sum_const]
      have hcard : (Finset.univ.filter (fun A : Finset (Fin N) => A.card = c)).card = Nat.choose N c := by
        have : Finset.univ.filter (fun A : Finset (Fin N) => A.card = c) =
            Finset.powersetCard c (Finset.univ : Finset (Fin N)) := by
          ext A; simp [Finset.mem_powersetCard]
        rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard]
    simp_rw [hleib]
    rw [Finset.sum_comm, Finset.smul_sum]
    let S : Finset (Fin (2 * m)) :=
      Finset.univ.filter (fun d : Fin (2 * m) => N ≤ d.1 + 1 ∧ d.1 + 1 ≤ 2 * N)
    have hsum_dite :
        (∑ d : Fin (2 * m),
          if h : N ≤ d.1 + 1 ∧ d.1 + 1 ≤ 2 * N then
            pairM r
              ((MvPolynomial.C ((Nat.factorial (d.1 + 1) : ℝ) *
                  (psiMScalar j.1 * (Nat.choose N (2 * N - (d.1 + 1)) : ℝ))) : RingX n q) •
                divIterM (2 * N - (d.1 + 1)) (d.1 + 1)
                  (fun t => unitBlockM m n q j (symCast (by omega) t)))
          else 0) =
        ∑ d ∈ S.attach,
          pairM r
            ((MvPolynomial.C ((Nat.factorial (d.1.1 + 1) : ℝ) *
                (psiMScalar j.1 * (Nat.choose N (2 * N - (d.1.1 + 1)) : ℝ))) : RingX n q) •
              divIterM (2 * N - (d.1.1 + 1)) (d.1.1 + 1)
                (fun t => unitBlockM m n q j (symCast (by
                  have hd := (Finset.mem_filter.mp d.2).2; omega) t))) := by
      have hsub0 : ∀ d ∈ (Finset.univ : Finset (Fin (2 * m))), d ∉ S →
          (if h : N ≤ d.1 + 1 ∧ d.1 + 1 ≤ 2 * N then
            pairM r
              ((MvPolynomial.C ((Nat.factorial (d.1 + 1) : ℝ) *
                  (psiMScalar j.1 * (Nat.choose N (2 * N - (d.1 + 1)) : ℝ))) : RingX n q) •
                divIterM (2 * N - (d.1 + 1)) (d.1 + 1)
                  (fun t => unitBlockM m n q j (symCast (by omega) t)))
          else 0) = 0 := fun d _ hd => by
        have hn : ¬ (N ≤ d.1 + 1 ∧ d.1 + 1 ≤ 2 * N) := by simpa [S] using hd
        simp only [hn, ↓reduceDIte]
      rw [← Finset.sum_subset (Finset.subset_univ S) hsub0, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hd : N ≤ d.1.1 + 1 ∧ d.1.1 + 1 ≤ 2 * N := (Finset.mem_filter.mp d.2).2
      simp only [hd, and_self, ↓reduceDIte]
    rw [hsum_dite]
    refine Finset.sum_bij (fun c hc =>
      ⟨⟨N + c - 1, by have hc' := Finset.mem_range.mp hc; have hj := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hc' := Finset.mem_range.mp hc; dsimp only; omega⟩⟩)
      (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ h
      have hc₁' := Finset.mem_range.mp hc₁
      have hc₂' := Finset.mem_range.mp hc₂
      have hv : N + c₁ - 1 = N + c₂ - 1 := congrArg (fun x => x.1.1) h
      omega
    · intro d _
      have hd := (Finset.mem_filter.mp d.2).2
      refine ⟨d.1.1 + 1 - N, Finset.mem_range.mpr (by omega),
        Subtype.ext (Fin.ext (by dsimp only; omega))⟩
    · intro c hc
      have hc' := Finset.mem_range.mp hc
      have hd_eq : N + c - 1 + 1 = N + c := by omega
      have hsub_eq : 2 * N - (N + c) = N - c := by omega
      have hchoose : Nat.choose N (N - c) = Nat.choose N c := Nat.choose_symm (by omega)
      have hdrop_eq : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (a : MI n) (w : WM m n q),
          dropIter r k₁ a w = dropIter r k₂ a w := by
        rintro _ _ rfl _ _; rfl
      dsimp only
      rw [pairM_const_smul, pairM_divIterM]
      have hsum_cast :
          ∑ t : SymSlotP n (N + c - 1 + 1 + (2 * N - (N + c - 1 + 1))),
            dropIter r (2 * N - (N + c - 1 + 1)) (miOfSlot t)
              (unitBlockM m n q j (symCast (by omega) t)) =
          ∑ t : SymSlotP n (2 * N),
            dropIter r (N - c) (miOfSlot t) (unitBlockM m n q j t) := by
        have heqD : N + c - 1 + 1 + (2 * N - (N + c - 1 + 1)) = 2 * N := by omega
        have heqk : 2 * N - (N + c - 1 + 1) = N - c := by omega
        refine Finset.sum_bij (fun t _ => symCast heqD t)
          (fun _ _ => Finset.mem_univ _)
          (fun t₁ _ t₂ _ h => by
            have hv : (symCast heqD t₁).1 = (symCast heqD t₂).1 := congrArg Subtype.val h
            exact Subtype.ext hv)
          (fun t _ => ⟨symCast heqD.symm t, Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun t _ => ?_)
        rw [← miOfSlot_symCast heqD t]
        exact hdrop_eq heqk (miOfSlot (symCast heqD t)) (unitBlockM m n q j (symCast heqD t))
      rw [hsum_cast, hd_eq, hsub_eq, hchoose]
      simp_rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul (RingX n q), smul_smul]
      congr 1
      simp only [← map_natCast (MvPolynomial.C : ℝ →+* RingX n q), ← map_mul]
      congr 1
      ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold blockA tildeA
  rw [pairM_const_smul, pairM_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [pairM_const_smul, pairM_const_smul, smul_smul, ← map_mul]
  · simp [pairM]

lemma divIterM_congr_steps {d k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (u : BlockM m n q (d + k₁)) (v : BlockM m n q (d + k₂))
    (h : ∀ t : SymSlotP n (d + k₁), u t = v (symCast (congrArg (d + ·) hk) t)) :
    divIterM k₁ d u = divIterM k₂ d v := by
  subst hk
  congr 1
  funext t
  exact h t

theorem div_ident_tildeA {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    divIterM k (2 * m + 1 - 2 * k)
      (fun t => tildeA m n q (2 * m + 1 - k) (symCast (by omega) t)) =
    ∑ r : Fin k,
      (MvPolynomial.C (elimCoeff m k r : ℝ) : RingX n q) •
        divIterM r.1 (2 * m + 1 - 2 * k) (tildeA m n q (2 * m + 1 - 2 * k + r.1)) := by
  have hexpand_step (s : ℕ) (hs : s ≤ k) :
      divIterM s (2 * m + 1 - 2 * k) (tildeA m n q (2 * m + 1 - 2 * k + s)) =
      ∑ j : Fin m,
        (MvPolynomial.C (psiMScalar j.1 *
          (if j.1 + 1 ≤ 2 * m + 1 - 2 * k + s ∧ 2 * m + 1 - 2 * k + s ≤ 2 * (j.1 + 1)
           then (Nat.choose (j.1 + 1) (2 * (j.1 + 1) - (2 * m + 1 - 2 * k + s)) : ℝ) else 0)) : RingX n q) •
          if h2j : 2 * m + 1 - 2 * k ≤ 2 * (j.1 + 1) then
            divIterM (2 * (j.1 + 1) - (2 * m + 1 - 2 * k)) (2 * m + 1 - 2 * k)
              (fun t => unitBlockM m n q j (symCast (by omega) t))
          else 0 := by
    rw [tildeA, divIterM_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.1 + 1 ≤ 2 * m + 1 - 2 * k + s ∧ 2 * m + 1 - 2 * k + s ≤ 2 * (j.1 + 1)
    · have h2j : 2 * m + 1 - 2 * k ≤ 2 * (j.1 + 1) := by omega
      simp only [hj, h2j, and_self, ↓reduceDIte, ↓reduceIte]
      rw [divIterM_const_smul, divIterM_add_steps]
      congr 1
      refine divIterM_congr_steps (by omega) _ _ fun t => ?_
      congr 1
    · simp only [hj, ↓reduceDIte, ↓reduceIte, mul_zero, map_zero, zero_smul]
      exact divIterM_zero s (2 * m + 1 - 2 * k)
  have hlhs_cast :
      (fun t : SymSlotP n (2 * m + 1 - 2 * k + k) =>
        tildeA m n q (2 * m + 1 - k) (symCast (by omega) t)) =
      tildeA m n q (2 * m + 1 - 2 * k + k) := by
    have hEq : ∀ {a b : ℕ} (h : a = b) (t : SymSlotP n a),
        tildeA m n q b (symCast h t) = tildeA m n q a t := by
      intro a b h t; subst h; rfl
    funext t
    exact hEq (by omega) t
  rw [hlhs_cast, hexpand_step k le_rfl]
  have hrhs_step (r : Fin k) :
      (MvPolynomial.C (elimCoeff m k r : ℝ) : RingX n q) •
        divIterM r.1 (2 * m + 1 - 2 * k) (tildeA m n q (2 * m + 1 - 2 * k + r.1)) =
      ∑ j : Fin m,
        (MvPolynomial.C ((elimCoeff m k r : ℝ) * (psiMScalar j.1 *
          (if j.1 + 1 ≤ 2 * m + 1 - 2 * k + r.1 ∧ 2 * m + 1 - 2 * k + r.1 ≤ 2 * (j.1 + 1)
           then (Nat.choose (j.1 + 1) (2 * (j.1 + 1) - (2 * m + 1 - 2 * k + r.1)) : ℝ) else 0))) : RingX n q) •
          if h2j : 2 * m + 1 - 2 * k ≤ 2 * (j.1 + 1) then
            divIterM (2 * (j.1 + 1) - (2 * m + 1 - 2 * k)) (2 * m + 1 - 2 * k)
              (fun t => unitBlockM m n q j (symCast (by omega) t))
          else 0 := by
    rw [hexpand_step r.1 r.isLt.le, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← map_mul]
  simp_rw [hrhs_step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum]
  congr 2
  have hbinom := congrArg (Rat.cast (K := ℝ)) (elimCoeff_binom hk1 hkm (j.1 + 1) (Nat.succ_pos _) j.isLt)
  simp only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast (K := ℝ)), Rat.cast_natCast,
    Rat.cast_zero] at hbinom
  have h2m : 2 * m + 1 - 2 * k + k = 2 * m + 1 - k := by omega
  rw [h2m, ← hbinom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

end LeibnizAndGrouping

end HigherMetrics
end
