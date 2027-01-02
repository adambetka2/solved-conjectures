module

public import WeakMitter.DifferentialAlgebra
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

lemma diffOpOrder_zero {n : ℕ} : diffOpOrder (0 : DiffOp n) = 0 := by
  simp [diffOpOrder]

lemma diffOpOrder_add_le {n : ℕ} (P Q : DiffOp n) :
    diffOpOrder (P + Q) ≤ max (diffOpOrder P) (diffOpOrder Q) := by
  unfold diffOpOrder
  rw [Finset.sup_le_iff]
  intro α hα
  have hmem := Finsupp.support_add hα
  rw [Finset.mem_union] at hmem
  rcases hmem with hP | hQ
  · exact le_trans (Finset.le_sup hP) (le_max_left _ _)
  · exact le_trans (Finset.le_sup hQ) (le_max_right _ _)

lemma diffOpOrder_smul_le {n : ℕ} (c : ℝ) (P : DiffOp n) :
    diffOpOrder (c • P) ≤ diffOpOrder P := by
  unfold diffOpOrder
  rw [Finset.sup_le_iff]
  intro α hα
  exact Finset.le_sup (Finsupp.support_smul hα)

lemma diffOpOrder_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → DiffOp n) (K : ℕ)
    (h : ∀ a ∈ s, diffOpOrder (F a) ≤ K) :
    diffOpOrder (∑ a ∈ s, F a) ≤ K := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, diffOpOrder_zero]
    exact Nat.zero_le K
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    refine le_trans (diffOpOrder_add_le (F a) (∑ b ∈ s, F b)) (max_le ?_ ?_)
    · exact h a (Finset.mem_cons_self a s)
    · exact ih fun b hb => h b (Finset.mem_cons_of_mem hb)

lemma exists_order_bound {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j))
    (hfin : Module.Finite ℝ (estimationAlgebra f hf h hh)) :
    ∃ K : ℕ, ∀ P : DiffOp n,
      evalDiffOp P ∈ estimationAlgebra f hf h hh → diffOpOrder P ≤ K := by
  let E := estimationAlgebra f hf h hh
  have hle : E ≤ diffOpSubalgebra n := estimationAlgebra_le_diffOpSubalgebra f hf h hh
  have hfg : (⊤ : Submodule ℝ E).FG := Module.Finite.fg_top
  rcases hfg with ⟨s, hs⟩
  have hpick : ∀ T : E, ∃ P : DiffOp n, evalDiffOp P = T.1 := fun T => hle T.2
  choose pick hpick_eq using hpick
  refine ⟨s.sup (fun T => diffOpOrder (pick T)), ?_⟩
  intro P hP
  have hmem : (⟨evalDiffOp P, hP⟩ : E) ∈ Submodule.span ℝ (s : Set E) := by
    rw [hs]; trivial
  rcases Submodule.mem_span_finset.mp hmem with ⟨c, _, hc⟩
  have hval : evalDiffOp P = evalDiffOp (∑ T ∈ s, c T • pick T) := by
    have h1 : (⟨evalDiffOp P, hP⟩ : E).1 = (∑ T ∈ s, c T • T).1 := congrArg Subtype.val hc.symm
    change evalDiffOp P = _ at h1
    rw [h1]
    have hsum : (∑ T ∈ s, c T • T).1 = ∑ T ∈ s, c T • T.1 := by
      have aux : ∀ t : Finset E, (∑ T ∈ t, c T • T).1 = ∑ T ∈ t, c T • T.1 := by
        intro t
        induction t using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change (c a • a).1 + (∑ T ∈ t, c T • T).1 = _
          rw [ih]
          rfl
      exact aux s
    rw [hsum]
    have heval_sum : evalDiffOp (∑ T ∈ s, c T • pick T) = ∑ T ∈ s, c T • evalDiffOp (pick T) := by
      change evalDiffOpLinear (∑ T ∈ s, c T • pick T) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      exact evalDiffOp_smul (c T) (pick T)
    rw [heval_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hpick_eq T]
  have hPeq : P = ∑ T ∈ s, c T • pick T := evalDiffOp_injective hval
  rw [hPeq]
  refine diffOpOrder_sum_le s (fun T => c T • pick T) _ fun T hT => ?_
  exact le_trans (diffOpOrder_smul_le (c T) (pick T)) (Finset.le_sup (f := fun T => diffOpOrder (pick T)) hT)

def dirDeriv {n : ℕ} (v : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, v i * partialDeriv i g x

lemma contDiff_dirDeriv {n : ℕ} (v : Fin n → ℝ) {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (dirDeriv v g) := by
  unfold dirDeriv
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_partialDeriv i hg)

lemma contDiff_iter_dirDeriv {n : ℕ} (v : Fin n → ℝ) (k : ℕ) {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    ContDiff ℝ (∞ : WithTop ℕ∞) ((dirDeriv v)^[k] g) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact contDiff_dirDeriv v ih

lemma dirDeriv_zero_fn {n : ℕ} (v : Fin n → ℝ) (x : Fin n → ℝ) :
    dirDeriv v (fun _ => (0 : ℝ)) x = 0 := by
  unfold dirDeriv
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [partialDeriv_const, mul_zero]

lemma dirDeriv_add {n : ℕ} (v : Fin n → ℝ) {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ (∞ : WithTop ℕ∞) g₁) (hg₂ : ContDiff ℝ (∞ : WithTop ℕ∞) g₂)
    (x : Fin n → ℝ) :
    dirDeriv v (fun y => g₁ y + g₂ y) x = dirDeriv v g₁ x + dirDeriv v g₂ x := by
  unfold dirDeriv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := partialDeriv_add i hg₁ hg₂ x
  change v i * partialDeriv i (g₁ + g₂) x = _
  rw [h, mul_add]

lemma dirDeriv_smul {n : ℕ} (v : Fin n → ℝ) (c : ℝ) {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (x : Fin n → ℝ) :
    dirDeriv v (fun y => c * g y) x = c * dirDeriv v g x := by
  unfold dirDeriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := partialDeriv_smul i c hg x
  change v i * partialDeriv i (c • g) x = _
  rw [h]
  ring

lemma dirDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (v : Fin n → ℝ)
    (G : ι → (Fin n → ℝ) → ℝ) (hG : ∀ a ∈ s, ContDiff ℝ (∞ : WithTop ℕ∞) (G a))
    (x : Fin n → ℝ) :
    dirDeriv v (fun y => ∑ a ∈ s, G a y) x = ∑ a ∈ s, dirDeriv v (G a) x := by
  unfold dirDeriv
  simp_rw [partialDeriv_sum s _ G hG x, Finset.mul_sum]
  exact Finset.sum_comm

lemma iter_dirDeriv_add {n : ℕ} (v : Fin n → ℝ) (k : ℕ) {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ (∞ : WithTop ℕ∞) g₁) (hg₂ : ContDiff ℝ (∞ : WithTop ℕ∞) g₂)
    (x : Fin n → ℝ) :
    (dirDeriv v)^[k] (fun y => g₁ y + g₂ y) x =
      (dirDeriv v)^[k] g₁ x + (dirDeriv v)^[k] g₂ x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have heq : (dirDeriv v)^[k] (fun y => g₁ y + g₂ y) =
        fun y => (dirDeriv v)^[k] g₁ y + (dirDeriv v)^[k] g₂ y := funext ih
    rw [heq]
    exact dirDeriv_add v (contDiff_iter_dirDeriv v k hg₁) (contDiff_iter_dirDeriv v k hg₂) x

lemma iter_dirDeriv_smul {n : ℕ} (v : Fin n → ℝ) (k : ℕ) (c : ℝ) {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (x : Fin n → ℝ) :
    (dirDeriv v)^[k] (fun y => c * g y) x = c * (dirDeriv v)^[k] g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have heq : (dirDeriv v)^[k] (fun y => c * g y) =
        fun y => c * (dirDeriv v)^[k] g y := funext ih
    rw [heq]
    exact dirDeriv_smul v c (contDiff_iter_dirDeriv v k hg) x

lemma iter_dirDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (v : Fin n → ℝ) (k : ℕ)
    (G : ι → (Fin n → ℝ) → ℝ) (hG : ∀ a ∈ s, ContDiff ℝ (∞ : WithTop ℕ∞) (G a))
    (x : Fin n → ℝ) :
    (dirDeriv v)^[k] (fun y => ∑ a ∈ s, G a y) x = ∑ a ∈ s, (dirDeriv v)^[k] (G a) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have heq : (dirDeriv v)^[k] (fun y => ∑ a ∈ s, G a y) =
        fun y => ∑ a ∈ s, (dirDeriv v)^[k] (G a) y := funext ih
    rw [heq]
    exact dirDeriv_sum s v (fun a => (dirDeriv v)^[k] (G a))
      (fun a ha => contDiff_iter_dirDeriv v k (hG a ha)) x

lemma dirDeriv_comm {n : ℕ} (u v : Fin n → ℝ) {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (x : Fin n → ℝ) :
    dirDeriv u (dirDeriv v g) x = dirDeriv v (dirDeriv u g) x := by
  unfold dirDeriv
  have h1 : ∀ i : Fin n,
      partialDeriv i (fun y => ∑ j : Fin n, v j * partialDeriv j g y) x =
      ∑ j : Fin n, v j * partialDeriv i (partialDeriv j g) x := by
    intro i
    rw [partialDeriv_sum Finset.univ i (fun j y => v j * partialDeriv j g y)
      (fun j _ => contDiff_const.mul (contDiff_partialDeriv j hg)) x]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact partialDeriv_smul i (v j) (contDiff_partialDeriv j hg) x
  have h2 : ∀ j : Fin n,
      partialDeriv j (fun y => ∑ i : Fin n, u i * partialDeriv i g y) x =
      ∑ i : Fin n, u i * partialDeriv j (partialDeriv i g) x := by
    intro j
    rw [partialDeriv_sum Finset.univ j (fun i y => u i * partialDeriv i g y)
      (fun i _ => contDiff_const.mul (contDiff_partialDeriv i hg)) x]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact partialDeriv_smul j (u i) (contDiff_partialDeriv i hg) x
  simp_rw [h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [partialDeriv_comm i j hg x]
  ring

lemma dirDeriv_add_vec {n : ℕ} (u v : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    dirDeriv (u + v) g x = dirDeriv u g x + dirDeriv v g x := by
  unfold dirDeriv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (u i + v i) * partialDeriv i g x = _
  ring

lemma dirDeriv_smul_vec {n : ℕ} (c : ℝ) (v : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    dirDeriv (c • v) g x = c * dirDeriv v g x := by
  unfold dirDeriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (c * v i) * partialDeriv i g x = _
  ring

lemma dirDeriv_iter_comm {n : ℕ} (u v : Fin n → ℝ) (k : ℕ) {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    dirDeriv u ((dirDeriv v)^[k] g) = (dirDeriv v)^[k] (dirDeriv u g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hk := contDiff_iter_dirDeriv v k hg
    have h1 : dirDeriv u (dirDeriv v ((dirDeriv v)^[k] g)) =
        dirDeriv v (dirDeriv u ((dirDeriv v)^[k] g)) :=
      funext fun x => dirDeriv_comm u v hk x
    rw [h1, ih hg]

lemma poisson_zakai_two {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j))
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (x ξ : Fin n → ℝ) :
    poisson (symbol (zakaiDiffOp f hf h hh) 2) F x ξ = dirDeriv ξ (fun y => F y ξ) x := by
  unfold poisson dirDeriv
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun η => symbol (zakaiDiffOp f hf h hh) 2 x η) =
      fun η => (1 / 2 : ℝ) * ∑ j : Fin n, (η j) ^ 2 :=
    funext fun η => symbol_zakaiDiffOp_two f hf h hh x η
  have h2 : (fun y => symbol (zakaiDiffOp f hf h hh) 2 y ξ) =
      fun _ => (1 / 2 : ℝ) * ∑ j : Fin n, (ξ j) ^ 2 :=
    funext fun y => symbol_zakaiDiffOp_two f hf h hh y ξ
  rw [h1, h2, partialDeriv_const, zero_mul, sub_zero]
  have hsq : partialDeriv i (fun η : Fin n → ℝ => (1 / 2 : ℝ) * ∑ j : Fin n, (η j) ^ 2) ξ = ξ i := by
    have hs : ContDiff ℝ (∞ : WithTop ℕ∞) (fun η : Fin n → ℝ => ∑ j : Fin n, (η j) ^ 2) :=
      ContDiff.sum fun j _ => (contDiff_coord j).pow 2
    change partialDeriv i ((1 / 2 : ℝ) • fun η : Fin n → ℝ => ∑ j : Fin n, (η j) ^ 2) ξ = ξ i
    rw [partialDeriv_smul i (1 / 2 : ℝ) hs ξ]
    rw [partialDeriv_sum Finset.univ i (fun j η => (η j) ^ 2)
      (fun j _ => (contDiff_coord j).pow 2) ξ]
    have hterm : ∀ j : Fin n, partialDeriv i (fun η : Fin n → ℝ => (η j) ^ 2) ξ =
        if j = i then 2 * ξ i else 0 := by
      intro j
      have hsq2 : (fun η : Fin n → ℝ => (η j) ^ 2) = fun η => η j * η j := by
        ext η; ring
      rw [hsq2, partialDeriv_mul i (contDiff_coord j) (contDiff_coord j) ξ, partialDeriv_coord]
      split_ifs with hji
      · subst hji; ring
      · ring
    simp [hterm]
  rw [hsq]

def adZakai {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j))
    (P : DiffOp n) : DiffOp n :=
  bracketDiffOp (zakaiDiffOp f hf h hh) P

lemma iter_adZakai_props {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j))
    (P : DiffOp n) (d : ℕ)
    (hmem : evalDiffOp P ∈ estimationAlgebra f hf h hh)
    (hord : diffOpOrder P ≤ d) (k : ℕ) :
    evalDiffOp ((adZakai f hf h hh)^[k] P) ∈ estimationAlgebra f hf h hh ∧
    diffOpOrder ((adZakai f hf h hh)^[k] P) ≤ d + k ∧
    ∀ x ξ : Fin n → ℝ,
      symbol ((adZakai f hf h hh)^[k] P) (d + k) x ξ =
        (dirDeriv ξ)^[k] (fun y => symbol P d y ξ) x := by
  have hZmem : evalDiffOp (zakaiDiffOp f hf h hh) ∈ estimationAlgebra f hf h hh := by
    rw [evalDiffOp_zakaiDiffOp]
    exact LieSubalgebra.subset_lieSpan (Or.inl rfl)
  induction k with
  | zero =>
    refine ⟨hmem, by simpa using hord, fun x ξ => rfl⟩
  | succ k ih =>
    rcases ih with ⟨ih_mem, ih_ord, ih_sym⟩
    simp only [Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_⟩
    · change evalDiffOp (bracketDiffOp (zakaiDiffOp f hf h hh) ((adZakai f hf h hh)^[k] P)) ∈ _
      rw [evalDiffOp_bracketDiffOp]
      exact (estimationAlgebra f hf h hh).lie_mem hZmem ih_mem
    · change diffOpOrder (bracketDiffOp (zakaiDiffOp f hf h hh) ((adZakai f hf h hh)^[k] P)) ≤ _
      have h1 := diffOpOrder_bracketDiffOp_le (zakaiDiffOp f hf h hh)
        ((adZakai f hf h hh)^[k] P) 2 (d + k) (diffOpOrder_zakaiDiffOp_le f hf h hh) ih_ord
      omega
    · intro x ξ
      change symbol (bracketDiffOp (zakaiDiffOp f hf h hh) ((adZakai f hf h hh)^[k] P)) (d + (k + 1)) x ξ = _
      have hdeg : d + (k + 1) = 2 + (d + k) - 1 := by omega
      rw [hdeg]
      rw [symbol_bracketDiffOp (zakaiDiffOp f hf h hh) ((adZakai f hf h hh)^[k] P)
        2 (d + k) (diffOpOrder_zakaiDiffOp_le f hf h hh) ih_ord (by omega) x ξ]
      rw [poisson_zakai_two]
      have heq : (fun y => symbol ((adZakai f hf h hh)^[k] P) (d + k) y ξ) =
          (dirDeriv ξ)^[k] (fun y => symbol P d y ξ) := funext fun y => ih_sym y ξ
      rw [heq]

lemma iter_adZakai_symbol_zero {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j))
    (K : ℕ) (hK : ∀ Q : DiffOp n, evalDiffOp Q ∈ estimationAlgebra f hf h hh → diffOpOrder Q ≤ K)
    (P : DiffOp n) (d M : ℕ)
    (hmem : evalDiffOp P ∈ estimationAlgebra f hf h hh)
    (hord : diffOpOrder P ≤ d) (hdM : K < d + M) :
    ∀ x ξ : Fin n → ℝ, (dirDeriv ξ)^[M] (fun y => symbol P d y ξ) x = 0 := by
  intro x ξ
  rcases iter_adZakai_props f hf h hh P d hmem hord M with ⟨hM_mem, _, hM_sym⟩
  rw [← hM_sym x ξ]
  exact symbol_eq_zero_of_lt _ (lt_of_le_of_lt (hK _ hM_mem) hdM) x ξ

lemma hasDerivAt_line {n : ℕ} (x v : Fin n → ℝ) {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (x + s • v)) (dirDeriv v g (x + t • v)) t := by
  have hlin : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    have h1 : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
    simpa using h1.const_add x
  have hgd : HasFDerivAt g (fderiv ℝ g (x + t • v)) (x + t • v) :=
    (hg.differentiable (by simp) (x + t • v)).hasFDerivAt
  have hcomp := hgd.comp_hasDerivAt t hlin
  have hv_eq : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hval : fderiv ℝ g (x + t • v) v = dirDeriv v g (x + t • v) := by
    conv_lhs => arg 2; rw [hv_eq]
    rw [map_sum]
    unfold dirDeriv partialDeriv
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, smul_eq_mul]
  rw [hval] at hcomp
  exact hcomp

lemma iteratedDeriv_line {n : ℕ} (x v : Fin n → ℝ) (k : ℕ) {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => g (x + s • v)) t = (dirDeriv v)^[k] g (x + t • v) := by
  induction k generalizing t with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv k (fun s : ℝ => g (x + s • v)) =
        fun s => (dirDeriv v)^[k] g (x + s • v) := funext ih
    rw [hfn]
    have hd := hasDerivAt_line x v (contDiff_iter_dirDeriv v k hg) t
    rw [hd.deriv]
    simp only [Function.iterate_succ_apply']

lemma taylor_eq_of_iteratedDeriv_eq_zero (M : ℕ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (hM : ∀ t : ℝ, iteratedDeriv M φ t = 0) :
    ∀ t : ℝ, φ t = ∑ k ∈ Finset.range M,
      (iteratedDeriv k φ 0 / (Nat.factorial k : ℝ)) * t ^ k := by
  induction M generalizing φ with
  | zero =>
    intro t
    have := hM t
    simp [iteratedDeriv_zero] at this
    simp [this]
  | succ M ih =>
    have hφ' : ContDiff ℝ (∞ : WithTop ℕ∞) (deriv φ) := by
      have hfd : deriv φ = fun t => fderiv ℝ φ t 1 := funext fun t => rfl
      rw [hfd]
      exact (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hM' : ∀ t : ℝ, iteratedDeriv M (deriv φ) t = 0 := by
      intro t
      rw [← iteratedDeriv_succ']
      exact hM t
    have hderiv_eq := ih (deriv φ) hφ' hM'
    let P : ℝ → ℝ := fun t =>
      ∑ k ∈ Finset.range (M + 1), (iteratedDeriv k φ 0 / (Nat.factorial k : ℝ)) * t ^ k
    have hP_diff : Differentiable ℝ P := by
      intro t
      refine DifferentiableAt.fun_sum fun k _ => ?_
      exact (differentiableAt_pow k).const_mul _
    have hP_deriv : ∀ t : ℝ, deriv P t = deriv φ t := by
      intro t
      have hterm : ∀ k ∈ Finset.range (M + 1),
          HasDerivAt (fun s : ℝ => (iteratedDeriv k φ 0 / (Nat.factorial k : ℝ)) * s ^ k)
            ((iteratedDeriv k φ 0 / (Nat.factorial k : ℝ)) * ((k : ℝ) * t ^ (k - 1))) t := by
        intro k _
        exact (hasDerivAt_pow k t).const_mul _
      have hsum : HasDerivAt P
          (∑ k ∈ Finset.range (M + 1),
            (iteratedDeriv k φ 0 / (Nat.factorial k : ℝ)) * ((k : ℝ) * t ^ (k - 1))) t :=
        HasDerivAt.fun_sum hterm
      rw [hsum.deriv, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      rw [hderiv_eq t]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← iteratedDeriv_succ']
      have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      rw [Nat.add_sub_cancel, hfac]
      push_cast
      field_simp [hpos, hfac_ne]
    have hP0 : P 0 = φ 0 := by
      change ∑ k ∈ Finset.range (M + 1),
        (iteratedDeriv k φ 0 / (Nat.factorial k : ℝ)) * (0 : ℝ) ^ k = φ 0
      rw [Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range M,
          (iteratedDeriv (k + 1) φ 0 / (Nat.factorial (k + 1) : ℝ)) * (0 : ℝ) ^ (k + 1) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
      rw [hrest, zero_add, iteratedDeriv_zero, Nat.factorial_zero]
      simp
    have hconst := is_const_of_deriv_eq_zero
      ((hφ.differentiable (by simp)).sub hP_diff)
      (fun t => by
        rw [deriv_sub ((hφ.differentiable (by simp)) t) (hP_diff t), hP_deriv t, sub_self])
    intro t
    have hdiff := hconst t 0
    change φ t - P t = φ 0 - P 0 at hdiff
    rw [hP0, sub_self] at hdiff
    linarith

lemma exists_homogeneous_poly_iter_dirDeriv {n : ℕ} (k : ℕ) (g : (Fin n → ℝ) → ℝ)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    ∃ p : MvPolynomial (Fin n) ℝ,
      p.IsHomogeneous k ∧ ∀ x : Fin n → ℝ, (dirDeriv x)^[k] g 0 = MvPolynomial.eval x p := by
  induction k generalizing g with
  | zero =>
    refine ⟨MvPolynomial.C (g 0), MvPolynomial.isHomogeneous_C (Fin n) (g 0), ?_⟩
    intro x
    simp
  | succ k ih =>
    have hstep : ∀ i : Fin n, ∃ p : MvPolynomial (Fin n) ℝ,
        p.IsHomogeneous k ∧
        ∀ x : Fin n → ℝ, (dirDeriv x)^[k] (partialDeriv i g) 0 = MvPolynomial.eval x p :=
      fun i => ih (partialDeriv i g) (contDiff_partialDeriv i hg)
    choose p hp_hom hp_eval using hstep
    refine ⟨∑ i : Fin n, MvPolynomial.X i * p i, ?_, ?_⟩
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
      have h1 : (MvPolynomial.X i * p i).IsHomogeneous (1 + k) :=
        (MvPolynomial.isHomogeneous_X ℝ i).mul (hp_hom i)
      simpa [Nat.add_comm] using h1
    · intro x
      rw [Function.iterate_succ_apply]
      have hdir : dirDeriv x g = fun y => ∑ i : Fin n, x i * partialDeriv i g y := rfl
      rw [hdir, iter_dirDeriv_sum Finset.univ x k (fun i y => x i * partialDeriv i g y)
        (fun i _ => contDiff_const.mul (contDiff_partialDeriv i hg)) 0]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iter_dirDeriv_smul x k (x i) (contDiff_partialDeriv i hg) 0, hp_eval i x]
      simp

lemma totalDegree_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (Fin n) ℝ) (K : ℕ)
    (h : ∀ a ∈ s, (F a).totalDegree ≤ K) :
    (∑ a ∈ s, F a).totalDegree ≤ K := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le K
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    refine le_trans (MvPolynomial.totalDegree_add (F a) (∑ b ∈ s, F b)) (max_le ?_ ?_)
    · exact h a (Finset.mem_cons_self a s)
    · exact ih fun b hb => h b (Finset.mem_cons_of_mem hb)

lemma exists_mvPoly_of_iter_dirDeriv_eq_zero {n : ℕ} (M : ℕ) (g : (Fin n → ℝ) → ℝ)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hM : ∀ x v : Fin n → ℝ, (dirDeriv v)^[M] g x = 0) :
    ∃ p : MvPolynomial (Fin n) ℝ,
      p.totalDegree ≤ M - 1 ∧ ∀ x : Fin n → ℝ, g x = MvPolynomial.eval x p := by
  have hhom : ∀ k : ℕ, ∃ p : MvPolynomial (Fin n) ℝ,
      p.IsHomogeneous k ∧ ∀ x : Fin n → ℝ, (dirDeriv x)^[k] g 0 = MvPolynomial.eval x p :=
    fun k => exists_homogeneous_poly_iter_dirDeriv k g hg
  choose p hp_hom hp_eval using hhom
  refine ⟨∑ k ∈ Finset.range M, MvPolynomial.C (1 / (Nat.factorial k : ℝ)) * p k, ?_, ?_⟩
  · refine totalDegree_sum_le (Finset.range M) _ (M - 1) fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hdeg_le : (MvPolynomial.C (1 / (Nat.factorial k : ℝ)) * p k).totalDegree ≤ k :=
      ((hp_hom k).C_mul (1 / (Nat.factorial k : ℝ))).totalDegree_le
    omega
  · intro x
    let φ : ℝ → ℝ := fun t => g (0 + t • x)
    have hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ :=
      hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hφM : ∀ t : ℝ, iteratedDeriv M φ t = 0 := by
      intro t
      rw [iteratedDeriv_line 0 x M hg t]
      exact hM (0 + t • x) x
    have htay := taylor_eq_of_iteratedDeriv_eq_zero M φ hφ hφM 1
    have hgx : φ 1 = g x := by simp [φ]
    rw [hgx] at htay
    rw [htay, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDeriv_line 0 x k hg 0]
    simp only [zero_smul, add_zero, one_pow, mul_one, map_mul, MvPolynomial.eval_C, hp_eval k x]
    ring

lemma bracket_zakai_mulOp {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j))
    (a : (Fin n → ℝ) → ℝ) (ha : ContDiff ℝ (∞ : WithTop ℕ∞) a)
    (φ : SmoothFn n) (x : Fin n → ℝ) :
    (⁅zakaiOp f hf h hh, mulOp a ha⁆ φ).1 x =
      (∑ i : Fin n, partialDeriv i a x * partialDeriv i φ.1 x) +
      ((1 / 2 : ℝ) * laplacian a x - ∑ i : Fin n, f x i * partialDeriv i a x) * φ.1 x := by
  have hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ.1 := mem_smoothFn.mp φ.2
  change (zakaiOp f hf h hh (mulOp a ha φ)).1 x - (mulOp a ha (zakaiOp f hf h hh φ)).1 x = _
  change ((1 / 2 : ℝ) * laplacian (fun y => a y * φ.1 y) x
      - ∑ i : Fin n, f x i * partialDeriv i (fun y => a y * φ.1 y) x
      - divergence f x * (a x * φ.1 x)
      - (1 / 2 : ℝ) * (∑ j : Fin m, (h j x) ^ 2) * (a x * φ.1 x)) -
    a x * ((1 / 2 : ℝ) * laplacian φ.1 x
      - ∑ i : Fin n, f x i * partialDeriv i φ.1 x
      - divergence f x * φ.1 x
      - (1 / 2 : ℝ) * (∑ j : Fin m, (h j x) ^ 2) * φ.1 x) = _
  have hlap : laplacian (fun y => a y * φ.1 y) x =
      a x * laplacian φ.1 x +
      2 * (∑ i : Fin n, partialDeriv i a x * partialDeriv i φ.1 x) +
      laplacian a x * φ.1 x := by
    unfold laplacian
    have hterm : ∀ i : Fin n,
        partialDeriv i (partialDeriv i (fun y => a y * φ.1 y)) x =
        a x * partialDeriv i (partialDeriv i φ.1) x +
        2 * (partialDeriv i a x * partialDeriv i φ.1 x) +
        partialDeriv i (partialDeriv i a) x * φ.1 x := by
      intro i
      have h1 : partialDeriv i (fun y => a y * φ.1 y) =
          fun y => partialDeriv i a y * φ.1 y + a y * partialDeriv i φ.1 y :=
        funext fun y => partialDeriv_mul i ha hφ y
      rw [h1]
      have hadd := partialDeriv_add i ((contDiff_partialDeriv i ha).mul hφ)
        (ha.mul (contDiff_partialDeriv i hφ)) x
      change partialDeriv i ((fun y => partialDeriv i a y * φ.1 y) +
          (fun y => a y * partialDeriv i φ.1 y)) x = _
      rw [hadd, partialDeriv_mul i (contDiff_partialDeriv i ha) hφ x,
        partialDeriv_mul i ha (contDiff_partialDeriv i hφ) x]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hgrad : (∑ i : Fin n, f x i * partialDeriv i (fun y => a y * φ.1 y) x) =
      (∑ i : Fin n, f x i * partialDeriv i a x) * φ.1 x +
      a x * (∑ i : Fin n, f x i * partialDeriv i φ.1 x) := by
    have hterm : ∀ i : Fin n,
        f x i * partialDeriv i (fun y => a y * φ.1 y) x =
        (f x i * partialDeriv i a x) * φ.1 x + a x * (f x i * partialDeriv i φ.1 x) := by
      intro i
      rw [partialDeriv_mul i ha hφ x]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hlap, hgrad]
  ring

lemma double_bracket_zakai_mulOp {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j))
    (a b : (Fin n → ℝ) → ℝ)
    (ha : ContDiff ℝ (∞ : WithTop ℕ∞) a) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) :
    ⁅⁅zakaiOp f hf h hh, mulOp a ha⁆, mulOp b hb⁆ =
      mulOp (fun x => ∑ i : Fin n, partialDeriv i a x * partialDeriv i b x)
        (ContDiff.sum fun i _ => (contDiff_partialDeriv i ha).mul (contDiff_partialDeriv i hb)) := by
  ext φ x
  have hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ.1 := mem_smoothFn.mp φ.2
  change (⁅zakaiOp f hf h hh, mulOp a ha⁆ (mulOp b hb φ)).1 x -
      b x * (⁅zakaiOp f hf h hh, mulOp a ha⁆ φ).1 x =
    (∑ i : Fin n, partialDeriv i a x * partialDeriv i b x) * φ.1 x
  rw [bracket_zakai_mulOp f hf h hh a ha (mulOp b hb φ) x,
    bracket_zakai_mulOp f hf h hh a ha φ x]
  change (∑ i : Fin n, partialDeriv i a x * partialDeriv i (fun y => b y * φ.1 y) x) +
      ((1 / 2 : ℝ) * laplacian a x - ∑ i : Fin n, f x i * partialDeriv i a x) * (b x * φ.1 x) -
    b x * ((∑ i : Fin n, partialDeriv i a x * partialDeriv i φ.1 x) +
      ((1 / 2 : ℝ) * laplacian a x - ∑ i : Fin n, f x i * partialDeriv i a x) * φ.1 x) = _
  have hgrad : (∑ i : Fin n, partialDeriv i a x * partialDeriv i (fun y => b y * φ.1 y) x) =
      (∑ i : Fin n, partialDeriv i a x * partialDeriv i b x) * φ.1 x +
      b x * (∑ i : Fin n, partialDeriv i a x * partialDeriv i φ.1 x) := by
    have hterm : ∀ i : Fin n,
        partialDeriv i a x * partialDeriv i (fun y => b y * φ.1 y) x =
        (partialDeriv i a x * partialDeriv i b x) * φ.1 x +
        b x * (partialDeriv i a x * partialDeriv i φ.1 x) := by
      intro i
      rw [partialDeriv_mul i hb hφ x]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hgrad]
  ring

lemma poly_degree_le_of_sq_le (m d : ℕ) (a b : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hm : a m ≠ 0)
    (hle : ∀ t : ℝ,
      (∑ k ∈ Finset.range (m + 1), a k * t ^ k) ^ 2 ≤
        C * ∑ k ∈ Finset.range (d + 1), b k * t ^ k) :
    2 * m ≤ d := by
  by_contra hlt
  push Not at hlt
  have hApos : 0 < (a m) ^ 2 := sq_pos_of_ne_zero hm
  let B₁ : ℝ := ∑ k ∈ Finset.range m, |a k|
  let B₂ : ℝ := ∑ k ∈ Finset.range (d + 1), |b k|
  have hB₁_nn : 0 ≤ B₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB₂_nn : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∀ t : ℝ, 1 ≤ t →
      |∑ k ∈ Finset.range m, a k * t ^ k| ≤ B₁ * t ^ (m - 1) := by
    intro t ht
    have htp : 0 ≤ t := by linarith
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [abs_mul, abs_pow, abs_of_nonneg htp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (abs_nonneg _)
  have h2 : ∀ t : ℝ, 1 ≤ t →
      |∑ k ∈ Finset.range (d + 1), b k * t ^ k| ≤ B₂ * t ^ (2 * m - 1) := by
    intro t ht
    have htp : 0 ≤ t := by linarith
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [abs_mul, abs_pow, abs_of_nonneg htp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (abs_nonneg _)
  have hm_pos : 1 ≤ m := by omega
  let t : ℝ := max 1 (max (2 * B₁ / |a m| + 1) (4 * C * B₂ / (a m) ^ 2 + 1))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := by linarith
  have ht_ge1 : 2 * B₁ / |a m| + 1 ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht_ge2 : 4 * C * B₂ / (a m) ^ 2 + 1 ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have hamp : 0 < |a m| := abs_pos.mpr hm
  have hB₁_bound : B₁ * t ^ (m - 1) ≤ (1 / 2 : ℝ) * |a m| * t ^ m := by
    have hmul : 2 * B₁ < |a m| * t := by
      have htmp : 2 * B₁ / |a m| < t := by linarith
      have := (div_lt_iff₀ hamp).mp htmp
      linarith
    have hpow : t ^ m = t * t ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hpow]
    have htm_pos : 0 ≤ t ^ (m - 1) := by positivity
    nlinarith
  have hlower_abs : (1 / 2 : ℝ) * |a m| * t ^ m ≤ |∑ k ∈ Finset.range (m + 1), a k * t ^ k| := by
    rw [Finset.sum_range_succ]
    have htri := abs_add_le
      ((∑ k ∈ Finset.range m, a k * t ^ k) + a m * t ^ m)
      (-(∑ k ∈ Finset.range m, a k * t ^ k))
    have hsimp : ((∑ k ∈ Finset.range m, a k * t ^ k) + a m * t ^ m) +
        (-(∑ k ∈ Finset.range m, a k * t ^ k)) = a m * t ^ m := by ring
    rw [hsimp, abs_neg] at htri
    have hlead : |a m * t ^ m| = |a m| * t ^ m := by
      rw [abs_mul, abs_pow, abs_of_pos ht_pos]
    have htail := h1 t ht1
    linarith
  have hlower_sq : (1 / 4 : ℝ) * (a m) ^ 2 * t ^ (2 * m) ≤
      (∑ k ∈ Finset.range (m + 1), a k * t ^ k) ^ 2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * |a m| * t ^ m := by positivity
    have hsq := sq_le_sq' (by linarith [abs_nonneg (∑ k ∈ Finset.range (m + 1), a k * t ^ k)]) hlower_abs
    rw [sq_abs] at hsq
    have hlhs : ((1 / 2 : ℝ) * |a m| * t ^ m) ^ 2 = (1 / 4 : ℝ) * (a m) ^ 2 * t ^ (2 * m) := by
      rw [mul_pow, mul_pow, sq_abs, ← pow_mul]
      ring
    linarith
  have hupper : C * ∑ k ∈ Finset.range (d + 1), b k * t ^ k ≤ C * B₂ * t ^ (2 * m - 1) := by
    have hle_abs : ∑ k ∈ Finset.range (d + 1), b k * t ^ k ≤ B₂ * t ^ (2 * m - 1) :=
      le_trans (le_abs_self _) (h2 t ht1)
    nlinarith
  have hstrict : C * B₂ * t ^ (2 * m - 1) < (1 / 4 : ℝ) * (a m) ^ 2 * t ^ (2 * m) := by
    have htmp : 4 * C * B₂ / (a m) ^ 2 < t := by linarith
    have hmul : 4 * C * B₂ < (a m) ^ 2 * t := by
      have := (div_lt_iff₀ hApos).mp htmp
      linarith
    have hpow : t ^ (2 * m) = t * t ^ (2 * m - 1) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
    rw [hpow]
    have htm_pos : 0 < t ^ (2 * m - 1) := by positivity
    nlinarith
  linarith [hle t]

lemma grad_sq_totalDegree_ge {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (p q : MvPolynomial (Fin n) ℝ)
    (hp : ∀ x : Fin n → ℝ, g x = MvPolynomial.eval x p)
    (hq : ∀ x : Fin n → ℝ, (∑ i : Fin n, (partialDeriv i g x) ^ 2) = MvPolynomial.eval x q)
    (hD : 1 ≤ p.totalDegree) :
    2 * (p.totalDegree - 1) ≤ q.totalDegree := by
  set D := p.totalDegree
  have htop_ne : MvPolynomial.homogeneousComponent D p ≠ 0 := by
    intro hzero
    have hex : ∃ s ∈ p.support, s.sum (fun _ m => m) = D := by
      have hne_supp : p.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hp0 : p = 0 := MvPolynomial.support_eq_empty.mp hempty
        have : D = 0 := by simp [D, hp0]
        omega
      rcases Finset.exists_mem_eq_sup p.support hne_supp (fun s => s.sum fun _ m => m) with
        ⟨s, hs, hsup⟩
      exact ⟨s, hs, hsup.symm⟩
    rcases hex with ⟨s, hs, hsD⟩
    have hc : (MvPolynomial.homogeneousComponent D p).coeff s = p.coeff s := by
      rw [MvPolynomial.coeff_homogeneousComponent]
      have hdeg : s.degree = D := hsD
      rw [ite_eq_left hdeg]
    rw [hzero] at hc
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc.symm
  have hex_x : ∃ x₀ : Fin n → ℝ, MvPolynomial.eval x₀ (MvPolynomial.homogeneousComponent D p) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact htop_ne ((MvPolynomial.homogeneousComponent_isHomogeneous D p).eq_zero_of_forall_eval_eq_zero hall)
  rcases hex_x with ⟨x₀, hx₀⟩
  have hg_line : ∀ t : ℝ, g (0 + t • x₀) =
      ∑ k ∈ Finset.range (D + 1),
        MvPolynomial.eval x₀ (MvPolynomial.homogeneousComponent k p) * t ^ k := by
    intro t
    rw [zero_add, hp (t • x₀)]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(MvPolynomial.homogeneousComponent_isHomogeneous k p).eval_smul t x₀, mul_comm]
  have hderiv_line : ∀ t : ℝ,
      dirDeriv x₀ g (0 + t • x₀) =
        ∑ k ∈ Finset.range D,
          ((k + 1 : ℝ) * MvPolynomial.eval x₀ (MvPolynomial.homogeneousComponent (k + 1) p)) * t ^ k := by
    intro t
    have h1 := (hasDerivAt_line 0 x₀ hg t).deriv
    have h2 : HasDerivAt
        (fun s : ℝ => ∑ k ∈ Finset.range (D + 1),
          MvPolynomial.eval x₀ (MvPolynomial.homogeneousComponent k p) * s ^ k)
        (∑ k ∈ Finset.range (D + 1),
          MvPolynomial.eval x₀ (MvPolynomial.homogeneousComponent k p) * ((k : ℝ) * t ^ (k - 1))) t :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k t).const_mul _
    have hfn : (fun s : ℝ => g (0 + s • x₀)) =
        fun s => ∑ k ∈ Finset.range (D + 1),
          MvPolynomial.eval x₀ (MvPolynomial.homogeneousComponent k p) * s ^ k :=
      funext hg_line
    rw [hfn] at h1
    rw [← h1, h2.deriv, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  have hq_line : ∀ t : ℝ,
      (∑ i : Fin n, (partialDeriv i g (0 + t • x₀)) ^ 2) =
        ∑ k ∈ Finset.range (q.totalDegree + 1),
          MvPolynomial.eval x₀ (MvPolynomial.homogeneousComponent k q) * t ^ k := by
    intro t
    rw [zero_add, hq (t • x₀)]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(MvPolynomial.homogeneousComponent_isHomogeneous k q).eval_smul t x₀, mul_comm]
  have hcs : ∀ t : ℝ,
      (∑ k ∈ Finset.range D,
        ((k + 1 : ℝ) * MvPolynomial.eval x₀ (MvPolynomial.homogeneousComponent (k + 1) p)) * t ^ k) ^ 2 ≤
      (∑ i : Fin n, (x₀ i) ^ 2) *
        ∑ k ∈ Finset.range (q.totalDegree + 1),
          MvPolynomial.eval x₀ (MvPolynomial.homogeneousComponent k q) * t ^ k := by
    intro t
    rw [← hderiv_line t, ← hq_line t]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x₀ (fun i => partialDeriv i g (0 + t • x₀))
  have hD_eq : (D - 1) + 1 = D := by omega
  rw [← hD_eq] at hcs
  refine poly_degree_le_of_sq_le (D - 1) q.totalDegree
    (fun k => (k + 1 : ℝ) * MvPolynomial.eval x₀ (MvPolynomial.homogeneousComponent (k + 1) p))
    (fun k => MvPolynomial.eval x₀ (MvPolynomial.homogeneousComponent k q))
    (∑ i : Fin n, (x₀ i) ^ 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hcs
  rw [hD_eq]
  have hDpos : ((D - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  exact mul_ne_zero hDpos hx₀

lemma ocone_degree_le_two {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j))
    (hfin : Module.Finite ℝ (estimationAlgebra f hf h hh))
    (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hgmem : mulOp g hg ∈ estimationAlgebra f hf h hh) :
    ∃ p : MvPolynomial (Fin n) ℝ,
      p.totalDegree ≤ 2 ∧ ∀ x : Fin n → ℝ, g x = MvPolynomial.eval x p := by
  rcases exists_order_bound f hf h hh hfin with ⟨K, hK⟩
  have hpoly_all : ∀ (u : (Fin n → ℝ) → ℝ) (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u),
      mulOp u hu ∈ estimationAlgebra f hf h hh →
      ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ K ∧ ∀ x, u x = MvPolynomial.eval x p := by
    intro u hu humem
    have hPmem : evalDiffOp (mulDiffOp0 u hu) ∈ estimationAlgebra f hf h hh := by
      rw [evalDiffOp_mulDiffOp0]; exact humem
    have h0 := iter_adZakai_symbol_zero f hf h hh K hK (mulDiffOp0 u hu) 0 (K + 1)
      hPmem (by rw [diffOpOrder_mulDiffOp0]) (by omega)
    have hdir0 : ∀ x v : Fin n → ℝ, (dirDeriv v)^[K + 1] u x = 0 := by
      intro x v
      have heq : (fun y => symbol (mulDiffOp0 u hu) 0 y v) = u :=
        funext fun y => symbol_mulDiffOp0 u hu y v
      simpa [heq] using h0 x v
    rcases exists_mvPoly_of_iter_dirDeriv_eq_zero (K + 1) u hu hdir0 with ⟨p, hpdeg, hpeval⟩
    exact ⟨p, by omega, hpeval⟩
  rcases hpoly_all g hg hgmem with ⟨p, _, hp_eval⟩
  by_cases hdeg : p.totalDegree ≤ 2
  · exact ⟨p, hdeg, hp_eval⟩
  · exfalso
    have hZmem : zakaiOp f hf h hh ∈ estimationAlgebra f hf h hh :=
      LieSubalgebra.subset_lieSpan (Or.inl rfl)
    have hgrow : ∀ s : ℕ, ∃ (u : (Fin n → ℝ) → ℝ) (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u)
        (q : MvPolynomial (Fin n) ℝ),
        mulOp u hu ∈ estimationAlgebra f hf h hh ∧
        (∀ x, u x = MvPolynomial.eval x q) ∧
        3 + s ≤ q.totalDegree := by
      intro s
      induction s with
      | zero =>
        exact ⟨g, hg, p, hgmem, hp_eval, by omega⟩
      | succ s ih =>
        rcases ih with ⟨u, hu, q, humem, hq_eval, hq_deg⟩
        let u' : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, (partialDeriv i u x) ^ 2
        have hu' : ContDiff ℝ (∞ : WithTop ℕ∞) u' :=
          ContDiff.sum fun i _ => (contDiff_partialDeriv i hu).pow 2
        have hu'_mem : mulOp u' hu' ∈ estimationAlgebra f hf h hh := by
          have hbr := double_bracket_zakai_mulOp f hf h hh u u hu hu
          have heq : mulOp u' hu' = ⁅⁅zakaiOp f hf h hh, mulOp u hu⁆, mulOp u hu⁆ := by
            rw [hbr]
            ext φ x
            change (∑ i : Fin n, (partialDeriv i u x) ^ 2) * φ.1 x =
              (∑ i : Fin n, partialDeriv i u x * partialDeriv i u x) * φ.1 x
            congr 1
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [heq]
          exact (estimationAlgebra f hf h hh).lie_mem
            ((estimationAlgebra f hf h hh).lie_mem hZmem humem) humem
        rcases hpoly_all u' hu' hu'_mem with ⟨q', _, hq'_eval⟩
        have hdeg' := grad_sq_totalDegree_ge u hu q q' hq_eval hq'_eval (by omega)
        exact ⟨u', hu', q', hu'_mem, hq'_eval, by omega⟩
    rcases hgrow K with ⟨u, hu, q, humem, hq_eval, hq_deg⟩
    rcases hpoly_all u hu humem with ⟨q₀, hq₀_deg, hq₀_eval⟩
    have hqq : q = q₀ := MvPolynomial.funext fun x => by rw [← hq_eval x, hq₀_eval x]
    rw [hqq] at hq_deg
    omega

lemma ocone_quadratic {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j))
    (hfin : Module.Finite ℝ (estimationAlgebra f hf h hh))
    (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hgmem : mulOp g hg ∈ estimationAlgebra f hf h hh) :
    ∃ (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ),
      (∀ i j, A i j = A j i) ∧
      ∀ x : Fin n → ℝ,
        g x = (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j) +
              (∑ i : Fin n, b i * x i) + c := by
  rcases ocone_degree_le_two f hf h hh hfin g hg hgmem with ⟨p, hpdeg, hpeval⟩
  refine ⟨fun i j => partialDeriv i (partialDeriv j g) 0,
    fun i => partialDeriv i g 0, g 0,
    fun i j => partialDeriv_comm i j hg 0, ?_⟩
  intro x
  let φ : ℝ → ℝ := fun t => g (0 + t • x)
  have hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ :=
    hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hφ_poly : ∀ t : ℝ, φ t =
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent 0 p) +
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent 1 p) * t +
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent 2 p) * t ^ 2 := by
    intro t
    change g (0 + t • x) = _
    rw [zero_add, hpeval (t • x)]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    have hsplit : ∑ k ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent k p =
        ∑ k ∈ Finset.range 3, MvPolynomial.homogeneousComponent k p := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro k _ hk
      rw [Finset.mem_range] at hk
      exact MvPolynomial.homogeneousComponent_eq_zero (n := k) (φ := p) (by omega)
    rw [hsplit, map_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [(MvPolynomial.homogeneousComponent_isHomogeneous 0 p).eval_smul t x,
      (MvPolynomial.homogeneousComponent_isHomogeneous 1 p).eval_smul t x,
      (MvPolynomial.homogeneousComponent_isHomogeneous 2 p).eval_smul t x]
    ring
  have hφ3 : ∀ t : ℝ, iteratedDeriv 3 φ t = 0 := by
    intro t
    set c0 := MvPolynomial.eval x (MvPolynomial.homogeneousComponent 0 p)
    set c1 := MvPolynomial.eval x (MvPolynomial.homogeneousComponent 1 p)
    set c2 := MvPolynomial.eval x (MvPolynomial.homogeneousComponent 2 p)
    have hd1 : deriv φ = fun s => c1 + 2 * c2 * s := by
      ext s
      rw [show φ = fun r => c0 + c1 * r + c2 * r ^ 2 from funext hφ_poly]
      have hd : HasDerivAt (fun r : ℝ => c0 + c1 * r + c2 * r ^ 2) (c1 + 2 * c2 * s) s := by
        have h1 : HasDerivAt (fun r : ℝ => c0 + c1 * r) c1 s := by
          simpa using ((hasDerivAt_id s).const_mul c1).const_add c0
        have h2 : HasDerivAt (fun r : ℝ => c2 * r ^ 2) (2 * c2 * s) s := by
          have := (hasDerivAt_pow 2 s).const_mul c2
          convert this using 1; ring
        exact h1.add h2
      exact hd.deriv
    have hd2 : deriv (fun s : ℝ => c1 + 2 * c2 * s) = fun _ => 2 * c2 := by
      ext s
      have hd : HasDerivAt (fun r : ℝ => c1 + 2 * c2 * r) (2 * c2) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * c2)).const_add c1
      exact hd.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hd1, hd2,
      deriv_const]
  have htay := taylor_eq_of_iteratedDeriv_eq_zero 3 φ hφ hφ3 1
  have hgx : φ 1 = g x := by simp [φ]
  rw [hgx, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htay
  rw [iteratedDeriv_line 0 x 0 hg 0, iteratedDeriv_line 0 x 1 hg 0,
    iteratedDeriv_line 0 x 2 hg 0] at htay
  simp only [zero_smul, add_zero, Function.iterate_zero_apply,
    Function.iterate_succ_apply', Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, one_pow, mul_one, div_one] at htay
  have hdir2 : dirDeriv x (dirDeriv x g) 0 =
      ∑ i : Fin n, ∑ j : Fin n, partialDeriv i (partialDeriv j g) 0 * x i * x j := by
    unfold dirDeriv
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialDeriv_sum Finset.univ i (fun j y => x j * partialDeriv j g y)
      (fun j _ => contDiff_const.mul (contDiff_partialDeriv j hg)) 0]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change x i * partialDeriv i (x j • partialDeriv j g) 0 = _
    rw [partialDeriv_smul i (x j) (contDiff_partialDeriv j hg) 0]
    ring
  have hdir1 : dirDeriv x g 0 = ∑ i : Fin n, partialDeriv i g 0 * x i := by
    unfold dirDeriv
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hdir1, hdir2] at htay
  linarith

lemma iter_dirDeriv_add_smul_binom {n : ℕ} (u v : Fin n → ℝ) (b : ℝ) (m : ℕ)
    (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (x : Fin n → ℝ) :
    (dirDeriv (u + b • v))^[m] g x =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * b ^ j * ((dirDeriv u)^[m - j] ((dirDeriv v)^[j] g) x) := by
  induction m generalizing g x with
  | zero =>
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hstep : dirDeriv (u + b • v) g =
        fun y => dirDeriv u g y + b * dirDeriv v g y := by
      ext y
      rw [dirDeriv_add_vec, dirDeriv_smul_vec]
    rw [hstep, iter_dirDeriv_add _ m (contDiff_dirDeriv u hg)
      (contDiff_const.mul (contDiff_dirDeriv v hg)) x]
    rw [iter_dirDeriv_smul _ m b (contDiff_dirDeriv v hg) x]
    rw [ih (dirDeriv u g) (contDiff_dirDeriv u hg) x,
      ih (dirDeriv v g) (contDiff_dirDeriv v hg) x]
    rw [Finset.mul_sum]
    have hleft : ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * b ^ j * ((dirDeriv u)^[m - j] ((dirDeriv v)^[j] (dirDeriv u g)) x) =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * b ^ j * ((dirDeriv u)^[m + 1 - j] ((dirDeriv v)^[j] g) x) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hcomm : (dirDeriv v)^[j] (dirDeriv u g) = dirDeriv u ((dirDeriv v)^[j] g) :=
        (dirDeriv_iter_comm u v j hg).symm
      rw [hcomm, ← Function.iterate_succ_apply (dirDeriv u) (m - j) ((dirDeriv v)^[j] g)]
      have hsub : (m - j).succ = m + 1 - j := by omega
      rw [hsub]
    have hright : ∑ j ∈ Finset.range (m + 1),
        b * ((Nat.choose m j : ℝ) * b ^ j * ((dirDeriv u)^[m - j] ((dirDeriv v)^[j] (dirDeriv v g)) x)) =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * b ^ (j + 1) * ((dirDeriv u)^[m - j] ((dirDeriv v)^[j + 1] g) x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Function.iterate_succ_apply (dirDeriv v) j g, pow_succ]
      ring
    rw [hleft, hright]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hsplit_left : ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * b ^ j * ((dirDeriv u)^[m + 1 - j] ((dirDeriv v)^[j] g) x) =
      (Nat.choose m 0 : ℝ) * b ^ 0 * ((dirDeriv u)^[m + 1 - 0] ((dirDeriv v)^[0] g) x) +
      ∑ j ∈ Finset.range m,
        (Nat.choose m (j + 1) : ℝ) * b ^ (j + 1) *
          ((dirDeriv u)^[m + 1 - (j + 1)] ((dirDeriv v)^[j + 1] g) x) := by
      rw [Finset.sum_range_succ']
      ring
    have hsplit_right : ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * b ^ (j + 1) * ((dirDeriv u)^[m - j] ((dirDeriv v)^[j + 1] g) x) =
      (∑ j ∈ Finset.range m,
        (Nat.choose m j : ℝ) * b ^ (j + 1) * ((dirDeriv u)^[m - j] ((dirDeriv v)^[j + 1] g) x)) +
      (Nat.choose m m : ℝ) * b ^ (m + 1) * ((dirDeriv u)^[m - m] ((dirDeriv v)^[m + 1] g) x) :=
      Finset.sum_range_succ _ m
    rw [hsplit_left, hsplit_right]
    have hmid : (∑ j ∈ Finset.range m,
        (Nat.choose m (j + 1) : ℝ) * b ^ (j + 1) *
          ((dirDeriv u)^[m + 1 - (j + 1)] ((dirDeriv v)^[j + 1] g) x)) +
      (∑ j ∈ Finset.range m,
        (Nat.choose m j : ℝ) * b ^ (j + 1) * ((dirDeriv u)^[m - j] ((dirDeriv v)^[j + 1] g) x)) =
      ∑ j ∈ Finset.range m,
        (Nat.choose (m + 1) (j + 1) : ℝ) * b ^ (j + 1) *
          ((dirDeriv u)^[m + 1 - (j + 1)] ((dirDeriv v)^[j + 1] g) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_add_right, Nat.choose_succ_succ]
      push_cast
      ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one]
    linarith [hmid]

lemma killing_vector_poly {n : ℕ} (M : ℕ) (c : Fin n → (Fin n → ℝ) → ℝ)
    (hc : ∀ k, ContDiff ℝ (∞ : WithTop ℕ∞) (c k))
    (hkill : ∀ x ξ : Fin n → ℝ,
      (dirDeriv ξ)^[M] (fun y => ∑ k : Fin n, c k y * ξ k) x = 0) :
    ∀ k : Fin n, ∃ p : MvPolynomial (Fin n) ℝ,
      p.totalDegree ≤ M ∧ ∀ x : Fin n → ℝ, c k x = MvPolynomial.eval x p := by
  intro k
  cases M with
  | zero =>
    refine ⟨0, by simp, fun x => ?_⟩
    have h0 := hkill x (unitVec k)
    simp only [Function.iterate_zero_apply] at h0
    have heval : ∑ j : Fin n, c j x * unitVec k j = c k x := by
      rw [Finset.sum_eq_single k]
      · rw [unitVec_same, mul_one]
      · intro j _ hne; rw [unitVec_ne hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    rw [heval] at h0
    simp [h0]
  | succ M' =>
    have hvan : ∀ x v : Fin n → ℝ, (dirDeriv v)^[M' + 2] (c k) x = 0 := by
      intro x v
      let u := unitVec k
      let A : (Fin n → ℝ) → ℝ := c k
      let B : (Fin n → ℝ) → ℝ := fun y => ∑ j : Fin n, c j y * v j
      have hA : ContDiff ℝ (∞ : WithTop ℕ∞) A := hc k
      have hB : ContDiff ℝ (∞ : WithTop ℕ∞) B := ContDiff.sum fun j _ => (hc j).mul contDiff_const
      have hpoly : ∀ (y : Fin n → ℝ) (b : ℝ),
          ∑ j ∈ Finset.range (M' + 3),
            b ^ j *
              ((if j ≤ M' + 1 then (Nat.choose (M' + 1) j : ℝ) *
                  ((dirDeriv u)^[M' + 1 - j] ((dirDeriv v)^[j] A) y) else 0) +
               (if 1 ≤ j then (Nat.choose (M' + 1) (j - 1) : ℝ) *
                  ((dirDeriv u)^[M' + 2 - j] ((dirDeriv v)^[j - 1] B) y) else 0)) = 0 := by
        intro y b
        have hlin : (fun z => ∑ j : Fin n, c j z * (u + b • v) j) =
            fun z => A z + b * B z := by
          ext z
          have h1 : ∀ j : Fin n, c j z * (u + b • v) j = c j z * u j + b * (c j z * v j) := by
            intro j
            change c j z * (u j + b * v j) = _
            ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_eq_single k]
          · change c k z * unitVec k k = A z
            rw [unitVec_same, mul_one]
          · intro j _ hne; change c j z * unitVec k j = 0; rw [unitVec_ne hne, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        have h0 := hkill y (u + b • v)
        rw [hlin, iter_dirDeriv_add _ (M' + 1) hA (contDiff_const.mul hB) y,
          iter_dirDeriv_smul _ (M' + 1) b hB y,
          iter_dirDeriv_add_smul_binom u v b (M' + 1) A hA y,
          iter_dirDeriv_add_smul_binom u v b (M' + 1) B hB y,
          Finset.mul_sum] at h0
        refine Eq.trans ?_ h0
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_range_succ]
          have hlast : b ^ (M' + 2) *
              (if M' + 2 ≤ M' + 1 then (Nat.choose (M' + 1) (M' + 2) : ℝ) *
                (dirDeriv u)^[M' + 1 - (M' + 2)] ((dirDeriv v)^[M' + 2] A) y else 0) = 0 := by
            rw [ite_eq_right (by omega), mul_zero]
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [ite_eq_left (by omega)]
          ring
        · rw [Finset.sum_range_succ']
          have hfirst : b ^ 0 *
              (if 1 ≤ 0 then (Nat.choose (M' + 1) (0 - 1) : ℝ) *
                (dirDeriv u)^[M' + 2 - 0] ((dirDeriv v)^[0 - 1] B) y else 0) = 0 := by
            rw [ite_eq_right (by omega), mul_zero]
          rw [hfirst, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsub : M' + 2 - (j + 1) = M' + 1 - j := by omega
          rw [ite_eq_left (by omega), Nat.add_sub_cancel, hsub, pow_succ]
          ring
      have hBtop : ∀ y : Fin n → ℝ, (dirDeriv v)^[M' + 1] B y = 0 := by
        intro y
        have hc := polynomial_sum_range_eq_zero (hpoly y) (M' + 2) le_rfl
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hc
        simpa [Nat.choose_self] using hc
      have hAmid : ∀ y : Fin n → ℝ,
          (dirDeriv v)^[M' + 1] A y +
            ((M' + 1 : ℕ) : ℝ) * dirDeriv u ((dirDeriv v)^[M'] B) y = 0 := by
        intro y
        have hc := polynomial_sum_range_eq_zero (hpoly y) (M' + 1) (by omega)
        rw [ite_eq_left (by omega), ite_eq_left (by omega)] at hc
        have hch : Nat.choose (M' + 1) M' = M' + 1 := by
          have := Nat.choose_symm (by omega : M' ≤ M' + 1)
          rw [Nat.add_sub_cancel_left] at this
          rw [← this, Nat.choose_one_right]
        have hsub1 : M' + 1 - (M' + 1) = 0 := Nat.sub_self _
        have hsub2 : M' + 2 - (M' + 1) = 1 := by omega
        have hsub3 : M' + 1 - 1 = M' := by omega
        rw [hsub1, hsub2, hsub3, Nat.choose_self, hch] at hc
        simpa using hc
      have hdiff : dirDeriv v (fun y => (dirDeriv v)^[M' + 1] A y +
          ((M' + 1 : ℕ) : ℝ) * dirDeriv u ((dirDeriv v)^[M'] B) y) x = 0 := by
        have hfn : (fun y => (dirDeriv v)^[M' + 1] A y +
            ((M' + 1 : ℕ) : ℝ) * dirDeriv u ((dirDeriv v)^[M'] B) y) = fun _ => 0 :=
          funext hAmid
        rw [hfn, dirDeriv_zero_fn]
      rw [dirDeriv_add v (contDiff_iter_dirDeriv v (M' + 1) hA)
        (contDiff_const.mul (contDiff_dirDeriv u (contDiff_iter_dirDeriv v M' hB))) x] at hdiff
      rw [dirDeriv_smul v ((M' + 1 : ℕ) : ℝ)
        (contDiff_dirDeriv u (contDiff_iter_dirDeriv v M' hB)) x] at hdiff
      rw [dirDeriv_comm v u (contDiff_iter_dirDeriv v M' hB) x] at hdiff
      have hBz : dirDeriv v ((dirDeriv v)^[M'] B) = fun _ => 0 := by
        ext y
        change (dirDeriv v)^[M' + 1] B y = 0
        exact hBtop y
      rw [hBz, dirDeriv_zero_fn, mul_zero, add_zero] at hdiff
      simpa only [Function.iterate_succ_apply'] using hdiff
    rcases exists_mvPoly_of_iter_dirDeriv_eq_zero (M' + 2) (c k) (hc k) hvan with ⟨p, hpdeg, hpeval⟩
    exact ⟨p, by omega, hpeval⟩

end WeakMitter
