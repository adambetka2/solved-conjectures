module

public import Conway99.SquareExcess

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

def advances (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  G.neighborFinset y ∩ across G x

lemma mem_advances : v ∈ advances G x y ↔ G.Adj y v ∧ v ∈ across G x := by
  simp [advances]

def keepEnd (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) where
  toFun X := Matrix.of fun i j => if j ∈ across G i then ∑ k ∈ advances G i j, X i k else 0
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, sum_add_distrib, ite_add_ite,
      add_zero]
  map_smul' c X := by
    ext i j
    simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, ← mul_sum]
    split <;> simp

def flipEnd (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) := (Matrix.transposeLinearEquiv V V ℚ ℚ).toLinearMap.comp (keepEnd G)

def crossEnd (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  keepEnd G + flipEnd G - (4 : ℚ) • (signProjection G).comp (keepEnd G)

lemma keep_apply (X : Matrix V V ℚ) (m : y ∈ across G x) :
    keepEnd G X x y = ∑ z ∈ advances G x y, X x z := ite_eq_left m

lemma keep_out (X : Matrix V V ℚ) (m : y ∉ across G x) : keepEnd G X x y = 0 :=
  ite_eq_right m

lemma flip_apply (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ) (x y : V) :
    flipEnd G X x y = keepEnd G X y x := rfl

lemma flip_out (X : Matrix V V ℚ) (m : y ∉ across G x) : flipEnd G X x y = 0 :=
  keep_out X fun d => m (Diagonal.reverse d)

lemma cross_out (X : Matrix V V ℚ) (m : y ∉ across G x) : crossEnd G X x y = 0 := by
  rw [crossEnd, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, sign_apply,
    ite_eq_right m, keep_out X m, flip_out X m, smul_zero, zero_add, sub_zero]

lemma cross_move (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) (q : circuit G x u y v) :
    crossEnd G X x y = keepEnd G X u v + keepEnd G X v u := by
  rw [crossEnd, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, sign_circuit h _ q,
    flip_apply, smul_eq_mul]
  ring

def PreservesNonneg (T : Module.End ℚ (Matrix V V ℚ)) : Prop :=
  ∀ ⦃X : Matrix V V ℚ⦄, (∀ i j, 0 ≤ X i j) → ∀ i j, 0 ≤ T X i j

omit [DecidableEq V] [Fintype V] in
lemma PreservesNonneg.comp {S T : Module.End ℚ (Matrix V V ℚ)}
    (p : PreservesNonneg S) (q : PreservesNonneg T) : PreservesNonneg (S.comp T) :=
  fun _ m => p (q m)

lemma keep_nonneg (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    PreservesNonneg (keepEnd G) := by
  intro X p i j
  by_cases m : j ∈ across G i
  · rw [keep_apply X m]; exact sum_nonneg fun k _ => p i k
  rw [keep_out X m]

lemma flip_nonneg (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    PreservesNonneg (flipEnd G) :=
  fun _ p i j => keep_nonneg G p j i

lemma cross_nonneg (h : G.IsSRGWith 99 14 1 2) : PreservesNonneg (crossEnd G) := by
  intro X p i j
  by_cases m : j ∈ across G i
  · obtain ⟨k,l,q⟩ := circuit_of_across h m
    rw [cross_move h X q]
    exact add_nonneg (keep_nonneg G p _ _) (keep_nonneg G p _ _)
  rw [cross_out X m]

lemma PreservesNonneg.trace {T : Module.End ℚ (Matrix V V ℚ)} (p : PreservesNonneg T) :
    0 ≤ LinearMap.trace ℚ _ T := by
  rw [trace_entries]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => p ?_ i j
  intro a b
  rw [Matrix.single_apply]
  split <;> norm_num

lemma trace_across {T : Module.End ℚ (Matrix V V ℚ)}
    (s : ∀ (X : Matrix V V ℚ) ⦃x y⦄, y ∉ across G x → T X x y = 0) :
    LinearMap.trace ℚ _ T = ∑ x, ∑ y ∈ across G x, T (Matrix.single x y 1) x y := by
  rw [trace_entries]
  refine sum_congr rfl fun x _ => ?_
  exact (sum_subset (subset_univ _) fun y _ e => s _ e).symm

lemma trace_across_le {T : Module.End ℚ (Matrix V V ℚ)} (h : G.IsSRGWith 99 14 1 2) (n : ℚ)
    (s : ∀ (X : Matrix V V ℚ) ⦃x y⦄, y ∉ across G x → T X x y = 0)
    (f : ∀ ⦃x y⦄, y ∈ across G x → T (Matrix.single x y 1) x y ≤ n) :
    LinearMap.trace ℚ _ T ≤ 8316 * n := by
  rw [trace_across s]
  refine (sum_le_sum (g := fun _ => (84 : ℚ) * n) (fun i _ => ?_)).trans ?_
  · simpa only [sum_const,count_across h,nsmul_eq_mul,Nat.cast_ofNat] using
      sum_le_sum (s := across G i) (fun j m => f m)
  rw [sum_const,card_univ,h.card,nsmul_eq_mul]
  apply le_of_eq
  norm_num
  ring

lemma keep_row (X : Matrix V V ℚ) (r : ∀ i, X x i = 0) (y : V) :
    keepEnd G X x y = 0 := by
  by_cases m : y ∈ across G x
  · rw [keep_apply X m]
    exact sum_eq_zero fun _ _ => r _
  exact keep_out X m

omit [Fintype V] in
lemma single_row (n : x ≠ i) (y j : V) : (Matrix.single x y (1 : ℚ)) i j = 0 := by
  rw [Matrix.single_apply,ite_eq_right (not_and.mpr (fun q => (n q).elim))]

lemma keep_single (m : j ∈ across G x) (t : y ∈ across G x) :
    keepEnd G (Matrix.single x y 1) x j = if G.Adj j y then 1 else 0 := by
  rw [keep_apply _ m]
  simp only [Matrix.single_apply, true_and, sum_ite_eq, mem_advances,t,and_true]

lemma keep_single_off (n : x ≠ i) (y j : V) :
    keepEnd G (Matrix.single x y 1) i j = 0 :=
  keep_row _ (single_row n y) j

end Conway99.Correspondence
