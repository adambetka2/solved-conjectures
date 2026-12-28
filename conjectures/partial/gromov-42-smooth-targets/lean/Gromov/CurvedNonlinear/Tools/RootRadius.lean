module

public import Gromov.CurvedNonlinear.Tools.SimpleSystem
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open Polynomial

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {P Q : K[X]} {a b : K} {r c d : Γ}

def controlled (v : Valuation K Γ) (r c : Γ) (P : K[X]) :=
  ∀ i : ℕ, v (P.coeff i) * r^i ≤ c

lemma value_product {k : ℕ} {ι : Type} {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, v (f i) * v b^k ≤ c) :
    v (∑ i ∈ s, f i) * v b^k ≤ c := by
  rw [← map_pow,← map_mul,Finset.sum_mul]
  exact v.map_sum_le fun i hi => by rw [map_mul,map_pow]; exact h i hi

lemma controlled.mul (hp : controlled v (v b) c P) (hq : controlled v (v b) d Q) :
    controlled v (v b) (c*d) (P*Q) := by
  intro k
  rw [coeff_mul]
  apply value_product
  intro x hx
  rw [map_mul,← Finset.mem_antidiagonal.mp hx,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hp _) (hq _) zero_le zero_le

lemma controlled.shift (hp : controlled v (v b) c P)
    (hn : ∀ n : ℕ, v (n:K) ≤ 1) (ha : v a ≤ v b) :
    controlled v (v b) c (taylor a P) := by
  intro k
  rw [taylor_coeff,eval_eq_sum,Polynomial.sum]
  apply value_product
  intro i _
  rw [hasseDeriv_coeff,map_mul,map_mul,map_pow,mul_assoc]
  have hi := hp (i+k)
  rw [pow_add] at hi
  apply le_trans _ hi
  apply mul_le_mul _ _ zero_le zero_le
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hn ((i+k).choose k))
      (zero_le : 0 ≤ v (P.coeff (i+k)))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le ha _) zero_le

lemma controlled_product (s : Multiset K) (h : ∀ z ∈ s, v b ≤ v (a-z)) :
    controlled v (v b) (v (eval a (s.map (fun x => X - C x)).prod))
      (taylor a (s.map (fun x => X - C x)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp [controlled,taylor_apply,coeff_one]; aesop
  | @cons z s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,map_mul,taylor_mul]
    apply controlled.mul _ (ih fun x hx => h _ (Multiset.mem_cons_of_mem hx))
    intro k
    rw [map_sub,taylor_X,taylor_C,eval_sub,eval_X,eval_C,coeff_sub,coeff_add,coeff_X,coeff_C,coeff_C]
    match k with
    | 0 => simp
    | 1 => simpa using h z (Multiset.mem_cons_self _ _)
    | k+2 => simp

def unramifiedIntegers (v : Valuation K Γ) := ∀ n : ℕ, v ((n:K)+1) = 1

lemma integers_ground (hv : unramifiedIntegers v) (n : ℕ) : v (n:K) ≤ 1 := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.cast_succ,hv]

lemma root_bound [IsAlgClosed K] (h : ∀ z ∈ P.roots, v b ≤ v (a-z)) :
    controlled v (v b) (v (eval a P)) (taylor a P) := by
  conv => arg 4; rw [(IsAlgClosed.splits P).eq_prod_roots]
  conv => arg 3; rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [eval_mul,map_mul,taylor_mul]
  apply controlled.mul _ (controlled_product _ h)
  intro k
  rw [taylor_C,eval_C,coeff_C]
  cases k <;> simp

lemma derivative_radius [IsAlgClosed K] (hv : unramifiedIntegers v) (ha : eval a P = 0)
    (h : ∀ z ∈ P.derivative.roots, v b ≤ v (a-z)) :
    controlled v (v b) (v (eval a P.derivative) * v b) (taylor a P) := by
  intro k
  cases k with
  | zero => simp [taylor_coeff_zero,ha]
  | succ i =>
    have hh := root_bound h i
    rw [taylor_derivative,coeff_derivative,map_mul,hv,mul_one] at hh
    rw [pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh zero_le

theorem critical_radius [IsAlgClosed K] (hv : unramifiedIntegers v)
    (ha : eval a P = 0) (hd : eval a P.derivative ≠ 0) :
    ∃ b : K, (b = 0 ∨ eval b P.derivative = 0) ∧ v (a-b) ≤ v a ∧ v b ≤ v a ∧
      controlled v (v (a-b)) (v (eval a P.derivative) * v (a-b)) (taylor b P) := by
  classical
  let S := insert 0 P.derivative.roots.toFinset
  obtain ⟨b,hb,hb'⟩ := Finset.exists_min_image S (fun z => v (a-z)) ⟨0,Finset.mem_insert_self _ _⟩
  have hh : v (a-b) ≤ v a := by simpa using hb' 0 (Finset.mem_insert_self _ _)
  have he : v b ≤ v a := by
    have := (v.map_sub a (a-b)).trans (max_le le_rfl hh)
    simpa using this
  refine ⟨b,?_,hh,he,?_⟩
  · rcases Finset.mem_insert.mp hb with rfl|hu
    · exact Or.inl rfl
    have hn : P.derivative ≠ 0 := by intro hh; rw [hh,eval_zero] at hd; contradiction
    exact Or.inr ((mem_roots hn).mp (Multiset.mem_toFinset.mp hu))
  have hl := derivative_radius (b := a-b) hv ha (fun z hz =>
    hb' z (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr hz)))
  have ht := hl.shift (a := b-a) (integers_ground hv) ((v.map_sub_swap b a).le)
  rwa [taylor_taylor,sub_add_cancel] at ht

end Gromov.CurvedNonlinear.Characteristic.Simple
end
