module

public import CliffordTorus.JetPrime

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus

open Polynomial Finset

variable {K : Type} [Field K] [CharZero K]

private theorem highest (p : ℚ[X]) (hp : p ≠ 0) (t : K) :
    aeval t (derivative^[p.natDegree] p) ≠ 0 := by
  have hn : (derivative^[p.natDegree] p).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative p _).trans (by omega))
  rw [eq_C_of_natDegree_eq_zero hn, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, aeval_C]
  apply (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (leadingCoeff_ne_zero.mpr hp)

theorem independent_values {ι : Type} [Fintype ι] (u : ι → ℚ[X])
    (hu : ∀ i, u i ≠ 0) (hd : Function.Injective fun i => (u i).natDegree)
    (δ : Derivation ℚ K K) {t : K} (ht : δ t ≠ 0)
    (w : ι → K) (hw : ∀ i, δ (w i) = 0)
    (hz : ∑ i, w i * aeval t (u i) = 0) : ∀ i, w i = 0 := by
  classical
  have ha (n : ℕ) : ∑ i, w i * aeval t (derivative^[n] (u i)) = 0 := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      have h := congrArg δ ih
      simp only [map_sum, Derivation.leibniz, Derivation.map_aeval, hw, smul_eq_mul,
        mul_zero, add_zero, map_zero, ← mul_assoc, ← sum_mul] at h
      simpa only [Function.iterate_succ_apply'] using (mul_eq_zero.mp h).resolve_right ht
  intro i
  by_contra hi
  let s := univ.filter (fun a => w a ≠ 0)
  obtain ⟨j,hj,hmax⟩ := exists_max_image s (fun a => (u a).natDegree)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have h := ha (u j).natDegree
  rw [sum_eq_single j] at h
  · exact mul_ne_zero (mem_filter.mp hj).2 (highest _ (hu j) _) h
  · intro l _ hl
    by_cases hw' : w l = 0
    · rw [hw', zero_mul]
    have hlt : (u l).natDegree < (u j).natDegree :=
      lt_of_le_of_ne (hmax _ (mem_filter.mpr ⟨mem_univ _,hw'⟩)) (mt (@hd l j) hl)
    rw [iterate_derivative_eq_zero hlt, map_zero, mul_zero]
  · simp

abbrev Axis := Fin 3
abbrev Coefficients := Axis × Bool → ℚ[X]

def tangent {A : Type} [CommRing A] [Algebra ℚ A] (u : Coefficients) (t : A)
    (s c : Axis → A) (i : Axis) : A :=
  c i * aeval t (u (i,true)) - s i * aeval t (u (i,false))

structure MovingDirection (u : Coefficients) (t D : K) (s c ξ : Axis → K) : Prop where
  degrees : Function.Injective fun i => (u i).natDegree
  nonzero : ∀ i, u i ≠ 0
  regular : D ≠ 0
  unit : ∀ i, aeval t (u (i,false)) ≠ 0
  circle : ∀ i, s i ^ 2 + c i ^ 2 = 1
  horizontal : ∀ i, ξ i = 0 → ∃ δ : Derivation ℚ K K,
    (∀ j, δ (ξ j) = 0) ∧ D * δ t = -tangent u t s c i ∧
    (∀ j, δ (s j) = if j = i then c j else 0) ∧
    (∀ j, δ (c j) = if j = i then -s j else 0)

namespace MovingDirection

variable {u : Coefficients} {t D : K} {s c ξ : Axis → K}

theorem transverse (h : MovingDirection u t D s c ξ) {i : Axis} (hi : ξ i = 0) :
    tangent u t s c i ≠ 0 := by
  intro hz
  obtain ⟨δ,_,he,hs,hc⟩ := h.horizontal i hi
  rw [hz, neg_zero] at he
  have ht := (mul_eq_zero.mp he).resolve_left h.regular
  have hx := congrArg δ hz
  simp only [tangent, map_sub, Derivation.leibniz, Derivation.map_aeval, ht, hc, hs,
    ite_true, smul_eq_mul, mul_zero, zero_add, map_zero] at hx
  unfold tangent at hz
  apply h.unit i
  linear_combination -s i * hz - c i * hx - aeval t (u (i,false)) * h.circle i

theorem separate (h : MovingDirection u t D s c ξ) {i j k : Axis}
    (hi : ξ i ≠ 0) (hk : ξ k = 0) (hij : i ≠ j) (hjk : j ≠ k) :
    ξ i * tangent u t s c j - ξ j * tangent u t s c i ≠ 0 := by
  intro hz
  obtain ⟨δ,hξ,he,hs,hc⟩ := h.horizontal k hk
  have ht : δ t ≠ 0 := by
    intro ht
    rw [ht, mul_zero] at he
    exact h.transverse hk (neg_eq_zero.mp he.symm)
  have hik : i ≠ k := fun heq => hi (heq ▸ hk)
  let w (a : Axis) := (if a = j then ξ i else 0) - (if a = i then ξ j else 0)
  have hw (a : Axis) : δ (w a) = 0 := by unfold w; split_ifs <;> simp [hξ]
  have hwk : w k = 0 := by simp [w, hjk.symm, hik.symm]
  let r (a : Axis × Bool) := w a.1 * (if a.2 then c a.1 else -s a.1)
  have hr (a : Axis × Bool) : δ (r a) = 0 := by
    rcases a with ⟨a,b⟩
    by_cases ha : a = k
    · simp [r, ha, hwk]
    cases b <;> simp [r, Derivation.leibniz, hw, hc, hs, ha]
  have hv : ∑ a, r a * aeval t (u a) = 0 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ a, w a * tangent u t s c a := by
        refine sum_congr rfl fun a _ => ?_
        simp [r, tangent]
        ring
      _ = 0 := by simpa [w, sub_mul, ite_mul, sum_sub_distrib] using hz
  have hzero := independent_values u h.nonzero h.degrees δ ht r hr hv
  have hc' := hzero (j,true)
  have hs' := hzero (j,false)
  simp [r,w,hij.symm,hi] at hc' hs'
  have hone := h.circle j
  simp [hc',hs'] at hone

end MovingDirection

structure Separated (v ξ : Axis → K) : Prop where
  transverse : ∀ {i}, ξ i = 0 → v i ≠ 0
  separate : ∀ {i j k}, ξ i ≠ 0 → ξ k = 0 → i ≠ j → j ≠ k →
    ξ i * v j - ξ j * v i ≠ 0

theorem MovingDirection.separated {u : Coefficients} {t D : K} {s c ξ : Axis → K}
    (h : MovingDirection u t D s c ξ) : Separated (tangent u t s c) ξ :=
  ⟨fun hi => h.transverse hi, fun hi hk hij hjk => h.separate hi hk hij hjk⟩

namespace Separated

variable {v ξ : Axis → K}

omit [CharZero K] in
private theorem one_zero (h : Separated v ξ) {i j k : Axis}
    (hi : ξ i ≠ 0) (hk : ξ k = 0) (hij : i ≠ j) (hjk : j ≠ k)
    {x y z : K} (hx : x ≠ 0) (hxy : ξ i * y + ξ j * x = 0)
    (hxz : ξ i * z + ξ k * x = 0)
    (hn : x * v j * v k +
      y * v i * v k +
      z * v i * v j = 0) : False := by
  rw [hk, zero_mul, add_zero] at hxz
  have hz := (mul_eq_zero.mp hxz).resolve_left hi
  rw [hz] at hn
  apply mul_ne_zero (mul_ne_zero hx (h.transverse hk)) (h.separate hi hk hij hjk)
  linear_combination ξ i * hn - v i * v k * hxy

theorem no_symbol (h : Separated v ξ) (hξ : ξ ≠ 0)
    (e : Axis → K)
    (hrow : ∀ i j, i ≠ j → ξ i * e j + ξ j * e i = 0)
    (hn : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      e i * v j * v k +
      e j * v i * v k +
      e k * v i * v j = 0) : e = 0 := by
  funext i
  change e i = 0
  by_contra he
  have hi : ξ i ≠ 0 := by
    intro hi
    apply hξ
    funext j
    by_cases hj : i = j
    · exact hj ▸ hi
    have hh := hrow i j hj
    rw [hi, zero_mul, zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_right he
  have other : ∀ a : Axis, ∃ b c : Axis, a ≠ b ∧ b ≠ c ∧ a ≠ c := by decide
  obtain ⟨j,k,hij,hjk,hik⟩ := other i
  have hz : (2 : K) * e i * (ξ j * ξ k) = 0 := by
    linear_combination ξ k * hrow i j hij + ξ j * hrow i k hik - ξ i * hrow j k hjk
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero he)) with hj|hk
  · exact h.one_zero hi hj hik hjk.symm he (hrow i k hik) (hrow i j hij)
      (hn i k j hik hjk.symm hij)
  · exact h.one_zero hi hk hij hjk he (hrow i j hij) (hrow i k hik)
      (hn i j k hij hjk hik)

end Separated
end CliffordTorus
end
