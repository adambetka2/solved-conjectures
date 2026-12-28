module

public import Gromov.CurvedNonlinear.Tools.TaylorWeight
public import Mathlib.Data.Set.Finite.List

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open IsLocalRing
open scoped Classical

variable {A K : Type} [CommRing A] [Algebra ℚ A] [Field K] [CharZero K] {m : ℕ}
    (D : Fin m → Derivation ℚ A A) (p : A →+* K) (V : ValuationSubring K) (t : K)

def visible (x : A) :=
  ∃ (l : List (Fin m)) (k : ℕ), V.valuation t ^ k ≤ V.valuation (scaled D p t x l)

def summit (x : A) (c : K) :=
  (∃ k : ℕ, V.valuation t ^ k ≤ V.valuation c) ∧
  (∀ l, V.valuation (scaled D p t x l) ≤ V.valuation c) ∧
  ∃ l, V.valuation (scaled D p t x l) = V.valuation c

variable {D p V t}
omit [CharZero K] in
lemma length_bound (hp : ∀ x, V.valuation (p x) ≤ 1) (t : K) (x : A) (l : List (Fin m)) :
    V.valuation (scaled D p t x l) ≤ V.valuation t ^ l.length := by
  rw [scaled,map_mul,map_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp (repeatD D l x)) (zero_le : 0 ≤ V.valuation t ^ l.length)

omit [CharZero K] in
lemma summit_exists (hp : ∀ x, V.valuation (p x) ≤ 1) (ht : V.valuation t ≤ 1)
    {x : A} (h : visible D p V t x) : ∃ c, summit D p V t x c := by
  obtain ⟨l,k,hl⟩ := h
  let S := (List.finite_length_le (Fin m) (max k l.length)).toFinset
  have hs : l ∈ S := by simp [S]
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image S (fun z => V.valuation (scaled D p t x z)) ⟨l,hs⟩
  have hv := hl.trans (hu l hs)
  refine ⟨_,⟨k,hv⟩,fun z => ?_,u,rfl⟩
  by_cases hh : z.length ≤ max k l.length
  · exact hu z (by simpa only [S,Set.Finite.mem_toFinset,Set.mem_ofPred] using hh)
  apply le_trans (length_bound hp t x z)
  exact (pow_le_pow_of_le_one zero_le ht (by omega : k ≤ z.length)).trans hv

omit [CharZero K] in
lemma summit_init {x : A} {c : K} (hc : 0 < V.valuation c) :
    initial D p V t x c⁻¹ ↔
      (∀ l, V.valuation (scaled D p t x l) ≤ V.valuation c) ∧
        ∃ l, V.valuation (scaled D p t x l) = V.valuation c := by
  simp only [initial,map_mul,map_inv₀,inv_mul_le_one₀ hc]
  apply and_congr_right
  intro _
  apply exists_congr
  intro l
  rw [← mul_left_cancel_iff_of_pos hc,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul,mul_one]

lemma summit_mul (hp : ∀ x, V.valuation (p x) ≤ 1) (ht : V.valuation t ≤ 1)
    (ht' : 0 < V.valuation t) {c d : K} {x y : A}
    (hx : summit D p V t x c) (hy : summit D p V t y d) :
    summit D p V t (x*y) (c*d) := by
  obtain ⟨i,hi⟩ := hx.1
  obtain ⟨j,hj⟩ := hy.1
  have hc := (pow_pos ht' i).trans_le hi
  have hd := (pow_pos ht' j).trans_le hj
  have hh : V.valuation t ^ (i+j) ≤ V.valuation (c*d) := by
    rw [pow_add,map_mul]
    exact mul_le_mul hi hj zero_le zero_le
  refine ⟨⟨_,hh⟩,(summit_init ((pow_pos ht' _).trans_le hh)).mp ?_⟩
  rw [mul_inv]
  exact initial_mul hp ht ((summit_init hc).mpr hx.2) ((summit_init hd).mpr hy.2)

omit [CharZero K] in
lemma inactive_iff (ht : V.valuation t ≤ 1)
    (ht' : 0 < V.valuation t) (x : A) :
    ¬visible D p V t x ↔ ∀ (l : List (Fin m)) (k : ℕ),
      V.valuation (p (repeatD D l x)) < V.valuation t ^ k := by
  simp only [visible,not_exists,not_le,scaled,map_mul,map_pow]
  constructor
  · intro h l k
    have hh := h l (l.length + k)
    rw [pow_add] at hh
    exact (mul_lt_mul_iff_right₀ (pow_pos ht' _)).mp hh
  intro h l k
  apply lt_of_le_of_lt _ (h l k)
  simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (n := l.length) zero_le ht)
    (zero_le : 0 ≤ V.valuation (p (repeatD D l x)))

omit [CharZero K] in
lemma inactive_mul (hp : ∀ x, V.valuation (p x) ≤ 1) (ht : V.valuation t ≤ 1)
    (ht' : 0 < V.valuation t) {x : A} (h : ¬visible D p V t x) (y : A) :
    ¬visible D p V t (x*y) := by
  rw [inactive_iff ht ht'] at h ⊢
  intro l
  induction l generalizing x y with
  | nil =>
    intro k
    simp only [repeatD,map_mul]
    apply lt_of_le_of_lt _ (h [] k)
    simpa [repeatD] using mul_le_mul_of_nonneg_left (hp y) (zero_le : 0 ≤ V.valuation (p x))
  | cons i l ih =>
    intro k
    rw [repeatD,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,repeat_add,map_add]
    apply lt_of_le_of_lt (V.valuation.map_add _ _)
    exact max_lt (ih h (D i y) k) (ih (x := D i x) (fun u => h (i::u)) y k)

def score (D : Fin m → Derivation ℚ A A) (p : A →+* K) (V : ValuationSubring K) (t : K) (x : A) :
    V.ValueGroup := if h : ∃ c, summit D p V t x c then V.valuation h.choose else 0

omit [CharZero K] in
lemma score_at {x : A} {c : K} (h : summit D p V t x c) :
    score D p V t x = V.valuation c := by
  have he : ∃ z, summit D p V t x z := ⟨_,h⟩
  rw [score,dite_eq_left he]
  obtain ⟨l,hl⟩ := h.2.2
  obtain ⟨u,hu⟩ := he.choose_spec.2.2
  exact le_antisymm (hu ▸ h.2.1 u) (hl ▸ he.choose_spec.2.1 l)

omit [CharZero K] in
lemma score_off {x : A} (h : ¬visible D p V t x) : score D p V t x = 0 := by
  apply dite_eq_right
  rintro ⟨c,⟨k,hk⟩,_,l,hl⟩
  exact h ⟨l,k,hl.symm ▸ hk⟩

lemma score_mul (hp : ∀ x, V.valuation (p x) ≤ 1) (ht : V.valuation t ≤ 1)
    (ht' : 0 < V.valuation t) (x y : A) :
    score D p V t (x*y) = score D p V t x * score D p V t y := by
  by_cases h : visible D p V t x
  · by_cases g : visible D p V t y
    · obtain ⟨c,hc⟩ := summit_exists hp ht h
      obtain ⟨d,hd⟩ := summit_exists hp ht g
      rw [score_at (summit_mul hp ht ht' hc hd),score_at hc,score_at hd,map_mul]
    rw [mul_comm x,score_off (inactive_mul hp ht ht' g x),score_off g,mul_zero]
  rw [score_off (inactive_mul hp ht ht' h y),score_off h,zero_mul]

end Gromov.CurvedNonlinear.Characteristic.Simple
end
