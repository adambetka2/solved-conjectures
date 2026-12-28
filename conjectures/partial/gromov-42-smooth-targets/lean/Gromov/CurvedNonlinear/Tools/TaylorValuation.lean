module

public import Gromov.CurvedNonlinear.Tools.WordMaximum

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open IsLocalRing
open scoped Classical

variable {A K : Type} [CommRing A] [Algebra ℚ A] [Field K] [CharZero K] {m : ℕ}
    {D : Fin m → Derivation ℚ A A} {p : A →+* K} {V : ValuationSubring K} {t : K}

section
omit [CharZero K]

lemma score_bound {x : A} {c : V.ValueGroup} (h : ∀ l, V.valuation (scaled D p t x l) ≤ c) :
    score D p V t x ≤ c := by
  unfold score
  split
  · rename_i he
    obtain ⟨l,hl⟩ := he.choose_spec.2.2
    exact hl ▸ h l
  exact zero_le

lemma score_lower (hp : ∀ x, V.valuation (p x) ≤ 1) (ht : V.valuation t ≤ 1)
    {x : A} {k : ℕ} {l : List (Fin m)} (h : V.valuation t ^ k ≤ V.valuation (scaled D p t x l)) :
    V.valuation (scaled D p t x l) ≤ score D p V t x := by
  obtain ⟨_,hc⟩ := summit_exists hp ht (show visible D p V t x from ⟨l,k,h⟩)
  rw [score_at hc]
  exact hc.2.1 l

lemma score_le (D : Fin m → Derivation ℚ A A) (hp : ∀ x, V.valuation (p x) ≤ 1)
    (ht : V.valuation t ≤ 1) (x : A) : score D p V t x ≤ 1 := by
  exact score_bound fun l => (length_bound hp t x l).trans (pow_le_one₀ zero_le ht)

lemma score_eq_one (D : Fin m → Derivation ℚ A A) (hp : ∀ x, V.valuation (p x) ≤ 1)
    (ht : V.valuation t ≤ 1) {x : A} (h : V.valuation (p x) = 1) : score D p V t x = 1 := by
  have he : V.valuation (scaled D p t x []) = 1 := by simp [scaled,repeatD,h]
  exact le_antisymm (score_le D hp ht x) (he ▸ score_lower hp ht (k := 0)
    (l := []) (x := x) (D := D) (by rw [pow_zero,he]))

lemma score_add (D : Fin m → Derivation ℚ A A) (hp : ∀ x, V.valuation (p x) ≤ 1)
    (ht : V.valuation t ≤ 1) (x y : A) :
    score D p V t (x+y) ≤ max (score D p V t x) (score D p V t y) := by
  by_cases h : visible D p V t (x+y)
  · obtain ⟨c,hc⟩ := summit_exists hp ht h
    obtain ⟨l,hl⟩ := hc.2.2
    obtain ⟨k,hk⟩ := hc.1
    rw [score_at hc]
    have hm : V.valuation c ≤ max (V.valuation (scaled D p t x l))
        (V.valuation (scaled D p t y l)) := by
      rw [← hl,scaled,repeat_add,map_add,mul_add]
      exact V.valuation.map_add _ _
    rcases le_max_iff.mp hm with hx|hy
    · exact le_max_of_le_left (hx.trans (score_lower hp ht (hk.trans hx)))
    exact le_max_of_le_right (hy.trans (score_lower hp ht (hk.trans hy)))
  rw [score_off h]
  exact zero_le

lemma score_diff (D : Fin m → Derivation ℚ A A) (hp : ∀ x, V.valuation (p x) ≤ 1)
    (ht : V.valuation t ≤ 1) (i : Fin m) (x : A) :
    V.valuation t * score D p V t (D i x) ≤ score D p V t x := by
  by_cases h : visible D p V t (D i x)
  · obtain ⟨c,hc⟩ := summit_exists hp ht h
    obtain ⟨l,hl⟩ := hc.2.2
    obtain ⟨k,hk⟩ := hc.1
    have he : V.valuation (scaled D p t x (i::l)) = V.valuation t * V.valuation c := by
      rw [← hl,scaled,List.length_cons,pow_succ',repeatD,mul_assoc,map_mul,scaled]
    rw [score_at hc,← he]
    apply score_lower hp ht (k := k+1)
    rw [pow_succ',he]
    exact mul_le_mul_of_nonneg_left hk zero_le
  rw [score_off h,mul_zero]
  exact zero_le
end

def weighted (D : Fin m → Derivation ℚ A A) (hp : ∀ x, V.valuation (p x) ≤ 1)
    (ht : V.valuation t ≤ 1) (ht' : 0 < V.valuation t) : Valuation A V.ValueGroup where
  toFun := score D p V t
  map_zero' := by
    refine le_antisymm (score_bound fun l => ?_) zero_le
    simp only [scaled]
    have hz : repeatD D l 0 = 0 := by
      induction l with
      | nil => rfl
      | cons i l ih => rw [repeatD,map_zero,ih]
    simp [hz]
  map_one' := score_eq_one D hp ht (by simp)
  map_mul' := score_mul hp ht ht'
  map_add_le_max' := score_add D hp ht

def minimalCenter (D : Fin m → Derivation ℚ A A) (Q P : Ideal A) (f : A) :=
  Minimal (fun J => J.IsPrime ∧ Stable D J ∧ Q ≤ J ∧ f ∈ J) P

variable {Q P : Ideal A} {f : A}
lemma weighted_stable (D : Fin m → Derivation ℚ A A) (hp : ∀ x, V.valuation (p x) ≤ 1)
    (ht : V.valuation t ≤ 1) (ht' : 0 < V.valuation t) :
    Stable D (weighted D hp ht ht').supp := by
  intro i x hx
  change score D p V t (D i x) = 0
  change score D p V t x = 0 at hx
  have hh := score_diff D hp ht i x
  rw [hx] at hh
  exact (mul_eq_zero.mp (le_antisymm hh zero_le)).resolve_left ht'.ne'

lemma weighted_ker (hp : ∀ x, V.valuation (p x) ≤ 1) (ht : V.valuation t ≤ 1)
    (ht' : 0 < V.valuation t) (h : Stable D (RingHom.ker p)) :
    RingHom.ker p ≤ (weighted D hp ht ht').supp := by
  intro x hx
  apply (weighted D hp ht ht').mem_supp_iff x |>.mpr
  apply le_antisymm _ zero_le
  apply score_bound
  intro l
  have hh : p (repeatD D l x) = 0 := into_core le_rfl h hx l
  simp [scaled,hh]

lemma weighted_sub (D : Fin m → Derivation ℚ A A) (hp : ∀ x, V.valuation (p x) ≤ 1)
    (ht : V.valuation t ≤ 1) (ht' : 0 < V.valuation t)
    (he : ∀ x, x ∈ P ↔ V.valuation (p x) < 1) : (weighted D hp ht ht').supp ≤ P := by
  intro x hx
  rw [he]
  by_contra hn
  change score D p V t x = 0 at hx
  rw [score_eq_one D hp ht (le_antisymm (hp _) (not_lt.mp hn))] at hx
  exact one_ne_zero hx

lemma weighted_survives (hp : ∀ x, V.valuation (p x) ≤ 1) (ht : V.valuation t ≤ 1)
    (ht' : 0 < V.valuation t) (he : ∀ x, x ∈ P ↔ V.valuation (p x) < 1)
    (h : Stable D (RingHom.ker p)) (hm : minimalCenter D (RingHom.ker p) P f)
    {g : A} (hg : g ∈ P) {k : ℕ} (hk : V.valuation t ^ k ≤ V.valuation (p g)) :
    weighted D hp ht ht' f ≠ 0 := by
  intro hz
  have hw' : P ≤ (weighted D hp ht ht').supp := hm.2
    ⟨inferInstance,weighted_stable D hp ht ht',weighted_ker hp ht ht' h,hz⟩
      (weighted_sub D hp ht ht' he)
  have hg' := hw' hg
  change score D p V t g = 0 at hg'
  have hu : V.valuation t ^ k ≤ V.valuation (scaled D p t g []) := by simpa [scaled,repeatD]
  have hw := hu.trans (score_lower hp ht hu)
  rw [hg'] at hw
  exact (pow_pos ht' k).not_ge hw

end Gromov.CurvedNonlinear.Characteristic.Simple
end
