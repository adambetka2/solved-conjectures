module

public import Gromov.CurvedNonlinear.Tools.SimpleSystem

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open scoped Classical

variable {K : Type} [Field K] [IsAlgClosed K] (V : ValuationSubring K)

def allowed (e : ℕ) (c t : K) := V.valuation (t^e * c) ≤ 1

lemma one_threshold {e : ℕ} (he : 0 < e) (c : K) :
    ∃ z : K, z ≠ 0 ∧ (V.valuation z = 1 ∨ V.valuation (z^e*c) = 1) ∧
      ∀ t : K, V.valuation t ≤ 1 → (allowed V e c t ↔ V.valuation t ≤ V.valuation z) := by
  by_cases hc : c = 0
  · exact ⟨1,one_ne_zero,Or.inl (map_one _),fun t ht => by simp [allowed,hc,ht]⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ he
  have hh : V.valuation (z^e*c) = 1 := by rw [hz,inv_mul_cancel₀ hc,map_one]
  refine ⟨z,fun h => ?_,Or.inr hh,fun t _ => ?_⟩
  · rw [h,zero_pow he.ne',zero_mul,map_zero] at hh
    exact zero_ne_one hh
  unfold allowed
  rw [← hh,map_mul,map_mul,map_pow,map_pow,
    mul_le_mul_iff_left₀ (V.valuation.pos_iff.mpr hc),pow_le_pow_iff_left₀ zero_le zero_le he.ne']

lemma joint_threshold {ι : Type} [Fintype ι] (e : ι → ℕ) (he : ∀ i, 0 < e i) (c : ι → K) :
    ∃ t : K, t ≠ 0 ∧ V.valuation t ≤ 1 ∧ (∀ i, allowed V (e i) (c i) t) ∧
      (∀ a, V.valuation a ≤ 1 → (∀ i, allowed V (e i) (c i) a) →
        V.valuation a ≤ V.valuation t) ∧
      (V.valuation t < 1 → ∃ i, V.valuation (t^e i*c i) = 1) := by
  choose z hz hu ha using fun i => one_threshold V (he i) (c i)
  let r : Option ι → K := fun o => o.elim 1 z
  obtain ⟨u,_,h⟩ := Finset.exists_min_image Finset.univ
    (fun u => V.valuation (r u)) Finset.univ_nonempty
  have ht : V.valuation (r u) ≤ 1 :=
    (h none (Finset.mem_univ _)).trans_eq (map_one _)
  refine ⟨r u,?_,ht,fun i => (ha i _ ht).mpr (h (some i) (Finset.mem_univ _)),?_,?_⟩
  · cases u with
    | none => exact one_ne_zero
    | some i => exact hz i
  · intro a ha' hl
    cases u with
    | none => exact ha'.trans_eq (map_one _).symm
    | some i => exact (ha i _ ha').mp (hl i)
  intro hl
  cases u with
  | none => exact False.elim (hl.ne (map_one _))
  | some i => exact ⟨i,(hu i).resolve_left hl.ne⟩

theorem largest_threshold {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β]
    (e : β → ι → ℕ) (he : ∀ b i, 0 < e b i) (c : β → ι → K) :
    ∃ (t : K) (b : β), t ≠ 0 ∧ V.valuation t ≤ 1 ∧ (∀ i, allowed V (e b i) (c b i) t) ∧
      ∀ a, (∀ i, allowed V (e a i) (c a i) t) → V.valuation t < 1 →
        ∃ i, V.valuation (t^e a i*c a i) = 1 := by
  choose z hz hl hu hm ha using fun b => joint_threshold V (e b) (he b) (c b)
  obtain ⟨b,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun b => V.valuation (z b)) Finset.univ_nonempty
  refine ⟨z b,b,hz b,hl b,hu b,fun a hh ht => ?_⟩
  have heq := le_antisymm (hm a _ (hl b) hh) (h a (Finset.mem_univ _))
  obtain ⟨i,hi⟩ := ha a (heq ▸ ht)
  refine ⟨i,?_⟩
  rw [map_mul,map_pow,heq,← map_pow,← map_mul]
  exact hi

end Gromov.CurvedNonlinear.Characteristic.Simple
end
