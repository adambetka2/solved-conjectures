module

public import Gromov.CurvedNonlinear.Tools.OrderedWeight
public import Gromov.CurvedNonlinear.Tools.TaylorDenominator
public import Gromov.CurvedNonlinear.Tools.WeightedSeries

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open MvPowerSeries
open scoped Classical

variable {ι R F : Type} [Fintype ι] [LinearOrder ι] [CommRing R] [Algebra ℚ R]
    [Field F] [CharZero F] {p : R →+* F} {D : ι → Derivation ℚ R R}
    {Q G : Ideal R} {h : R} {m : ℕ}

def begins (f : MvPowerSeries ι F) (a : ι →₀ ℕ) :=
  coeff a f ≠ 0 ∧ ∀ n : ι →₀ ℕ, toDegLex n < toDegLex a → coeff n f = 0

def starts (I : Ideal (MvPowerSeries ι F)) := {a | ∃ f ∈ I, begins f a}

omit [CharZero F] in
lemma begins_some {f : MvPowerSeries ι F} (h : f ≠ 0) : ∃ a, begins f a := by
  let S := {n : DegLex (ι →₀ ℕ) | coeff (ofDegLex n) f ≠ 0}
  have hh : S.Nonempty := by
    by_contra he
    apply h
    ext n
    rw [map_zero]
    exact Classical.byContradiction fun hz => he ⟨toDegLex n,hz⟩
  let a := wellFounded_lt.min S hh
  refine ⟨ofDegLex a,wellFounded_lt.min_mem S hh,?_⟩
  intro n hn
  by_contra hz
  exact wellFounded_lt.not_lt_min S (show toDegLex n ∈ S from hz) hn

local instance (priority := high) orderDecide (α : Type) : DecidableEq α := Classical.typeDecidableEq α

lemma begins_lift (hd : Commutes D) (hf : Slice.Fractions p)
    {a : ι →₀ ℕ} (ha : a ∈ starts (Q.map (Slice.taylor hd p))) :
    ∃ B ∈ symbolicIdeal D Q, begins (MvPowerSeries.map p B) a := by
  obtain ⟨f,hf',he⟩ := ha
  obtain ⟨d,B,hp,hB,h⟩ := shadow_relation hd hf hf' (a.degree+1)
  refine ⟨B,hB,?_,?_⟩
  · rw [← h a (Nat.lt_succ_self _),coeff_C_mul]
    exact mul_ne_zero hp he.1
  intro n hn
  have hh : n.degree < a.degree + 1 := Nat.lt_succ_of_le (Finsupp.DegLex.monotone_degree hn.le)
  rw [← h n hh,coeff_C_mul,he.2 n hn,mul_zero]

lemma initial_family (hd : Commutes D) (hf : Slice.Fractions p)
    (Q : Ideal R) (hl : RingHom.ker p < G) :
    ∃ (J : Type) (_ : Fintype J) (a : J → (ι →₀ ℕ)) (w : (ι →₀ ℕ) →+ ℕ) (c : R)
      (k : ℕ) (g B : J → MvPowerSeries ι R) (d : J → R),
      (∀ f ∈ Q.map (Slice.taylor hd p), f ≠ 0 → ∃ n, covered a n ∧ coeff n f ≠ 0) ∧
      (∀ n, n ≠ 0 → 0 < w n) ∧ c ∈ G ∧ p c ≠ 0 ∧ (∀ i, B i ∈ symbolicIdeal D Q) ∧
      (∀ i, leading w (a i) (g i)) ∧ ∀ i,
        C (p c)^k * undoWeight p w c (g i) = C (p (d i)) * MvPowerSeries.map p (B i) := by
  let I := Q.map (Slice.taylor hd p)
  obtain ⟨L,hL,hL'⟩ := finite_below (starts I)
  obtain ⟨w,hw,hw'⟩ := finite_weight L
  choose B hB hb using fun i : ↥L => begins_lift hd hf (Q := Q) (hL i i.property)
  obtain ⟨e,he,he'⟩ := exists_mem_notMem_of_lt hl
  let a (i : ↥L) := i.val
  let b (i : ↥L) := coeff (a i) (B i)
  let c := e * ∏ i, b i
  have hc : p c ≠ 0 := by
    rw [show c = _ from rfl,map_mul,map_prod]
    refine mul_ne_zero he' (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    exact (hb i).1
  let k := L.sup w + 1
  have hh (i : ↥L) : ∀ n, n ≠ a i → p (coeff n (B i)) ≠ 0 → w (a i) < w n := by
    intro n hn hn'
    apply hw' _ i.property
    apply lt_of_le_of_ne
    · exact le_of_not_gt fun h => hn' ((hb i).2 n h)
    exact mt toDegLex_inj.mp (Ne.symm hn)
  have heq (i : ↥L) : b i ∣ c := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) _
  choose g d hg he'' using fun i => normalize_weight (B i) (hh i) hc (heq i) k
    (Nat.lt_succ_of_le (Finset.le_sup i.property))
  refine ⟨↥L,inferInstance,a,w,c,k,g,B,d,?_,hw,Ideal.mul_mem_right _ _ he,hc,hB,hg,he''⟩
  intro f hf' hn
  obtain ⟨n,hf''⟩ := begins_some hn
  obtain ⟨b,hb,hb'⟩ := hL' n ⟨f,hf',hf''⟩
  exact ⟨n,⟨⟨b,hb⟩,hb'⟩,hf''.1⟩

end Gromov.CurvedNonlinear.Characteristic.Simple
end
