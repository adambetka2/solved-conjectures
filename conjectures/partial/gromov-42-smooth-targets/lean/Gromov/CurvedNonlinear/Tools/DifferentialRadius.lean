module

public import Gromov.CurvedNonlinear.Tools.TaylorValuation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open IsLocalRing
open scoped Classical

variable {A K : Type} [CommRing A] [Algebra ℚ A] [Field K] [CharZero K] {m : ℕ}
    {D : Fin m → Derivation ℚ A A} {p : A →+* K} {V : ValuationSubring K}
    {P Q : Ideal A} {f : A}

omit [CharZero K] in
lemma radius_choice [IsAlgClosed K] (he : ∀ x, x ∈ P ↔ V.valuation (p x) < 1)
    (hs : Stable D P) (hf : f ∈ P) (hz : p f ≠ 0) (k : ℕ) :
    ∃ (t : K) (g : A), 0 < V.valuation t ∧ V.valuation t < 1 ∧ g ∈ P ∧
      V.valuation t ^ (k+1) = V.valuation (p g) ∧
      ∀ l, l.length ≤ k → V.valuation (p (repeatD D l f)) ≤ V.valuation t ^ (k+1) := by
  let S := (List.finite_length_le (Fin m) k).toFinset
  have hn : [] ∈ S := by simp [S]
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image S (fun u => V.valuation (p (repeatD D u f))) ⟨_,hn⟩
  let g := repeatD D l f
  have hg : g ∈ P := into_core le_rfl hs hf l
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (p g) (Nat.succ_pos k)
  have heq : V.valuation t ^ (k+1) = V.valuation (p g) := by rw [← map_pow,ht]
  have hp : 0 < V.valuation (p g) := ((V.valuation.pos_iff).mpr hz).trans_le (hl _ hn)
  have ht' : 0 < V.valuation t := by
    by_contra! h
    rw [← heq,le_antisymm h zero_le,zero_pow (by omega)] at hp
    exact lt_irrefl _ hp
  refine ⟨t,g,ht',?_,hg,heq,fun u hu => ?_⟩
  · rw [← pow_lt_one_iff_of_nonneg zero_le (Nat.succ_ne_zero k),heq]
    exact (he _).mp hg
  rw [heq]
  exact hl _ (by simpa only [S,Set.Finite.mem_toFinset,Set.mem_ofPred] using hu)

structure Radius {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (D : Fin m → Derivation ℚ A A) (Q P : Ideal A) (f : A) (k : ℕ)
    (v : Valuation A Γ) (r : Γ) : Prop where
  positive : 0 < r
  small : r < 1
  bounded : ∀ x, v x ≤ 1
  external : ∀ x, x ∉ P → v x = 1
  vanishes : Q ≤ v.supp
  survives : v f ≠ 0
  control : v f ≤ r ^ (k+1)
  derivative : ∀ i x, r * v (D i x) ≤ v x

theorem finite_radius [IsAlgClosed K] (hp : ∀ x, V.valuation (p x) ≤ 1)
    (he : ∀ x, x ∈ P ↔ V.valuation (p x) < 1)
    (h : Stable D (RingHom.ker p)) (hm : minimalCenter D (RingHom.ker p) P f)
    (hz : p f ≠ 0) (k : ℕ) :
    ∃ (v : Valuation A V.ValueGroup) (r : V.ValueGroup), Radius D (RingHom.ker p) P f k v r := by
  obtain ⟨t,g,ht',ht,hg,heq,hl⟩ := radius_choice he hm.1.2.1 hm.1.2.2.2 hz k
  refine ⟨weighted D hp ht.le ht',V.valuation t,ht',ht,score_le D hp ht.le,
    fun x hx => score_eq_one D hp ht.le (le_antisymm (hp x) (not_lt.mp (mt (he x).mpr hx))),
    weighted_ker hp ht.le ht' h,weighted_survives hp ht.le ht' he h hm hg heq.le,?_,
    score_diff D hp ht.le⟩
  apply score_bound
  intro l
  by_cases hh : l.length ≤ k
  · rw [scaled,map_mul,map_pow]
    simpa only [one_mul] using mul_le_mul (pow_le_one₀ (n := l.length) zero_le ht.le)
      (hl l hh) zero_le zero_le
  exact (length_bound hp t f l).trans (pow_le_pow_of_le_one zero_le ht.le (by omega))

theorem radius_family (hQ : Q.IsPrime) (h : Stable D Q)
    (hm : minimalCenter D Q P f) (hf : f ∉ Q) :
    ∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ)
      (v : ℕ → Valuation A Γ) (r : ℕ → Γ), ∀ k, Radius D Q P f k (v k) (r k) := by
  obtain ⟨L,hL,p,rfl,_⟩ := fraction_at Q hQ
  let K := AlgebraicClosure L
  let j := algebraMap L K
  let u := j.comp p
  have he : RingHom.ker u = RingHom.ker p := by
    ext x
    rw [RingHom.mem_ker,RingHom.mem_ker]
    exact map_eq_zero_iff j j.injective
  rw [← he] at h hm hf ⊢
  let _ : CharZero K := (RingHom.charZero_iff
    (u.comp (algebraMap ℚ A)).injective).mp inferInstance
  obtain ⟨V,a,ha,hr⟩ := dominate hm.1.1 hm.1.2.2.1 u rfl
  have hx (x : A) : (a x : K) = u x := DFunLike.congr_fun ha _
  have hp (x : A) : V.valuation (u x) ≤ 1 := by rw [← hx]; exact V.valuation_le_one _
  have he' (x : A) : x ∈ P ↔ V.valuation (u x) < 1 := by
    rw [← hr,RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff,V.valuation_lt_one_iff,hx]
  choose v r hv using finite_radius hp he' h hm hf
  exact ⟨_,inferInstance,v,r,hv⟩

end Gromov.CurvedNonlinear.Characteristic.Simple
end
