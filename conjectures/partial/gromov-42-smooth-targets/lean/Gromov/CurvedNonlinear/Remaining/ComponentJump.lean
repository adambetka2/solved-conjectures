module

public import Gromov.CurvedNonlinear.Remaining.NormalNilpotent

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {P Q : Ideal (Pol n q)}

open Coisotropic

def jump (P Q : Ideal (Pol n q)) (k j : ℕ) :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K) (ξ : Fin n → K)
      (ν : Type) (_ : Fintype ν) (A : Adapter p ν),
    RingHom.ker p = P ∧ ann n q ≤ RingHom.ker (eval₂Hom p ξ) ∧
    Surviving A ξ (Slice.cone (horizontal q) Q) n ∧ nullity (A.B ξ) = k ∧
    ∃ (L : Type) (_ : Field L) (φ : Symb n q →+* L),
      RingHom.ker φ = Slice.cone (horizontal q) Q ∧ nullity (A.bundle.map φ) = j

theorem jump_over (hn : 0 < n) (hq : slots n < q)
    (h : Minimal bad P) (hs : ¬Persistent n q)
    (hQ : Q ∈ (I n q).minimalPrimes) (hl : Q ≤ P) :
    ∃ k j, 0 < j ∧ j < k ∧ k * (q - slots n + k) ≤ n ∧ jump P Q k j := by
  obtain ⟨hp,_,ht⟩ := h.1
  have hb := no_test_bound P ht
  have hu := Extension.size hn hq
  have hns : ¬Stable (horizontal q) Q :=
    fun ht => hs (Coisotropic.persistent hn hq hu hp hb ⟨Q,hQ,hl,ht⟩)
  unfold Stable at hns
  push Not at hns
  obtain ⟨i,f,hf,hi⟩ := hns
  have hd := specialize hp hQ.1.1 hl hf hi
  obtain ⟨E,hE,_,r,z,η,K,hK,_,π,rfl,hx,hz,hv⟩ :=
    Slice.pierce commute hQ.1.1 hd (Slice.proper hn hq hu ht hQ)
  let p := Slice.position π r z η
  let ξ := Slice.moved π z η
  let J := Slice.cone (horizontal q) Q
  have hc : J ≤ RingHom.ker (eval₂Hom p ξ) := fun F hF => hv F hF
  have he : RingHom.ker p = RingHom.ker r :=
    same_position h (hQ.1.2.trans (under Q hc))
  have hg : ¬Ambient.Tests (RingHom.ker p) := by rwa [he]
  have hw : Slice.Freedom p ξ := Slice.freedom hb hx
  obtain ⟨ν,hν,⟨A⟩⟩ := adapt p (Adapter.rank hg hu)
  have hi : Involutive J := fun _ h _ g => Vanishes.bracket h g hQ.1.1 commute
  have hm : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ J := by
    intro s
    rw [A.sub]
    exact conormal_support hQ (minor_mem _ _ (A.normal_c s))
  obtain ⟨L,hL,φ,hφ,hj,hk⟩ := Coisotropic.obstruction hq hz hw
    (Slice.prime _ hQ.1.1) hi hc hm
  have ha := Coisotropic.survives hq hz hw le_rfl (no_test_bound _ hg) hi hc hm (by omega)
  exact ⟨_,_,hj,hk,Coisotropic.cost hq.le (hw.fixed A) hz,K,hK,inferInstance,p,ξ,ν,hν,A,
    he,(conormal_support hQ).trans hc,ha,rfl,L,hL,φ,hφ,rfl⟩

def nilpotentNormal (P : Ideal (Pol n q)) :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K),
    RingHom.ker p = P ∧ Slice.Fractions p ∧ ∃ f ∈ P, ∃ F ∈ ann n q,
      eval₂Hom p (direct p f) F ≠ 0 ∧ direct p f ≠ 0 ∧
      ∃ k : ℕ, 2 ≤ k ∧ expand p f ^ k ∈ (I n q).map (expand p) ∧
        ∀ Q ∈ (I n q).minimalPrimes, Q ≤ P → expand p f ∉ Q.map (expand p)

abbrev flatMap (n q : ℕ) :=
  obstructionMap (P := Dilation.zeroPrime n q) (RingHom.ker_isPrime Dilation.project)

def MovingLoss (P : Ideal (Pol n q)) :=
  Minimal bad P ∧ Obstruction P ∧ Slice.Tangential (horizontal q) P ∧
    ¬Stable (horizontal q) P ∧ nilpotentNormal P ∧ ∃ hp : P.IsPrime, obstructionMap hp ≠ 0

theorem components (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q)
    (he : flatMap n q = 0) :
    ∃ P : Ideal (Pol n q), MovingLoss P ∧
      ∀ Q ∈ (I n q).minimalPrimes, Q ≤ P →
        ∃ k j, 0 < j ∧ j < k ∧ k * (q - slots n + k) ≤ n ∧ jump P Q k j := by
  have hs : ¬Persistent n q := fun hp => (stationary_map hn hq).mp hp he
  obtain ⟨P,hm,ho,ht,hp,hh⟩ := minimal_failure hn hq h
  have hns : ¬Stable (horizontal q) P := by
    intro hst
    exact hs (Dilation.persistent_here hq (Extension.size hn hq) hp hm.1.2.1 hst
      (mobile_of_stable hn (no_test_bound _ hm.1.2.2) hst))
  refine ⟨P,⟨hm,ho,ht,hns,?_,hp,hh⟩,fun _ => jump_over hn hq hm hs⟩
  obtain ⟨K,hK,p,rfl,hf⟩ := fraction_at P hp
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  exact ⟨K,hK,inferInstance,p,rfl,hf,normal_nilpotent hn hq hm hf hns⟩

theorem twelve (h : ¬Case42 12 79) :
    (flatMap 12 79 ≠ 0 ∧ StationaryAt 12 79 2) ∨
    (flatMap 12 79 = 0 ∧ ∃ P : Ideal (Pol 12 79), MovingLoss P ∧
      ∀ Q ∈ (I 12 79).minimalPrimes, Q ≤ P → jump P Q 2 1 ∨ jump P Q 3 1 ∨ jump P Q 3 2) := by
  have hn : 0 < 12 := by decide
  have hq : slots 12 < 79 := by decide
  by_cases he : flatMap 12 79 = 0
  · obtain ⟨P,hP,hj⟩ := components hn hq h he
    refine .inr ⟨he,P,hP,fun Q hQ hl => ?_⟩
    obtain ⟨k,j,hj,hk,hc,ha⟩ := hj Q hQ hl
    have hu : k ≤ 3 := by
      by_contra ht
      have hh := Nat.mul_le_mul (show 4 ≤ k by omega)
        (Nat.add_le_add_left (show 4 ≤ k by omega) (79 - slots 12))
      exact (by decide : ¬4 * (79 - slots 12 + 4) ≤ 12) (hh.trans hc)
    rcases (show k = 2 ∧ j = 1 ∨ k = 3 ∧ j = 1 ∨ k = 3 ∧ j = 2 by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr ha)
  obtain ⟨k,hk,hc,ha⟩ := at_stationary hn hq (by decide) ((stationary_map hn hq).mpr he)
  have he' : k = 2 := by
    by_contra hg
    have hh := Nat.mul_le_mul (show 3 ≤ k by omega)
      (Nat.add_le_add_left (show 3 ≤ k by omega) (79 - slots 12))
    exact (by decide : ¬3 * (79 - slots 12 + 3) ≤ 12-1) (hh.trans hc)
  subst k
  exact .inl ⟨he,ha⟩

theorem general_reduction
    (flat : ∀ n q, HigherNullity n q → flatMap n q = 0)
    (moving : ∀ n q, HigherNullity n q → ∀ P : Ideal (Pol n q), MovingLoss P →
      ∃ Q ∈ (I n q).minimalPrimes, Q ≤ P ∧
        ∀ k j, 0 < j → j < k → k * (q - slots n + k) ≤ n → ¬jump P Q k j) :
    Conjecture42 := by
  apply conjecture42_iff_higher_nullity.mpr
  intro n q hq
  by_contra h
  have hn : 0 < n := by have := hq.2; omega
  obtain ⟨P,hP,hj⟩ := components hn hq.1 h (flat n q hq)
  obtain ⟨Q,hQ,hl,hk⟩ := moving n q hq P hP
  obtain ⟨k,j,hj,hjk,hc,ha⟩ := hj Q hQ hl
  exact hk k j hj hjk hc ha

end Gromov.CurvedNonlinear.Characteristic
end
