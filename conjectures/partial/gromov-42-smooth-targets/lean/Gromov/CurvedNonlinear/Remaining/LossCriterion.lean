module

public import Gromov.CurvedNonlinear.Remaining.PolynomialLoss
public import Gromov.CurvedNonlinear.Remaining.TaylorEquations
public import Gromov.CurvedNonlinear.Remaining.NullityTwo

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

variable {P Q : Ideal (Pol n q)}

theorem constant_symbol {c : Pol n q} (hc : c ∈ I n q) : C c ∈ ann n q := by
  apply Graded.ann_of
  intro s
  apply First.lead
  intro d
  cases d with
  | zero =>
    refine ⟨_,hc s,fun t a _ => ?_⟩
    by_cases ha : a = 0
    · by_cases ht : t = s <;> simp [ha,ht,deg,Graded.basic,valueRow,smul_eq_mul]
    have hn : idx a ≠ 0 := fun h => ha (idx_inj (h.trans idx_zero.symm))
    by_cases ht : t = s <;> simp [ht,Graded.basic,valueRow,smul_eq_mul,ha,coeff_C,hn]
  | succ d =>
    refine ⟨0,Submodule.zero_mem _,fun t a h => ?_⟩
    have ha : a ≠ 0 := by intro e; simp [e,deg] at h
    have hn : idx a ≠ 0 := fun h => ha (idx_inj (h.trans idx_zero.symm))
    by_cases ht : t = s <;> simp [ht,Graded.basic,smul_eq_mul,coeff_C,hn]

theorem loss_forces (hl : LossPair P) : I n q ≤ P := by
  obtain ⟨_,_,v,_,_,_,_,_,hs⟩ := hl
  intro c hc
  by_contra hn
  apply hs c hn _ (constant_symbol hc v)
  change zeroOver _ ((C c : Symb n q) • v - (C c : Symb n q) • v)
  rw [sub_self]
  intro j
  exact Ideal.zero_mem _

def TaylorLoss (P : Ideal (Pol n q)) :=
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (r : Pol n q →+* L) (z : Fin n → L),
    RingHom.ker r = P ∧ z ≠ 0 ∧ Slice.Fractions (eval₂Hom r z) ∧
    ann n q ≤ RingHom.ker (eval₂Hom r z) ∧
    Extension.systemRows (expand r) = ⊤ ∧
    Module.annihilator (symbols n L) (original r) ≤ RingHom.ker (centre z) ∧
    IsEmpty (FirstOrderDeform.{0,0,0} (bracketData n L) (original r)) ∧ Defect r

theorem taylor_loss (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests P) (hh : AtInfinity P) : TaylorLoss P := by
  obtain ⟨K,hK,p,ξ,rfl,hξ,hf⟩ := hh
  let ψ := eval₂Hom p ξ
  obtain ⟨L,hL,φ,he,hφ⟩ := fraction_at (RingHom.ker ψ) (RingHom.ker_isPrime ψ)
  have : CharZero L := (RingHom.charZero_iff
    (φ.comp (algebraMap ℚ (Symb n q))).injective).mp inferInstance
  let r := φ.comp (C : Pol n q →+* Symb n q)
  let z := fun i : Fin n => φ (X i)
  have ez : φ = eval₂Hom r z := by
    apply MvPolynomial.ringHom_ext
    · intro a; rw [eval₂Hom_C]; rfl
    intro i; rw [eval₂Hom_X']
  rw [ez] at he hφ
  have hr : RingHom.ker r = RingHom.ker p := (projection he).trans (projection (ξ := ξ) rfl).symm
  have hz : z ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
    intro e
    have hx : X i ∈ RingHom.ker (eval₂Hom r z) := by rw [RingHom.mem_ker,eval₂Hom_X',e]; rfl
    rw [he,RingHom.mem_ker,show ψ = eval₂Hom p ξ by rfl,eval₂Hom_X'] at hx
    exact hi hx
  have ha : ann n q ≤ RingHom.ker (eval₂Hom r z) := by rw [he]; exact fun _ h => hf _ h
  have hj : ¬Ambient.Tests (RingHom.ker r) := by rwa [hr]
  have hu := Extension.size hn hq
  exact ⟨L,hL,inferInstance,r,z,hr,hz,hφ,ha,taylor_top hn hq hj,centre_support hφ ha,
    no_deformation hn hq hu hj hz hφ ha,forced_defect hn hq hu hj hz hφ ha⟩

theorem polynomial_criterion (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) : I n q ≤ P ↔ LossPair P := by
  refine ⟨fun hi => ?_,loss_forces⟩
  obtain ⟨_,_,_,_,_,rfl,_,_,_,_,_,_,hd⟩ := taylor_loss hn hq ht (supported hn hq hp hi ht)
  exact loss_pair hd

theorem stationary_criterion (hn : 0 < n) (hq : slots n < q) :
    Coisotropic.Persistent n q ↔ LossPair (Dilation.zeroPrime n q) := by
  rw [Dilation.canonical hn hq (Extension.size hn hq)]
  exact polynomial_criterion (P := Dilation.zeroPrime n q) hn hq (RingHom.ker_isPrime Dilation.project)
    (by
      rintro ⟨f,t,h,_⟩
      exact (h 0).2.2.1 (Dilation.zero_mobile n q _ _ (h 0).1 _ (h 0).2.1))

omit [CharZero K] in
theorem moving_support (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hQ : Q ∈ (I n q).minimalPrimes)
    {ξ : Fin n → K} (hξ : ξ ≠ 0) (hl : Slice.cone (horizontal q) Q ≤ RingHom.ker (eval₂Hom p ξ)) :
    ann n q ≤ RingHom.ker (eval₂Hom p ξ) ∧ TaylorLoss (RingHom.ker p) ∧ LossPair (RingHom.ker p) := by
  have ha := (conormal_support hQ).trans hl
  have hh : AtInfinity (RingHom.ker p) := ⟨K,inferInstance,p,ξ,rfl,hξ,fun _ h => ha h⟩
  exact ⟨ha,taylor_loss hn hq ht hh,(polynomial_criterion hn hq
    (RingHom.ker_isPrime p) ht).mp (hQ.1.2.trans (under Q hl))⟩

def Obstruction (P : Ideal (Pol n q)) :=
  ∃ hp : P.IsPrime, ¬Ambient.Tests P ∧ LossPair P ∧ TaylorLoss P ∧
    ∀ k b : ℕ, Top n q ≤ sat (equations row ⊔ P ^ k • above n q b) hp

theorem required (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    ∃ P : Ideal (Pol n q), Obstruction P := by
  obtain ⟨_,_,P,hP⟩ := necessary hn hq h
  obtain ⟨hp,hi,ht,_⟩ := hP
  exact ⟨P,hp,ht,(polynomial_criterion hn hq hp ht).mp hi,
    taylor_loss hn hq ht (supported hn hq hp hi ht),escape_orders hn hq hp ht⟩

theorem first_obstruction (h : ¬Case42 12 79) :
    (∃ P : Ideal (Pol 12 79), Obstruction P) ∧
    ((LossPair (Dilation.zeroPrime 12 79) ∧ StationaryAt 12 79 2) ∨
      JumpAt 12 79 2 1 ∨ JumpAt 12 79 3 1 ∨ JumpAt 12 79 3 2) := by
  have hn : 0 < 12 := by decide
  have hq : slots 12 < 79 := by decide
  have hu : 2*12 ≤ 79 := by decide
  refine ⟨required hn hq h,?_⟩
  rcases (Coisotropic.alternative hn hq h).2.2 with hp|hm
  · obtain ⟨k,hk,hc,hs⟩ := at_stationary hn hq hu hp
    have h2 : k = 2 := by
      by_contra he
      have hh := Nat.mul_le_mul (show 3 ≤ k by omega)
        (Nat.add_le_add_left (show 3 ≤ k by omega) (79 - slots 12))
      exact (by decide : ¬3 * (79 - slots 12 + 3) ≤ 12-1) (hh.trans hc)
    subst k
    exact .inl ⟨(stationary_criterion hn hq).mp hp,hs⟩
  obtain ⟨k,j,hk,hc,hj,hjk,ha⟩ := at_jump hn hq hu hm
  have hu' : k ≤ 3 := by
    by_contra he
    have hh := Nat.mul_le_mul (show 4 ≤ k by omega)
      (Nat.add_le_add_left (show 4 ≤ k by omega) (79 - slots 12))
    exact (by decide : ¬4 * (79 - slots 12 + 4) ≤ 12) (hh.trans hc)
  rcases (show k = 2 ∧ j = 1 ∨ k = 3 ∧ j = 1 ∨ k = 3 ∧ j = 2 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr (.inl ha)
  · exact .inr (.inr (.inl ha))
  · exact .inr (.inr (.inr ha))

theorem sufficient (h : ∀ n q, HigherNullity n q → ∀ P : Ideal (Pol n q),
    P.IsPrime → ¬Ambient.Tests P → ¬LossPair P) : Conjecture42 := by
  apply conjecture42_iff_higher_nullity.mpr
  intro n q hq
  have hn : 0 < n := by have := hq.2; omega
  by_contra he
  obtain ⟨P,hp,ht,hl,_⟩ := required hn hq.1 he
  exact h n q hq P hp ht hl

end Gromov.CurvedNonlinear.Characteristic
end
