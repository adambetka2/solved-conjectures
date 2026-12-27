module

public import Gromov.Curved.Degeneration.Joint

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

variable {n q : ℕ} {P Q : Ideal (Pol n q)}

abbrev localRows (h : Q.IsPrime) := sat (equations row) h

def amplitude (k : ℕ) : ℕ → Pol n q
  | 0 => 1
  | d+1 => -((k+d+1 : ℕ) : Pol n q) * amplitude k d

lemma amplitude_unit (k d : ℕ) : IsUnit (amplitude (n := n) (q := q) k d) := by
  induction d with
  | zero => rw [amplitude]; exact isUnit_one
  | succ d ih =>
    rw [amplitude]
    have h : IsUnit ((k+d+1 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
    have hu := h.map (algebraMap ℚ (Pol n q))
    rw [map_natCast] at hu
    exact hu.neg.mul ih

def normalMonomial (f : Pol n q) (a : MI n) := ∏ i, horizontal q i f ^ a i

lemma normal_step (f : Pol n q) (a : MI n) (i : Fin n) :
    normalMonomial f (a + unitMI i) = normalMonomial f a * horizontal q i f := by
  simp only [normalMonomial,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  simp [unitMI,apply_ite]

variable {f : Pol n q} {k d : ℕ}

lemma conormal_cell (hp : Q.IsPrime) (s : SymSlot n)
    (h : f ^ (k+1) • valueRow q s ∈ localRows hp) (a : MI n) :
    (localRows hp).mkQ (f ^ (k+deg a) • cell q s a) =
      (amplitude k (deg a) * normalMonomial f a) •
        (localRows hp).mkQ (f^k • valueRow q s) := by
  induction a using mi_induction with
  | base => simp [amplitude,deg,normalMonomial,cell,valueRow]
  | step a i ih =>
    have hh : f ^ (k+deg a+1) • cell q s a ∈ localRows hp := by
      rw [pow_succ',mul_smul,← Submodule.Quotient.mk_eq_zero]
      change (localRows hp).mkQ _ = 0
      rw [map_smul,ih,smul_comm,← map_smul,← mul_smul,← pow_succ']
      rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr h,smul_zero]
    have hd := ((system.toSystem.saturate hp).closed i _ hh)
    rw [next_product,Derivation.leibniz_pow,Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul,
      show next q i (cell q s a) = cell q s (a+unitMI i) by simp [cell,next_single,Universal.inc]] at hd
    have hz : (localRows hp).mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hd
    rw [map_add,mul_comm (f ^ (k + deg a)),← mul_assoc,mul_smul,map_smul,ih] at hz
    rw [deg_step,← Nat.add_assoc,amplitude,normal_step,eq_neg_of_add_eq_zero_right hz,
      ← neg_smul,← mul_smul]
    congr 1
    ring

lemma order_of_power (hQ : Q ∈ (I n q).minimalPrimes) (hf : f ∈ Q) :
    ∃ k : ℕ, (∀ s, f^(k+1) • valueRow q s ∈ localRows hQ.1.1) ∧
      ∃ s, f^k • valueRow q s ∉ localRows hQ.1.1 := by
  classical
  have hex : ∃ k : ℕ, ∀ s, f^k • valueRow q s ∈ localRows hQ.1.1 := by
    obtain ⟨a,ha,m,hm⟩ := separate_component hQ hf
    exact ⟨m,fun s => ⟨a^m,fun h => ha (hQ.1.1.mem_of_pow_mem m h),by
      rw [← mul_smul,← mul_pow,mul_comm a]; exact hm s⟩⟩
  have he := Nat.find_spec hex
  have hl : ∀ d < Nat.find hex, ¬∀ s, f^d • valueRow q s ∈ localRows hQ.1.1 :=
    fun _ e => Nat.find_min hex e
  generalize Nat.find hex = d at he hl
  cases d with
  | zero =>
    simp only [pow_zero,one_smul] at he
    exact (annihilator_le hQ.1.1 he hQ.1.2).elim
  | succ d =>
    have hx := hl d (Nat.lt_succ_self d)
    push Not at hx
    exact ⟨d,he,hx⟩

def symbolRow (s : SymSlot n) (F : Symb n q) : Row n q :=
  ∑ a ∈ F.support, F.coeff a • cell q s (fun i => a i)

lemma symbolRow_apply (s t : SymSlot n) (F : Symb n q) (a : MI n) :
    symbolRow s F (t,a) = ((F • Graded.basic q s) t).coeff (idx a) := by
  classical
  rw [symbolRow,sum_apply]
  by_cases ht : t = s
  · subst t
    rw [Finset.sum_eq_single (idx a)]
    · simp [cell,Graded.basic,smul_eq_mul]
    · intro b _ hb
      have hh : (s,a) ≠ (s,fun i => b i) := by
        intro he
        apply hb
        have h : a = fun i => b i := congrArg Prod.snd he
        ext i
        simp [h]
      simp [cell,Finsupp.single_eq_of_ne hh]
    · intro ha
      simp [notMem_support_iff.mp ha]
  have hh (b : Graded.Pow n) : (t,a) ≠ (s,fun i => b i) := fun h => ht (congrArg Prod.fst h)
  simp [Graded.basic,ht,cell,Finsupp.single_eq_of_ne (hh _)]

lemma homogeneous_value (hp : Q.IsPrime) (s : SymSlot n)
    (h : f ^ (k+1) • valueRow q s ∈ localRows hp) {F : Symb n q}
    (hd : ∀ a ∈ F.support, SymbolPair.size a = d) :
    (localRows hp).mkQ (f ^ (k+d) • symbolRow s F) =
      (amplitude k d * eval (grad (horizontal q) f) F) •
        (localRows hp).mkQ (f^k • valueRow q s) := by
  rw [symbolRow,Finset.smul_sum,map_sum,eval_eq',Finset.mul_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he : deg (fun i => a i) = d := hd a ha
  have hh := conormal_cell hp s h (fun i => a i)
  rw [he] at hh
  rw [smul_comm,map_smul,hh,← mul_smul]
  congr 1
  unfold normalMonomial grad
  ring

lemma lower_vanish (hp : Q.IsPrime)
    (h : ∀ s, f ^ (k+1) • valueRow q s ∈ localRows hp) (w : Row n q)
    (hw : ∀ t a, d ≤ deg a → w (t,a) = 0) : f ^ (k+d) • w ∈ localRows hp := by
  apply distribute
  intro t a
  rw [smul_apply,smul_eq_mul]
  by_cases ha : d ≤ deg a
  · rw [hw t a ha,mul_zero,zero_smul]; exact Submodule.zero_mem _
  rw [mul_comm,mul_smul]
  apply Submodule.smul_mem
  rw [← Submodule.Quotient.mk_eq_zero]
  change (localRows hp).mkQ _ = 0
  rw [show k+d = (d-deg a)+(k+deg a) by omega,pow_add,mul_smul,map_smul,
    conormal_cell hp t (h t) a,smul_comm,← map_smul,← mul_smul,← pow_add]
  have he : f ^ (d - deg a + k) • valueRow q t ∈ localRows hp := by
    rw [show d - deg a + k = (d-deg a-1)+(k+1) by omega,pow_add,mul_smul]
    exact Submodule.smul_mem _ _ (h t)
  rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr he,smul_zero]

lemma layer_vanish (hQ : Q ∈ (I n q).minimalPrimes) (hf : f ∈ Q) {F : Symb n q}
    (hF : F ∈ ann n q) (hd : ∀ a ∈ F.support, SymbolPair.size a = d) :
    eval (grad (horizontal q) f) F ∈ Q := by
  obtain ⟨k,hk,s,hs⟩ := order_of_power hQ hf
  have hh : Graded.Lead (F • Graded.basic q s) := hF _
  obtain ⟨w,hw,he⟩ := hh.first d
  have hl : f^(k+d) • (w - symbolRow s F) ∈ localRows hQ.1.1 := by
    apply lower_vanish hQ.1.1 hk
    intro t a ha
    rw [sub_apply,he _ _ ha,symbolRow_apply]
    by_cases hz : deg a = d
    · simp [hz]
    have hn : idx a ∉ F.support := fun h => hz (by
      have hh := hd _ h
      simpa [SymbolPair.size,deg] using hh)
    by_cases ht : t = s <;> simp [hz,ht,Graded.basic,notMem_support_iff.mp hn]
  rw [smul_sub] at hl
  have hu := (Submodule.sub_mem_iff_right _ (le_sat _ hQ.1.1
    (Submodule.smul_mem _ (f^(k+d)) hw))).mp hl
  have hx : (localRows hQ.1.1).mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
  rw [homogeneous_value hQ.1.1 s (hk s) hd,Submodule.mkQ_apply,← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero] at hx
  by_contra hn
  exact hs (cancel_sat hQ.1.1 (hQ.1.1.mul_notMem
    (fun h => hQ.1.1.ne_top (Q.eq_top_of_isUnit_mem h (amplitude_unit k d))) hn) hx)

theorem conormal_support (hQ : Q ∈ (I n q).minimalPrimes) :
    ann n q ≤ Slice.cone (horizontal q) Q := by
  intro F hF f hf
  rw [SymbolPair.layers F,map_sum]
  apply Q.sum_mem
  intro d _
  apply layer_vanish hQ hf (SymbolPair.layer_ann hF d)
  intro a ha
  by_contra hn
  exact mem_support_iff.mp ha (by rw [SymbolPair.layer_coeff,ite_eq_right hn])

lemma infinity_mono (hp : P.IsPrime) (hl : Q ≤ P) (h : AtInfinity Q) : AtInfinity P := by
  obtain ⟨K,hK,p,ξ,rfl,hξ,hf⟩ := h
  obtain ⟨V,a,ha,hr⟩ := dominate hp hl p rfl
  obtain ⟨z,t,j,hj,hz⟩ := normalize V ξ (Function.ne_iff.mp hξ)
  refine ⟨IsLocalRing.ResidueField V,inferInstance,(IsLocalRing.residue V).comp a,
    fun k => IsLocalRing.residue V (z k),hr,?_,?_⟩
  · intro he
    have := congrFun he j
    simp [hj] at this
  intro F hF
  have ht : eval₂Hom a z F = 0 := by
    apply V.toSubring.subtype_injective
    rw [map_eval₂Hom,ha,map_zero]
    change eval₂Hom p (fun k => (z k : K)) F = 0
    simp only [hz]
    exact SymbolPair.scale_ann hf t F hF
  rw [← map_eval₂Hom,ht,map_zero]

theorem supported (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (hI : I n q ≤ P) (ht : ¬Ambient.Tests P) : AtInfinity P := by
  by_contra h
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_minimalPrimes_le hI
  have hs : Stable (horizontal q) Q := by
    intro i f hf
    by_contra hi
    obtain ⟨L,hL,p,ξ,he,hξ,_,hv⟩ := specialize hp hQ.1.1 hQP hf hi
    exact h ⟨L,hL,p,ξ,he,hξ,fun F hF => hv F (conormal_support hQ hF)⟩
  have inv : Invariant P := ⟨Q,hQ,hQP,hs⟩
  have hb : Bounded P := by
    by_contra he
    exact ht (Conditions.tests (many he _))
  obtain ⟨T,hT,hI',hl,hs,hm⟩ := free_prime hn hp hb inv
  exact h (infinity_mono hp hl (at_infinity hq hT hI' hs hm))

end Gromov.CurvedNonlinear.Characteristic
end
