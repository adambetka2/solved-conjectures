module

public import Gromov.CurvedNonlinear.Remaining.DefectSupport

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

variable {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}
    {u v : Vec n q} {d : ℕ} {i : Fin n}

lemma singleDegree.shift (h : singleDegree d u) (i : Fin n) :
    singleDegree (d+1) ((X i : Symb n q) • u) := by
  rintro ⟨s,a⟩ hs
  change (X i * u s).coeff a ≠ 0 at hs
  rw [coeff_X_mul'] at hs
  split at hs
  · rename_i hi
    have hu : Finsupp.single i 1 ≤ a :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    have hd := h (s,a - Finsupp.single i 1) hs
    change SymbolPair.size a = d+1
    rw [← hd]
    change SymbolPair.size a = SymbolPair.size (a - Finsupp.single i 1)+1
    conv_lhs => rw [← tsub_add_cancel_of_le hu]
    simp [SymbolPair.size,Finset.sum_add_distrib,Finsupp.single_apply]
  · exact (hs rfl).elim

lemma singleDegree.derivative (h : singleDegree d u) (i : Fin n) :
    singleDegree d (rate i u) := by
  intro j hj
  apply h j
  intro he
  exact hj (by rw [entry,rate,dx_coeff,show (u j.1).coeff j.2 = 0 from he,map_zero])

lemma singleDegree.add (hu : singleDegree d u) (hv : singleDegree d v) :
    singleDegree d (u + v) := by
  intro j hj
  by_cases h : entry j u = 0
  · apply hv j
    intro he
    rw [entry,Pi.add_apply,AddMonoidAlgebra.coeff_add,add_apply,
      show (u j.1).coeff j.2 = 0 from h,show (v j.1).coeff j.2 = 0 from he,add_zero] at hj
    exact hj rfl
  exact hu j h

lemma axis_rate (i : Fin n) (u : Vec n q) :
    rate i ((X i : Symb n q) • u) = (X i : Symb n q) • rate i u := by
  funext s
  simp [rate,dx_mul,dx_X]

def adjacent (P : Ideal (Pol n q)) (d : ℕ) (u v : Vec n q) :=
  Graded.Pair u v ∧ singleDegree (d+1) u ∧ singleDegree d v ∧ zeroOver P u

lemma adjacent.next (h : adjacent P d u v) (i : Fin n) :
    adjacent P (d+1) ((X i : Symb n q) • u) ((X i : Symb n q) • v + rate i u) :=
  ⟨h.1.axis i,h.2.1.shift i,(h.2.2.1.shift i).add (h.2.1.derivative i),
    (vanished P).smul_mem _ h.2.2.2⟩

lemma adjacent.detect {hj : J.IsPrime} (h : adjacent P d u v) (hv : v ∉ killed P hj) :
    visible P hj d := by
  refine ⟨u,v,h.1,h.2.1,h.2.2.1,?_,h.2.2.2,hv⟩
  rintro rfl
  exact hv (le_sat _ hj (Submodule.mem_sup_left h.1.drop))

lemma count_unit {m : ℕ} (hm : 0 < m) : IsUnit (m : Symb n q) := by
  have hh : IsUnit (m : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')
  simpa using hh.map (algebraMap ℚ (Symb n q))

lemma after_zero {hj : J.IsPrime} (hi : X i ∉ J)
    (h : adjacent P d u v) (hv : v ∈ killed P hj) (hu : rate i u ∉ killed P hj) (m : ℕ) :
    ∃ a b, adjacent P (d+m) a b ∧ rate i a ∉ killed P hj ∧
      (X i : Symb n q) • b - (m : Symb n q) • rate i a ∈ killed P hj := by
  induction m with
  | zero =>
    refine ⟨u,v,h,hu,?_⟩
    rw [Nat.cast_zero,zero_smul,sub_zero]
    exact (killed P hj).smul_mem _ hv
  | succ m ih =>
    obtain ⟨a,b,ha,hr,he⟩ := ih
    refine ⟨_,_,ha.next i,?_,?_⟩
    · rw [axis_rate]
      exact fun he => hr (cancel_sat hj hi he)
    rw [axis_rate,Nat.cast_succ,add_smul,one_smul,smul_add,add_sub_add_right_eq_sub,
      smul_comm (m : Symb n q) (X i),← smul_sub]
    exact (killed P hj).smul_mem _ he

lemma visible_later {hj : J.IsPrime} (hi : X i ∉ J)
    (h : adjacent P d u v) (hv : v ∈ killed P hj) (hu : rate i u ∉ killed P hj) :
    ∀ k > d, visible P hj k := by
  intro k hk
  let m := k-d
  obtain ⟨a,b,ha,hr,he⟩ := after_zero hi h hv hu m
  rw [show k = d+m from (Nat.add_sub_of_le hk.le).symm]
  apply ha.detect
  intro hb
  have hm := ((killed P hj).sub_mem_iff_right ((killed P hj).smul_mem (X i) hb)).mp he
  obtain ⟨z,hz⟩ := (count_unit (n := n) (q := q) (m := m) (by unfold m; omega)).exists_left_inv
  have hx := (killed P hj).smul_mem z hm
  rw [← mul_smul,hz,one_smul] at hx
  exact hr hx

lemma reaches_order {hj : J.IsPrime} (hi : X i ∉ J) (h : visible P hj d)
    (k : ℕ) (hk : d ≤ k) :
    ∃ a b, adjacent P k a b ∧ (b ∉ killed P hj ∨ rate i a ∉ killed P hj) := by
  induction k,hk using Nat.le_induction with
  | base =>
    obtain ⟨a,b,he,ha,hb,_,hz,hh⟩ := h
    exact ⟨a,b,⟨he,ha,hb,hz⟩,.inl hh⟩
  | succ k _ ih =>
    obtain ⟨a,b,ha,hh⟩ := ih
    refine ⟨_,_,ha.next i,?_⟩
    rw [axis_rate]
    by_cases hr : rate i a ∈ killed P hj
    · exact .inl fun he => (hh.resolve_right (not_not.mpr hr)) (cancel_sat hj hi
        (((killed P hj).add_mem_iff_left hr).mp he))
    exact .inr fun he => hr (cancel_sat hj hi he)

theorem one_exception {hj : J.IsPrime} (hz : nonzero J) (h : visible P hj d)
    (k : ℕ) (hk : d ≤ k) (hm : ¬visible P hj k) : ∀ l > k, visible P hj l := by
  obtain ⟨i,hi⟩ := hz
  obtain ⟨a,b,ha,hh⟩ := reaches_order hi h k hk
  have hb : b ∈ killed P hj := Classical.byContradiction fun he => hm (ha.detect he)
  exact visible_later hi ha hb (hh.resolve_left (not_not.mpr hb))

theorem correction_orders (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests P)
    (hj : J.IsPrime) (hb : baseIdeal J = P) (hz : nonzero J) :
    ann n q ≤ J ↔ ∃ d, ∀ k ≥ d, visible P hj k := by
  constructor
  · intro ha
    obtain ⟨d,hd⟩ := visible_at hn hq ht hj ha hb hz
    by_cases h : ∀ k ≥ d, visible P hj k
    · exact ⟨d,h⟩
    push Not at h
    obtain ⟨k,hk,hm⟩ := h
    exact ⟨k+1,one_exception hz hd k hk hm⟩
  rintro ⟨d,h⟩ f hf
  obtain ⟨a,b,_,_,_,_,_,he⟩ := h d le_rfl
  by_contra hh
  exact he ⟨f,hh,Submodule.mem_sup_left (hf b)⟩

theorem at_covector (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests P)
    {L : Type} [Field L] (r : Pol n q →+* L) (hr : RingHom.ker r = P)
    {ξ : Fin n → L} (hξ : ξ ≠ 0) :
    ann n q ≤ RingHom.ker (eval₂Hom r ξ) ↔
      ∃ d, ∀ k ≥ d, visible P (RingHom.ker_isPrime (eval₂Hom r ξ)) k := by
  apply correction_orders hn hq ht _ ((projection (p := r) (ξ := ξ) rfl).symm.trans hr)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
  exact ⟨i,by rw [RingHom.mem_ker,eval₂Hom_X']; exact hi⟩

theorem moving_orders (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests P)
    {Q : Ideal (Pol n q)} (hQ : Q ∈ (I n q).minimalPrimes)
    {L : Type} [Field L] (r : Pol n q →+* L) (hr : RingHom.ker r = P)
    {ξ : Fin n → L} (hξ : ξ ≠ 0) (hl : Slice.cone (horizontal q) Q ≤ RingHom.ker (eval₂Hom r ξ)) :
    ∃ d, ∀ k ≥ d, visible P (RingHom.ker_isPrime (eval₂Hom r ξ)) k :=
  (at_covector hn hq ht r hr hξ).mp ((conormal_support hQ).trans hl)

theorem stationary_orders (hn : 0 < n) (hq : slots n < q)
    (h : flatMap n q ≠ 0) :
    ∃ (L : Type) (_ : Field L) (r : Pol n q →+* L) (ξ : Fin n → L),
      RingHom.ker r = Dilation.zeroPrime n q ∧ ξ ≠ 0 ∧
        ∃ d, ∀ k ≥ d, visible (Dilation.zeroPrime n q) (RingHom.ker_isPrime (eval₂Hom r ξ)) k := by
  have ht : ¬Ambient.Tests (Dilation.zeroPrime n q) := by
    rintro ⟨a,t,ha,_⟩
    exact (ha 0).2.2.1 (Dilation.zero_mobile n q _ _ (ha 0).1 _ (ha 0).2.1)
  have hp : (Dilation.zeroPrime n q).IsPrime := RingHom.ker_isPrime Dilation.project
  obtain ⟨L,hL,r,ξ,hr,hξ,ha⟩ := supported hn hq hp ((map_criterion hn hq hp ht).mpr h) ht
  exact ⟨L,hL,r,ξ,hr,hξ,(at_covector hn hq ht r hr hξ).mp (fun _ hf => ha _ hf)⟩

end Gromov.CurvedNonlinear.Characteristic
end
