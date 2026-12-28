module

public import Gromov.CurvedNonlinear.Tools.Hyperplane

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open MvPolynomial Matrix

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {y : SymSlot n → K}

def second {A : Type} [CommRing A] (p : Pol n q →+* A) (y : SymSlot n → A) (k : Fin q) :=
  ∑ i, ∑ j, p (H k i j) * y (Sym2.mk i j)

def first {A : Type} [CommRing A] (p : Pol n q →+* A) (y : SymSlot n → A) (k : Fin q) (i : Fin n) :=
  ∑ j, p (U k j) * y (Sym2.mk i j)

def polarization (p : Pol n q →+* K) (ξ : Fin n → K) (y : SymSlot n → K) :=
  y ≠ 0 ∧ (∀ c : Fin q → Pol n q, (∀ j, (∑ k, c k * U k j) = 0) →
    ∑ k, p (c k) * second p y k = 0) ∧ ∀ k, ∑ i, ξ i * first p y k i = 0

def pairing (p : Pol n q →+* K) (y : SymSlot n → K) (v : SymSlot n → Pol n q) :=
  ∑ s, p (v s) * y s

omit [CharZero K] in
lemma pairing_unit (s : SymSlot n) :
    pairing p y (unitRows (Pol n q) s) = y s := by
  simp [pairing,unitRows,Pi.single_apply,ite_mul]

omit [CharZero K] in
lemma pairing_sum {α : Type} [Fintype α] (c : α → Pol n q) (v : α → SymSlot n → Pol n q) :
    pairing p y (∑ i, c i • v i) = ∑ i, p (c i) * pairing p y (v i) := by
  simp only [pairing,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

omit [CharZero K] in
lemma normal_pairing (c : Weight n q) (r : SymSlot n) :
    pairing p y (Stack.matrix H Sym2.mk c r) = ∑ k, p (c r k) * second p y k := by
  change pairing p y (∑ k, c r k • Stack.zeroth H Sym2.mk (unitRows (Pol n q)) k) = _
  rw [pairing_sum]
  refine Finset.sum_congr rfl fun k _ => congrArg (p (c r k) * ·) ?_
  have he {α : Type} [Fintype α] (v : α → SymSlot n → Pol n q) :
      pairing p y (∑ i, v i) = ∑ i, pairing p y (v i) := by
    simp only [pairing,Finset.sum_apply,map_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold Stack.zeroth second
  rw [he]
  simp only [pairing_sum,pairing_unit]

omit [CharZero K] in
lemma first_pairing (d : Weight n q) (i : Fin n) (r : SymSlot n) :
    pairing p y (gradientMatrix U Sym2.mk d i r) = ∑ k, p (d r k) * first p y k i := by
  change pairing p y (∑ k, d r k • flux U Sym2.mk (unitRows (Pol n q)) k i) = _
  simp only [flux,pairing_sum,pairing_unit,first]

omit [CharZero K] in
lemma pairing_test (h : polarization p ξ y) (c d : Weight n q) (hc : Normal c)
    (t : K) : eval₂Hom p (t • ξ) (minor U H Sym2.mk c d) = 0 := by
  rw [minor,pencil_value]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨y,h.1,?_⟩
  ext r
  simp only [mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply,add_mul,Finset.sum_add_distrib,
    Finset.sum_mul,Pi.smul_apply,smul_eq_mul]
  have h₀ : pairing p y (Stack.matrix H Sym2.mk c r) = 0 := by
    rw [normal_pairing]
    exact h.2.1 (c r) (hc r)
  rw [show (∑ i, p (Stack.matrix H Sym2.mk c r i) * y i) = 0 from h₀,zero_add,
    Finset.sum_comm]
  have hh (i : Fin n) : (∑ s, t * ξ i * p (gradientMatrix U Sym2.mk d i r s) * y s) =
      ∑ k, t * p (d r k) * (ξ i * first p y k i) := by
    calc
      _ = t * ξ i * pairing p y (gradientMatrix U Sym2.mk d i r) := by
        simp only [pairing,Finset.mul_sum,mul_assoc]
      _ = _ := by
        rw [first_pairing,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hh]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,h.2.2,mul_zero,Finset.sum_const_zero]

theorem characteristic_ray (h : polarization p ξ y) : Contains (rayIdeal p ξ) :=
  fun c d hc => ray_mem.mpr (pairing_test h c d hc)

theorem excludes_phase (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker p))
    (hz : ξ ≠ 0) (h : polarization p ξ y) {δ : Fin n → Derivation ℚ K K}
    (hd : ∀ i a, δ i (p a) = p (horizontal q i a)) :
    ¬frobenius δ ξ := no_frobenius hn hq ht hz (characteristic_ray h) hd

section Limit

variable {A : Type} [CommRing A] {u : Pol n q →+* A} {b : SymSlot n → A}
    {z : Fin n → SymSlot n → A} {a : A} {v : Fin n → A} {m : Fin n → Fin n → A}
    {e : Fin n → A} {π : A →+* K}

def transport (u : Pol n q →+* A) (a : A) (v : Fin n → A) (b : SymSlot n → A)
    (z : Fin n → SymSlot n → A) :=
  ∀ k, a * second u b k + ∑ i, ∑ j,
    u (U k j) * (v i * b (Sym2.mk i j) + a * z i (Sym2.mk i j)) = 0

def closedPhase (a : A) (v e : Fin n → A) (m : Fin n → Fin n → A) :=
  ∀ i j, a * (m i j - m j i) = e i * v j - e j * v i

lemma normal_transport (h : transport u a v b z) (ha : IsLeftRegular a)
    {c : Fin q → Pol n q} (hc : ∀ j, (∑ k, c k * U k j) = 0) :
    ∑ k, u (c k) * second u b k = 0 := by
  apply ha
  dsimp only
  have he : (∑ k, u (c k) * (a * second u b k + ∑ i, ∑ j,
      u (U k j) * (v i * b (Sym2.mk i j) + a * z i (Sym2.mk i j)))) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [h k,mul_zero]
  simp only [mul_add _ (a * second u b _),Finset.sum_add_distrib] at he
  have hz : (∑ k, u (c k) * (∑ i, ∑ j,
      u (U k j) * (v i * b (Sym2.mk i j) + a * z i (Sym2.mk i j)))) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [← mul_assoc,← map_mul,← Finset.sum_mul,← map_sum,hc,map_zero,zero_mul]
  rw [hz,add_zero] at he
  rw [mul_zero,Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans he

omit [CharZero K] in
lemma residue_transport (h : transport u a v b z) (ha : IsLeftRegular a) (hπ : π a = 0)
    (hb : π ∘ b ≠ 0) : polarization (π.comp u) (π ∘ v) (π ∘ b) := by
  refine ⟨hb,fun c hc => ?_,fun k => ?_⟩
  · have he := congrArg π (normal_transport h ha hc)
    simpa only [map_sum,map_mul,map_zero,second,Function.comp_apply,RingHom.comp_apply] using he
  have he := congrArg π (h k)
  simp only [map_add,map_mul,map_sum,map_zero,hπ,zero_mul,zero_add,add_zero] at he
  simp only [first,Function.comp_apply,RingHom.comp_apply,Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_) he
  ring

lemma closed_identity (h : closedPhase a v e m) (ha : IsLeftRegular a)
    {t : Fin n} (ht : v t = 1) (hm : ∀ i, m i t = 0) (i j : Fin n) :
    m i j - m j i = -m t i * v j - -m t j * v i := by
  have hi := h i t
  have hj := h j t
  rw [hm,ht] at hi hj
  apply ha
  linear_combination h i j - v j * hi + v i * hj

theorem no_phase_limit (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker (π.comp u))) (h : transport u a v b z)
    (ha : IsLeftRegular a) (hπ : π a = 0) (hb : π ∘ b ≠ 0) (hc : closedPhase a v e m)
    {t : Fin n} (hv : v t = 1) (hm : ∀ i, m i t = 0)
    {δ : Fin n → Derivation ℚ K K}
    (hd : ∀ i f, δ i (π (u f)) = π (u (horizontal q i f)))
    (hw : ∀ i j, δ i (π (v j)) = π (m i j)) : False := by
  have hz : π ∘ v ≠ 0 := by
    intro he
    have hh := congrFun he t
    simp [hv] at hh
  apply excludes_phase hn hq ht hz (residue_transport h ha hπ hb) hd
  refine ⟨fun i => -π (m t i),fun i j => ?_⟩
  simpa only [Function.comp_apply,hw,map_sub,map_mul,map_neg] using congrArg π (closed_identity hc ha hv hm i j)

end Limit

end Gromov.CurvedNonlinear.Characteristic.Simple
end
