module

public import Gromov.CurvedNonlinear.Remaining.TaylorEquations
public import Gromov.CurvedNonlinear.Tools.PhaseLimit

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {D : Fin n → Derivation ℚ K K} {v : Fin n → K}
    {y : SymSlot n → K}

def covariant (D : Fin n → Derivation ℚ K K) (v : Fin n → K) (i : Fin n) : K →+ K :=
  (D i).toLinearMap.toAddMonoidHom + AddMonoidHom.mulLeft (v i)

lemma covariant_apply (i : Fin n) (x : K) :
    covariant D v i x = D i x + v i * x := rfl

lemma covariant_product (i : Fin n) (a x : K) :
    covariant D v i (a*x) = D i a * x + a * covariant D v i x := by
  simp only [covariant_apply,Derivation.leibniz,smul_eq_mul]
  ring

lemma covariant_commute (hc : Commutes D) (hv : ∀ i j, D i (v j) = D j (v i))
    (i j : Fin n) (x : K) : covariant D v i (covariant D v j x) =
      covariant D v j (covariant D v i x) := by
  simp only [covariant_apply,map_add,Derivation.leibniz,smul_eq_mul,hc i j x,hv i j]
  ring

variable {L : Fin n → K →+ K}

omit [CharZero K] in
lemma word_perm (h : ∀ i j x, L i (L j x) = L j (L i x))
    {l m : List (Fin n)} (hp : l.Perm m) (x : K) : word L l x = word L m x := by
  induction hp with
  | nil => rfl
  | cons i _ ih => simp only [word,ih]
  | swap i j l => simp only [word,h j i]
  | trans _ _ ih ih' => exact ih.trans ih'

def gaugeJet (L : Fin n → K →+ K) (y : SymSlot n → K) (t : Universal.Slot n) :=
  word L (Slice.counts (idx t.2)).choose (y t.1)

omit [CharZero K] in
lemma gauge_zero (h : ∀ i j x, L i (L j x) = L j (L i x)) (s : SymSlot n) :
    gaugeJet L y (s,0) = y s := by
  change word L (Slice.counts (idx 0)).choose (y s) = word L [] (y s)
  apply word_perm h
  exact List.perm_iff_count.mpr fun i => ((Slice.counts (idx (0 : MI n))).choose_spec i).trans
    (by simp)

omit [CharZero K] in
lemma gauge_shift (h : ∀ i j x, L i (L j x) = L j (L i x)) (i : Fin n) (t : Universal.Slot n) :
    gaugeJet L y (Universal.inc i t) = L i (gaugeJet L y t) := by
  change word L (Slice.counts (idx (t.2+unitMI i))).choose (y t.1) =
    word L (i::(Slice.counts (idx t.2)).choose) (y t.1)
  apply word_perm h
  apply List.perm_iff_count.mpr
  intro j
  rw [(Slice.counts _).choose_spec]
  have hc := (Slice.counts (idx t.2)).choose_spec j
  by_cases he : j = i
  · subst j
    simp
    exact hc.symm
  simp [he,Ne.symm he]
  exact hc.symm

def readGauge (p : Pol n q →+* K) (L : Fin n → K →+ K) (y : SymSlot n → K) :
    Row n q →+ K :=
  Finsupp.liftAddHom fun t => (AddMonoidHom.mulRight (gaugeJet L y t)).comp p.toAddMonoidHom

omit [CharZero K] in
lemma read_single (t : Universal.Slot n) (a : Pol n q) :
    readGauge p L y (Finsupp.single t a) = p a * gaugeJet L y t := by
  rw [readGauge,Finsupp.liftAddHom_apply_single]
  rfl

omit [CharZero K] in
lemma read_smul (a : Pol n q) (w : Row n q) :
    readGauge p L y (a • w) = p a * readGauge p L y w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [smul_add,map_add,map_add,hv,hw,mul_add]
  | single t x =>
    rw [Finsupp.smul_single,read_single,read_single,smul_eq_mul,map_mul,mul_assoc]

omit [CharZero K] in
lemma read_value (h : ∀ i j x, L i (L j x) = L j (L i x)) (s : SymSlot n) :
    readGauge p L y (valueRow q s) = y s := by
  rw [valueRow,read_single,gauge_zero h,map_one,one_mul]

lemma read_prolong (hc : Commutes D) (hv : ∀ i j, D i (v j) = D j (v i))
    (hp : ∀ i a, D i (p a) = p (horizontal q i a))
    (i : Fin n) (w : Row n q) :
    readGauge p (covariant D v) y (Ambient.next q i w) =
    covariant D v i (readGauge p (covariant D v) y w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add,map_add,map_add,hv,hw,map_add]
  | single t a =>
    rw [next_single,map_add,read_single,read_single,read_single,gauge_shift (covariant_commute hc hv),
      covariant_product,hp]
    rfl

lemma read_row (hc : Commutes D) (hv : ∀ i j, D i (v j) = D j (v i))
    (hp : ∀ i a, D i (p a) = p (horizontal q i a))
    (h : transport p 1 v y (fun i s => D i (y s))) (r : Fin q) :
    readGauge p (covariant D v) y (row r) = 0 := by
  simp only [row,Stack.zeroth,map_add,map_sum,read_smul,
    read_prolong hc hv hp,read_value (covariant_commute hc hv),covariant_apply]
  simpa only [one_mul,second,add_comm] using h r

lemma read_vanish (hc : Commutes D) (hv : ∀ i j, D i (v j) = D j (v i))
    (hp : ∀ i a, D i (p a) = p (horizontal q i a))
    (h : transport p 1 v y (fun i s => D i (y s))) {w : Row n q}
    (hw : w ∈ residue (RingHom.ker p)) : readGauge p (covariant D v) y w = 0 := by
  obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add]
  have h₀ (l : List (Fin n)) (x : Row n q) (he : readGauge p (covariant D v) y x = 0) :
      readGauge p (covariant D v) y (wordD q l x) = 0 := by
    induction l generalizing x with
    | nil => exact he
    | cons i l ih =>
      apply ih (Ambient.next q i x)
      rw [read_prolong hc hv hp,he,map_zero]
  have he : readGauge p (covariant D v) y u = 0 := by
    unfold equations at hu
    clear hw
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r,l,rfl⟩ := hx
      exact h₀ l _ (read_row hc hv hp h r)
    | zero => exact map_zero _
    | add x z _ _ hx hz => rw [map_add,hx,hz,zero_add]
    | smul a x _ hx => rw [read_smul,hx,mul_zero]
  rw [he,zero_add]
  refine Submodule.smul_induction_on ht ?_ (fun _ _ h g => by rw [map_add,h,g,zero_add])
  intro a ha x _
  rw [read_smul,RingHom.mem_ker.mp ha,zero_mul]

theorem no_regular (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker p))
    (hc : Commutes D) (hv : ∀ i j, D i (v j) = D j (v i))
    (hp : ∀ i a, D i (p a) = p (horizontal q i a))
    (h : transport p 1 v y (fun i s => D i (y s))) : y = 0 := by
  funext s
  obtain ⟨a,ha,he⟩ := full_residue hn hq (RingHom.ker_isPrime p) ht
    (show valueRow q s ∈ Top n q from Submodule.mem_top)
  have hh := read_vanish hc hv hp h he
  rw [read_smul,read_value (covariant_commute hc hv)] at hh
  exact (mul_eq_zero.mp hh).resolve_left ha

lemma divide_phase {a : K} (ha : a ≠ 0)
    (h : closedPhase a v (fun i => D i a) (fun i j => D i (v j))) (i j : Fin n) :
    D i (v j / a) = D j (v i / a) := by
  have he (i j : Fin n) : D i (v j) =
      a * D i (v j / a) + (v j / a) * D i a := by
    conv_lhs => rw [← mul_div_cancel₀ (v j) ha]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  have hi := h i j
  dsimp only at hi
  rw [he i j,he j i] at hi
  field_simp at hi
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  linear_combination hi

omit [CharZero K] in
lemma divide_transport {a : K} (ha : a ≠ 0)
    {z : Fin n → SymSlot n → K} (h : transport p a v y z) :
    transport p 1 (fun i => v i / a) y z := by
  intro k
  apply mul_left_cancel₀ ha
  dsimp only
  rw [mul_zero,mul_add,one_mul,Finset.mul_sum]
  refine Eq.trans (congrArg (a * second p y k + ·) ?_) (h k)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

lemma commute_extension {A : Type} [CommRing A] [Algebra ℚ A] {π : A →+* K}
    {E : Fin n → Derivation ℚ A A} (hf : Slice.Fractions π) (hc : Commutes E)
    (he : ∀ i x, D i (π x) = π (E i x)) : Commutes D := by
  intro i j x
  obtain ⟨a,b,ha,hb⟩ := hf x
  have h (z : A) : D i (D j (π z)) = D j (D i (π z)) := by
    simp only [he,hc i j]
  have hh : D i (D j (π a * x)) = D j (D i (π a * x)) := by
    rw [← hb]
    exact h b
  simp only [Derivation.leibniz,smul_eq_mul,map_add,h a] at hh
  apply mul_left_cancel₀ ha
  linear_combination hh

end Gromov.CurvedNonlinear.Characteristic.Simple
end
