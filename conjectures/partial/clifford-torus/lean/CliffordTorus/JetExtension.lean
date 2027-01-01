module

public import CliffordTorus.OrderedRows

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus.Ordered

open Gromov Gromov.Curved Gromov.Curved.Conormal Gromov.Universal

abbrev Rows (R : Type) [CommRing R] := Universal.Slot 3 →₀ R

variable {R A : Type} [CommRing R] [CommRing A]

def push (p : A →+* R) : Rows A →+ Rows R :=
  Finsupp.mapRange.addMonoidHom p.toAddMonoidHom

theorem push_smul (p : A →+* R) (a : A) (v : Rows A) :
    push p (a • v) = p a • push p v := by
  ext i
  change p ((a • v) i) = (p a • push p v) i
  rw [smul_apply, smul_eq_mul, map_mul, smul_apply, smul_eq_mul]
  rfl

variable [Algebra ℚ R] (p : Base →+* R) (D : Axis → Derivation ℚ R R)

def prolong (i : Axis) : Rows R →+ Rows R :=
  Finsupp.mapRange.addMonoidHom (D i).toLinearMap.toAddMonoidHom +
    Finsupp.mapDomain.addMonoidHom (inc i)

theorem product (i : Axis) (a : R) (v : Rows R) :
    prolong D i (a • v) = D i a • v + a • prolong D i v := by
  change Finsupp.mapRange (D i) (map_zero _) (a • v) + Finsupp.mapDomain (inc i) (a • v) =
    D i a • v + a • (Finsupp.mapRange (D i) (map_zero _) v + Finsupp.mapDomain (inc i) v)
  rw [Finsupp.mapDomain_smul, smul_add, ← add_assoc]
  congr 1
  apply Finsupp.ext
  intro s
  simp only [Finsupp.mapRange_apply, smul_apply, add_apply,
    smul_eq_mul, Derivation.leibniz]
  rw [add_comm, mul_comm (v s)]

variable (hd : ∀ i x, D i (p x) = p (rationalTotal 7 i x))

include hd in
theorem push_next (i : Axis) (v : Row 3 7) :
    prolong D i (push p v) = push p (next 7 i v) := by
  rw [next_apply, map_add]
  change Finsupp.mapRange (D i) (map_zero _) (push p v) + Finsupp.mapDomain (inc i)
      (Finsupp.mapRange p (map_zero _) v) = _ + _
  rw [Finsupp.mapDomain_mapRange _ _ _ _ (map_add p)]
  congr 1
  ext a
  exact hd i (v a)

def extended : Submodule R (Rows R) :=
  Submodule.span R (push p '' (equations (F 3 7) : Set (Row 3 7)))

omit [Algebra ℚ R] in
theorem push_mem {v : Row 3 7} (hv : v ∈ equations (F 3 7)) :
    push p v ∈ extended p := Submodule.subset_span ⟨v,hv,rfl⟩

include hd in
theorem extended_system :
    Stack.Equations D (prolong D) (extended p) (fun k i => p (first k i))
      (fun k i j => p (second k i j)) Sym2.mk (fun r => push p (value r)) := by
  refine ⟨⟨product D,?_⟩,?_⟩
  · intro i v hv
    unfold extended at hv
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨w,hw,rfl⟩ := h
      rw [push_next p D hd]
      exact push_mem p (equations_closed _ _ _ hw)
    | zero => simp
    | add v w _ _ hv hw =>
      rw [map_add]
      exact (extended p).add_mem hv hw
    | smul a v hv ih =>
      rw [product]
      exact (extended p).add_mem ((extended p).smul_mem _ hv) ((extended p).smul_mem _ ih)
  · intro k
    have h := push_mem p (system.row k)
    simp only [Stack.zeroth, map_add, map_sum, push_smul, ← push_next p D hd] at h
    exact h

omit [Algebra ℚ R] in
theorem restrict_mem (r : R →+* Base) (hr : ∀ x, r (p x) = x)
    {v : Rows R} (hv : v ∈ extended p) :
    push r v ∈ equations (F 3 7) := by
  unfold extended at hv
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨w,hw,rfl⟩ := h
    have he : push r (push p w) = w := Finsupp.ext fun i => hr (w i)
    rwa [he]
  | zero => simp
  | add v w _ _ hv hw =>
    rw [map_add]
    exact (equations _).add_mem hv hw
  | smul a v _ ih =>
    rw [push_smul]
    exact (equations _).smul_mem _ ih

include hd in
theorem universal_of_prime (r : R →+* Base) (hr : ∀ x, r (p x) = x)
    (hc : Commutes D) {P : Ideal Base} (hp : P.IsPrime)
    (exclude : ∀ J, JetPrime D (P.comap r) J →
      (∀ a b : CliffordTorus.Slot → Fin 7 → R, (∀ l j, ∑ k, a l k * p (first k j) = 0) →
        minor (fun k i => p (first k i)) (fun k i j => p (second k i j)) Sym2.mk a b ∈ J) → False)
    (hlive : ∃ b ∈ Universal.ideal 3 7, ¬ stays (rationalTotal 7) P b) :
    ∃ b ∈ Universal.ideal 3 7, b ∉ P := by
  rw [← normalized] at hlive ⊢
  obtain ⟨b,hb,hl⟩ := hlive
  have he (l : List Axis) (x : Base) : repeatD D l (p x) = p (repeatD (rationalTotal 7) l x) := by
    induction l generalizing x with
    | nil => rfl
    | cons i l ih => rw [repeatD, hd, ih, repeatD]
  have hs : ¬ stays D (P.comap r) (p b) := by
    intro hs
    apply hl
    intro l
    have h := hs l
    rwa [Ideal.mem_comap, he, hr] at h
  have hm : p b ∈ Gromov.multipliers (extended p) (fun s => push p (value s)) := by
    intro s
    rw [← push_smul]
    exact push_mem _ (hb s)
  have hx : ∃ a ∈ Gromov.multipliers (extended p) (fun s => push p (value s)),
      a ∉ P.comap r := by
    by_contra! h
    obtain ⟨J,hJ,hminor⟩ := jet_prime_of_failure (extended_system p D hd) hc
      (Ideal.comap_isPrime P r (H := hp)) (fun _ hx => h _ hx) ⟨_,hm,hs⟩
    exact exclude J hJ hminor
  obtain ⟨a,ha,hn⟩ := hx
  refine ⟨r a,?_,hn⟩
  intro s
  have hh := restrict_mem p r hr (ha s)
  rw [push_smul, show push r (push p (value s)) = value s from
    Finsupp.ext fun i => hr (value s i)] at hh
  exact hh

include hd in
theorem universal_multiplier (r : R →+* Base) (hr : ∀ x, r (p x) = x)
    (hc : Commutes D) {P : Ideal Base} (hp : P.IsPrime)
    (frame : FlatFrame D (P.comap r) (fun k i => p (first k i))
      (fun k i j => p (second k i j)))
    (hlive : ∃ b ∈ Universal.ideal 3 7, ¬ stays (rationalTotal 7) P b) :
    ∃ b ∈ Universal.ideal 3 7, b ∉ P := by
  exact universal_of_prime p D hd r hr hc hp (fun _ => frame_exclusion frame) hlive

end CliffordTorus.Ordered
end
