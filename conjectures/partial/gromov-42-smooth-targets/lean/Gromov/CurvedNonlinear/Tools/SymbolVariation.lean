module

public import Gromov.CurvedNonlinear.Tools.ConnectionVariation
public import Gromov.CurvedNonlinear.Tools.DifferentialSpan

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}

open Gromov.Differential

def symbolD (E : Finset (Address n q)) (j : Outside E) :
    Derivation ℚ (Symb n q) (Symb n q) := Slice.lift (variation E j)

def vectorD (E : Finset (Address n q)) (j : Outside E) :
    Vec n q →+ Vec n q where
  toFun v s := symbolD E j (v s)
  map_zero' := by ext; simp
  map_add' v w := by ext; simp

lemma vector_rule (E : Finset (Address n q)) (j : Outside E) (a : Symb n q) (v : Vec n q) :
    vectorD E j (a • v) = symbolD E j a • v + a • vectorD E j v := by
  funext s
  change symbolD E j (a * v s) = symbolD E j a * v s + a * symbolD E j (v s)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm (v s)]

lemma basic_zero (E : Finset (Address n q)) (s : SymSlot n) (j : Outside E) :
    vectorD E j (Graded.basic q s) = 0 := by
  funext t
  change symbolD E j (Graded.basic q s t) = 0
  rw [Graded.basic]
  by_cases ht : t = s
  · rw [ht,Pi.single_eq_same,Derivation.map_one_eq_zero]
  rw [Pi.single_eq_of_ne ht,map_zero]

lemma variation_C (E : Finset (Address n q)) (l : List (Outside E)) (a : Pol n q) :
    repeatD (symbolD E) l (C a) = C (repeatD (variation E) l a) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [repeatD,repeatD]
    change repeatD (symbolD E) l (dx (variation E i) (C a)) = _
    rw [dx_C,ih]

lemma fresh_symbol (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) (E : Finset (Address n q)) :
    ∃ c ∈ I n q, ∀ J ∈ directions P, C c ∉ core (symbolD E) J := by
  obtain ⟨c,hc,l,hl⟩ := fresh_multiplier hn hq hp ht E
  refine ⟨c,hc,fun J hJ h => hl ?_⟩
  have hh : repeatD (symbolD E) l (C c) ∈ J := h l
  rw [variation_C] at hh
  rw [← hJ.2.2.1]
  exact hh

lemma missing_basic (hJ : J ∈ directions P) :
    ∃ s, Graded.basic q s ∉ sat (Graded.leading n q) hJ.1 := by
  by_contra! h
  exact annihilator_le hJ.1 h (fun _ hf => hJ.2.1 (Graded.ann_of hf))

abbrev fixedSpan (E : Finset (Address n q)) :=
  constants (vectorD E) (Graded.leading n q)

theorem beyond_fixed (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) (E : Finset (Address n q)) :
    ∃ c ∈ I n q, ∀ J ∈ directions P, ∀ hj : J.IsPrime, ∀ s,
      Graded.basic q s ∉ sat (Graded.leading n q) hj →
      (C c : Symb n q) • Graded.basic q s ∉ sat (fixedSpan E) hj := by
  obtain ⟨c,hc,he⟩ := fresh_symbol hn hq hp ht E
  exact ⟨c,hc,fun J hJ hj s hs =>
    outside_span (vector_rule E) hj hs (basic_zero E s) (he J hJ)⟩

theorem new_variation (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) (hJ : J ∈ directions P) (E : Finset (Address n q)) :
    ∃ j : Outside E, ∃ v ∈ Graded.leading n q, vectorD E j v ∉ sat (Graded.leading n q) hJ.1 := by
  obtain ⟨s,hs⟩ := missing_basic hJ
  obtain ⟨c,hc,he⟩ := fresh_symbol hn hq hp ht E
  exact variation_witness (vector_rule E) hJ.1 hs (basic_zero E s) (he J hJ) (constant_symbol hc _)

def usedJets (v : Vec n q) : Finset (Address n q) :=
  Finset.univ.biUnion (fun s => (v s).support.biUnion (fun a => ((v s).coeff a).vars))

lemma frozen_vector {v : Vec n q} {E : Finset (Address n q)} (h : usedJets v ⊆ E)
    (j : Outside E) : vectorD E j v = 0 := by
  funext s
  change dx (variation E j) (v s) = 0
  ext a : 1
  rw [dx_coeff]
  by_cases ha : a ∈ (v s).support
  · have hh : Sum.inr j.val ∉ ((v s).coeff a).vars := fun hx => j.property
      (h (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨a,ha,hx⟩⟩))
    exact pderiv_eq_zero_of_notMem_vars hh
  rw [notMem_support_iff.mp ha,map_zero]
  rfl

theorem no_finite_list (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) (U : Submodule (Symb n q) (Vec n q)) (hf : U.FG)
    (hl : U ≤ Graded.leading n q) :
    ∃ c ∈ I n q, ∀ J ∈ directions P, ∀ hj : J.IsPrime, ∃ s,
      (C c : Symb n q) • Graded.basic q s ∈ Graded.leading n q ∧
      (C c : Symb n q) • Graded.basic q s ∉ sat U hj := by
  classical
  obtain ⟨T,rfl⟩ := hf
  let E := T.biUnion usedJets
  have he : Submodule.span (Symb n q) (T : Set (Vec n q)) ≤ fixedSpan E := by
    refine Submodule.span_le.mpr fun v hv => Submodule.subset_span
      ⟨hl (Submodule.subset_span hv),frozen_vector ?_⟩
    exact fun _ hh => Finset.mem_biUnion.mpr ⟨v,hv,hh⟩
  obtain ⟨c,hc,ha⟩ := beyond_fixed hn hq hp ht E
  refine ⟨c,hc,fun J hJ hj => ?_⟩
  obtain ⟨s,hs⟩ := missing_basic hJ
  refine ⟨s,constant_symbol hc _,?_⟩
  rintro ⟨a,ha',hw⟩
  exact ha J hJ hj s hs ⟨a,ha',he hw⟩

theorem no_local_basis (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) (hJ : J ∈ directions P)
    (U : Submodule (Symb n q) (Vec n q)) (hf : U.FG) (hl : U ≤ Graded.leading n q) :
    sat U hJ.1 < sat (Graded.leading n q) hJ.1 := by
  obtain ⟨c,_,he⟩ := no_finite_list hn hq hp ht U hf hl
  obtain ⟨_,hs,hw⟩ := he J hJ hJ.1
  refine lt_of_le_not_ge (Local.through hJ.1 (hl.trans (le_sat _ _))) ?_
  exact fun h => hw (h (le_sat _ _ hs))

end Gromov.CurvedNonlinear.Characteristic
end
