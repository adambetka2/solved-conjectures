module

public import Gromov.CurvedNonlinear.Tools.AxisKernel
public import Gromov.CurvedNonlinear.Tools.VerticalOrbit
public import Gromov.CurvedNonlinear.Tools.DiagonalFrame

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

abbrev stalk (p : Pol n q →+* K) (ξ : Fin n → K) :=
  sat (Graded.leading n q) (RingHom.ker_isPrime (eval₂Hom p ξ))

omit [CharZero K] in
lemma missing (ha : ann n q ≤ RingHom.ker (eval₂Hom p ξ)) :
    ∃ s : SymSlot n, basic q s ∉ stalk p ξ := by
  by_contra! h
  have hh : ⊤ ≤ stalk p ξ := by
    intro u _
    rw [← Graded.basis_sum u]
    exact Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (h s))
  obtain ⟨f,hf,hg⟩ := clear_finite (RingHom.ker_isPrime _) (Module.Finite.fg_top) hh
  exact hf (ha (Graded.ann_of fun s => hg (basic q s) Submodule.mem_top))

def principalAt (a : Probe n q) (i : Fin n) (k : ℕ) (s : SymSlot n) : Vec n q :=
  ((diffAxis q i)^[k] (minor U H Sym2.mk a.c a.d)) • basic q s

def breaks (p : Pol n q →+* K) (ξ : Fin n → K) (s : SymSlot n)
    (i : Fin n) (a : Probe n q) :=
  ∃ k < a.order, (∀ j ≤ k, principalAt a i j s ∈ stalk p ξ) ∧
    principalAt a i (k+1) s ∉ stalk p ξ

omit [CharZero K] in
theorem first_break {s : SymSlot n} (hs : basic q s ∉ stalk p ξ)
    {i : Fin n} {a : Probe n q} (ha : eval₂Hom p ξ (a.read i) ≠ 0) : breaks p ξ s i a := by
  classical
  have hm : ∃ k, principalAt a i k s ∉ stalk p ξ :=
    ⟨a.order,fun h => hs (cancel_sat (RingHom.ker_isPrime _) (t := a.read i) ha h)⟩
  have hx : Nat.find hm ≤ a.order :=
    Nat.find_min' hm (fun h => hs (cancel_sat (RingHom.ker_isPrime _) (t := a.read i) ha h))
  have hl := Nat.find_spec hm
  have hr (j) (hj : j < Nat.find hm) : principalAt a i j s ∈ stalk p ξ :=
    of_not_not (Nat.find_min hm hj)
  generalize Nat.find hm = k at hx hl hr
  cases k with
  | zero =>
    exact (hl (le_sat _ _ (Graded.minor_mem _ _ a.normal (basic q s)))).elim
  | succ k => exact ⟨k,hx,fun j hj => hr _ (by omega),hl⟩

def detects (T : Finset (Probe n q)) :=
  ∀ (K : Type) [Field K] (p : Pol n q →+* K) (ξ : Fin n → K),
    ¬Ambient.Tests (RingHom.ker p) → ξ ≠ 0 → ∀ i : Fin n, ∃ a ∈ T, eval₂Hom p ξ (a.read i) ≠ 0

def Probe.scalar (a : Probe n q) := minor U H Sym2.mk a.c a.d

lemma Probe.low (a : Probe n q) :
    a.scalar ∈ Coisotropic.low n q := by
  intro l u j hj
  apply fixed_det (symbolMatrix U H Sym2.mk a.c a.d)
  apply symbol_fixed a.fixedC a.fixedD (move_U _ _ _)
  intro k r s
  change Ambient.motion _ _ j (H k r s) = 0
  simp [move_H,hj.ne']

def minorTests (n q : ℕ) :=
  Constraint (Probe.scalar (n := n) (q := q)) (Ideal.span (Set.range Probe.scalar))

lemma minor_test (h : minorTests n q F) : tests n q F := by
  let op (a : Probe n q) : operators n q := ⟨a.scalar,actual _ (Graded.minor_mem _ _ a.normal)⟩
  let A := fun a : operators n q => a.val
  have hh : Ideal.span (Set.range (Probe.scalar (n := n) (q := q))) ≤ ann n q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Graded.minor_mem _ _ a.normal
  change Constraint A (ann n q) F
  unfold minorTests at h
  induction h with
  | start hg => exact .start (hh hg)
  | speed a ha i => exact Constraint.speed (A := A) (J := ann n q) (op a) ha i
  | bracket a _ ih => exact Constraint.bracket (A := A) (op a) ih
  | transport a ha _ ih => exact Constraint.transport (A := A) (op a) ha ih

def obstruction (T : Finset (Probe n q)) (p : Pol n q →+* K) (ξ : Fin n → K) :=
  (∀ G, minorTests n q G → eval₂Hom p ξ G = 0) ∧
    ∃ s : SymSlot n, ∀ i : Fin n, ∃ a ∈ T, breaks p ξ s i a

variable {T : Finset (Probe n q)}

theorem obstructed (hn : 0 < n) (hq : slots n < q) (hT : detects T)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (ha : ann n q ≤ RingHom.ker (eval₂Hom p ξ)) : obstruction T p ξ := by
  obtain ⟨s,hs⟩ := missing ha
  refine ⟨fun _ h => test_zero hn hq ht hz ha (minor_test h),s,fun i => ?_⟩
  obtain ⟨a,ha,hv⟩ := hT K p ξ ht hz i
  exact ⟨a,ha,first_break hs hv⟩

variable {L : Type} [Field L] (p : Pol n q →+* K) (j : K →+* L) (η : Fin n → L)

theorem exact_at (hn : 0 < n) (hq : slots n < q) (hT : detects T)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : η ≠ 0)
    (h : ¬obstruction T (j.comp p) η) : Frame.exactCover p j η := by
  have : CharZero L := (RingHom.charZero_iff j.injective).mp inferInstance
  apply Frame.exact_of_outside
  exact fun ha => h (obstructed hn hq hT (by rwa [RingHom.ker_comp_of_injective p j.injective]) hz ha)

theorem exact_of_test (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : η ≠ 0)
    (hf : tests n q F) (hv : eval₂Hom (j.comp p) η F ≠ 0) : Frame.exactCover p j η := by
  have : CharZero L := (RingHom.charZero_iff j.injective).mp inferInstance
  apply Frame.exact_of_outside
  exact fun ha => hv (test_zero hn hq (by rwa [RingHom.ker_comp_of_injective p j.injective]) hz ha hf)

theorem exact_of_minor (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : η ≠ 0)
    (a : Probe n q) (i : Fin n)
    (hv : eval₂Hom (j.comp p) η (pderiv i a.scalar) ≠ 0) : Frame.exactCover p j η :=
  exact_of_test p j η hn hq ht hz (speed_test (Graded.minor_mem _ _ a.normal) a.low i) hv

end Gromov.CurvedNonlinear.Characteristic.Flow
end
