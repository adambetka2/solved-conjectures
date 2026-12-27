module

public import SquareGap.Range.ParityTest

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Sheet
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {p : Plaq L T} {A X : Finset (Plaq L T)} {e : Link4 L T}

lemma single_neg (b : ℝ) : single (-b) = single b := by
  have h := integral_su2Haar_mul_left SU2.negOne (fun u => Real.exp (b * SU2.normTrace u))
  simp only [SU2.normTrace_negOne_mul, mul_neg, ← neg_mul] at h
  exact h

lemma dot_center (u v : SU2) : dot (SU2.negOne * u) v = -dot u v := by
  rw [dot_trace, dot_trace, mul_assoc, SU2.normTrace_negOne_mul]

lemma excess_shift (hL : 2 ≤ L) (hT : 2 ≤ T) (hp : p ∈ plaqs L T) (he : e ∈ edges p)
    (b : ℝ) (U : Config4 L T) (u : SU2) :
    excess b p (Function.update U e (SU2.negOne * u)) =
      excess (-b) p (Function.update U e u) := by
  obtain ⟨V,v⟩ := hinge_face hL hT hp he
  rw [v.action, v.action, kernel, kernel, density, density, single_neg, dot_center, mul_neg, neg_mul]

lemma sym_shift (hL : 2 ≤ L) (hT : 2 ≤ T) (hp : p ∈ plaqs L T)
    (e : Link4 L T) (b : ℝ) (U : Config4 L T) (u : SU2) :
    sym b p (Function.update U e (SU2.negOne * u)) = sym b p (Function.update U e u) := by
  simp only [sym, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
  by_cases he : e ∈ edges p
  · rw [excess_shift hL hT hp he, excess_shift hL hT hp he (-b), neg_neg, add_comm]
  have h (c : ℝ) (x : SU2) : excess c p (Function.update U e x) = excess c p U :=
    (plaquettes L T c).on p e he U x
  simp_rw [h]

lemma alt_shift (hL : 2 ≤ L) (hT : 2 ≤ T) (hp : p ∈ plaqs L T)
    (e : Link4 L T) (b : ℝ) (U : Config4 L T) (u : SU2) :
    alt b p (Function.update U e (SU2.negOne * u)) =
      (if e ∈ edges p then -1 else 1) * alt b p (Function.update U e u) := by
  simp only [alt, _root_.smul_apply, _root_.sub_apply, smul_eq_mul]
  split_ifs with he
  · rw [excess_shift hL hT hp he, excess_shift hL hT hp he (-b), neg_neg]
    ring
  have h (c : ℝ) (x : SU2) : excess c p (Function.update U e x) = excess c p U :=
    (plaquettes L T c).on p e he U x
  simp_rw [h, one_mul]

def sector (b : ℝ) (A X : Finset (Plaq L T)) : Fun (Link4 L T) :=
  (∏ p ∈ A, alt b p) * ∏ p ∈ X \ A, sym b p

theorem sector_zero (hL : 2 ≤ L) (hT : 2 ≤ T) (hx : X ⊆ plaqs L T)
    (ha : A ⊆ X) (hn : ¬ Count.EvenFaces A) (b : ℝ) :
    haar (sector b A X) = 0 := by
  obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp hn
  rw [Count.mem_parity] at he
  rw [haar, integral_split e]
  have sign (U : Config4 L T) (u : SU2) :
      sector b A X (Function.update U e (SU2.negOne * u)) =
      -sector b A X (Function.update U e u) := by
    simp only [sector, _root_.mul_apply, _root_.prod_apply]
    have a := prod_congr (s₁ := A) (s₂ := A) rfl
      (fun p hp => alt_shift hL hT (hx (ha hp)) e b U u)
    have c := prod_congr (s₁ := X \ A) (s₂ := X \ A) rfl
      (fun p hp => sym_shift hL hT (hx (mem_sdiff.mp hp).1) e b U u)
    rw [a,c,prod_mul_distrib,← prod_filter,prod_const,he.neg_one_pow]
    ring
  have inner (U : Config4 L T) : (∫ u, sector b A X (Function.update U e u) ∂su2Haar) = 0 := by
    have h := integral_su2Haar_mul_left SU2.negOne (fun u => sector b A X (Function.update U e u))
    simp_rw [sign, integral_neg] at h
    linarith
  simp_rw [inner, integral_zero]

theorem sectors (b : ℝ) (X : Finset (Plaq L T)) :
    weight b X = ∑ A ∈ X.powerset, haar (sector b A X) := by
  have h (p : Plaq L T) : excess b p = alt b p + sym b p := by
    ext U
    simp only [sym, alt, _root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul]
    ring
  unfold weight
  simp_rw [h]
  rw [prod_add, haar_sum]
  rfl

theorem even_reduction : EvenReduction := by
  intro L T _ _ hL hT X hx hi b
  rw [sectors, sum_eq_single_of_mem ∅ (empty_mem_powerset X)]
  · simp [sector]
  exact fun A ha hne => sector_zero hL hT hx (mem_powerset.mp ha)
    (hi A (mem_powerset.mp ha) (ne_empty_iff_nonempty.mp hne)) b

end Results.YMSquareBound.Range.Sheet
