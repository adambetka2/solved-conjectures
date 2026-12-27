module

public import SquareGap.Range.CenterSigns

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

lemma kernel_product (b : ℝ) (x u : SU2) :
    kernel b x u * kernel (-b) x u =
    1 / single b ^ 2 - 1 - kernel b x u - kernel (-b) x u := by
  have h : density b x u * density (-b) x u = 1 / single b ^ 2 := by
    rw [density,density,single_neg,div_mul_div_comm,← Real.exp_add,neg_mul,
      add_neg_cancel,Real.exp_zero,sq]
  unfold kernel
  linarith

lemma kernel_cross (b : ℝ) (x : SU2) :
    (∫ u, kernel b x u * kernel (-b) x u ∂su2Haar) = 1 / single b ^ 2 - 1 := by
  simp_rw [kernel_product]
  have h := integrable_haar (kernel_fixed b x)
  rw [integral_sub, integral_sub, kernel_integral, kernel_integral]
  · simp
  · exact integrable_const _
  · exact h
  · exact (integrable_const _).sub h
  exact integrable_haar (kernel_fixed _ _)

lemma sym_second (b : ℝ) (x : SU2) :
    (∫ u, ((1 / 2 : ℝ) * (kernel b x u + kernel (-b) x u)) ^ 2 ∂su2Haar) = symVar b := by
  have h (u : SU2) :
      ((1 / 2 : ℝ) * (kernel b x u + kernel (-b) x u)) ^ 2 =
        (kernel b x u ^ 2 + kernel (-b) x u ^ 2) / 4 + kernel b x u * kernel (-b) x u / 2 := by
    ring
  have f := kernel_fixed b x
  have g := kernel_fixed (-b) x
  simp_rw [h]
  rw [integral_add, integral_div, integral_div, integral_add, second_moment,
    second_moment, kernel_cross, mul_neg, single_neg, single_neg, symVar]
  · ring
  · exact integrable_haar (f.pow 2)
  · exact integrable_haar (g.pow 2)
  · exact integrable_haar (((f.pow 2).add (g.pow 2)).div_const _)
  exact integrable_haar ((f.mul g).div_const _)

theorem symVar_nonneg (b : ℝ) : 0 ≤ symVar b := by
  rw [← sym_second b 1]
  exact integral_nonneg fun u => sq_nonneg _

lemma sym_update (hL : 2 ≤ L) (hT : 2 ≤ T) (hp : p ∈ plaqs L T) (he : e ∈ edges p)
    (b : ℝ) (U : Config4 L T) :
    (∫ u, sym b p (Function.update U e u) ^ 2 ∂su2Haar) = symVar b := by
  obtain ⟨V,v⟩ := hinge_face hL hT hp he
  simp only [sym, _root_.smul_apply, _root_.add_apply, smul_eq_mul, v.action]
  exact sym_second b _

def squares (b : ℝ) (A : Finset (Plaq L T)) : Fun (Link4 L T) :=
  ∏ p ∈ A, (sym b p) ^ 2

lemma squares_fixed (b : ℝ) (hf : Fresh A e) (U : Config4 L T) (u : SU2) :
    squares b A (Function.update U e u) = squares b A U := by
  rw [squares, _root_.prod_apply, _root_.prod_apply]
  refine prod_congr rfl fun p hp => ?_
  have h (c : ℝ) : excess c p (Function.update U e u) = excess c p U :=
    (plaquettes L T c).on p e (hf p hp) U u
  simp only [sym, _root_.pow_apply, _root_.smul_apply, _root_.add_apply, h]

lemma square_peel (hL : 2 ≤ L) (hT : 2 ≤ T) (hx : X ⊆ plaqs L T)
    (hc : Connected X) (ha : A ⊆ X) (hn : A ≠ X) (b : ℝ) :
    haar (squares b A) = symVar b ^ A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A = ∅
    · simp [h, squares, haar_one]
    obtain ⟨e,⟨p,hp,he,hu⟩,_⟩ := hc A ha (ne_empty_iff_nonempty.mp h) hn
    have hf : Fresh (A.erase p) e :=
      fun q hq hqe => (mem_erase.mp hq).1 (hu q (mem_erase.mp hq).2 hqe)
    have hsub := (erase_subset p A).trans ha
    have hne : A.erase p ≠ X := fun k => (notMem_erase p A) (k.symm ▸ ha hp)
    have his := ih (A.erase p) (erase_ssubset hp) hsub hne
    have hprod : squares b A = (sym b p) ^ 2 * squares b (A.erase p) :=
      (mul_prod_erase A (fun q => (sym b q) ^ 2) hp).symm
    rw [hprod, haar, integral_split e]
    simp_rw [_root_.mul_apply, _root_.pow_apply, squares_fixed b hf, integral_mul_const,
      sym_update hL hT (hx (ha hp)) he, integral_const_mul]
    change symVar b * haar (squares b (A.erase p)) = _
    rw [his, ← pow_succ', card_erase_add_one hp]

lemma haar_cs {E : Type*} [Fintype E] [DecidableEq E] (F G : Fun E) :
    haar (F * G) ^ 2 ≤ haar (F ^ 2) * haar (G ^ 2) := by
  have h (r : ℝ) : 0 ≤ haar (F ^ 2) * (r * r) + (2 * haar (F * G)) * r + haar (G ^ 2) := by
    rw [show (2 * haar (F * G)) * r = haar (F * G) * (2*r) by ring]
    unfold haar
    rw [← integral_mul_const, ← integral_mul_const, ← integral_add, ← integral_add]
    · refine integral_nonneg fun U => ?_
      simp only [Pi.zero_apply, _root_.pow_apply, _root_.mul_apply]
      nlinarith only [sq_nonneg (F U * r + G U)]
    · exact ((Results.YMSurfaceGap.integrable _).mul_const _).add
        ((Results.YMSurfaceGap.integrable _).mul_const _)
    · exact Results.YMSurfaceGap.integrable _
    · exact (Results.YMSurfaceGap.integrable _).mul_const _
    · exact (Results.YMSurfaceGap.integrable _).mul_const _
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

lemma proper_square (hL : 2 ≤ L) (hT : 2 ≤ T) (hx : X ⊆ plaqs L T)
    (hc : Connected X) (ha : A ⊆ X) (hn : A ≠ X) (b : ℝ) :
    haar ((∏ p ∈ A, sym b p) ^ 2) = symVar b ^ A.card := by
  rw [← prod_pow]
  exact square_peel hL hT hx hc ha hn b

theorem odd_bound : OddBound := by
  intro L T _ _ hL hT X hx hn hc he b
  have hi : ∀ A ⊆ X, A.Nonempty → ¬ Count.EvenFaces A := by
    intro A ha hp h
    by_cases hf : A = X
    · exact he (hf ▸ h)
    exact Count.proper_odd hc A ha hp hf h
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < X.card)
  have heq : ({p} : Finset (Plaq L T)) ≠ X := by
    intro h
    rw [← h, card_singleton] at hn
    omega
  have hn' : X.erase p ≠ X := fun k => (notMem_erase p X) (k.symm ▸ hp)
  have h := haar_cs (∏ q ∈ ({p} : Finset (Plaq L T)), sym b q) (∏ q ∈ X.erase p, sym b q)
  rw [proper_square hL hT hx hc (singleton_subset_iff.mpr hp) heq,
    proper_square hL hT hx hc (erase_subset _ _) hn', ← pow_add, card_singleton,
    Nat.add_comm, card_erase_add_one hp, prod_singleton, mul_prod_erase _ _ hp] at h
  rw [even_reduction hL hT hx hi]
  exact h

end Results.YMSquareBound.Range.Sheet
