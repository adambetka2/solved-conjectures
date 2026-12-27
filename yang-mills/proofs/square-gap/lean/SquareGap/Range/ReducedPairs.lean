module

public import SquareGap.Range.MarginalError
public import SquareGap.Range.CorrelationAngle
public import SquareGap.FieldTable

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

namespace Results.YMSquareBound.Range

def PriceLimit (m e t p q : ℝ) : Prop :=
  m ≤ t ∧ m ≤ p ∧ e ≤ q

def Reduced (S : Fun (Fin 4)) (A : Finset (Fin 4)) {i j : Fin 4} (hij : i ≠ j)
    (h : Fin 4 → Fin 4 → ℝ) (b e : ℝ) : Prop :=
  0 ≤ e ∧ ∃ (T : Fun (Fin 4)),
    (∀ F : Fun (Fin 4), (∀ k ∉ insert i (insert j A), Free F k) → gibbsExpect S F = gibbsExpect T F) ∧
    (∀ k ∉ insert i (insert j A), Free T k) ∧
    ∀ V (s : Fin 2 → ℝ), (∀ a, 0 ≤ s a) →
      (∀ a, s a = 0 ∨ s a + b ≤ size h (pairing i j hij a)) →
      Linked (fibre T (pairing i j hij) V) (reach b s + e)

variable {b θ t q e m p : ℝ} {h : Fin 4 → Fin 4 → ℝ} {i j k l : Fin 4} {A : Finset (Fin 4)}

theorem Reduced.estimate {S : Fun (Fin 4)} {hij : i ≠ j} (r : Reduced S A hij h θ e)
    (hi : i ∉ A) (hj : j ∉ A) (h0 : 0 ≤ θ) (hm : θ ≤ m) (rate : PriceLimit m e t p q)
    {lo s : Fin 4 → ℝ} (low : ∀ a, lo a ≤ size h a) (rooted : ∀ a, root (max (lo a - t) 0) ≤ s a) :
    (layers S).Bound A i j (p * (s i * s j) + q) := by
  obtain ⟨e0,T,same,free,link⟩ := r
  let d := fun a => max (lo a - t) 0
  have pos := mul_nonneg h0 (mul_pos (root_pos (d i)) (root_pos (d j))).le
  obtain ⟨mt, hp, hq⟩ := rate
  have g : (layers S).Bound A i j (θ * (root (d i) * root (d j)) + e) := by
    refine bound_of_linked hij hi hj (add_nonneg pos e0) same free fun V => ?_
    let k := fun a => d (pairing i j hij a)
    exact link V k (fun a => le_max_right _ _) (fun a => gate (hm.trans mt) (low _))
  exact g.weaken (add_le_add (prod_le h0 (hm.trans hp) (rooted i) (rooted j)) hq)

lemma pairing_off (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (a : Fin 2) :
    pairing i j hij a ≠ k := by
  rcases pairing_cases hij a with h|h
  · rw [h]; exact hki.symm
  · rw [h]; exact hkj.symm

open Direction (width width_nn)

theorem reduced_single (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hb : 0 ≤ b) (hB : b ≤ 13/20) (hs : ∀ a, size h a ≤ 13/4) :
    Reduced (squareAction b h) {l} hij h (drop b (size h (last i j l)))
      (3/4 * width b (size h (last i j l))) := by
  obtain ⟨hki, hkj, hkl, cover⟩ := last_spec i j l hij hil hjl
  let k := last i j l
  have out : k ∉ insert i (insert j ({l} : Finset (Fin 4))) := by simp [k, hki, hkj, hkl]
  refine ⟨mul_nonneg (by norm_num) (width_nn _ _),marg (squareAction b h) k,
    fun F hf => (expect_marg _ _ (hf k out)).symm, ?_, fun V =>
    Direction.pair_error k _ V hb hB hs (pairing_off hij hki hkj)⟩
  intro a ha
  have e : a = k := by
    simp only [mem_insert, mem_singleton, not_or] at ha
    exact (((cover a).resolve_left ha.1).resolve_left ha.2.1).resolve_left ha.2.2
  rw [e]
  exact marg_update _ _

def doubleCost (b r s t : ℝ) : ℝ :=
  dampedError (77/100 * width b r) (width b r) t + 7/10 * width (drop b r) s

theorem reduced_double
    (hij : i ≠ j) (hkl : k ≠ l) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (cover : ∀ a, a = i ∨ a = j ∨ a = k ∨ a = l)
    (hb : 0 ≤ b) (hB : b ≤ 13/20) (hs : ∀ a, size h a ≤ 13/4)
    (ht : size h l + drop b (size h k) ≤ t) :
    Reduced (squareAction b h) ∅ hij h (drop (drop b (size h k)) (size h l))
      (doubleCost b (size h k) (size h l) t) := by
  have k0 : 0 ≤ size h k := Real.sqrt_nonneg _
  have l0 : 0 ≤ size h l := Real.sqrt_nonneg _
  obtain ⟨p,hp,hθ⟩ := Direction.first_fit hb hB k0 (hs k)
  have θ0 := drop_nonneg hb k0
  obtain ⟨n, c, near⟩ := p.second hkl (by linarith) ht θ0
  have d0 := (abs_nonneg _).trans (near (fun _ => 1))
  have a0 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 7/10) (width_nn (drop b (size h k)) (size h l))
  refine ⟨add_nonneg d0 a0, marg (marg (squareAction b h) k) l, ?_, ?_, ?_⟩
  · intro F hf
    exact ((expect_marg _ _ (hf l (by simp [hli, hlj]))).trans (expect_marg _ _ (hf k (by simp [hki, hkj])))).symm
  · intro a ha
    simp only [mem_insert, notMem_empty, or_false, not_or] at ha
    rcases ((cover a).resolve_left ha.1).resolve_left ha.2 with rfl|rfl
    · exact marg_free hkl.symm (marg_update _ _)
    · exact marg_update _ _
  · intro V s hz strong
    have link := Direction.second_error l (pairing i j hij) (Function.update V k n)
      θ0 hθ hs (pairing_off hij hli hlj) s hz strong
    have φ0 := drop_nonneg θ0 l0
    obtain ⟨_,w,f⟩ := Direction.second_fit θ0 hθ l0 (hs l)
    have small := Direction.reach_le s hz φ0
    unfold doubleCost
    rw [add_comm (dampedError _ _ _),← add_assoc]
    refine Angle.tilt link (add_nonneg (reach_nonneg φ0 s) a0) (by linarith only [small,w,f])
      d0 (c := c) fun u => ?_
    have e := near (Function.extend (pairing i j hij) u V)
    rw [extend_off (pairing_off hij hki hkj)] at e
    exact e

end Results.YMSquareBound.Range
