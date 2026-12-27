module

public import SquareGap.Range.FaceProduct


@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Gromov.Quantum.ThermalScale (ci cp cp_pos)
open Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
set_option maxRecDepth 8192

variable {p q r s : Tile} {e : Edge} {b : ℝ}
variable {F G : Site → ℝ}

lemma other_three (hr : r ∈ faces) (hp : p ∈ faces) (hq : q ∈ faces) (hs : s ∈ faces)
    (a : r ≠ p) (b : r ≠ q) (c : r ≠ s) :
    ∃ e ∈ links r, e ∉ links p ∧ e ∉ links q ∧ e ∉ links s := by
  obtain ⟨e,he,h⟩ := edge_outside hr {p,q,s}
    (by simp [insert_subset_iff,singleton_subset_iff,hp,hq,hs]) (by simp [a,b,c]) (by
      have := card_insert_le p {q,s}
      have := card_insert_le q {s}
      have := card_singleton s
      omega)
  exact ⟨e,he,h p (by simp),h q (by simp),h s (by simp)⟩

lemma Shape.exclude (h : Shape p q F) (hp : p ∈ faces) (hq : q ∈ faces)
    (hr : r ∈ faces) (hs : s ∈ faces) (hn : r ∉ ({p,q} : Finset _)) :
    (∫ U, F U * tilePair r s U ∂ν) = 0 := by
  simp only [mem_insert,mem_singleton,not_or] at hn
  by_cases n : r = s
  · subst s
    obtain ⟨e,he,a,b,_⟩ := other_three hr hp hq hp hn.1 hn.2 hn.1
    exact integral_vanishes h.cont (pair_cont _ _) (h.outside a b) (double_vanishes hr he)
  obtain ⟨e,he,a,b,c⟩ := other_three hr hp hq hs hn.1 hn.2 n
  exact integral_vanishes h.cont (pair_cont _ _) (h.outside a b) (single_vanishes hr he c)

lemma Shape.restrict (h : Shape p q F) (hp : p ∈ faces) (hq : q ∈ faces) :
    (∫ U, F U * centeredSquare U ∂ν) =
      ∑ r ∈ ({p,q} : Finset Tile), ∑ s ∈ ({p,q} : Finset Tile),
        ∫ U, F U * tilePair r s U ∂ν := by
  have t : ({p,q} : Finset Tile) ⊆ faces := by simp [insert_subset_iff,singleton_subset_iff,hp,hq]
  have g (r s : Tile) : Continuous (fun X => F X * tilePair r s X) := h.cont.mul (pair_cont r s)
  have k (r : Tile) :
      Continuous (fun X => ∑ s ∈ faces, F X * tilePair r s X) :=
    continuous_finsetSum faces fun s _ => g r s
  simp_rw [← pair_sum, Finset.mul_sum]
  rw [integral_finsetSum (f := fun r X => ∑ s ∈ faces, F X * tilePair r s X)
    _ (fun r _ => ci (k r))]
  simp_rw [fun r => integral_finsetSum (μ := ν) (f := fun s X => F X * tilePair r s X) faces (fun s _ => ci (g r s))]
  symm
  trans ∑ r ∈ ({p,q} : Finset Tile), ∑ s ∈ faces, ∫ U, F U * tilePair r s U ∂ν
  · refine sum_congr rfl fun r hr => sum_subset t ?_
    intro s hs hn
    rw [swap_product]
    exact h.exclude hp hq hs (t hr) hn
  exact sum_subset t fun r hr hn => sum_eq_zero fun s hs => h.exclude hp hq hr hs hn

lemma Shape.diagonal (h : Shape p p F) (hp : p ∈ faces) :
    (∫ U, F U * centeredSquare U ∂ν) = ∫ U, F U * tilePair p p U ∂ν := by
  simpa only [insert_eq_of_mem (mem_singleton_self _),sum_singleton] using h.restrict hp hp

lemma Shape.mixed (h : Shape p q F) (hp : p ∈ faces) (hq : q ∈ faces) (hn : p ≠ q) :
    (∫ U, F U * centeredSquare U ∂ν) = 2 * ∫ U, F U * tilePair p q U ∂ν := by
  obtain ⟨i,hi,ki⟩ := clean hp hq hn
  obtain ⟨j,hj,kj⟩ := clean hq hp hn.symm
  have a : (∫ U, F U * tilePair p p U ∂ν) = 0 := by
    simp_rw [mul_comm (F _)]
    exact integral_vanishes (pair_cont _ _) h.cont (fixed_pair kj kj) (h.right kj hj)
  have b : (∫ U, F U * tilePair q q U ∂ν) = 0 := by
    simp_rw [mul_comm (F _)]
    exact integral_vanishes (pair_cont _ _) h.cont (fixed_pair ki ki) (h.left hi ki)
  rw [h.restrict hp hq]
  simp only [sum_insert (show p ∉ ({q} : Finset Tile) by simp [hn]),sum_singleton,
    a,b,zero_add,add_zero,swap_product q p,two_mul]

def allPairs (f : Tile → Tile → Site → ℝ) (X : Site) :=
  ∑ p ∈ faces, ∑ q ∈ faces, f p q X

lemma square_cont : Continuous centeredSquare :=
  (continuous_spAction.pow 2).sub continuous_const

lemma all_cont {f : Tile → Tile → Site → ℝ}
    (h : ∀ p ∈ faces, ∀ q ∈ faces, Continuous (f p q)) :
    Continuous (allPairs f) :=
  continuous_finsetSum faces fun p hp => continuous_finsetSum faces (h p hp)

lemma sum_pairs {f : Tile → Tile → Site → ℝ}
    (h : ∀ p ∈ faces, ∀ q ∈ faces, Continuous (f p q)) :
    (∫ U, allPairs f U ∂ν) = ∑ p ∈ faces, ∑ q ∈ faces, ∫ U, f p q U ∂ν := by
  unfold allPairs
  rw [integral_finsetSum (f := fun p U => ∑ q ∈ faces, f p q U)
    _ (fun p hp => ci (continuous_finsetSum _ (h p hp)))]
  exact sum_congr rfl fun p hp => integral_finsetSum _ (fun q hq => ci (h p hp q hq))

lemma sum_product_pairs {f : Tile → Tile → Site → ℝ} (h : ∀ p ∈ faces, ∀ q ∈ faces, Continuous (f p q))
    (a b c : ℝ)
    (ha : ∀ p ∈ faces, (∫ U, f p p U * centeredSquare U ∂ν) = a)
    (hb : ∀ p ∈ faces, ∀ q ∈ faces, p ≠ q → (links p ∩ links q).Nonempty →
        (∫ U, f p q U * centeredSquare U ∂ν) = b)
    (hc : ∀ p ∈ faces, ∀ q ∈ faces, p ≠ q → ¬(links p ∩ links q).Nonempty →
        (∫ U, f p q U * centeredSquare U ∂ν) = c) :
    (∫ U, allPairs f U * centeredSquare U ∂ν) = 192 * (a + 12*b + 179*c) := by
  have g : (fun U => allPairs f U * centeredSquare U) =
      allPairs (fun p q U => f p q U * centeredSquare U) := by
    funext U
    simp only [allPairs,sum_mul]
  rw [g,sum_pairs (f := fun p q U => f p q U * centeredSquare U) (fun p hp q hq => (h p hp q hq).mul square_cont)]
  refine (sum_congr rfl (fun p hp => pair_totals hp _ a b c (ha p hp) (hb p hp) (hc p hp))).trans ?_
  rw [sum_const,count_faces,nsmul_eq_mul]
  norm_num

end Results.YMSquareBound.Range.Cubic
