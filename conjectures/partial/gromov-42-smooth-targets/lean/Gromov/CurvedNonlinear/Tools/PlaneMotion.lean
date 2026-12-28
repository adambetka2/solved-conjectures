module

public import Gromov.CurvedNonlinear.Tools.IntegralPlane

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {N : Fin n → Fin n → K} {D : Fin n → Derivation ℚ K K}

omit [CharZero K] in
lemma transverse (h : ChartPlane (Slice.rows p (horizontal q)) N) {f : Pol n q} (hf : p f = 0)
    (i : Fin n) : ∑ j, complementary N i j * p (horizontal q j f) = 0 := by
  have he := congrFun (h.total (Slice.row p (horizontal q) f)
    (Submodule.subset_span ⟨f,hf,rfl⟩)) i
  simp only [sectionAt,Slice.row] at he
  simp only [complementary,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← he]
  exact sub_eq_zero.mpr (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

lemma tracking (h : ChartPlane (Slice.rows p (horizontal q)) N) :
    ∃ D, tracked D p (complementary N) := by
  have he (i : Fin n) : ∃ d : Derivation ℚ K K,
      ∀ f, d (p f) = ∑ j, complementary N i j * p (horizontal q j f) := by
    refine Gromov.Extension.extend (rationalMap p)
      (fun f => ∑ j, complementary N i j * p (horizontal q j f)) ?_ ?_ ?_
      (fun _ hf => transverse h hf i)
    · intro x y
      simp only [map_add,mul_add,Finset.sum_add_distrib]
    · intro x y
      simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,mul_add,Finset.mul_sum,
        Finset.sum_add_distrib]
      simp only [mul_left_comm (complementary N i _)]
      rfl
    intro r
    simp only [Derivation.map_algebraMap,map_zero,mul_zero,Finset.sum_const_zero]
  choose D hD using he
  exact ⟨D,hD⟩

lemma tracked_commutator {w : Fin n → Fin n → K} (h : tracked D p w)
    (i j : Fin n) (f : Pol n q) :
    D i (D j (p f)) - D j (D i (p f)) =
      ∑ k, (D i (w j k) - D j (w i k)) * p (horizontal q k f) := by
  rw [h j f,h i f,map_sum,map_sum]
  simp only [Derivation.leibniz,smul_eq_mul,h i (horizontal q _ f),h j (horizontal q _ f),
    Finset.sum_add_distrib,Finset.mul_sum]
  have hs : (∑ k, ∑ l, w j k * (w i l * p (horizontal q l (horizontal q k f)))) =
      ∑ k, ∑ l, w i k * (w j l * p (horizontal q l (horizontal q k f))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      by rw [commute k l,mul_left_comm]
  rw [hs,add_sub_add_left_eq_sub]
  simp only [sub_mul,Finset.sum_sub_distrib,mul_comm (p _)]

lemma tangent_curvature (h : tracked D p (complementary N)) (i j : Fin n)
    {z : Fin n → K} (hz : z ∈ Slice.rows p (horizontal q)) :
    ∑ k, (D i (N k j) - D j (N k i)) * z k = 0 := by
  unfold Slice.rows at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f,hf,rfl⟩ := hz
    have hh := tracked_commutator h j i f
    rw [hf,map_zero,map_zero,map_zero,sub_zero] at hh
    have he (d : Fin n) (k l : Fin n) :
        D d (complementary N k l) = - D d (N l k) := by
      unfold complementary
      split <;> simp
    simpa only [Slice.row,he,neg_sub_neg] using hh.symm
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hx,hy,zero_add]
  | smul a x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,← Finset.mul_sum,hx,mul_zero]

lemma plane_symmetric (h : ChartPlane (Slice.rows p (horizontal q)) N)
    (hD : tracked D p (complementary N)) : symmetric D N := by
  intro i j k
  have he := tangent_curvature hD i j (h.rows k)
  rw [Finset.sum_eq_single k] at he
  · rcases h.axes k with hk|hk
    · simp [hk]
    simpa [hk,sub_eq_zero] using he
  · intro l _ hl
    rcases h.axes l with hl'|hl'
    · simp [hl']
    simp [hl',Ne.symm hl]
  simp

lemma plane_commutes (hf : Slice.Fractions p)
    (h : ChartPlane (Slice.rows p (horizontal q)) N)
    (hD : tracked D p (complementary N)) : Commutes D := by
  intro i j x
  have he (f : Pol n q) : D i (D j (p f)) = D j (D i (p f)) := by
    apply sub_eq_zero.mp
    rw [tracked_commutator hD]
    have hu (k : Fin n) : D i (complementary N j k) = D j (complementary N i k) := by
      simp only [complementary,map_sub,plane_symmetric h hD i j k]
      simp [apply_ite]
    simp only [hu,sub_self,zero_mul,Finset.sum_const_zero]
  obtain ⟨a,b,ha,hb⟩ := hf x
  have hh : D i (D j (p a * x)) = D j (D i (p a * x)) := by
    rw [← hb]
    exact he b
  simp only [Derivation.leibniz,smul_eq_mul,map_add,he a] at hh
  apply mul_left_cancel₀ ha
  linear_combination hh

lemma plane_contains (hf : Slice.Fractions p)
    (hm : RingHom.ker p ∈ (I n q).minimalPrimes)
    (h : ChartPlane (Slice.rows p (horizontal q)) N) :
    Contains (RingHom.ker (subspaceMap p N)) := by
  intro c d hc
  apply subspace_mem.mpr
  intro s
  have hu : sectionAt N s ∈ Slice.rows p (horizontal q) := by
    rw [section_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h.rows i)
  obtain ⟨f,t,hf',ht,he⟩ := Slice.realize p hf hu
  have hz := minor_vanishes system hm c d hc
  have hh := hz.scaled hm.1.1 p rfl (show f ∈ RingHom.ker p from hf') t⁻¹
  simpa only [he,inv_mul_cancel_left₀ ht] using hh

omit [CharZero K] in
lemma plane_notzero (hs : ¬Stable (horizontal q) (RingHom.ker p))
    (h : ChartPlane (Slice.rows p (horizontal q)) N) : ∃ i, N i i = 1 := by
  unfold Stable at hs
  push Not at hs
  obtain ⟨i,f,hf,hi⟩ := hs
  by_contra! hh
  have he (j : Fin n) : N j = 0 := by
    rcases h.axes j with h'|h'
    · exact h'
    exact False.elim (hh j (by simp [h']))
  have hw := congrFun (h.total (Slice.row p (horizontal q) f)
    (Submodule.subset_span ⟨f,hf,rfl⟩)) i
  apply hi
  rw [RingHom.mem_ker]
  simpa only [sectionAt,he,Pi.zero_apply,mul_zero,Finset.sum_const_zero,Slice.row] using hw.symm

end Gromov.CurvedNonlinear.Characteristic.Simple
end
