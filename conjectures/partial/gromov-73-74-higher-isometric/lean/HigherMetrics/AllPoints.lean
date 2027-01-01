module

public import HigherMetrics.AxisExclusion
public import Gromov.Curved.Certificate

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open MvPolynomial Matrix
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Universal Gromov.Targets Gromov.Nash
open Gromov.Curved.Poly
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric

namespace HigherMetrics

section FreeIdeal

variable {m n q : ℕ}

lemma symDim_mono {n d₁ d₂ : ℕ} (hn : 0 < n) (hd : d₁ ≤ d₂) :
    symDim n d₁ ≤ symDim n d₂ := by
  unfold symDim
  have h1 : n + d₁ - 1 - d₁ = n - 1 := by omega
  have h2 : n + d₂ - 1 - d₂ = n - 1 := by omega
  rw [← Nat.choose_symm (by omega : d₁ ≤ n + d₁ - 1), h1,
      ← Nat.choose_symm (by omega : d₂ ≤ n + d₂ - 1), h2]
  exact Nat.choose_le_choose (n - 1) (by omega)

lemma oscIndex_card_add_n_le (hn : 0 < n) (hm : 0 < m) :
    Fintype.card (OscIndex n m) + n ≤ higherThreshold n m + 1 := by
  rw [Fintype.card_sigma]
  simp_rw [symSlotP_card]
  unfold higherThreshold
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction m' with
  | zero =>
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, mul_one]
    have h1 : symDim n 1 = n := by
      unfold symDim
      have : n + 1 - 1 = n := by omega
      rw [this, Nat.choose_one_right]
    have h2 : symDim n 2 = n * (n + 1) / 2 := by
      unfold symDim
      have : n + 2 - 1 = n + 1 := by omega
      rw [this, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
    rw [h1, h2]
    by_cases hn3 : 3 ≤ n
    · have : 4 * n ≤ n * (n + 1) := by nlinarith
      omega
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> decide
  | succ k ih =>
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmono : symDim n (k + 1 + 1) ≤ symDim n (2 * (k + 1 + 1)) :=
      symDim_mono hn (by omega)
    have ih' : (∑ x : Fin (k + 1), symDim n (x.1 + 1)) + n ≤
        (∑ j : Fin (k + 1), symDim n (2 * (j.1 + 1))) + 1 := ih (Nat.succ_pos k)
    omega

def oscIndexMI (idx : OscIndex n m) : MI n :=
  miOfSlot idx.2

lemma oscIndexMI_deg (idx : OscIndex n m) : deg (oscIndexMI idx) = idx.1.1 + 1 :=
  deg_miOfSlot idx.2

lemma oscIndexMI_inj : Function.Injective (oscIndexMI (m := m) (n := n)) := by
  rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ h
  have hd := congrArg deg h
  rw [oscIndexMI, oscIndexMI, deg_miOfSlot, deg_miOfSlot] at hd
  have hi : i₁ = i₂ := Fin.ext (by dsimp only at hd; omega)
  subst hi
  exact congrArg (Sigma.mk i₁) (miOfSlot_injective h)

def minorPoly (m n q : ℕ) (ι : OscIndex n m ↪ Fin q) : RingX n q :=
  (Matrix.of fun y x : OscIndex n m => (MvPolynomial.X (ι y, oscIndexMI x) : RingX n q)).det

def idealFree (m n q : ℕ) : Ideal (RingX n q) :=
  Ideal.span (Set.range (minorPoly m n q))

lemma minorPoly_ne_zero (ι : OscIndex n m ↪ Fin q) : minorPoly m n q ι ≠ 0 := by
  intro h0
  let z : Index n q → ℝ := fun t =>
    if ∃ y : OscIndex n m, t = (ι y, oscIndexMI y) then 1 else 0
  have hev := congrArg (MvPolynomial.eval z) h0
  rw [map_zero, minorPoly, RingHom.map_det] at hev
  have hId : (MvPolynomial.eval z).mapMatrix
      (Matrix.of fun y x : OscIndex n m => (MvPolynomial.X (ι y, oscIndexMI x) : RingX n q)) = 1 := by
    ext y x
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      MvPolynomial.eval_X, Matrix.one_apply, z]
    by_cases hyx : y = x
    · subst hyx
      have hex : ∃ w : OscIndex n m, (ι y, oscIndexMI y) = (ι w, oscIndexMI w) := ⟨y, rfl⟩
      simp only [↓reduceIte, hex]
    · have hnex : ¬ ∃ w : OscIndex n m, (ι y, oscIndexMI x) = (ι w, oscIndexMI w) := by
        rintro ⟨w, hw⟩
        have h1 : ι y = ι w := congrArg Prod.fst hw
        have h2 : oscIndexMI x = oscIndexMI w := congrArg Prod.snd hw
        exact hyx ((ι.injective h1).trans (oscIndexMI_inj h2).symm)
      simp only [hyx, hnex, ↓reduceIte]
  rw [hId, Matrix.det_one] at hev
  exact one_ne_zero hev

lemma minorPoly_vars_subset (ι : OscIndex n m ↪ Fin q) :
    (minorPoly m n q ι).vars ⊆
      Finset.univ.image fun p : OscIndex n m × OscIndex n m => (ι p.1, oscIndexMI p.2) := by
  let S : Finset (Index n q) :=
    Finset.univ.image fun p : OscIndex n m × OscIndex n m => (ι p.1, oscIndexMI p.2)
  have hmem : minorPoly m n q ι ∈ subringOf S := by
    unfold minorPoly
    rw [Matrix.det_apply]
    refine (subringOf S).sum_mem fun σ _ => ?_
    rw [Units.smul_def]
    refine zsmul_mem ((subringOf S).prod_mem fun y _ => subring_X ?_) _
    exact Finset.mem_image.mpr ⟨(σ y, y), Finset.mem_univ _, rfl⟩
  exact mem_supported.mp hmem

theorem idealFree_avoids_small_sets (hn : 0 < n) (hm : 0 < m) (hq : higherThreshold n m < q) :
    ∀ B : Finset (Index n q), B.card ≤ n →
      ∃ f ∈ idealFree m n q, f ≠ 0 ∧ Disjoint f.vars B := by
  intro B hB
  let freeRows : Finset (Fin q) := Finset.univ \ B.image Prod.fst
  have hcard : Fintype.card (OscIndex n m) ≤ freeRows.card := by
    have himg : (B.image Prod.fst).card ≤ B.card := Finset.card_image_le
    have hsub : freeRows.card = q - (B.image Prod.fst).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hbound := oscIndex_card_add_n_le hn hm
    omega
  obtain ⟨ι₀⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hcard :
    Fintype.card (OscIndex n m) ≤ Fintype.card ↥freeRows)
  let ι : OscIndex n m ↪ Fin q := ι₀.trans (Function.Embedding.subtype _)
  refine ⟨minorPoly m n q ι, Ideal.subset_span ⟨ι, rfl⟩, minorPoly_ne_zero ι, ?_⟩
  refine Finset.disjoint_left.mpr fun t ht htB => ?_
  obtain ⟨⟨y, x⟩, _, rfl⟩ := Finset.mem_image.mp (minorPoly_vars_subset ι ht)
  have hmem : (ι₀ y).1 ∈ freeRows := (ι₀ y).2
  exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem Prod.fst htB)

theorem prod_ideal_avoids (I₁ I₂ : Ideal (RingX n q))
    (h₁ : ∀ B : Finset (Index n q), B.card ≤ n → ∃ f ∈ I₁, f ≠ 0 ∧ Disjoint f.vars B)
    (h₂ : ∀ B : Finset (Index n q), B.card ≤ n → ∃ f ∈ I₂, f ≠ 0 ∧ Disjoint f.vars B) :
    ∀ B : Finset (Index n q), B.card ≤ n →
      ∃ f ∈ I₁ * I₂, f ≠ 0 ∧ Disjoint f.vars B := by
  intro B hB
  obtain ⟨f₁, hf₁, hne₁, hd₁⟩ := h₁ B hB
  obtain ⟨f₂, hf₂, hne₂, hd₂⟩ := h₂ B hB
  refine ⟨f₁ * f₂, Ideal.mul_mem_mul hf₁ hf₂, mul_ne_zero hne₁ hne₂, ?_⟩
  exact (Finset.disjoint_union_left.mpr ⟨hd₁, hd₂⟩).mono_left (MvPolynomial.vars_mul f₁ f₂)

lemma length_word_exists {n : ℕ} (a : MI n) : (word_exists a).choose.length = deg a := by
  have hsum : ∀ l : List (Fin n), (∑ i : Fin n, l.count i) = l.length := fun l => by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons, beq_iff_eq]
      simp
  rw [← hsum, deg]
  refine Finset.sum_congr rfl fun i _ => (word_exists a).choose_spec i

theorem osculatingFree_of_idealFree {b : RingX n q} (hb : b ∈ idealFree m n q)
    {d : ℕ} (hmd : m ≤ d) {X : R n → R q} (hX : ContDiff ℝ ∞ X) (x : R n)
    (hne : denom b d (jet d X x) ≠ 0) :
    OsculatingFree m X x := by
  have hex : ∃ ι : OscIndex n m ↪ Fin q, denom (minorPoly m n q ι) d (jet d X x) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    unfold idealFree at hb
    refine Submodule.span_induction (p := fun f _ => denom f d (jet d X x) = 0) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨ι, rfl⟩; exact hall ι
    · simp [denom]
    · intro f g _ _ hf hg; simp only [denom] at hf hg ⊢; rw [map_add, hf, hg, add_zero]
    · intro a f _ hf; simp only [denom] at hf ⊢; rw [smul_eq_mul, map_mul, hf, mul_zero]
  obtain ⟨ι, hι⟩ := hex
  let M : Matrix (OscIndex n m) (OscIndex n m) ℝ :=
    Matrix.of fun y idx => dTuple (repT idx.2) X x (ι y)
  have hMeq : (MvPolynomial.aeval (gather d (jet d X x))).toRingHom.mapMatrix
      (Matrix.of fun y idx : OscIndex n m => (MvPolynomial.X (ι y, oscIndexMI idx) : RingX n q)) = M := by
    ext y idx
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, M]
    have hO : IsOpen (Set.univ : Set (R n)) := isOpen_univ
    let pt : (Set.univ : Set (R n)) := ⟨x, Set.mem_univ _⟩
    have hXO : OnPatch Set.univ X := fun _ => hX.contDiffAt
    have hlen : (word_exists (oscIndexMI idx)).choose.length ≤ d := by
      have hdeg := length_word_exists (oscIndexMI idx)
      rw [hdeg, oscIndexMI_deg]
      exact Nat.le_trans idx.1.isLt hmd
    have hread := gather_reads hO pt pt hXO d (ι y, oscIndexMI idx) hlen
    rw [hread]
    have hmi : oscIndexMI idx = miOfTuple (repT idx.2) := miOfSlot_eq_miOfTuple idx.2
    rw [hmi]
    exact lift_miOfTuple_eq_dTuple hO pt pt hXO (repT idx.2) (ι y)
  have hdet : M.det ≠ 0 := by
    rw [← hMeq, ← RingHom.map_det]
    exact hι
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hMv : M.mulVec c = 0 := by
    ext y
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin q) => v.ofLp (ι y)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      WithLp.ofLp_zero, Pi.zero_apply, dTupleVec] at hcoord
    simpa [Matrix.mulVec, dotProduct, M, mul_comm] using hcoord
  have hc0 : c = 0 := by
    have hmul := congrArg (M.adjugate *ᵥ ·) hMv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left hdet
  intro idx
  exact congrFun hc0 idx

end FreeIdeal

section AllPointsTheorem

variable {m n q : ℕ}

theorem psiM_cover_with_free (hn : 0 < n) (hm : 0 < m) (hq : higherThreshold n m < q) :
    ∃ (b : RingX n q) (S : Finset (Index n q)) (G : Finset (RingX n q)),
      S.Nonempty ∧ b ∈ idealPsiM m n q ∧ b ∈ idealFree m n q ∧
      b ∈ subringOf S ∧ Gromov.Curved.Poly.Cover S G b := by
  have havoid := prod_ideal_avoids (idealPsiM m n q) (idealFree m n q)
    (psiM_avoids_small_sets hn hm hq) (idealFree_avoids_small_sets hn hm hq)
  obtain ⟨b, hb_prod, S, G, hSne, hbS, hcov⟩ :=
    Gromov.Curved.Poly.certificate_of (Nat.zero_lt_of_lt hq) (idealPsiM m n q * idealFree m n q) havoid
  have hb_inf := Ideal.mul_le_inf hb_prod
  exact ⟨b, S, G, hSne, hb_inf.1, hb_inf.2, hbS, hcov⟩

theorem psiM_machine_with_free (hn : 0 < n) (hm : 0 < m) (hq : higherThreshold n m < q) :
    ∃ (d : ℕ) (S : GenMachine (psiMOp m n q) d) (U : Set (R n → R q)),
      m ≤ d ∧
      U = {X : R n → R q | ContDiff ℝ ∞ X ∧ ∀ x : R n, jet d X x ∈ S.domain} ∧
      StrongGeneric n q U ∧
      ∀ X ∈ U,
        (∀ x : R n, OsculatingFree m X x) ∧
        (∀ x : R n, jet d X x ∈ S.domain) ∧
        (∀ h : R n → TargetM n m, ContDiff ℝ ∞ h →
          linPsiM m X (fun y => S.coeff (jet d X y) (jet d h y)) = h) ∧
        ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
          UniformCompactOpen (PsiM (n := n) (q := q) m) (fun _ => True) X K L := by
  obtain ⟨b, Sset, G, hSne, hb_psi, hb_free, _, hcov⟩ := psiM_cover_with_free hn hm hq
  obtain ⟨A, hA⟩ := of_multiplierT hb_psi
  let d := max (ExprT.budgetT A b) m
  have hd_budget : ExprT.budgetT A b ≤ d := le_max_left _ _
  have hd_m : m ≤ d := le_max_right _ _
  have hd_w : Expr.weight b ≤ d := (le_max_left _ _).trans hd_budget
  let S : GenMachine (psiMOp m n q) d :=
    machineOfPlanT (psiMOp m n q) (slotM m) (F_PsiM m n q) A b d hd_budget hA
      (fun _ _ _ _ h => funext h) (fun _ _ => trivial) (by
        intro O hO pt X V hX hV
        let P := Expr.fieldModel hO (fields hO pt hX)
        refine ⟨linPsiM_op m P, fun s h r => adjT_F_PsiM m P s h r, fun s => ?_⟩
        have hfn_sum {ι : Type} (T : Finset ι) (g : ι → Fn pt) :
            (∑ x ∈ T, g x : Fn pt).val pt = ∑ x ∈ T, (g x).val pt := by
          induction T using Finset.cons_induction with
          | empty => rfl
          | cons x t hx ih => rw [Finset.sum_cons, Finset.sum_cons, Subalgebra.coe_add, Pi.add_apply, ih]
        have hev_X {k : ℕ} (r : Fin q) (I : Fin k → Fin n) :
            (P.ev (MvPolynomial.X (r, miOfTuple I))).val pt = dTuple I X pt.val r := by
          have h1 := model_eval hO (underlying (fields hO pt hX))
            (fun a => (fields hO pt hX a).property) (MvPolynomial.X (r, miOfTuple I)) pt
          refine h1.trans ?_
          unfold RealChart.evaluate
          rw [MvPolynomial.aeval_X]
          exact lift_miOfTuple_eq_dTuple hO pt pt hX I r
        change (Nat.factorial (2 * (s.1.1 + 1)) : ℝ)⁻¹ *
          (∑ σ : Equiv.Perm (Fin (2 * (s.1.1 + 1))),
            ∑ r : Fin q,
              (P.ev (MvPolynomial.X (r, miOfTuple (leftHalf s.2 σ))) *
                wordD P (wordOfTuple (rightHalf s.2 σ)) (fields hO pt hV r) +
               P.ev (MvPolynomial.X (r, miOfTuple (rightHalf s.2 σ))) *
                wordD P (wordOfTuple (leftHalf s.2 σ)) (fields hO pt hV r)) : Fn pt).val pt =
          linPsiM m X V pt.val s
        rw [hfn_sum]
        unfold linPsiM
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hfn_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Pi.add_apply, Pi.mul_apply, hev_X]
        dsimp only [P]
        rw [wordD_fieldModel_eq_dTuple, wordD_fieldModel_eq_dTuple]
        ring)
  let U : Set (R n → R q) := {X | ContDiff ℝ ∞ X ∧ ∀ x : R n, jet d X x ∈ S.domain}
  have hgen : StrongGeneric n q U := strongGeneric_of_cover hSne hcov hd_w
  refine ⟨d, S, U, hd_m, rfl, hgen, ?_⟩
  rintro X ⟨hX, hdom⟩
  refine ⟨fun x => osculatingFree_of_idealFree hb_free hd_m hX x (hdom x), hdom, ?_, ?_⟩
  · intro h hh
    funext x
    exact S.solves (Reg.of_global hX) (hdom x) (Reg.of_global hh) (Filter.Eventually.of_forall fun _ => trivial)
  · intro K L hK hL hKL
    exact uniformCompactOpen_of_machine S hK hL hKL (fun _ _ => Reg.of_global hX) (fun x _ => hdom x)

theorem psiM_all_points_openness : TargetPsiMAllPointsOpen := by
  intro n m q hn hm hq
  obtain ⟨d, S, U, _, _, hgen, hprops⟩ := psiM_machine_with_free hn hm hq
  let R : DiffRule n q d (TargetM n m) := ⟨S.domain, S.coeff, S.isOpen, S.regular⟩
  exact ⟨d, R, U, hgen, hprops⟩

end AllPointsTheorem

end HigherMetrics
end
