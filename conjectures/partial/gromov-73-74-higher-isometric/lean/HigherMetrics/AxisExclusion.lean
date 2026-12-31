module

public import HigherMetrics.Seed
public import HigherOrderPDE.HigherIsometric.Axis.Rank
public import HigherOrderPDE.HigherIsometric.Axis.Minor
public import HigherOrderPDE.HigherIsometric.Axis.Weight
public import HigherOrderPDE.HigherIsometric.Axis.Omission
public import HigherOrderPDE.HigherIsometric.AllPoints.Symmetry
public import Gromov.Curved.Avoids

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Matrix
open Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric HigherOrderPDE.HigherIsometric.Axis
open HigherOrderPDE.HigherIsometric.AllPoints

namespace HigherMetrics

def AvoidsSmallSetsPsiM (m n q : ℕ) : Prop :=
  ∀ B : Finset (Index n q), B.card ≤ n →
    ∃ f ∈ idealPsiM m n q, f ≠ 0 ∧ Disjoint f.vars B

section CaseOne

variable {n q : ℕ}

private def sym2EquivSlotM1 (n : ℕ) : SymSlot n ≃ SlotM n 1 where
  toFun p := ⟨⟨0, by omega⟩, symOfTuple ![p.out.1, p.out.2]⟩
  invFun s := s(repT s.2 0, repT s.2 1)
  left_inv p := by
    dsimp only
    have hrep := symOfTuple_repT (symOfTuple ![p.out.1, p.out.2])
    have heq : Multiset.ofList [repT (symOfTuple ![p.out.1, p.out.2]) 0,
        repT (symOfTuple ![p.out.1, p.out.2]) 1] =
        Multiset.ofList [p.out.1, p.out.2] := by
      have h1 : (symOfTuple (repT (symOfTuple ![p.out.1, p.out.2]))).val =
          Multiset.ofList [repT (symOfTuple ![p.out.1, p.out.2]) 0,
            repT (symOfTuple ![p.out.1, p.out.2]) 1] := by
        change Multiset.ofList (List.ofFn _) = _; simp [List.ofFn_succ]
      have h2 : (symOfTuple ![p.out.1, p.out.2]).val = Multiset.ofList [p.out.1, p.out.2] := by
        change Multiset.ofList (List.ofFn _) = _; simp [List.ofFn_succ]
      rw [← h1, hrep, h2]
    have hpair : s(repT (symOfTuple ![p.out.1, p.out.2]) 0,
        repT (symOfTuple ![p.out.1, p.out.2]) 1) = s(p.out.1, p.out.2) := by
      rw [Sym2.eq_iff]
      have hmem : repT (symOfTuple ![p.out.1, p.out.2]) 0 ∈
          Multiset.ofList [p.out.1, p.out.2] := by
        rw [← heq]; simp
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h0 | h0
      · left
        rw [h0] at heq
        have h1 : Multiset.ofList [repT (symOfTuple ![p.out.1, p.out.2]) 1] =
            Multiset.ofList [p.out.2] := by
          simpa using congrArg (fun m => m.erase p.out.1) heq
        exact ⟨h0, by simpa using h1⟩
      · right
        rw [h0] at heq
        have h1 : Multiset.ofList [repT (symOfTuple ![p.out.1, p.out.2]) 1] =
            Multiset.ofList [p.out.1] := by
          have hswap : Multiset.ofList [p.out.1, p.out.2] = Multiset.ofList [p.out.2, p.out.1] :=
            Quotient.sound (List.Perm.swap _ _ [])
          rw [hswap] at heq
          simpa using congrArg (fun m => m.erase p.out.2) heq
        exact ⟨h0, by simpa using h1⟩
    exact hpair.trans (Sym2.mk_fst_out_snd_out p)
  right_inv s := by
    rcases s with ⟨j, t⟩
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hj
    dsimp only
    congr 1
    have hout := Sym2.mk_fst_out_snd_out s(repT t 0, repT t 1)
    rcases Sym2.eq_iff.mp hout with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hrep : ![(s(repT t 0, repT t 1).out).1,
          (s(repT t 0, repT t 1).out).2] = repT t := by
        funext k; fin_cases k
        · exact h0
        · exact h1
      rw [hrep, symOfTuple_repT]
    · apply Subtype.ext
      have h1' : (symOfTuple ![(s(repT t 0, repT t 1).out).1,
          (s(repT t 0, repT t 1).out).2]).val =
          Multiset.ofList [repT t 1, repT t 0] := by
        rw [h0, h1]; change Multiset.ofList (List.ofFn _) = _; simp [List.ofFn_succ]
      have h2' : t.val = Multiset.ofList [repT t 0, repT t 1] := by
        conv_lhs => rw [← symOfTuple_repT t]
        change Multiset.ofList (List.ofFn _) = _; simp [List.ofFn_succ]
      rw [h1', h2']
      exact Quotient.sound (List.Perm.swap _ _ [])

private def rowEquivM1 (n q : ℕ) : Row n q ≃ₗ[RingX n q] RowT n q (SlotM n 1) :=
  Finsupp.domLCongr (Equiv.prodCongr (sym2EquivSlotM1 n) (Equiv.refl (MI n)))

private lemma rowEquivM1_single (p : SymSlot n) (a : MI n) (f : RingX n q) :
    rowEquivM1 n q (Finsupp.single (p, a) f) =
      Finsupp.single (sym2EquivSlotM1 n p, a) f := by
  simp [rowEquivM1]

private lemma rowEquivM1_next (i : Fin n) (w : Row n q) :
    rowEquivM1 n q (next q i w) = nextT q i (rowEquivM1 n q w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single s f =>
    rcases s with ⟨p, a⟩
    rw [next_single, map_add, rowEquivM1_single, rowEquivM1_single, rowEquivM1_single, nextT_single]
    rfl

private lemma rowEquivM1_wordD (l : List (Fin n)) (w : Row n q) :
    rowEquivM1 n q (Gromov.Universal.wordD q l w) = wordDT q l (rowEquivM1 n q w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    change rowEquivM1 n q (Gromov.Universal.wordD q l (next q i w)) =
      wordDT q l (nextT q i (rowEquivM1 n q w))
    rw [ih, rowEquivM1_next]

private lemma rowEquivM1_F (r : Fin q) :
    rowEquivM1 n q (Gromov.Universal.F n q r) = F_PsiM 1 n q r := by
  unfold Gromov.Universal.F F_PsiM
  rw [Fin.sum_univ_one]
  have hpsi : psiMScalar 0 = 1 := by norm_num [psiMScalar, Nat.factorial]
  simp only [Fin.val_zero, hpsi, map_one, one_smul]
  rw [map_sum]
  let e2 : SymSlot n ≃ SymSlotP n 2 :=
    { toFun := fun p => (sym2EquivSlotM1 n p).2
      invFun := fun t => s(repT t 0, repT t 1)
      left_inv := (sym2EquivSlotM1 n).left_inv
      right_inv := fun t => by
        have h := (sym2EquivSlotM1 n).right_inv ⟨⟨0, by omega⟩, t⟩
        exact eq_of_heq (Sigma.mk.inj h).2 }
  refine Fintype.sum_equiv e2 _ _ fun p => ?_
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
    rcases hfin (σ 0) with h0 | h0
    · left; refine Equiv.ext fun k => ?_; rcases hfin k with rfl | rfl
      · exact h0
      · rcases hfin (σ 1) with h1 | h1
        · exact absurd (congrArg Fin.val (σ.injective (h1.trans h0.symm))) Nat.one_ne_zero
        · exact h1
    · right; refine Equiv.ext fun k => ?_; rcases hfin k with rfl | rfl
      · simpa using h0
      · rcases hfin (σ 1) with h1 | h1
        · simpa using h1
        · exact absurd (congrArg Fin.val (σ.injective (h1.trans h0.symm))) Nat.one_ne_zero
  have hne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) => (σ 0).1) h
    simp at h0
  rw [hperm, Finset.sum_pair hne_swap]
  have hwd1 : ∀ (b : Fin n) (w : RowT n q (SlotM n 1)), wordDT q [b] w = nextT q b w :=
    fun _ _ => rfl
  have h1 : ∀ a b : Fin n,
      wordDT q (wordOfTuple (fun _ : Fin 1 => b))
        (Finsupp.single (sym2EquivSlotM1 n p, (0 : MI n))
          (MvPolynomial.X (r, miOfTuple (fun _ : Fin 1 => a)))) =
      nextT q b (Finsupp.single (sym2EquivSlotM1 n p, (0 : MI n)) (MvPolynomial.X (r, unitMI a))) := by
    intro a b
    have hw : wordOfTuple (fun _ : Fin 1 => b) = [b] := rfl
    have hm : miOfTuple (fun _ : Fin 1 => a) = unitMI a := by
      funext i; unfold miOfTuple unitMI
      by_cases hi : a = i <;> simp [hi, eq_comm]
    rw [hw, hm, hwd1]
  have hl1 : leftHalf (d := 0 + 1) (e2 p) (1 : Equiv.Perm (Fin 2)) = fun _ => repT (e2 p) 0 := by
    funext k; have hk : k = 0 := Fin.ext (by omega); subst hk; rfl
  have hr1 : rightHalf (d := 0 + 1) (e2 p) (1 : Equiv.Perm (Fin 2)) = fun _ => repT (e2 p) 1 := by
    funext k; have hk : k = 0 := Fin.ext (by omega); subst hk; rfl
  have hl2 : leftHalf (d := 0 + 1) (e2 p) (Equiv.swap 0 1) = fun _ => repT (e2 p) 1 := by
    funext k; have hk : k = 0 := Fin.ext (by omega); subst hk; simp [leftHalf]
  have hr2 : rightHalf (d := 0 + 1) (e2 p) (Equiv.swap 0 1) = fun _ => repT (e2 p) 0 := by
    funext k; have hk : k = 0 := Fin.ext (by omega); subst hk; simp [rightHalf]
  have hs_eq : (⟨(0 : Fin 1), e2 p⟩ : SlotM n 1) = sym2EquivSlotM1 n p :=
    Sigma.ext (Fin.ext rfl) HEq.rfl
  rw [hs_eq, hl1, hr1, hl2, hr2, h1, h1]
  have hp_eq : s(repT (e2 p) 0, repT (e2 p) 1) = p := (sym2EquivSlotM1 n).left_inv p
  have hp_out := hp_eq.trans (Sym2.mk_fst_out_snd_out p).symm
  simp only [summand, map_add, rowEquivM1_next, rowEquivM1_single]
  rcases Sym2.eq_iff.mp hp_out with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · rw [e0, e1, add_comm]
  · rw [e0, e1]

lemma idealPsiM_one_eq : idealPsiM 1 n q = Gromov.Curved.Poly.I (0 : Perturbation n q) := by
  have hrows : Gromov.Curved.Poly.rows (0 : Perturbation n q) = Gromov.Universal.F n q := by
    funext r
    simp [Gromov.Curved.Poly.rows, Gromov.Curved.Stack.zeroth]
  rw [Gromov.Curved.Poly.I, hrows]
  ext f
  constructor
  · intro hf p
    have h1 := hf (sym2EquivSlotM1 n p)
    have himg : rowEquivM1 n q (f • valueRow q p) ∈ equationsT (F_PsiM 1 n q) := by
      rw [map_smul, valueRow, rowEquivM1_single]
      exact h1
    have hmap_eq : Submodule.map (rowEquivM1 n q).toLinearMap (equations (Gromov.Universal.F n q)) =
        equationsT (F_PsiM 1 n q) := by
      unfold equations equationsT
      rw [Submodule.map_span]
      congr 1
      ext w
      constructor
      · rintro ⟨_, ⟨r, l, rfl⟩, rfl⟩
        exact ⟨r, l, by
          change rowEquivM1 n q (Gromov.Universal.wordD q l (Gromov.Universal.F n q r)) = _
          rw [rowEquivM1_wordD, rowEquivM1_F]⟩
      · rintro ⟨r, l, rfl⟩
        exact ⟨Gromov.Universal.wordD q l (Gromov.Universal.F n q r), ⟨r, l, rfl⟩, by
          change rowEquivM1 n q (Gromov.Universal.wordD q l (Gromov.Universal.F n q r)) = _
          rw [rowEquivM1_wordD, rowEquivM1_F]⟩
    rw [← hmap_eq] at himg
    obtain ⟨u, hu, heq⟩ := himg
    exact (rowEquivM1 n q).injective heq ▸ hu
  · intro hf s
    have h1 := hf ((sym2EquivSlotM1 n).symm s)
    have hmem : rowEquivM1 n q (f • valueRow q ((sym2EquivSlotM1 n).symm s)) ∈
        equationsT (F_PsiM 1 n q) := by
      unfold equations at h1
      refine Submodule.span_induction (p := fun w _ => rowEquivM1 n q w ∈ equationsT (F_PsiM 1 n q))
        ?_ ?_ ?_ ?_ h1
      · rintro _ ⟨r, l, rfl⟩
        rw [rowEquivM1_wordD, rowEquivM1_F]
        exact wordT_mem (F_PsiM 1 n q) r l
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
      · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx
    rw [map_smul, valueRow, rowEquivM1_single, Equiv.apply_symm_apply] at hmem
    exact hmem

lemma slots_eq_higherThreshold_one (n : ℕ) : Gromov.slots n = higherThreshold n 1 := by
  rw [Gromov.slots, higherThreshold, Fin.sum_univ_one]
  simp only [Fin.val_zero]
  unfold symDim
  have h1 : n + 2 - 1 = n + 1 := by omega
  rw [h1, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem psiM_avoids_one (hn : 0 < n) (hq : higherThreshold n 1 < q) :
    AvoidsSmallSetsPsiM 1 n q := by
  intro B hB
  have hlow : Gromov.Curved.Poly.Lower (0 : Perturbation n q) :=
    ⟨fun _ _ _ => zero_mem _, fun _ _ _ => rfl⟩
  rw [idealPsiM_one_eq]
  exact Gromov.Curved.Poly.avoids hn (slots_eq_higherThreshold_one n ▸ hq) hlow B hB

end CaseOne

section GeneralWordDescent

variable {R M I : Type} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {D : I → Derivation ℚ R R} {T : I → M →+ M} {S : Submodule R M}

def wordT_left (T : I → M →+ M) : List I → M →+ M
  | [] => AddMonoidHom.id M
  | i :: l => (T i).comp (wordT_left T l)

lemma wordT_left_append (T : I → M →+ M) (l₁ l₂ : List I) (u : M) :
    wordT_left T (l₁ ++ l₂) u = wordT_left T l₁ (wordT_left T l₂ u) := by
  induction l₁ with
  | nil => rfl
  | cons i l₁ ih =>
    change T i (wordT_left T (l₁ ++ l₂) u) = T i (wordT_left T l₁ (wordT_left T l₂ u))
    rw [ih]

def derivProd (D : I → Derivation ℚ R R) (f : R) : List I → R
  | [] => 1
  | i :: l => D i f * derivProd D f l

lemma derivProd_append (D : I → Derivation ℚ R R) (f : R) (l₁ l₂ : List I) :
    derivProd D f (l₁ ++ l₂) = derivProd D f l₁ * derivProd D f l₂ := by
  induction l₁ with
  | nil => simp [derivProd]
  | cons i l₁ ih => simp [derivProd, ih, mul_assoc]

lemma next_power_word (H : System D T S) {f : R} {N : ℕ} {u : M}
    (h : f ^ N • u ∈ S) (l : List I) :
    f ^ (N + l.length) • wordT_left T l u ∈ S := by
  induction l with
  | nil => simpa [wordT_left] using h
  | cons i l ih =>
    have hlen : N + (i :: l).length = (N + l.length) + 1 := by simp; omega
    rw [hlen]
    exact next_power H ih i

lemma at_word (H : System D T S) {f : R} {N : ℕ} {u : M}
    (h : f ^ (N + 1) • u ∈ S) (l : List I) :
    f ^ (N + l.length) • wordT_left T l u -
      ((-1 : R) ^ l.length * ((Nat.ascFactorial (N + 1) l.length : ℕ) : R) * derivProd D f l) •
        (f ^ N • u) ∈ S := by
  induction l with
  | nil =>
    simp [wordT_left, derivProd]
  | cons i l ih =>
    have hprev : f ^ ((N + l.length) + 1) • wordT_left T l u ∈ S := by
      have := next_power_word H h l
      rwa [show N + 1 + l.length = (N + l.length) + 1 by omega] at this
    have hfirst := at_first H hprev i
    have hscale := S.smul_mem ((↑(N + l.length + 1 : ℕ) : R) * D i f) ih
    rw [smul_sub] at hscale
    have hdiff := S.sub_mem hfirst hscale
    have hsimp :
        (f ^ (N + l.length + 1) • T i (wordT_left T l u) +
          ((↑(N + l.length + 1 : ℕ) : R) * D i f) • (f ^ (N + l.length) • wordT_left T l u)) -
        (((↑(N + l.length + 1 : ℕ) : R) * D i f) • (f ^ (N + l.length) • wordT_left T l u) -
          ((↑(N + l.length + 1 : ℕ) : R) * D i f) •
            (((-1 : R) ^ l.length * ((Nat.ascFactorial (N + 1) l.length : ℕ) : R) *
              derivProd D f l) • (f ^ N • u))) =
        f ^ (N + (i :: l).length) • wordT_left T (i :: l) u -
          ((-1 : R) ^ (i :: l).length * ((Nat.ascFactorial (N + 1) (i :: l).length : ℕ) : R) *
            derivProd D f (i :: l)) • (f ^ N • u) := by
      rw [show ∀ x y z : M, (x + y) - (y - z) = x + z from fun _ _ _ => by abel]
      rw [smul_smul, sub_eq_add_neg, ← neg_smul]
      have hlen : N + (i :: l).length = N + l.length + 1 := by simp; omega
      have hw : wordT_left T (i :: l) u = T i (wordT_left T l u) := rfl
      rw [hlen, hw]
      congr 2
      simp only [List.length_cons, Nat.ascFactorial_succ, Nat.cast_mul, derivProd, pow_succ]
      have hadd : N + 1 + l.length = N + l.length + 1 := by omega
      rw [hadd]
      ring
    rwa [hsimp] at hdiff

end GeneralWordDescent

section HighJetFreedom

variable {n q : ℕ} {L : Type} [Field L] [Algebra ℝ L]

private def topMask (M : ℕ) (m : Index n q →₀ ℕ) : Index n q →₀ ℕ :=
  m.filter fun u => deg u.2 = M + 1

private def lowMask (M : ℕ) (m : Index n q →₀ ℕ) : Index n q →₀ ℕ :=
  m.filter fun u => deg u.2 ≠ M + 1

private lemma lowMask_add_topMask (M : ℕ) (m : Index n q →₀ ℕ) :
    lowMask M m + topMask M m = m := by
  ext u
  simp only [add_apply, lowMask, topMask, Finsupp.filter_apply]
  by_cases h : deg u.2 = M + 1 <;> simp [h]

private def topCoeff (M : ℕ) (α : Index n q →₀ ℕ) (f : RingX n q) : RingX n q :=
  ∑ m ∈ f.support.filter (fun m => topMask M m = α),
    MvPolynomial.monomial (lowMask M m) (f.coeff m)

private lemma topCoeff_mem_low {M : ℕ} {f : RingX n q}
    (hf : f ∈ subringOf (indices n q (M + 1))) (α : Index n q →₀ ℕ) :
    topCoeff M α f ∈ subringOf (indices n q M) := by
  unfold topCoeff
  refine (subringOf (indices n q M)).sum_mem fun m hm => ?_
  have hm_supp : m ∈ f.support := (Finset.mem_filter.mp hm).1
  rw [MvPolynomial.monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ _) ?_
  rw [Finsupp.prod]
  refine (subringOf (indices n q M)).prod_mem fun u hu => ?_
  have hu_low : u ∈ (lowMask M m).support := hu
  have hne : deg u.2 ≠ M + 1 := by
    intro heq
    rw [Finsupp.mem_support_iff, lowMask, Finsupp.filter_apply] at hu_low
    simp [heq] at hu_low
  have hm_u : m u ≠ 0 := by
    rw [Finsupp.mem_support_iff, lowMask, Finsupp.filter_apply] at hu_low
    simpa [hne] using hu_low
  have hu_vars : u ∈ f.vars := by
    rw [MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨m, hm_supp, Finsupp.mem_support_iff.mpr hm_u⟩
  have hle : deg u.2 ≤ M + 1 := included.mp (mem_supported.mp hf hu_vars)
  exact pow_mem (subring_X (included.mpr (by omega))) _

private lemma sum_topCoeff_mul (M : ℕ) (f : RingX n q) :
    ∑ α ∈ f.support.image (topMask M), topCoeff M α f * MvPolynomial.monomial α 1 = f := by
  have h1 : ∑ α ∈ f.support.image (topMask M), topCoeff M α f * MvPolynomial.monomial α 1 =
      ∑ α ∈ f.support.image (topMask M),
        ∑ m ∈ f.support.filter (fun m => topMask M m = α),
          MvPolynomial.monomial m (f.coeff m) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    unfold topCoeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hα : topMask M m = α := (Finset.mem_filter.mp hm).2
    rw [MvPolynomial.monomial_mul_monomial, mul_one, ← hα, lowMask_add_topMask]
  rw [h1, Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm)]
  exact f.as_sum.symm


private lemma topCoeff_pderiv_top (M : ℕ) {u : Index n q} (hu : deg u.2 = M + 1)
    (α : Index n q →₀ ℕ) (hα : ∀ v ∈ α.support, deg v.2 = M + 1) (f : RingX n q) :
    topCoeff M α (pderiv u f) =
      MvPolynomial.C ((α u + 1 : ℕ) : ℝ) * topCoeff M (α + Finsupp.single u 1) f := by
  ext m
  have hα' : ∀ v ∈ (α + Finsupp.single u 1).support, deg v.2 = M + 1 := by
    intro v hv
    rcases Finset.mem_union.mp (Finsupp.support_add hv) with h1 | h2
    · exact hα v h1
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; exact hu
  have hcoeff_valid (β : Index n q →₀ ℕ) (hβ : ∀ v ∈ β.support, deg v.2 = M + 1) (g : RingX n q) :
      (topCoeff M β g).coeff m = if topMask M m = 0 then g.coeff (m + β) else 0 := by
    unfold topCoeff
    rw [MvPolynomial.coeff_sum]
    by_cases hm0 : topMask M m = 0
    · simp only [hm0, ↓reduceIte]
      have htop_add : topMask M (m + β) = β := by
        ext v
        simp only [topMask, Finsupp.filter_apply, add_apply]
        by_cases hv : deg v.2 = M + 1
        · simp only [hv, ↓reduceIte]
          have hmv : m v = 0 := by
            have := congrArg (fun h : Index n q →₀ ℕ => h v) hm0
            simpa [topMask, hv] using this
          rw [hmv, zero_add]
        · simp only [hv, ↓reduceIte]
          by_contra hne
          exact hv (hβ v (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
      have hlow_add : lowMask M (m + β) = m := by
        ext v
        simp only [lowMask, Finsupp.filter_apply, add_apply]
        by_cases hv : deg v.2 = M + 1
        · simp only [hv, ne_eq, not_true_eq_false, ↓reduceIte]
          have hmv : m v = 0 := by
            have := congrArg (fun h : Index n q →₀ ℕ => h v) hm0
            simpa [topMask, hv] using this
          exact hmv.symm
        · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]
          have hβv : β v = 0 := by
            by_contra hne
            exact hv (hβ v (Finsupp.mem_support_iff.mpr hne))
          rw [hβv, add_zero]
      by_cases hsupp : m + β ∈ g.support
      · rw [Finset.sum_eq_single_of_mem (m + β) (Finset.mem_filter.mpr ⟨hsupp, htop_add⟩)]
        · rw [hlow_add, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]
        · intro k hk hne
          rw [MvPolynomial.coeff_monomial]
          have hkne : lowMask M k ≠ m := fun heq => hne (by
            rw [← lowMask_add_topMask M k, heq, (Finset.mem_filter.mp hk).2])
          simp [hkne.symm]
      · rw [MvPolynomial.notMem_support_iff.mp hsupp]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [MvPolynomial.coeff_monomial]
        have hkne : lowMask M k ≠ m := fun heq => hsupp (by
          rw [← heq, ← (Finset.mem_filter.mp hk).2, lowMask_add_topMask]; exact (Finset.mem_filter.mp hk).1)
        simp [hkne.symm]
    · simp only [hm0, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [MvPolynomial.coeff_monomial]
      have hkne : lowMask M k ≠ m := fun heq => hm0 (by
        rw [← heq]; ext v; simp only [topMask, lowMask, Finsupp.filter_apply, zero_apply]
        by_cases h : deg v.2 = M + 1 <;> simp [h])
      simp [hkne.symm]
  rw [MvPolynomial.coeff_C_mul, hcoeff_valid α hα, hcoeff_valid _ hα']
  split_ifs with hm0
  · rw [MvPolynomial.coeff_pderiv]
    have hmu : m u = 0 := by
      have := congrArg (fun h : Index n q →₀ ℕ => h u) hm0
      simpa [topMask, hu] using this
    simp only [add_apply, hmu, zero_add, add_assoc]
    push_cast
    ring
  · rw [mul_zero]

private lemma pderiv_monomial_top_zero {M : ℕ} {t : Index n q} (ht : deg t.2 ≤ M)
    {α : Index n q →₀ ℕ} (hα : ∀ v ∈ α.support, deg v.2 = M + 1) :
    pderiv t (MvPolynomial.monomial α (1 : ℝ)) = 0 := by
  ext m
  rw [MvPolynomial.coeff_pderiv, show (0 : RingX n q).coeff m = 0 from rfl, MvPolynomial.coeff_monomial]
  split_ifs with h
  · exfalso
    have ht_mem : t ∈ α.support := by
      rw [Finsupp.mem_support_iff, ← h, add_apply, Finsupp.single_eq_same]
      omega
    have := hα t ht_mem
    omega
  · simp

lemma free_above_all [CharZero L] (p : Point n q L) {a : ℕ}
    (hfree : ∀ j > a, FreeAt p j) (M : ℕ) (hM : a + 1 ≤ M) :
    ∀ t : Index n q, deg t.2 = a + 1 →
      ∃ δ : Derivation ℝ L L,
        ∀ j ∈ indices n q M, δ (p (X j)) = if j = t then 1 else 0 := by
  have hclaim : ∀ M : ℕ, a + 1 ≤ M →
      ∀ (t : Index n q), deg t.2 = a + 1 →
        ∀ f ∈ subringOf (indices n q M), p f = 0 → p (pderiv t f) = 0 := by
    intro M
    induction M with
    | zero => intro hM; omega
    | succ M ih =>
      intro hM t ht
      by_cases hbase : M = a
      · subst hbase
        intro f hf hfp
        obtain ⟨δ, hδ⟩ := hfree (M + 1) (Nat.lt_succ_self M) t ht
        have he : ∀ g ∈ subringOf (indices n q (M + 1)), δ (p g) = p (pderiv t g) := by
          intro g hg
          rw [subringOf, supported_eq_adjoin_X] at hg
          induction hg using Algebra.adjoin_induction with
          | mem u hu =>
            obtain ⟨j, hj, rfl⟩ := hu
            rw [hδ j hj, pderiv_X, Pi.single_apply]
            split <;> simp
          | algebraMap r => simp
          | add x y _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
          | mul x y _ _ h₁ h₂ =>
            simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, h₁, h₂]
        have hf_eq := he f hf
        rw [hfp, map_zero] at hf_eq
        exact hf_eq.symm
      · have hMa : a + 1 ≤ M := by omega
        have hcoeff_zero : ∀ d : ℕ, ∀ f ∈ subringOf (indices n q (M + 1)),
            f.totalDegree ≤ d → p f = 0 →
            ∀ α : Index n q →₀ ℕ, (∀ v ∈ α.support, deg v.2 = M + 1) →
              p (topCoeff M α f) = 0 := by
          intro d
          induction d with
          | zero =>
            intro f hf hd hfp α hα
            have hdeg0 : f.totalDegree = 0 := Nat.eq_zero_of_le_zero hd
            have hfC : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
            have hc0 : f.coeff 0 = 0 := by
              have h1 := congrArg p hfC
              rw [hfp, MvPolynomial.C_eq_algebraMap, AlgHom.commutes] at h1
              exact (algebraMap ℝ L).injective (by simpa using h1.symm)
            rw [hfC, hc0, map_zero]
            simp [topCoeff]
          | succ d ihd =>
            intro f hf hd hfp
            have hne_zero : ∀ α : Index n q →₀ ℕ, α ≠ 0 →
                (∀ v ∈ α.support, deg v.2 = M + 1) → p (topCoeff M α f) = 0 := by
              intro α hα0 hα
              obtain ⟨u, hu_supp⟩ := Finsupp.support_nonempty_iff.mpr hα0
              have hu_deg : deg u.2 = M + 1 := hα u hu_supp
              have hpu : p (pderiv u f) = 0 := by
                obtain ⟨δ, hδ⟩ := hfree (M + 1) (by omega) u hu_deg
                have he : ∀ g ∈ subringOf (indices n q (M + 1)), δ (p g) = p (pderiv u g) := by
                  intro g hg
                  rw [subringOf, supported_eq_adjoin_X] at hg
                  induction hg using Algebra.adjoin_induction with
                  | mem z hz =>
                    obtain ⟨j, hj, rfl⟩ := hz
                    rw [hδ j hj, pderiv_X, Pi.single_apply]
                    split <;> simp
                  | algebraMap r => simp
                  | add x y _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
                  | mul x y _ _ h₁ h₂ =>
                    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, h₁, h₂]
                have hf_eq := he f hf
                rw [hfp, map_zero] at hf_eq
                exact hf_eq.symm
              have hpd_deg : (pderiv u f).totalDegree ≤ d := by
                by_cases hmem : u ∈ f.vars
                · have hlt := (partial_degree hmem).2; omega
                · have h0 : pderiv u f = 0 := MvPolynomial.pderiv_eq_zero_of_notMem_vars hmem
                  rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
              let α' : Index n q →₀ ℕ := α - Finsupp.single u 1
              have hα'_add : α' + Finsupp.single u 1 = α := by
                ext v
                by_cases hv : u = v
                · subst hv
                  simp only [α', add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
                  have : 1 ≤ α u := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu_supp))
                  omega
                · simp [α', add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hv)]
              have hα'_valid : ∀ v ∈ α'.support, deg v.2 = M + 1 := fun v hv =>
                hα v (Finsupp.support_tsub hv)
              have hih := ihd (pderiv u f) (pderiv_supported hf u) hpd_deg hpu α' hα'_valid
              rw [topCoeff_pderiv_top M hu_deg α' hα'_valid f, hα'_add, map_mul] at hih
              have hc_ne : p (MvPolynomial.C ((α' u + 1 : ℕ) : ℝ)) ≠ 0 := by
                rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
                exact (map_ne_zero_iff (algebraMap ℝ L) (algebraMap ℝ L).injective).mpr
                  (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
              exact (mul_eq_zero.mp hih).resolve_left hc_ne
            intro α hα
            by_cases hα0 : α = 0
            · subst hα0
              have hsum := congrArg p (sum_topCoeff_mul M f)
              rw [hfp, map_sum] at hsum
              by_cases h0mem : (0 : Index n q →₀ ℕ) ∈ f.support.image (topMask M)
              · rw [Finset.sum_eq_single_of_mem 0 h0mem] at hsum
                · simpa using hsum
                · intro β hβ hβ0
                  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hβ
                  have hβv : ∀ v ∈ (topMask M m).support, deg v.2 = M + 1 := fun v hv => by
                    by_contra hne
                    rw [Finsupp.mem_support_iff, topMask, Finsupp.filter_apply] at hv
                    simp [hne] at hv
                  rw [map_mul, hne_zero _ hβ0 hβv, zero_mul]
              · have hemp : f.support.filter (fun m => topMask M m = 0) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro m hm h0
                  exact h0mem (Finset.mem_image.mpr ⟨m, hm, h0⟩)
                unfold topCoeff
                rw [hemp, Finset.sum_empty, map_zero]
            · exact hne_zero α hα0 hα
        intro f hf hfp
        have hdecomp := sum_topCoeff_mul M f
        rw [← hdecomp, map_sum, map_sum]
        refine Finset.sum_eq_zero fun α hα => ?_
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hα
        have hαv : ∀ v ∈ (topMask M m).support, deg v.2 = M + 1 := fun v hv => by
          by_contra hne
          rw [Finsupp.mem_support_iff, topMask, Finsupp.filter_apply] at hv
          simp [hne] at hv
        rw [Derivation.leibniz, pderiv_monomial_top_zero (by omega : deg t.2 ≤ M) hαv,
          smul_zero, zero_add, smul_eq_mul, map_mul]
        have hlow := topCoeff_mem_low hf (topMask M m)
        have hlow0 := hcoeff_zero f.totalDegree f hf le_rfl hfp (topMask M m) hαv
        rw [ih hMa t ht _ hlow hlow0, mul_zero]
  intro t ht
  let A := subringOf (indices n q M)
  let e : A →ₐ[ℝ] L := p.comp A.val
  let d : A → L := fun f => p (pderiv t f.val)
  have add (f g : A) : d (f + g) = d f + d g := by
    change p (pderiv t (f.val + g.val)) = _; rw [map_add, map_add]
  have prod (f g : A) : d (f * g) = e f * d g + e g * d f := by
    change p (pderiv t (f.val * g.val)) = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl
  have base (r : ℝ) : d (algebraMap ℝ A r) = 0 := by
    change p (pderiv t (MvPolynomial.C r)) = _; rw [pderiv_C, map_zero]
  have zero (f : A) (hf : e f = 0) : d f = 0 := hclaim M hM t ht f.val f.property hf
  obtain ⟨δ, hδ⟩ := Extension.extend e d add prod base zero
  refine ⟨δ, fun j hj => ?_⟩
  have he : δ (p (X j)) = p (pderiv t (X j)) := hδ ⟨_, subring_X hj⟩
  rw [he, pderiv_X, Pi.single_apply]
  split <;> simp

theorem movement_on_component_anyM [CharZero L] {a M : ℕ}
    (ha₀ : 1 ≤ a) (hM : a + 1 ≤ M) (p : Point n q L) (hfree : ∀ j > a, FreeAt p j)
    {f : RingX n q} (hf : f ∈ subringOf (indices n q a)) (u : Index n q)
    (hu : u ∈ level n q a) (ha : deg u.2 = a) (hw : p (pderiv u f) ≠ 0)
    (x : Vec L n) :
    ∃ δ : Derivation ℝ L L,
      Fixed p a δ ∧
      (∀ t ∈ indices n q M, t.1 ≠ u.1 → δ (p (X t)) = 0) ∧
      ∀ i, δ (gradient p f i) = x i := by
  let w (t : Index n q) := p (pderiv t f)
  obtain ⟨b, hb, hba, hbu, hs⟩ := shift_onto w u hu ha hw
  obtain ⟨c, hc⟩ := hs x
  have hc' (i : Fin n) : ∑ j, c j * effect a w (Universal.shift j b) i = x i := by
    simpa [Fintype.linearCombination_apply, Finset.sum_apply] using congrFun hc i
  have hd (j : Fin n) : deg (Universal.shift j b).2 = a + 1 := by
    simp [Universal.shift, deg_step, hba]
  choose D hD using fun j => free_above_all p hfree M hM (Universal.shift j b) (hd j)
  have old (j : Fin n) : Fixed p a (D j) := by
    intro t ht
    have hb' := included.mp ht
    have ne : t ≠ Universal.shift j b := fun he => by rw [he, hd] at hb'; omega
    rw [hD j t (included.mpr (hb'.trans (by omega)))]
    simp only [ne, ↓reduceIte]
  have other (j : Fin n) (t : Index n q) (ht : t ∈ indices n q M) (hcomp : t.1 ≠ u.1) :
      D j (p (X t)) = 0 := by
    have ne : t ≠ Universal.shift j b := fun he => hcomp ((congrArg Prod.fst he).trans hbu)
    rw [hD j t ht]
    simp only [ne, ↓reduceIte]
  have hg (j i : Fin n) : D j (gradient p f i) = effect a w (Universal.shift j b) i := by
    rw [shifted ha₀ p (D j) (old j) hf i]
    exact Finset.sum_congr rfl fun t ht => by
      have hdeg_le : deg (Universal.shift i t).2 ≤ a + 1 := (mem_level.mp (shift_mem ht i)).2
      rw [hD j _ (included.mpr (hdeg_le.trans hM))]
  let δ := ∑ j, c j • D j
  have ev (z : L) : δ z = ∑ j, c j * D j z := by
    change dEval z δ = _
    rw [show δ = ∑ j, c j • D j from rfl, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul (dEval z) _ _
  refine ⟨δ, fun t ht => ?_, fun t ht hcomp => ?_, fun i => ?_⟩
  · rw [ev]; exact Finset.sum_eq_zero fun j _ => by rw [old j t ht, mul_zero]
  · rw [ev]; exact Finset.sum_eq_zero fun j _ => by rw [other j t ht hcomp, mul_zero]
  · rw [ev, ← hc' i]; exact Finset.sum_congr rfl fun j _ => by rw [hg]

end HighJetFreedom

section SymmetryM

variable {m n q : ℕ}

def liftRowTM (D : Derivation ℝ (RingX n q) (RingX n q)) :
    RowT n q (SlotM n m) →+ RowT n q (SlotM n m) :=
  Finsupp.mapRange.addMonoidHom D.toLinearMap.toAddMonoidHom

lemma liftRowTM_single (D : Derivation ℝ (RingX n q) (RingX n q))
    (s : SlotT n (SlotM n m)) (f : RingX n q) :
    liftRowTM D (Finsupp.single s f) = Finsupp.single s (D f) :=
  Finsupp.mapRange_single (hf := map_zero _)

lemma liftRowTM_product (D : Derivation ℝ (RingX n q) (RingX n q))
    (f : RingX n q) (w : RowT n q (SlotM n m)) :
    liftRowTM D (f • w) = D f • w + f • liftRowTM D w := by
  apply Finsupp.ext
  intro s
  change D (f • w s) = D f • w s + f • D (w s)
  rw [smul_eq_mul, Derivation.leibniz, add_comm, smul_eq_mul, mul_comm (w s)]
  rfl

lemma liftRowTM_nextT (D : Derivation ℝ (RingX n q) (RingX n q))
    (hcomm : ∀ i f, D (total q i f) = total q i (D f))
    (i : Fin n) (w : RowT n q (SlotM n m)) :
    liftRowTM D (nextT q i w) = nextT q i (liftRowTM D w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single s f =>
    rw [nextT_single, map_add, liftRowTM_single, liftRowTM_single, liftRowTM_single,
      nextT_single, hcomm]

lemma liftRowTM_wordDT (D : Derivation ℝ (RingX n q) (RingX n q))
    (hcomm : ∀ i f, D (total q i f) = total q i (D f))
    (l : List (Fin n)) (w : RowT n q (SlotM n m)) :
    liftRowTM D (wordDT q l w) = wordDT q l (liftRowTM D w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    change liftRowTM D (wordDT q l (nextT q i w)) = wordDT q l (nextT q i (liftRowTM D w))
    rw [ih, liftRowTM_nextT D hcomm]

lemma shear_F_PsiM (r s v : Fin q) :
    liftRowTM (shear n r s) (F_PsiM m n q v) = if v = r then F_PsiM m n q s else 0 := by
  unfold F_PsiM
  rw [map_sum]
  have hterm (j : Fin m) :
      liftRowTM (shear n r s)
        ((MvPolynomial.C (psiMScalar j.1) : RingX n q) •
          ∑ t : SymSlotP n (2 * (j.1 + 1)),
            ∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
              wordDT q (wordOfTuple (rightHalf t σ))
                (Finsupp.single ((⟨j, t⟩ : SlotM n m), 0)
                  (MvPolynomial.X (v, miOfTuple (leftHalf t σ))))) =
      if v = r then
        (MvPolynomial.C (psiMScalar j.1) : RingX n q) •
          ∑ t : SymSlotP n (2 * (j.1 + 1)),
            ∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
              wordDT q (wordOfTuple (rightHalf t σ))
                (Finsupp.single ((⟨j, t⟩ : SlotM n m), 0)
                  (MvPolynomial.X (s, miOfTuple (leftHalf t σ))))
      else 0 := by
    rw [liftRowTM_product, MvPolynomial.derivation_C, zero_smul, zero_add, map_sum]
    by_cases h : v = r
    · subst h
      simp [liftRowTM_wordDT _ (shear_total v s), liftRowTM_single, shear_X]
    · simp [liftRowTM_wordDT _ (shear_total r s), liftRowTM_single, shear_X, h]
  simp_rw [hterm]
  by_cases h : v = r <;> simp [h]

theorem shear_idealPsiM (r s : Fin q) {f : RingX n q} (hf : f ∈ idealPsiM m n q) :
    shear n r s f ∈ idealPsiM m n q := by
  intro t
  have hw := hf t
  have hcl : liftRowTM (shear n r s) (f • valueRowT q t) ∈ equationsT (F_PsiM m n q) := by
    unfold equationsT at hw
    refine Submodule.span_induction
      (p := fun w _ => liftRowTM (shear n r s) w ∈ equationsT (F_PsiM m n q)) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨v, l, rfl⟩
      rw [liftRowTM_wordDT _ (shear_total r s), shear_F_PsiM]
      split_ifs
      · exact wordT_mem (F_PsiM m n q) s l
      · simp
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro a x hx ih
      rw [liftRowTM_product]
      exact (equationsT _).add_mem ((equationsT _).smul_mem _ hx) ((equationsT _).smul_mem _ ih)
  simpa [liftRowTM_product, valueRowT, liftRowTM_single] using hcl

theorem shear_minimal_psiM {P : Ideal (RingX n q)} (hP : P ∈ (idealPsiM m n q).minimalPrimes)
    (r s : Fin q) {f : RingX n q} (hf : f ∈ P) :
    shear n r s f ∈ P :=
  Gromov.Curved.Conormal.minimal_stable hP ((shear n r s).restrictScalars ℚ)
    (fun _ hg => shear_idealPsiM r s hg) f hf

theorem shear_retarget_psiM {L : Type} [Field L] [Algebra ℝ L]
    (p : Point n q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsiM m n q).minimalPrimes)
    {a : ℕ} {f : RingX n q} (hf : f ∈ subringOf (indices n q a)) (hf0 : p f = 0)
    (r₀ r₁ : Fin q) (β : MI n) (hne : p (pderiv (r₀, β) f) ≠ 0) :
    ∃ f' ∈ subringOf (indices n q a), p f' = 0 ∧ p (pderiv (r₁, β) f') ≠ 0 := by
  by_cases h1 : p (pderiv (r₁, β) f) ≠ 0
  · exact ⟨f, hf, hf0, h1⟩
  · push Not at h1
    have hrs : r₀ ≠ r₁ := fun e => hne (e ▸ h1)
    refine ⟨shear n r₀ r₁ f, shear_subringOf_indices r₀ r₁ hf,
      shear_minimal_psiM hP r₀ r₁ hf0, ?_⟩
    have hcomm := congrArg p (pderiv_shear_comm r₀ r₁ hrs β f)
    rw [map_sub] at hcomm
    have h0 : p (shear n r₀ r₁ (pderiv (r₁, β) f)) = 0 :=
      shear_minimal_psiM hP r₀ r₁ h1
    rw [h0, sub_zero] at hcomm
    rwa [hcomm]

theorem pderiv_zero_idealPsiM (r : Fin q) {f : RingX n q} (hf : f ∈ idealPsiM m n q) :
    pderiv (r, (0 : MI n)) f ∈ idealPsiM m n q := by
  have hF0 (v : Fin q) : liftRowTM (pderiv (r, (0 : MI n))) (F_PsiM m n q v) = 0 := by
    unfold F_PsiM
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [liftRowTM_product, pderiv_C, zero_smul, zero_add, map_sum]
    have hinner : ∑ t : SymSlotP n (2 * (j.1 + 1)),
        liftRowTM (pderiv (r, (0 : MI n)))
          (∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
            wordDT q (wordOfTuple (rightHalf t σ))
              (Finsupp.single ((⟨j, t⟩ : SlotM n m), 0)
                (MvPolynomial.X (v, miOfTuple (leftHalf t σ))))) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [liftRowTM_wordDT _ (pderiv_zero_total r), liftRowTM_single, pderiv_X]
      have hne : (v, miOfTuple (leftHalf t σ)) ≠ (r, (0 : MI n)) := by
        intro he
        have hd := congrArg deg (congrArg Prod.snd he)
        rw [deg_miOfTuple] at hd
        simp [deg] at hd
      simp [hne]
    rw [hinner, smul_zero]
  intro t
  have hw := hf t
  have hcl : liftRowTM (pderiv (r, (0 : MI n))) (f • valueRowT q t) ∈ equationsT (F_PsiM m n q) := by
    unfold equationsT at hw
    refine Submodule.span_induction
      (p := fun w _ => liftRowTM (pderiv (r, (0 : MI n))) w ∈ equationsT (F_PsiM m n q))
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨v, l, rfl⟩
      rw [liftRowTM_wordDT _ (pderiv_zero_total r), hF0, map_zero]
      exact zero_mem _
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro a x hx ih
      rw [liftRowTM_product]
      exact (equationsT _).add_mem ((equationsT _).smul_mem _ hx) ((equationsT _).smul_mem _ ih)
  simpa [liftRowTM_product, valueRowT, liftRowTM_single] using hcl

theorem pderiv_zero_minimal_psiM {P : Ideal (RingX n q)} (hP : P ∈ (idealPsiM m n q).minimalPrimes)
    (r : Fin q) {f : RingX n q} (hf : f ∈ P) :
    pderiv (r, (0 : MI n)) f ∈ P :=
  Gromov.Curved.Conormal.minimal_stable hP ((pderiv (r, (0 : MI n))).restrictScalars ℚ)
    (fun _ hg => pderiv_zero_idealPsiM r hg) f hf

theorem independent_zeroJet_psiM {L : Type} [Field L] [Algebra ℝ L]
    (p : Point n q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsiM m n q).minimalPrimes) :
    Independent p (indices n q 0) := by
  classical
  intro g hg hgp
  by_contra hgne
  have hex : ∃ d, ∃ f ∈ subringOf (indices n q 0), p f = 0 ∧ f ≠ 0 ∧ f.totalDegree = d :=
    ⟨_, g, hg, hgp, hgne, rfl⟩
  obtain ⟨f, hf, hfp, hfne, hdeg⟩ := Nat.find_spec hex
  have hvars : f.vars.Nonempty := by
    by_contra hemp
    have hc := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have h₀ : algebraMap ℝ L (f.coeff 0) = 0 := (p.commutes _).symm.trans (hc ▸ hfp)
    have hz : f.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℝ L).injective).mp h₀
    exact hfne (hc.trans (by rw [hz, map_zero]))
  obtain ⟨⟨r₀, β₀⟩, hv⟩ := hvars
  have hβ0 : β₀ = 0 := degree_zero β₀ (Nat.eq_zero_of_le_zero (included.mp (mem_supported.mp hf hv)))
  subst hβ0
  obtain ⟨hp_ne, hp_lt⟩ := partial_degree hv
  rw [hdeg] at hp_lt
  exact Nat.find_min hex hp_lt ⟨_, pderiv_supported hf _, pderiv_zero_minimal_psiM hP r₀ hfp, hp_ne, rfl⟩

theorem retarget_and_move_psiM {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (hn : 0 < n) (hm : 0 < m) (hq : higherThreshold n m < q)
    (p : Point n q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsiM m n q).minimalPrimes)
    {B : Finset (Index n q)} (homit : Omit p B) (rStar : Fin q) :
    ∃ (a : ℕ) (f' : RingX n q),
      1 ≤ a ∧
      f' ∈ subringOf (indices n q a) ∧
      p f' = 0 ∧
      ∀ x : Vec L n, ∃ δ : Derivation ℝ L L,
        (∀ t ∈ indices n q (2 * m), t.1 ≠ rStar → δ (p (X t)) = 0) ∧
        ∀ i : Fin n, δ (gradient p f' i) = x i := by
  obtain ⟨b, hb_mem, hb_ne⟩ := psiM_universal_seed hn hm hq
  obtain ⟨a, hact, hfree⟩ := last_active p homit ⟨b, hP.1.2 hb_mem, hb_ne⟩
  have hind0 := independent_zeroJet_psiM p hP
  have ha1 : 1 ≤ a := by
    by_contra hlt
    have ha0 : a = 0 := by omega
    subst ha0
    obtain ⟨f, hf, hf0, t, _, hne⟩ := hact
    have hfz := hind0 f hf hf0
    rw [hfz, map_zero, map_zero] at hne
    exact hne rfl
  obtain ⟨f, hf, hf0, u, hu_deg, hu_ne⟩ := hact
  obtain ⟨f', hf', hf'0, hpd_ne⟩ := shear_retarget_psiM p hP hf hf0 u.1 rStar u.2 hu_ne
  refine ⟨a, f', ha1, hf', hf'0, fun x => ?_⟩
  have hu_lvl : (rStar, u.2) ∈ level n q a := mem_level.mpr ⟨fun h0 => by
    rw [h0, show deg (0 : MI n) = 0 by simp [deg]] at hu_deg; omega, hu_deg.le⟩
  let M := max (a + 1) (2 * m)
  obtain ⟨δ, _, hfix_other, hgrad⟩ := movement_on_component_anyM ha1 (le_max_left _ _) p hfree
    hf' (rStar, u.2) hu_lvl hu_deg hpd_ne x
  refine ⟨δ, fun t ht hne => hfix_other t (included.mpr ((included.mp ht).trans (le_max_right _ _))) hne, hgrad⟩

end SymmetryM

section ColumnsAndSymbolM

variable {m n q : ℕ} {L : Type} [Field L] [Algebra ℝ L]

abbrev ColM (n m : ℕ) := Σ d : Fin (2 * m), SymSlotP n (d.1 + 1)
abbrev EqnM (n m : ℕ) := Σ k : Fin m, SymSlotP n (2 * m - 1 - 2 * k.1)

def prependTuple {d : ℕ} : ∀ {k : ℕ}, (Fin k → Fin n) → SymSlotP n d → SymSlotP n (d + k)
  | 0, _, t => t
  | _ + 1, w, t => w (Fin.last _) ::ₛ prependTuple (Fin.init w) t

def multTuple {d : ℕ} : ∀ {k : ℕ}, SymSlotP n d → (Fin k → Fin n) → ℕ
  | 0, _, _ => 1
  | _ + 1, t, w =>
      multTuple t (Fin.init w) * times (prependTuple (Fin.init w) t) (w (Fin.last _))

lemma multTuple_pos {d k : ℕ} (t : SymSlotP n d) (w : Fin k → Fin n) : 0 < multTuple t w := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => exact Nat.mul_pos (ih _) (times_pos _ _)

lemma prependTuple_const_val {d k : ℕ} (a : Fin n) (t : SymSlotP n d) :
    (prependTuple (fun _ : Fin k => a) t).val = Multiset.replicate k a + t.val := by
  induction k with
  | zero => simp [prependTuple]
  | succ k ih =>
    change a ::ₘ (prependTuple (fun _ : Fin k => a) t).val = _
    rw [ih, Multiset.replicate_succ, Multiset.cons_add]

lemma prependTuple_const_inj {d k : ℕ} (a : Fin n) :
    Function.Injective (fun t : SymSlotP n d => prependTuple (fun _ : Fin k => a) t) := by
  intro t₁ t₂ h
  apply Subtype.ext
  have hv := congrArg Subtype.val h
  rw [prependTuple_const_val, prependTuple_const_val] at hv
  exact add_left_cancel hv

private lemma colM_val_eq {m : ℕ} {d₁ d₂ : Fin (2 * m)}
    {x : SymSlotP n (d₁.1 + 1)} {y : SymSlotP n (d₂.1 + 1)}
    (h : (⟨d₁, x⟩ : ColM n m) = ⟨d₂, y⟩) : x.val = y.val := by
  have hd : d₁ = d₂ := congrArg Sigma.fst h
  subst hd
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)

def removeAtM (a : Fin n) : EqnM n m → ColM n m
  | ⟨k, t⟩ =>
    ⟨⟨2 * m - 1 - k.1, by have := k.isLt; omega⟩,
      symCast (by dsimp only; have := k.isLt; omega)
        (prependTuple (fun _ : Fin (k.1 + 1) => a) t)⟩

lemma removeAtM_inj (a : Fin n) : Function.Injective (removeAtM (m := m) a) := by
  rintro ⟨k₁, t₁⟩ ⟨k₂, t₂⟩ h
  have hk_val : 2 * m - 1 - k₁.1 = 2 * m - 1 - k₂.1 := congrArg (fun x : ColM n m => x.1.1) h
  have hk : k₁ = k₂ := Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega)
  subst hk
  have hv : (prependTuple (fun _ : Fin (k₁.1 + 1) => a) t₁).val =
      (prependTuple (fun _ : Fin (k₁.1 + 1) => a) t₂).val := colM_val_eq h
  rw [prependTuple_const_inj a (Subtype.ext hv)]

def keepM (m : ℕ) (a : Fin n) : Finset (ColM n m) :=
  Finset.univ \ Finset.univ.image (removeAtM a)

lemma lostM_iff (a : Fin n) (j : ColM n m) :
    j ∉ keepM m a ↔ ∃ z : EqnM n m, removeAtM a z = j := by
  simp only [keepM, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_image]

lemma keepM_card (m : ℕ) (a : Fin n) : (keepM m a).card = higherThreshold n m := by
  rw [keepM, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ (removeAtM_inj a)]
  simp only [Finset.card_univ, Fintype.card_sigma, symSlotP_card]
  have hcol : ∑ d : Fin (2 * m), symDim n (d.1 + 1) =
      (∑ j : Fin m, symDim n (2 * j.1 + 1)) + ∑ j : Fin m, symDim n (2 * (j.1 + 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
      ring
  have heqn : ∑ k : Fin m, symDim n (2 * m - 1 - 2 * k.1) =
      ∑ j : Fin m, symDim n (2 * j.1 + 1) := by
    refine Fintype.sum_equiv (Fin.revPerm) _ _ fun k => ?_
    congr 1
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have := k.isLt
    omega
  rw [hcol, heqn, higherThreshold]
  omega

def constSlot (d : ℕ) (a : Fin n) : SymSlotP n d :=
  ⟨Multiset.replicate d a, Multiset.card_replicate d a⟩

def witnessM {m : ℕ} (hm : 2 ≤ m) (i j k : Fin n) : ColM n m :=
  if k = i then
    ⟨⟨2 * m - 2, by omega⟩, symCast (by dsimp only; omega) (constSlot (2 * m - 1) j)⟩
  else
    ⟨⟨2 * m - 1, by omega⟩, k ::ₛ constSlot (2 * m - 1) j⟩

lemma witnessM_inj {m : ℕ} (hm : 2 ≤ m) (i j : Fin n) :
    Function.Injective (witnessM hm i j) := by
  intro k₁ k₂ h
  unfold witnessM at h
  split_ifs at h with h1 h2 h2
  · exact h1.trans h2.symm
  · exfalso; have := congrArg (fun x : ColM n m => x.1.1) h; dsimp only at this; omega
  · exfalso; have := congrArg (fun x : ColM n m => x.1.1) h; dsimp only at this; omega
  · have hv : (k₁ ::ₛ constSlot (2 * m - 1) j).val = (k₂ ::ₛ constSlot (2 * m - 1) j).val :=
      colM_val_eq h
    exact (Sym.cons_inj_left _ _ _).mp (Subtype.ext hv)

private lemma colM_ext {m : ℕ} {x y : ColM n m} (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) :
    x = y := by
  rcases x with ⟨d₁, s₁⟩
  rcases y with ⟨d₂, s₂⟩
  dsimp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk d₁) (Subtype.ext h2)

lemma witnessM_in {m : ℕ} (hm : 2 ≤ m) {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    witnessM hm i j k ∈ keepM m i \ keepM m j := by
  refine Finset.mem_sdiff.mpr ⟨?_, (lostM_iff j _).mpr ?_⟩
  · by_contra hn
    obtain ⟨⟨r, t⟩, hr⟩ := (lostM_iff i _).mp hn
    unfold witnessM removeAtM at hr
    split_ifs at hr with hki
    · have hrv : 2 * m - 1 - r.1 = 2 * m - 2 := congrArg (fun x : ColM n m => x.1.1) hr
      have hr1 : r.1 = 1 := by have := r.isLt; omega
      have hv := congrArg (Multiset.count i) (colM_val_eq hr)
      change Multiset.count i (prependTuple (fun _ : Fin (r.1 + 1) => i) t).val =
          Multiset.count i (Multiset.replicate (2 * m - 1) j) at hv
      rw [prependTuple_const_val, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_replicate] at hv
      simp [hij.symm, hr1] at hv
    · have hrv : 2 * m - 1 - r.1 = 2 * m - 1 := congrArg (fun x : ColM n m => x.1.1) hr
      have hr0 : r.1 = 0 := by have := r.isLt; omega
      have hv := congrArg (Multiset.count i) (colM_val_eq hr)
      change Multiset.count i (prependTuple (fun _ : Fin (r.1 + 1) => i) t).val =
          Multiset.count i (k ::ₘ Multiset.replicate (2 * m - 1) j) at hv
      rw [prependTuple_const_val, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_cons, Multiset.count_replicate] at hv
      simp [hij.symm, Ne.symm hki, hr0] at hv
  · unfold witnessM
    split_ifs with hki
    · refine ⟨⟨⟨1, by omega⟩, constSlot (2 * m - 3) j⟩, ?_⟩
      apply colM_ext (Fin.ext (by dsimp [removeAtM]; omega))
      change (prependTuple (fun _ : Fin 2 => j) (constSlot (2 * m - 3) j)).val =
        Multiset.replicate (2 * m - 1) j
      rw [prependTuple_const_val]
      change Multiset.replicate 2 j + Multiset.replicate (2 * m - 3) j = Multiset.replicate (2 * m - 1) j
      rw [← Multiset.replicate_add, show 2 + (2 * m - 3) = 2 * m - 1 by omega]
    · let t₀ : SymSlotP n (2 * m - 1 - 2 * 0) := symCast (by omega) (k ::ₛ constSlot (2 * m - 2) j)
      refine ⟨⟨⟨0, by omega⟩, t₀⟩, ?_⟩
      refine colM_ext (Fin.ext (show (removeAtM j ⟨⟨0, by omega⟩, t₀⟩).1.1 = 2 * m - 1 from rfl)) ?_
      change (prependTuple (fun _ : Fin 1 => j) t₀).val =
        k ::ₘ Multiset.replicate (2 * m - 1) j
      rw [prependTuple_const_val]
      change Multiset.replicate 1 j + (k ::ₘ Multiset.replicate (2 * m - 2) j) =
        k ::ₘ Multiset.replicate (2 * m - 1) j
      rw [Multiset.replicate_one, Multiset.singleton_add, Multiset.cons_swap,
        ← Multiset.replicate_succ, show (2 * m - 2) + 1 = 2 * m - 1 by omega]

theorem separationM {m : ℕ} (hm : 2 ≤ m) {i j : Fin n} (hij : i ≠ j) :
    n ≤ (keepM m i \ keepM m j).card := by
  have hh : Finset.univ.image (witnessM hm i j) ⊆ keepM m i \ keepM m j := by
    intro w hw
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    exact witnessM_in hm hij k
  simpa only [Finset.card_image_of_injective _ (witnessM_inj hm i j), Finset.card_univ,
    Fintype.card_fin] using Finset.card_le_card hh

def letterM : ColM n m → MI n
  | ⟨_, t⟩ => miOfSlot t

lemma letterM_deg (j : ColM n m) : deg (letterM j) ≤ 2 * m := by
  rcases j with ⟨d, t⟩
  rw [letterM, deg_miOfSlot]
  exact d.isLt

lemma letterM_inj : Function.Injective (letterM (m := m) (n := n)) := by
  rintro ⟨d₁, t₁⟩ ⟨d₂, t₂⟩ h
  have hd := congrArg deg h
  rw [letterM, letterM, deg_miOfSlot, deg_miOfSlot] at hd
  have heq : d₁ = d₂ := Fin.ext (by omega)
  subst heq
  exact congrArg (Sigma.mk d₁) (miOfSlot_injective h)

def lettersM (r : Fin q) (z : Others r × ColM n m) : Index n q :=
  (z.1.val, letterM z.2)

lemma lettersM_inj (r : Fin q) : Function.Injective (lettersM (m := m) (n := n) r) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (letterM_inj (congrArg Prod.snd h))

def flatM (p : Point n q L) (r : Fin q) : Matrix (Others r) (ColM n m) L :=
  Matrix.of fun u j => p (X (lettersM r (u, j)))

def errorsM (L : Type) [Field L] (m : ℕ) (r : Fin q) (B : Finset (Index n q)) :
    (↥(rest r B) → L) →ₗ[L] Matrix (Others r) (ColM n m) L where
  toFun e := Matrix.of fun u j =>
    if h : lettersM r (u, j) ∈ rest r B then e ⟨lettersM r (u, j), h⟩ else 0
  map_add' e f := by ext u j; simp only [Matrix.of_apply, Matrix.add_apply]; split <;> simp
  map_smul' c e := by
    ext u j; simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]; split <;> simp

lemma vary_flatM [CharZero L] {p : Point n q L} {B : Finset (Index n q)} (ho : Omit p B) (r : Fin q) :
    Varies (flatM (m := m) p r) (errorsM L m r B) := by
  intro Y
  let g : Others r × ColM n m → L := fun z => Y z.1 z.2
  let y := Function.extend (lettersM r) g (0 : Index n q → L)
  let S := indices n q (2 * m) \ B
  obtain ⟨δ, hδ⟩ := prescribe p (ho S Finset.sdiff_disjoint) y
  let e : ↥(rest r B) → L := fun t => y t - δ (p (X t.val))
  refine ⟨δ, e, fun u j => ?_⟩
  let t := lettersM r (u, j)
  have he : y t = Y u j := (lettersM_inj r).extend_apply g _ (u, j)
  change Y u j = δ (p (X t)) + (if h : t ∈ rest r B then e ⟨t, h⟩ else 0)
  split
  · rw [← he]; exact (add_sub_cancel _ _).symm
  · rename_i h
    have ht : t ∈ S := Finset.mem_sdiff.mpr ⟨included.mpr (letterM_deg j),
      fun ht => h (Finset.mem_filter.mpr ⟨ht, u.property⟩)⟩
    rw [add_zero, hδ t ht, he]

lemma omit_rowM (hn : 0 < n) (hq : higherThreshold n m < q)
    {B : Finset (Index n q)} (hb : B.card ≤ n) : ∃ r : Fin q, (rest r B).card < n := by
  by_cases h : B.Nonempty
  · obtain ⟨t, ht⟩ := h
    refine ⟨t.1, lt_of_lt_of_le (Finset.card_lt_card ?_) hb⟩
    exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨t, ht, fun h => (Finset.mem_filter.mp h).2 rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨⟨0, by omega⟩, by simpa [rest] using hn⟩

theorem frozen_axisM [CharZero L] (hn : 0 < n) (hm : 2 ≤ m) (hq : higherThreshold n m < q)
    {p : Point n q L} {B : Finset (Index n q)} (hb : B.card ≤ n) (ho : Omit p B) :
    ∃ (r : Fin q) (i : Fin n), ∀ v : ColM n m → L, (∀ j, j ∉ keepM m i → v j = 0) →
      (flatM p r).mulVec v = 0 → v = 0 := by
  obtain ⟨r, hr⟩ := omit_rowM hn hq hb
  refine ⟨r, rank_alternative (S := keepM m) (vary_flatM ho r) (fun i => ?_) ?_ ?_⟩
  · rw [keepM_card, show Fintype.card (Others r) = q - 1 by
      change Fintype.card {u : Fin q // ¬ u = r} = _
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]]
    omega
  · simpa only [Fintype.card_fin, Fintype.card_coe] using hr
  · intro i j hij
    rw [Fintype.card_coe]
    exact hr.trans_le (separationM hm hij)

def colOfWord (k : Fin m) (t : SymSlotP n (2 * m - 1 - 2 * k.1))
    (w : Fin (k.1 + 1) → Fin n) : ColM n m :=
  ⟨⟨2 * m - 1 - k.1, by have := k.isLt; omega⟩,
    symCast (by dsimp only; have := k.isLt; omega) (prependTuple w t)⟩

def symRowM {A : Type} [CommRing A] (ξ : Fin n → A) (z : EqnM n m) : ColM n m → A :=
  ∑ w : Fin (z.1.1 + 1) → Fin n,
    Pi.single (colOfWord z.1 z.2 w)
      ((multTuple z.2 w : A) * ∏ p : Fin (z.1.1 + 1), ξ (w p))

def stackM {A R : Type} [CommRing A] (Z : Matrix R (ColM n m) A) (ξ : Fin n → A) :
    Matrix (R ⊕ EqnM n m) (ColM n m) A :=
  Matrix.of (Sum.elim Z.row (symRowM ξ))

lemma symRowM_action {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (ξ : Fin n → A) (z : EqnM n m) (v : ColM n m → M) :
    ∑ j : ColM n m, symRowM ξ z j • v j =
      ∑ w : Fin (z.1.1 + 1) → Fin n,
        ((multTuple z.2 w : A) * ∏ p : Fin (z.1.1 + 1), ξ (w p)) • v (colOfWord z.1 z.2 w) := by
  simp only [symRowM, Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [Pi.single_apply, ite_smul]

omit [Algebra ℝ L] in
lemma stackM_axis [CharZero L] {R : Type} {Z : Matrix R (ColM n m) L} {a : Fin n}
    (hi : ∀ v, (∀ j, j ∉ keepM m a → v j = 0) → Z.mulVec v = 0 → v = 0) :
    ∀ v, (stackM Z (axis L a)).mulVec v = 0 → v = 0 := by
  intro v hv
  refine hi v (fun j hj => ?_) (funext fun r => congrFun hv (.inl r))
  obtain ⟨z, rfl⟩ := (lostM_iff a j).mp hj
  have e : ∑ k, symRowM (axis L a) z k • v k = (0 : L) := congrFun hv (.inr z)
  rw [symRowM_action] at e
  let w₀ : Fin (z.1.1 + 1) → Fin n := fun _ => a
  rw [Finset.sum_eq_single_of_mem w₀ (Finset.mem_univ _)] at e
  · have hprod : (∏ p : Fin (z.1.1 + 1), axis L a (w₀ p)) = 1 := by
      simp [axis, w₀]
    have hmul_ne : (multTuple z.2 w₀ : L) ≠ 0 :=
      Nat.cast_ne_zero.mpr (multTuple_pos z.2 w₀).ne'
    rw [hprod, mul_one, smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hmul_ne
  · intro w _ hw
    have hex : ∃ p : Fin (z.1.1 + 1), w p ≠ a := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    obtain ⟨p, hp⟩ := hex
    have hprod0 : (∏ q : Fin (z.1.1 + 1), axis L a (w q)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) (by simp [axis, hp])
    rw [hprod0, mul_zero, zero_smul]

def degreeM {R : Type} : R ⊕ EqnM n m → ℕ
  | .inl _ => 0
  | .inr z => z.1.1 + 1

lemma lead_singleM {δ : Derivation ℝ L L} {j : ColM n m} {x y : L} {d : ℕ}
    (h : Leading δ d x y) (k : ColM n m) :
    Leading δ d ((Pi.single j x : ColM n m → L) k) ((Pi.single j y : ColM n m → L) k) := by
  simp only [Pi.single_apply]
  split
  · exact h
  · exact lead_zero _ _

lemma lead_stackM {R : Type} {δ : Derivation ℝ L L} {Z : Matrix R (ColM n m) L}
    {ξ : Fin n → L} {a : Fin n}
    (hz : ∀ r j, δ (Z r j) = 0) (he : ∀ i, δ (ξ i) = axis L a i) :
    ∀ r j, Leading δ (degreeM r) (stackM Z ξ r j) (stackM Z (axis L a) r j) := by
  have hh (i : Fin n) : Leading δ 1 (ξ i) (axis L a i) := by
    refine ⟨by simpa using he i, ?_⟩
    simp only [axis, Pi.single_apply]
    split
    · exact δ.map_one_eq_zero
    · exact map_zero δ
  rintro (r | z) j
  · exact lead_const (hz r j)
  · change Leading δ (z.1.1 + 1) (symRowM ξ z j) (symRowM (axis L a) z j)
    simp only [symRowM, Finset.sum_apply]
    refine lead_sum fun w _ => lead_singleM ?_ j
    have hprod : Leading δ (∑ _p : Fin (z.1.1 + 1), 1)
        (∏ p : Fin (z.1.1 + 1), ξ (w p)) (∏ p : Fin (z.1.1 + 1), axis L a (w p)) :=
      lead_prod fun p _ => hh (w p)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hprod
    simpa only [zero_add] using (lead_const (δ.map_natCast (multTuple z.2 w))).mul hprod

lemma map_stackM {A A' R : Type} [CommRing A] [CommRing A'] (p : A →+* A')
    (Z : Matrix R (ColM n m) A) (ξ : Fin n → A) :
    (stackM Z ξ).map p = stackM (Z.map p) (p ∘ ξ) := by
  ext i j
  rcases i with r | z
  · rfl
  · simp [stackM, symRowM, Pi.single_apply, Finset.sum_apply, apply_ite p]

def jetRowsM (m n : ℕ) (r : Fin q) : Matrix (Others r) (ColM n m) (RingX n q) :=
  Matrix.of fun u j => X (lettersM r (u, j))

def constrainM (m : ℕ) (r : Fin q) (f : RingX n q) :
    Matrix (Others r ⊕ EqnM n m) (ColM n m) (RingX n q) :=
  stackM (jetRowsM m n r) (fun i => rationalTotal q i f)

theorem moving_minorM [CharZero L] (hn : 0 < n) (hm : 2 ≤ m) (hq : higherThreshold n m < q)
    (p : Point n q L) (hp : RingHom.ker p.toRingHom ∈ (idealPsiM m n q).minimalPrimes)
    {B : Finset (Index n q)} (hb : B.card ≤ n) (ho : Omit p B) :
    ∃ (r : Fin q) (f : RingX n q), p f = 0 ∧
      ∃ s : ColM n m → Others r ⊕ EqnM n m,
        (((constrainM m r f).map p.toRingHom).submatrix s id).det ≠ 0 := by
  obtain ⟨r, i, hi⟩ := frozen_axisM hn hm hq hb ho
  obtain ⟨_, f, _, _, hf, hmove⟩ := retarget_and_move_psiM hn (by omega) hq p hp ho r
  obtain ⟨δ, hz, he⟩ := hmove (axis L i)
  have ht : ∀ u j, δ (flatM p r u j) = 0 :=
    fun u j => hz (lettersM r (u, j)) (included.mpr (letterM_deg j)) u.property
  refine ⟨r, f, hf, ?_⟩
  rw [constrainM, map_stackM]
  exact leading_minor (lead_stackM ht he) (stackM_axis hi)

end ColumnsAndSymbolM

section DivergenceDescentM

variable {m n q : ℕ}

lemma divIterM_expand (k d : ℕ) (u : BlockM m n q (d + k)) (t : SymSlotP n d) :
    divIterM k d u t =
      ∑ w : Fin k → Fin n,
        multTuple t w • wordT_left (nextT q) (wordOfTuple w) (u (prependTuple w t)) := by
  induction k with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → Fin n)) = {Fin.elim0} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim w Fin.elim0
    rw [huniv, Finset.sum_singleton]
    simp [divIterM, multTuple, wordOfTuple, wordT_left, prependTuple]
  | succ k ih =>
    rw [divIterM, ih (divM u)]
    let eSnoc : (Fin k → Fin n) × Fin n ≃ (Fin (k + 1) → Fin n) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun w => (Fin.init w, w (Fin.last k))
        left_inv := fun ⟨w, i⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun w => Fin.snoc_init_self w }
    rw [← Fintype.sum_equiv eSnoc
      (fun p : (Fin k → Fin n) × Fin n =>
        multTuple t (Fin.snoc p.1 p.2) •
          wordT_left (nextT q) (wordOfTuple (Fin.snoc p.1 p.2))
            (u (prependTuple (Fin.snoc p.1 p.2) t))) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold divM
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_nsmul, smul_smul]
    let wi : Fin (k + 1) → Fin n := Fin.snoc w i
    have hinit : Fin.init wi = w := by simp [wi]
    have hlast : wi (Fin.last k) = i := by simp [wi]
    have hword : wordOfTuple wi = wordOfTuple w ++ [i] := by
      unfold wordOfTuple
      rw [List.ofFn_succ', List.concat_eq_append]
      change List.ofFn (Fin.init wi) ++ [wi (Fin.last k)] = List.ofFn w ++ [i]
      rw [hinit, hlast]
    have hmult : multTuple t wi = multTuple t w * times (prependTuple w t) i := by
      simp [multTuple, hinit, hlast]
    have hprep : prependTuple wi t = i ::ₛ prependTuple w t := by
      simp [prependTuple, hinit, hlast]
    change _ = multTuple t wi • wordT_left (nextT q) (wordOfTuple wi) (u (prependTuple wi t))
    rw [hword, wordT_left_append, hmult, hprep]
    rfl

lemma derivProd_wordOfTuple {R : Type} [CommRing R] [Algebra ℚ R]
    (D : Fin n → Derivation ℚ R R) (f : R) {k : ℕ} (w : Fin k → Fin n) :
    derivProd D f (wordOfTuple w) = ∏ p : Fin k, D (w p) f := by
  induction k with
  | zero => simp [wordOfTuple, derivProd]
  | succ k ih =>
    have hof : wordOfTuple w = wordOfTuple (Fin.init w) ++ [w (Fin.last k)] :=
      (List.ofFn_succ' w).trans List.concat_eq_append
    rw [hof, derivProd_append, ih (Fin.init w), Fin.prod_univ_castSucc]
    simp [derivProd, Fin.init]

theorem psiMSystem (m n q : ℕ) :
    System (rationalTotal (n := n) q) (nextT (T := SlotM n m) q)
      (equationsT (F_PsiM m n q)) :=
  ⟨nextT_product q, equationsT_closed (F_PsiM m n q)⟩

abbrev satPsiM (m : ℕ) {P : Ideal (RingX n q)} (hp : P.IsPrime) :
    Submodule (RingX n q) (WM m n q) :=
  sat (equationsT (F_PsiM m n q)) hp

def unknownM (m n q : ℕ) : ColM n m → WM m n q
  | ⟨d, t⟩ => blockA m n q (d.1 + 1) t

def TogetherM (S : Submodule (RingX n q) (WM m n q)) (f : RingX n q) (N : ℕ) : Prop :=
  ∀ j : ColM n m, f ^ N • unknownM m n q j ∈ S

lemma tildeA_eq_smul_blockA (d : ℕ) :
    tildeA m n q d = (MvPolynomial.C ((Nat.factorial d : ℝ)⁻¹) : RingX n q) • blockA m n q d := by
  unfold blockA
  rw [smul_smul, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)),
    map_one, one_smul]

lemma blockA_symCast {a b : ℕ} (h : a = b) (s : SymSlotP n a) :
    blockA m n q b (symCast h s) = blockA m n q a s := by
  subst h; rfl

lemma tildeA_symCast {a b : ℕ} (h : a = b) (s : SymSlotP n a) :
    tildeA m n q b (symCast h s) = tildeA m n q a s := by
  subst h; rfl

lemma togetherM_start {P : Ideal (RingX n q)} (hp : P ∈ (idealPsiM m n q).minimalPrimes)
    {f : RingX n q} (hf : f ∈ P) :
    ∃ N : ℕ, TogetherM (satPsiM m hp.1.1) f N := by
  obtain ⟨c, hc, N₀, hm⟩ := separate_component hp hf
  have hunit (s : SlotM n m) : f ^ N₀ • valueRowT q s ∈ satPsiM m hp.1.1 := by
    have e := hm s
    rw [mul_pow, mul_smul, smul_comm] at e
    have : P.IsPrime := hp.1.1
    exact ⟨c ^ N₀, P.primeCompl.pow_mem hc N₀, e⟩
  have hSys := (psiMSystem m n q).saturate hp.1.1
  refine ⟨N₀ + m, fun ⟨d, t⟩ => ?_⟩
  unfold unknownM blockA tildeA
  simp only [Pi.smul_apply, Finset.sum_apply, smul_comm (f ^ (N₀ + m)), Finset.smul_sum]
  refine (satPsiM m hp.1.1).sum_mem fun j _ => (satPsiM m hp.1.1).smul_mem _ ?_
  split_ifs with hj
  · simp only [Pi.smul_apply, smul_comm (f ^ (N₀ + m))]
    refine (satPsiM m hp.1.1).smul_mem _ ?_
    rw [divIterM_expand]
    rw [Finset.smul_sum]
    refine (satPsiM m hp.1.1).sum_mem fun w _ => ?_
    rw [smul_comm]
    refine (satPsiM m hp.1.1).toAddSubmonoid.nsmul_mem ?_ _
    have hpow : f ^ (N₀ + (2 * (j.1 + 1) - (d.1 + 1))) •
        wordT_left (nextT q) (wordOfTuple w)
          (unitBlockM m n q j (symCast (by omega) (prependTuple w t))) ∈ satPsiM m hp.1.1 := by
      have := next_power_word hSys (hunit ⟨j, symCast (by omega) (prependTuple w t)⟩)
        (wordOfTuple w)
      rwa [length_wordOfTuple] at this
    have hle : 2 * (j.1 + 1) - (d.1 + 1) ≤ m := by have := j.isLt; omega
    have hsplit : N₀ + m = (m - (2 * (j.1 + 1) - (d.1 + 1))) + (N₀ + (2 * (j.1 + 1) - (d.1 + 1))) := by omega
    rw [hsplit, pow_add, mul_smul]
    exact (satPsiM m hp.1.1).smul_mem _ hpow
  · simp

lemma reduceM_k {P : Ideal (RingX n q)} (hp : P.IsPrime) {f : RingX n q} {N : ℕ}
    (hT : TogetherM (satPsiM m hp) f (N + 1)) (z : EqnM n m) :
    ∑ j : ColM n m, symRowM (fun i => rationalTotal q i f) z j • (f ^ N • unknownM m n q j) ∈
      satPsiM m hp := by
  let S := satPsiM m hp
  have hSys := (psiMSystem m n q).saturate hp
  let k := z.1
  let K := k.1 + 1
  let deg₀ := 2 * m - 1 - 2 * k.1
  have hk1 : 1 ≤ K := Nat.succ_pos _
  have hkm : K ≤ m := k.isLt
  have hdeg₀ : 2 * m + 1 - 2 * K = deg₀ := by omega
  have hdiv := congrFun (div_ident_tildeA (n := n) (q := q) hk1 hkm)
    (symCast hdeg₀.symm z.2)
  have hrhs_mem :
      f ^ (N + K) •
        (∑ r : Fin K,
          (MvPolynomial.C (elimCoeff m K r : ℝ) : RingX n q) •
            divIterM r.1 (2 * m + 1 - 2 * K) (tildeA m n q (2 * m + 1 - 2 * K + r.1)))
        (symCast hdeg₀.symm z.2) ∈ S := by
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
    refine S.sum_mem fun r _ => ?_
    rw [smul_comm]
    refine S.smul_mem _ ?_
    rw [divIterM_expand, Finset.smul_sum]
    refine S.sum_mem fun w _ => ?_
    rw [smul_comm]
    refine S.toAddSubmonoid.nsmul_mem ?_ _
    let d_r : Fin (2 * m) := ⟨2 * m - 2 * K + r.1, by omega⟩
    have hd_r : 2 * m + 1 - 2 * K + r.1 = d_r.1 + 1 := by dsimp only [d_r]; omega
    have hmem_t : f ^ (N + 1) • tildeA m n q (2 * m + 1 - 2 * K + r.1)
        (prependTuple w (symCast hdeg₀.symm z.2)) ∈ S := by
      rw [tildeA_eq_smul_blockA, Pi.smul_apply, smul_comm]
      refine S.smul_mem _ ?_
      rw [← blockA_symCast hd_r (prependTuple w (symCast hdeg₀.symm z.2))]
      exact hT ⟨d_r, symCast hd_r (prependTuple w (symCast hdeg₀.symm z.2))⟩
    have hnext := next_power_word hSys hmem_t (wordOfTuple w)
    rw [length_wordOfTuple] at hnext
    have hsplit : N + K = (K - 1 - r.1) + (N + 1 + r.1) := by have := r.isLt; omega
    rw [hsplit, pow_add, mul_smul]
    exact S.smul_mem _ hnext
  have hlhs_mem :
      f ^ (N + K) •
        divIterM K (2 * m + 1 - 2 * K)
          (fun s => tildeA m n q (2 * m + 1 - K) (symCast (by omega) s))
          (symCast hdeg₀.symm z.2) ∈ S := by
    rwa [hdiv]
  have hcast_lhs :
      divIterM K (2 * m + 1 - 2 * K)
        (fun s => tildeA m n q (2 * m + 1 - K) (symCast (by omega) s))
        (symCast hdeg₀.symm z.2) =
      divIterM K deg₀
        (fun s => tildeA m n q (2 * m - k.1) (symCast (by omega) s)) z.2 := by
    have h1 : 2 * m + 1 - K = 2 * m - k.1 := by omega
    have hgen : ∀ {d₁ d₂ b₁ b₂ : ℕ} (hd : d₁ = d₂) (hb : b₁ = b₂)
        (h₁ : d₁ + K = b₁) (h₂ : d₂ + K = b₂) (t : SymSlotP n d₂),
        divIterM K d₁ (fun s => tildeA m n q b₁ (symCast h₁ s)) (symCast hd.symm t) =
        divIterM K d₂ (fun s => tildeA m n q b₂ (symCast h₂ s)) t := by
      rintro d₁ _ b₁ _ rfl rfl _ _ t
      rfl
    exact hgen hdeg₀ h1 (by omega) (by omega) z.2
  rw [hcast_lhs, divIterM_expand, Finset.smul_sum] at hlhs_mem
  have hblock_col (w : Fin K → Fin n) :
      blockA m n q (2 * m - k.1) (symCast (by omega) (prependTuple w z.2)) =
      unknownM m n q (colOfWord k z.2 w) := by
    have hdeg : 2 * m - k.1 = 2 * m - 1 - k.1 + 1 := by have := k.isLt; omega
    rw [← blockA_symCast hdeg]
    exact congrArg (blockA m n q _) (Subtype.ext rfl)
  have hsum_diff :
      ∑ w : Fin K → Fin n,
        (multTuple z.2 w : ℕ) •
          (f ^ (N + K) • wordT_left (nextT q) (wordOfTuple w)
            (tildeA m n q (2 * m - k.1) (symCast (by omega) (prependTuple w z.2))) -
          ((-1 : RingX n q) ^ K * ((Nat.ascFactorial (N + 1) K : ℕ) : RingX n q) *
            derivProd (rationalTotal q) f (wordOfTuple w)) •
            (f ^ N • tildeA m n q (2 * m - k.1) (symCast (by omega) (prependTuple w z.2)))) ∈ S := by
    refine S.sum_mem fun w _ => S.toAddSubmonoid.nsmul_mem ?_ _
    have hmem_w : f ^ (N + 1) • tildeA m n q (2 * m - k.1) (symCast (by omega) (prependTuple w z.2)) ∈ S := by
      rw [tildeA_eq_smul_blockA, Pi.smul_apply, smul_comm]
      refine S.smul_mem _ ?_
      rw [hblock_col w]
      exact hT (colOfWord k z.2 w)
    have haw := at_word hSys hmem_w (wordOfTuple w)
    rwa [length_wordOfTuple] at haw
  have hcomb := S.sub_mem hlhs_mem hsum_diff
  simp only [smul_sub, Finset.sum_sub_distrib, smul_comm (f ^ (N + K)), sub_sub_cancel] at hcomb
  let scalar : ℝ := (-1 : ℝ) ^ K * (Nat.ascFactorial (N + 1) K : ℝ) *
      (Nat.factorial (2 * m - k.1) : ℝ)⁻¹
  have hasc_pos : ∀ r : ℕ, 0 < Nat.ascFactorial (N + 1) r := fun r => by
    induction r with
    | zero => exact Nat.one_pos
    | succ r ihr =>
      rw [Nat.ascFactorial_succ]
      exact Nat.mul_pos (by omega) ihr
  have hscalar_ne : scalar ≠ 0 := by
    dsimp only [scalar]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
    · exact Nat.cast_ne_zero.mpr (hasc_pos K).ne'
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hres := S.smul_mem (MvPolynomial.C scalar⁻¹ : RingX n q) hcomb
  rw [symRowM_action]
  convert hres using 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← hblock_col w, tildeA_eq_smul_blockA, Pi.smul_apply, smul_comm (f ^ N), derivProd_wordOfTuple]
  simp only [← Nat.cast_smul_eq_nsmul (RingX n q), smul_smul]
  congr 1
  have hsc : (MvPolynomial.C scalar⁻¹ : RingX n q) * MvPolynomial.C scalar = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hscalar_ne, map_one]
  calc ((multTuple z.2 w : RingX n q) * ∏ p : Fin K, rationalTotal q (w p) f) * f ^ N
      = ((multTuple z.2 w : RingX n q) * ∏ p : Fin K, rationalTotal q (w p) f) * f ^ N *
          (MvPolynomial.C scalar⁻¹ * MvPolynomial.C scalar) := by rw [hsc, mul_one]
    _ = _ := by
          simp only [scalar, map_mul, map_pow, map_neg, map_one, map_natCast]
          ring

lemma togetherM_step {L : Type} [Field L] [Algebra ℝ L]
    (p : Point n q L) (hp : (RingHom.ker p.toRingHom).IsPrime)
    {f : RingX n q} {N : ℕ}
    (r : Fin q) (hr : ∃ s : ColM n m → Others r ⊕ EqnM n m,
      (((constrainM m r f).map p.toRingHom).submatrix s id).det ≠ 0)
    (h : TogetherM (satPsiM m hp) f (N + 1)) :
    TogetherM (satPsiM m hp) f N := by
  apply eliminate hp (A := constrainM m r f) _ hr
  rintro (u | z)
  · change ∑ j : ColM n m, (X (u.val, letterM j) : RingX n q) • (f ^ N • unknownM m n q j) ∈ satPsiM m hp
    simp_rw [smul_comm _ (f ^ N)]
    rw [← Finset.smul_sum]
    have hrow : ∑ j : ColM n m, (X (u.val, letterM j) : RingX n q) • unknownM m n q j =
        F_PsiM m n q u.val := by
      rw [grouped_F_PsiM, Fintype.sum_sigma]
      rfl
    rw [hrow]
    have he : F_PsiM m n q u.val ∈ equationsT (F_PsiM m n q) :=
      Submodule.subset_span ⟨u.val, [], rfl⟩
    exact (satPsiM m hp).smul_mem _ (le_sat _ hp he)
  · exact reduceM_k hp h z

lemma togetherM_end {P : Ideal (RingX n q)} (hp : P ∈ (idealPsiM m n q).minimalPrimes)
    {f : RingX n q} (h : TogetherM (satPsiM m hp.1.1) f 0) : False := by
  let S := satPsiM m hp.1.1
  have hSys := (psiMSystem m n q).saturate hp.1.1
  have htilde (d : Fin (2 * m)) (t : SymSlotP n (d.1 + 1)) : tildeA m n q (d.1 + 1) t ∈ S := by
    have ht := h ⟨d, t⟩
    rw [pow_zero, one_smul] at ht
    rw [tildeA_eq_smul_blockA, Pi.smul_apply]
    exact S.smul_mem _ ht
  have hdiv_mem : ∀ {k d : ℕ} (u : BlockM m n q (d + k)),
      (∀ t, u t ∈ S) → ∀ t, divIterM k d u t ∈ S := by
    intro k d u hu t
    rw [divIterM_expand]
    refine S.sum_mem fun w _ => S.toAddSubmonoid.nsmul_mem ?_ _
    have hstep : ∀ (l : List (Fin n)) (v : WM m n q), v ∈ S → wordT_left (nextT q) l v ∈ S := by
      intro l
      induction l with
      | nil => intro v hv; exact hv
      | cons i l ih => intro v hv; exact hSys.closed i _ (ih v hv)
    exact hstep _ _ (hu _)
  have hdown : ∀ s : ℕ, s ≤ m → ∀ j : Fin m, m - s ≤ j.1 →
      ∀ t : SymSlotP n (2 * (j.1 + 1)), unitBlockM m n q j t ∈ S := by
    intro s
    induction s with
    | zero => intro _ j hj; omega
    | succ s ih =>
      intro hs j hj t
      by_cases hgt : m - s ≤ j.1
      · exact ih (by omega) j hgt t
      · let d : Fin (2 * m) := ⟨2 * j.1 + 1, by have := j.isLt; omega⟩
        have hd : 2 * (j.1 + 1) = d.1 + 1 := by dsimp only [d]; omega
        have hmem := htilde d (symCast hd t)
        rw [tildeA_symCast hd t] at hmem
        unfold tildeA at hmem
        simp only [Finset.sum_apply] at hmem
        have hother : ∑ l ∈ Finset.univ.erase j,
            (if h : l.1 + 1 ≤ 2 * (j.1 + 1) ∧ 2 * (j.1 + 1) ≤ 2 * (l.1 + 1) then
              (MvPolynomial.C (psiMScalar l.1 * (Nat.choose (l.1 + 1) (2 * (l.1 + 1) - 2 * (j.1 + 1)) : ℝ)) : RingX n q) •
                divIterM (2 * (l.1 + 1) - 2 * (j.1 + 1)) (2 * (j.1 + 1))
                  (fun s => unitBlockM m n q l (symCast (by omega) s))
            else 0) t ∈ S := by
          refine S.sum_mem fun l hl => ?_
          have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
          split_ifs with hcond
          · have hge : m - s ≤ l.1 := by
              have hne : l.1 ≠ j.1 := fun e => hlj (Fin.ext e)
              omega
            simp only [Pi.smul_apply]
            refine S.smul_mem _ (hdiv_mem _ (fun u => ih (by omega) l hge _) t)
          · exact zero_mem S
        have hsingle := S.sub_mem hmem hother
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_sub_cancel_right] at hsingle
        have hself : j.1 + 1 ≤ 2 * (j.1 + 1) ∧ 2 * (j.1 + 1) ≤ 2 * (j.1 + 1) := ⟨by omega, le_rfl⟩
        simp only [hself, and_self, ↓reduceDIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
          mul_one, Pi.smul_apply] at hsingle
        have hdiv0 : ∀ (k : ℕ) (hk : k = 0) (u : BlockM m n q (2 * (j.1 + 1) + k))
            (s₀ : SymSlotP n (2 * (j.1 + 1))),
            divIterM k (2 * (j.1 + 1)) u s₀ = u (symCast (by omega) s₀) := by
          rintro _ rfl u s₀; rfl
        rw [hdiv0 _ (Nat.sub_self _)] at hsingle
        have hpsi_ne : psiMScalar j.1 ≠ 0 := by
          unfold psiMScalar
          exact mul_ne_zero (pow_ne_zero _ (by norm_num))
            (div_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        have hres := S.smul_mem (MvPolynomial.C (psiMScalar j.1)⁻¹ : RingX n q) hsingle
        rw [smul_smul, ← map_mul, inv_mul_cancel₀ hpsi_ne, map_one, one_smul] at hres
        exact hres
  apply annihilator_le (S := equationsT (F_PsiM m n q)) (e := valueRowT q) hp.1.1 _ hp.1.2
  rintro ⟨j, t⟩
  exact hdown m le_rfl j (by omega) t

theorem exclusionM {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (hn : 0 < n) (hm : 2 ≤ m) (hq : higherThreshold n m < q)
    (p : Point n q L) (hp : RingHom.ker p.toRingHom ∈ (idealPsiM m n q).minimalPrimes)
    {B : Finset (Index n q)} (hb : B.card ≤ n) (ho : Omit p B) : False := by
  obtain ⟨r, f, hf, hr⟩ := moving_minorM hn hm hq p hp hb ho
  obtain ⟨N, hN⟩ := togetherM_start (f := f) hp hf
  induction N with
  | zero => exact togetherM_end hp hN
  | succ k ih => exact ih (togetherM_step p hp.1.1 r hr hN)

theorem psiM_avoids_ge_two (hn : 0 < n) (hm : 2 ≤ m) (hq : higherThreshold n m < q) :
    AvoidsSmallSetsPsiM m n q := by
  intro B hb
  let A := supported ℝ (↑B : Set (Index n q))ᶜ
  let T : Submonoid (RingX n q) :=
    { carrier := {u | u ∈ A ∧ u ≠ 0}
      one_mem' := ⟨one_mem _, one_ne_zero⟩
      mul_mem' := fun {u v} hu hv => ⟨mul_mem hu.1 hv.1, mul_ne_zero hu.2 hv.2⟩ }
  have nd : ¬ Disjoint (idealPsiM m n q : Set (RingX n q)) T := by
    intro dis
    obtain ⟨Q, hQ, hcQ, hdis⟩ := Ideal.exists_le_prime_disjoint (idealPsiM m n q) T dis
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hcQ
    have := hP.1.1
    let D := RingX n q ⧸ P
    let F := FractionRing D
    let p : Point n q F := (IsScalarTower.toAlgHom ℝ D F).comp (Ideal.Quotient.mkₐ ℝ P)
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
    have he : RingHom.ker p.toRingHom = P := by
      ext f
      exact (map_eq_zero_iff _ (IsFractionRing.injective D F)
        (x := Ideal.Quotient.mk P f)).trans Ideal.Quotient.eq_zero_iff_mem
    apply exclusionM hn hm hq p (he.symm ▸ hP) hb
    intro S hs f hf hz
    by_contra hn'
    have hp : f ∈ P := by rw [← he]; exact hz
    have hm' : f ∈ A := mem_supported.mpr fun _ ht =>
      Finset.disjoint_left.mp hs (mem_supported.mp hf ht)
    exact Set.disjoint_left.mp hdis (hPQ hp) ⟨hm', hn'⟩
  obtain ⟨f, hf, hfm⟩ := Set.not_disjoint_iff.mp nd
  exact ⟨f, hf, hfm.2, Finset.disjoint_left.mpr fun _ ht => mem_supported.mp hfm.1 ht⟩

theorem psiM_avoids_small_sets (hn : 0 < n) (hm : 0 < m) (hq : higherThreshold n m < q) :
    AvoidsSmallSetsPsiM m n q := by
  by_cases hm1 : m = 1
  · subst hm1
    exact psiM_avoids_one hn hq
  · exact psiM_avoids_ge_two hn (by omega) hq

end DivergenceDescentM

end HigherMetrics
end
