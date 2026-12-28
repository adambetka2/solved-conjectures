module

public import Gromov.CurvedNonlinear.Tools.NormalEuler

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

variable {n q : ℕ} {P : Ideal (Pol n q)} {K : Type} [Field K]
    (p : Pol n q →+* K) (W : Submodule (Pol n q) (Row n q))

abbrev remainderRows (F : Finset (Pol n q)) (b : ℕ) :=
  errors (Ambient.next (n := n) q) (valueRow q) (F : Set (Pol n q)) b

def small (b : ℕ) (w : Row n q) :=
  ∀ k, ∃ F : Finset (Pol n q), (∀ a ∈ F, depth (horizontal q) p k a) ∧
    w ∈ sat (W ⊔ remainderRows F b) (RingHom.ker_isPrime p)

variable {p W} {w z : Row n q} {b d : ℕ}

lemma rem_mono {F G : Finset (Pol n q)} (hf : F ⊆ G) (hb : b ≤ d) :
    remainderRows F b ≤ remainderRows G d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,l,hl,s,rfl⟩
  exact Submodule.subset_span ⟨a,hf ha,l,hl.trans hb,s,rfl⟩

lemma widen {A B : Submodule (Pol n q) (Row n q)} (hl : A ≤ B)
    (h : w ∈ sat A (RingHom.ker_isPrime p)) : w ∈ sat B (RingHom.ker_isPrime p) := by
  obtain ⟨a,ha,hw⟩ := h
  exact ⟨a,ha,hl hw⟩

lemma small_mono (hw : small p W b w) (hb : b ≤ d) : small p W d w := by
  intro k
  obtain ⟨F,hF,h⟩ := hw k
  exact ⟨F,hF,widen (sup_le_sup_left (rem_mono (Finset.Subset.refl _) hb) _) h⟩

lemma small_old (hw : w ∈ W) : small p W 0 w :=
  fun _ => ⟨∅,by simp,le_sat _ _ (Submodule.mem_sup_left hw)⟩

def negligible (p : Pol n q →+* K) (W : Submodule (Pol n q) (Row n q)) :
    Submodule (Pol n q) (Row n q) where
  carrier := {u | ∃ b, small p W b u}
  zero_mem' := ⟨0,small_old W.zero_mem⟩
  add_mem' := by
    classical
    rintro x y ⟨b,hb⟩ ⟨d,hd⟩
    refine ⟨max b d,fun k => ?_⟩
    obtain ⟨F,hF,hx⟩ := hb k
    obtain ⟨G,hG,hy⟩ := hd k
    refine ⟨F ∪ G,fun a ha => (Finset.mem_union.mp ha).elim (hF _) (hG _),?_⟩
    exact Submodule.add_mem _
      (widen (sup_le_sup_left (rem_mono Finset.subset_union_left (le_max_left _ _)) _) hx)
      (widen (sup_le_sup_left (rem_mono Finset.subset_union_right (le_max_right _ _)) _) hy)
  smul_mem' := by
    rintro a x ⟨b,hb⟩
    refine ⟨b,fun k => ?_⟩
    obtain ⟨F,hF,hx⟩ := hb k
    exact ⟨F,hF,Submodule.smul_mem _ a hx⟩

theorem negligible_system (hW : System (horizontal q) (Ambient.next q) W) :
    System (horizontal q) (Ambient.next q) (negligible p W) := by
  classical
  refine ⟨next_product _,?_⟩
  rintro i x ⟨b,hb⟩
  refine ⟨b+1,fun k => ?_⟩
  obtain ⟨F,hF,a,ha,hw⟩ := hb (k+1)
  let G := F ∪ F.image (horizontal q i)
  have hl : remainderRows F b ≤ remainderRows G (b+1) :=
    rem_mono Finset.subset_union_left (Nat.le_succ _)
  have ht : W ⊔ remainderRows F b ≤ W ⊔ remainderRows G (b+1) := sup_le_sup_left hl _
  refine ⟨G,?_,?_⟩
  · intro f hf
    rcases Finset.mem_union.mp hf with h|h
    · exact fun l he => hF f h l (by omega)
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
    exact shift_depth _ _ (hF g hg) i
  have hn : Ambient.next q i (a • x) ∈ W ⊔ remainderRows G (b+1) := by
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hw
    rw [← he,map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (hW.closed i u hu)) (Submodule.mem_sup_right ?_)
    clear he
    unfold remainderRows errors at hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f,hf,l,hh,s,rfl⟩ := hy
      rw [next_product]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf),
          l,by omega,s,rfl⟩)
        (Submodule.subset_span ⟨f,Finset.mem_union_left _ hf,i::l,by simp [hh],s,rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x hx ih =>
      rw [next_product]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hl hx)) (Submodule.smul_mem _ _ ih)
  rw [next_product] at hn
  have hu := le_sat _ (RingHom.ker_isPrime p) hn
  exact cancel_sat (RingHom.ker_isPrime p) ha ((Submodule.add_mem_iff_right _
    (Submodule.smul_mem _ (horizontal q i a) (show x ∈ sat (W ⊔ remainderRows G (b+1)) (RingHom.ker_isPrime p)
      from ⟨a,ha,ht hw⟩))).mp hu)

lemma gen_depth {F : Finset (Pol n q)} {t : ℕ}
    (hF : ∀ a ∈ F, depth (horizontal q) p (t+1) a) (j : ℕ) (hj : j ≤ t) :
    generations (horizontal q) (F : Set (Pol n q)) j ⊆ RingHom.ker p := by
  suffices hh : ∀ f ∈ generations (horizontal q) (F : Set (Pol n q)) j,
      depth (horizontal q) p (t+1-j) f from fun f hf => hh f hf [] (by simp; omega)
  induction j with
  | zero => exact hF
  | succ j ih =>
    rw [generations]
    intro f hf
    obtain ⟨i,g,hg,rfl⟩ := Set.mem_iUnion.mp hf
    have hu := ih (by omega) g hg
    rw [show t+1-j = t+1-(j+1)+1 by omega] at hu
    exact shift_depth _ _ hu i

theorem negligible_eq (hpr : P.IsPrime) (h : Maximal (admissible P) W)
    (hp : RingHom.ker p = (scalars W).radical) : negligible p W = W := by
  classical
  have hw : W ≤ negligible p W := fun x hx => ⟨0,small_old hx⟩
  have hi : scalars W ≤ RingHom.ker p := Ideal.le_radical.trans hp.ge
  have hP : RingHom.ker p ≤ P := by
    rw [hp]
    exact hpr.isRadical.radical_le_iff.mpr h.1.2.2
  refine le_antisymm (h.2 ⟨negligible_system h.1.1,h.1.2.1.trans hw,?_⟩ hw) hw
  refine le_trans ?_ hP
  intro a ha
  by_contra he
  choose b hb using (show ∀ s, ∃ d, small p W d (a • valueRow q s) from ha)
  let t := Finset.univ.sup b
  choose F hF hm using fun s => small_mono (hb s)
    (show b s ≤ t from Finset.le_sup (Finset.mem_univ _)) (t+1)
  let G := Finset.univ.biUnion F
  have hg (x) (hx : x ∈ G) : depth (horizontal q) p (t+1) x := by
    obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hx
    exact hF s x hs
  apply annihilator_le (RingHom.ker_isPrime p) _ hi
  apply Descent.descend h.1.1 (RingHom.ker_isPrime p) (Finset.finite_toSet G) t
  · rw [saturated h (RingHom.ker_isPrime p) hi hP]
    exact fun j hj => (gen_depth hg j hj).trans hp.le
  intro s
  obtain ⟨r,hr,hu⟩ := hm s
  refine ⟨r*a,(RingHom.ker_isPrime p).mul_notMem hr he,?_⟩
  rw [mul_smul]
  exact sup_le_sup_left (rem_mono (show F s ⊆ G from
    fun _ hx => Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hx⟩) le_rfl) W hu

lemma order_bound (w : Row n q) :
    ∃ b, ∀ g : Pol n q, g • w ∈ remainderRows {g} b := by
  classical
  choose l hl using fun t : Universal.Slot n => cell_word (q := q) t.1 t.2
  let b := w.support.sup fun t => (l t).length
  refine ⟨b,fun g => ?_⟩
  apply distribute
  intro s d
  rw [smul_apply,smul_eq_mul,mul_smul,smul_comm]
  by_cases ht : (s,d) ∈ w.support
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨g,Finset.mem_singleton_self _,l (s,d),
      Finset.le_sup (f := fun t => (l t).length) ht,
      s,congrArg (fun y => g • y) (hl (s,d))⟩
  simp [Finsupp.notMem_support_iff.mp ht]

def rowIdeal (W : Submodule (Pol n q) (Row n q)) (w : Row n q) : Ideal (Pol n q) :=
  W.colon {w}

lemma mem_row {f : Pol n q} : f ∈ rowIdeal W w ↔ f • w ∈ W := by
  simp [rowIdeal,Submodule.mem_colon]

theorem normal_test [CharZero K] (hpr : P.IsPrime) (h : Maximal (admissible P) W)
    (hp : RingHom.ker p = (scalars W).radical)
    {u : Fin n → Pol n q} {c : Pol n q} (hu : projects (horizontal q) p u c)
    (hw : ∀ i, u i • w ∈ W) :
    (scalars W).radical ≤ rowIdeal W w := by
  classical
  have hh : Ideal.span (Set.range u) ≤ rowIdeal W w := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_row.mpr (hw i)
  intro f hf
  rw [mem_row,← negligible_eq hpr h hp]
  obtain ⟨b,hb⟩ := order_bound w
  refine ⟨b,fun k => ?_⟩
  obtain ⟨a,g,ha,hg,he⟩ := approximation _ p commute hu (show p f = 0 from hp.ge hf) k
  refine ⟨{g},fun x hx => ?_,a,ha,?_⟩
  · rw [Finset.mem_singleton.mp hx]
    exact fun l hl => hg l (by omega)
  rw [← mul_smul]
  have hw' := mem_row.mp (hh he)
  rw [sub_smul] at hw'
  exact Submodule.mem_sup.mpr ⟨_,hw',_,hb g,sub_add_cancel _ _⟩

theorem finite_test (hpr : P.IsPrime) (h : Maximal (admissible P) W) :
    ∃ u : Fin n → Pol n q, (∀ i, u i ∈ (scalars W).radical) ∧
      ∀ v, (∀ i, u i • v ∈ W) → (scalars W).radical ≤ rowIdeal W v := by
  obtain ⟨K,hK,p,hp,hF⟩ := fraction_at (scalars W).radical (support hpr h).1.1.1
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨u,c,hu⟩ := projection (horizontal q) p hF
  exact ⟨u,fun i => hp.le (hu.1 i),fun v => normal_test hpr h hp hu⟩

theorem common_kernel (hpr : P.IsPrime) (h : Maximal (admissible P) W) :
    ∃ v ∉ W, rowIdeal W v = (scalars W).radical := by
  classical
  obtain ⟨u,hu,ht⟩ := finite_test hpr h
  obtain ⟨v,hv,he⟩ := finite_kernel hpr h (Finset.univ.image u) (by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact hu i)
  refine ⟨v,hv,le_antisymm ?_ (ht v fun i => he _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  intro a ha
  by_contra hn
  exact hv (cancellation hpr h hn (mem_row.mp ha))

lemma ideal_step {J B : Ideal (Pol n q)}
    (ht : ∀ v, J ≤ rowIdeal W v → B ≤ rowIdeal W v)
    {k : ℕ} (hj : J^k ≤ rowIdeal W w) :
    B^k ≤ rowIdeal W w := by
  induction k generalizing w with
  | zero => simpa using hj
  | succ k ih =>
    rw [pow_succ] at hj ⊢
    refine Ideal.mul_le.mpr fun r hr s hs => ?_
    have he : J ≤ rowIdeal W (r • w) := by
      intro a ha
      have hh : J^k ≤ rowIdeal W (a • w) := by
        intro c hc
        rw [mem_row,← mul_smul]
        exact mem_row.mp (Ideal.mul_le.mp hj c hc a ha)
      rw [mem_row,smul_comm]
      exact mem_row.mp (ih hh hr)
    rw [mem_row,mul_smul,smul_comm]
    exact mem_row.mp (ht _ he hs)

theorem power_bound (hpr : P.IsPrime) (h : Maximal (admissible P) W) :
    ∃ k : ℕ, (scalars W).radical ^ k ≤ scalars W := by
  obtain ⟨u,hu,ht⟩ := finite_test hpr h
  let J := Ideal.span (Set.range u)
  have hl : J ≤ (scalars W).radical := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hu i)
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hl
    (Submodule.fg_span (Set.finite_range u))
  have hh (v) (hv : J ≤ rowIdeal W v) : (scalars W).radical ≤ rowIdeal W v :=
    ht v (fun i => mem_row.mp (hv (Ideal.subset_span (Set.mem_range_self i))))
  refine ⟨k,fun a ha s => mem_row.mp (ideal_step hh ?_ ha)⟩
  exact fun g hg => mem_row.mpr (hk hg s)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
