module

public import Gromov.CurvedNonlinear.Tools.KernelProjection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential.Relations

open Matrix

variable {ι κ R K F : Type} [Fintype ι] [CommRing R] [Field K] [Field F]
variable {p : R →+* K} {r : R →+* F}

theorem rank_specializes (hr : Function.Injective r) (A : κ → ι → R) :
    rowRank p A ≤ rowRank r A := by
  classical
  obtain ⟨α,u,_,he,hu⟩ := exists_linearIndependent' K (change p A)
  have := hu.finite
  let _ := Fintype.ofFinite α
  obtain ⟨d,G,hd,h⟩ := dual_rows (p := p) (A ∘ u) hu
  have hh := lift_dual hr (fun hz => hd (by rw [hz,map_zero])) h
  unfold rowRank
  rw [← he,finrank_span_eq_card hu,← finrank_span_eq_card hh]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨a,rfl⟩
  exact ⟨u a,rfl⟩

def respects (a : κ → ℕ) (b : ι → ℕ) (A : κ → ι → R) :=
  ∀ j i, a j ≠ b i → A j i = 0

def part (a : κ → ℕ) (d : ℕ) (A : κ → ι → R) (j : κ) :=
  if a j = d then A j else 0

def rest (a : κ → ℕ) (d : ℕ) (A : κ → ι → R) (j : κ) :=
  if a j = d then 0 else A j

def clip (b : ι → ℕ) (d : ℕ) : (ι → R) →ₗ[R] (ι → R) where
  toFun x i := if b i = d then x i else 0
  map_add' x y := by funext i; by_cases h : b i = d <;> simp [h]
  map_smul' c x := by funext i; by_cases h : b i = d <;> simp [h]

variable {a : κ → ℕ} {b : ι → ℕ} {A : κ → ι → R}

omit [Fintype ι] in
lemma respects_change (p : R →+* K) (h : respects a b A) :
    respects a b (change p A) := by
  intro j i hi
  rw [change,h _ _ hi,map_zero]

omit [Fintype ι] in
lemma part_change (p : R →+* K) (a : κ → ℕ) (d : ℕ) (A : κ → ι → R) :
    change p (part a d A) = part a d (change p A) := by
  funext j i
  by_cases h : a j = d <;> simp [change,part,h]

omit [Fintype ι] in
lemma span_zero (B : κ → ι → K) (i : ι) (h : ∀ j, B j i = 0)
    {x : ι → K} (hx : x ∈ Submodule.span K (Set.range B)) : x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨j,rfl⟩ := hy; exact h j
  | zero => rfl
  | add v w _ _ hv hw => simp [hv,hw]
  | smul a v _ hv => simp [hv]

theorem rank_split (p : R →+* K) (h : respects a b A) (d : ℕ) :
    rowRank p A = rowRank p (part a d A) + rowRank p (rest a d A) := by
  let U := Submodule.span K (Set.range (change p (part a d A)))
  let V := Submodule.span K (Set.range (change p (rest a d A)))
  have he : Submodule.span K (Set.range (change p A)) = U ⊔ V := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      by_cases hj : a j = d
      · apply Submodule.mem_sup_left
        exact Submodule.subset_span ⟨j,by funext i; simp [change,part,hj]⟩
      apply Submodule.mem_sup_right
      exact Submodule.subset_span ⟨j,by funext i; simp [change,rest,hj]⟩
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      by_cases hj : a j = d
      · exact Submodule.subset_span ⟨j,by funext i; simp [change,part,hj]⟩
      rw [show change p (part a d A) j = 0 by funext i; simp [change,part,hj]]
      exact Submodule.zero_mem _
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : a j = d
    · rw [show change p (rest a d A) j = 0 by funext i; simp [change,rest,hj]]
      exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨j,by funext i; simp [change,rest,hj]⟩
  have hd : Disjoint U V := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    funext i
    by_cases hi : b i = d
    · refine span_zero _ i ?_ hy
      intro j
      by_cases hj : a j = d
      · simp [change,rest,hj]
      simp [change,rest,hj,h j i (by omega)]
    refine span_zero _ i ?_ hx
    intro j
    by_cases hj : a j = d
    · simp [change,part,hj,h j i (by omega)]
    simp [change,part,hj]
  have hh := U.finrank_sup_add_finrank_inf_eq V
  rw [hd.eq_bot,finrank_bot,add_zero] at hh
  unfold rowRank
  rw [he]
  exact hh

theorem accumulate (hr : Function.Injective r) (h : respects a b A) (s : Finset ℕ)
    (hs : ∀ d ∈ s, rowRank p (part a d A) < rowRank r (part a d A)) :
    rowRank p A + s.card ≤ rowRank r A := by
  induction s using Finset.induction_on generalizing A with
  | empty => simpa using rank_specializes (p := p) hr A
  | @insert d s hd ih =>
    have hh : respects a b (rest a d A) := by
      intro j i hi
      by_cases hj : a j = d <;> simp [rest,hj,h j i hi]
    have hu := ih hh (by
      intro k hk
      have hkd : k ≠ d := by rintro rfl; contradiction
      rw [show part a k (rest a d A) = part a k A by
        funext j
        by_cases hj : a j = k <;> simp [part,rest,hj,hkd]]
      exact hs _ (Finset.mem_insert_of_mem hk))
    have he := hs d (Finset.mem_insert_self _ _)
    rw [rank_split p h d,rank_split r h d,Finset.card_insert_of_notMem hd]
    omega

lemma clip_dot (h : respects a b A) (d : ℕ) (x : ι → R) (j : κ) :
    A j ⬝ᵥ clip b d x = part a d A j ⬝ᵥ x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a j = b i
  · by_cases hj : b i = d <;> simp [clip,part,hi,hj]
  by_cases hj : a j = d <;> simp [part,hj,h j i hi]

lemma clip_kernel (h : respects a b A) (d : ℕ) {x : ι → R} (hx : annihilates A x) :
    annihilates A (clip b d x) := by
  intro j
  rw [clip_dot h]
  by_cases hj : a j = d <;> simp [part,hj,hx j]

lemma clip_choose (h : respects a b A) (W : Submodule R (ι → R)) {x : ι → R}
    (hx : annihilates A x) (hw : x ∉ W) :
    ∃ d : ℕ, annihilates A (clip b d x) ∧ clip b d x ∉ W := by
  by_contra! hh
  apply hw
  have he : ∑ d ∈ Finset.univ.image b, clip b d x = x := by
    funext i
    simp [Finset.sum_apply,clip]
  rw [← he]
  exact W.sum_mem fun d _ => hh d (clip_kernel h d hx)

theorem part_drop (hr : Function.Injective r) (h : respects a b A) (d : ℕ)
    (W : Submodule K (ι → K)) (hw : ∀ x, annihilates A x → p ∘ x ∈ W)
    {z : ι → K} (hz : annihilates (change p A) z) (hne : clip b d z ∉ W) :
    rowRank p (part a d A) < rowRank r (part a d A) := by
  by_contra! he
  obtain ⟨c,P,hc,hP,hu⟩ := project_relations hr he
  have hh : annihilates (change p (part a d A)) z := by
    rw [part_change]
    intro j
    by_cases hj : a j = d <;> simp [part,hj,hz j]
  have ha := congrArg (clip b d) (hu z hh)
  rw [map_sum,map_smul] at ha
  have hb : p c • clip b d z ∈ W := by
    rw [← ha]
    refine W.sum_mem fun i _ => ?_
    rw [map_smul]
    apply W.smul_mem
    rw [show clip b d (p ∘ P i) = p ∘ clip b d (P i) by
      funext l; by_cases hl : b l = d <;> simp [clip,hl]]
    exact hw _ (fun j => (clip_dot h d (P i) j).trans (hP i j))
  have hv := W.smul_mem (p c)⁻¹ hb
  rw [inv_smul_smul₀ hc] at hv
  exact hne hv

end Gromov.Differential.Relations
end
