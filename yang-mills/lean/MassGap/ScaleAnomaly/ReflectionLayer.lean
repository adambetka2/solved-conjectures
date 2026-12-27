module

public import MassGap.ScaleAnomaly.PlaquetteIndex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Filter MeasureTheory Topology
open YMMassGap YMMassGap.Strings

namespace YMMassGap.ScaleAnomaly

section ReflectionLayer

variable {L M : ℕ} [NeZero L] [NeZero (2 * M)]

abbrev SpaceSite (L : ℕ) : Type := Fin L × Fin L × Fin L

abbrev CrossIdx (L : ℕ) : Type := Bool × SpaceSite L × Fin 3

def atTime (s : SpaceSite L) (t : Fin (2 * M)) : Site4 L (2 * M) := (s.1, s.2.1, s.2.2, t)

def crossTime (hM : 2 ≤ M) (b : Bool) : Fin (2 * M) :=
  if b then ⟨2 * M - 1, by omega⟩ else ⟨M - 1, by omega⟩

def upperTime (hM : 2 ≤ M) (b : Bool) : Fin (2 * M) :=
  if b then ⟨2 * M - 1, by omega⟩ else ⟨M, by omega⟩

def spaceDir (μ : Fin 3) : Fin 4 := ⟨μ.val, by omega⟩

lemma spaceDir_ne (μ : Fin 3) : spaceDir μ ≠ 3 := by
  intro h
  have h' : μ.val = 3 := congrArg (fun a : Fin 4 => a.val) h
  omega

lemma spaceDir_injective : Function.Injective spaceDir := fun μ ν h =>
  Fin.ext (show μ.val = ν.val from congrArg (fun a : Fin 4 => a.val) h)

def temporal (e : PlaneIdx) : Prop := (3 : Fin 4) ∈ e.1

instance : DecidablePred temporal := fun e => by unfold temporal; infer_instance

lemma temporal_plane (μ : Fin 3) : temporal (plane (spaceDir μ) 3 (spaceDir_ne μ)) :=
  Sym2.mem_mk_right _ _

lemma exists_spaceDir : ∀ e : PlaneIdx, temporal e → ∃ μ : Fin 3, e = plane (spaceDir μ) 3 (spaceDir_ne μ) := by
  intro e he
  induction e using planeIdx_cases with
  | _ μ ν h =>
    rcases Sym2.mem_iff.mp he with h3 | h3
    · subst h3
      refine ⟨⟨ν.val, ?_⟩, Subtype.ext Sym2.eq_swap⟩
      have : ν.val ≠ 3 := fun h' => h (Fin.ext h'.symm)
      omega
    · subst h3
      refine ⟨⟨μ.val, ?_⟩, rfl⟩
      have : μ.val ≠ 3 := fun h' => h (Fin.ext h')
      omega

lemma not_temporal_plane {μ ν : Fin 4} (h : μ ≠ ν) (ht : ¬temporal (plane μ ν h)) : μ.val < 3 ∧ ν.val < 3 := by
  have h1 : μ ≠ 3 := fun h1 => ht (h1 ▸ Sym2.mem_mk_left _ _)
  have h2 : ν ≠ 3 := fun h2 => ht (h2 ▸ Sym2.mem_mk_right _ _)
  constructor
  · have : μ.val ≠ 3 := fun h' => h1 (Fin.ext h')
    omega
  · have : ν.val ≠ 3 := fun h' => h2 (Fin.ext h')
    omega

def plaqTime (a : Plaq4 L (2 * M)) : ℕ := a.1.2.2.2.val

def isUp (a : Plaq4 L (2 * M)) : Prop := M ≤ plaqTime a ∧ (temporal a.2 → plaqTime a < 2 * M - 1)

def isCr (a : Plaq4 L (2 * M)) : Prop := temporal a.2 ∧ (plaqTime a = M - 1 ∨ plaqTime a = 2 * M - 1)

instance : DecidablePred (isUp (L := L) (M := M)) := fun a => by unfold isUp; infer_instance
instance : DecidablePred (isCr (L := L) (M := M)) := fun a => by unfold isCr; infer_instance

def reflPlaq (hM : 1 ≤ M) (a : Plaq4 L (2 * M)) : Plaq4 L (2 * M) :=
  (siteTimeReflect (thetaLinkTime hM) (if temporal a.2 then stepSite4 a.1 3 else a.1), a.2)

lemma plaqTime_lt (a : Plaq4 L (2 * M)) : plaqTime a < 2 * M := a.1.2.2.2.isLt

lemma plaqTime_refl_spatial (hM : 1 ≤ M) (a : Plaq4 L (2 * M)) (h : ¬temporal a.2) :
    plaqTime (reflPlaq hM a) = 2 * M - 1 - plaqTime a := by
  unfold reflPlaq plaqTime
  simp only [h, ↓reduceIte]
  rfl

lemma plaqTime_refl_temporal (hM : 1 ≤ M) (a : Plaq4 L (2 * M)) (h : temporal a.2) :
    plaqTime (reflPlaq hM a) = if plaqTime a = 2 * M - 1 then 2 * M - 1 else 2 * M - 2 - plaqTime a := by
  have ht := plaqTime_lt a
  unfold reflPlaq
  simp only [h, ↓reduceIte]
  change 2 * M - 1 - (plaqTime a + 1) % (2 * M) = _
  split_ifs with hl
  · rw [hl, show 2 * M - 1 + 1 = 2 * M by omega, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma plaq_ext (a b : Plaq4 L (2 * M)) (h1 : a.1.1 = b.1.1) (h2 : a.1.2.1 = b.1.2.1)
    (h3 : a.1.2.2.1 = b.1.2.2.1) (h4 : plaqTime a = plaqTime b) (h5 : a.2 = b.2) : a = b :=
  Prod.ext (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Fin.ext h4)))) h5

lemma reflPlaq_space (hM : 1 ≤ M) (a : Plaq4 L (2 * M)) :
    (reflPlaq hM a).1.1 = a.1.1 ∧ (reflPlaq hM a).1.2.1 = a.1.2.1 ∧
      (reflPlaq hM a).1.2.2.1 = a.1.2.2.1 ∧ (reflPlaq hM a).2 = a.2 := by
  unfold reflPlaq
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

lemma reflPlaq_involutive (hM : 1 ≤ M) (a : Plaq4 L (2 * M)) : reflPlaq hM (reflPlaq hM a) = a := by
  have h1 := reflPlaq_space hM a
  have h2 := reflPlaq_space hM (reflPlaq hM a)
  refine plaq_ext _ _ (h2.1.trans h1.1) (h2.2.1.trans h1.2.1) (h2.2.2.1.trans h1.2.2.1) ?_
    (h2.2.2.2.trans h1.2.2.2)
  have ht := plaqTime_lt a
  by_cases h : temporal a.2
  · rw [plaqTime_refl_temporal hM _ (by rw [h1.2.2.2]; exact h), plaqTime_refl_temporal hM a h]
    split_ifs <;> omega
  · rw [plaqTime_refl_spatial hM _ (by rw [h1.2.2.2]; exact h), plaqTime_refl_spatial hM a h]
    omega

lemma reflPlaq_cross (hM : 2 ≤ M) {a : Plaq4 L (2 * M)} (h : isCr a) : reflPlaq (by omega : 1 ≤ M) a = a := by
  have h1 := reflPlaq_space (by omega : 1 ≤ M) a
  refine plaq_ext _ _ h1.1 h1.2.1 h1.2.2.1 ?_ h1.2.2.2
  rw [plaqTime_refl_temporal _ a h.1]
  rcases h.2 with h2 | h2 <;> split_ifs <;> omega

lemma isUp_refl (hM : 2 ≤ M) (a : Plaq4 L (2 * M)) :
    isUp (reflPlaq (by omega : 1 ≤ M) a) ↔ ¬isUp a ∧ ¬isCr a := by
  have h1 := reflPlaq_space (by omega : 1 ≤ M) a
  have ht := plaqTime_lt a
  unfold isUp isCr
  rw [h1.2.2.2]
  by_cases h : temporal a.2
  · rw [plaqTime_refl_temporal _ a h]
    simp only [h, true_implies, true_and]
    split_ifs <;> omega
  · rw [plaqTime_refl_spatial _ a h]
    simp only [h, false_implies, and_true, false_and, not_false_eq_true]
    omega

lemma not_isUp_of_isCr (hM : 2 ≤ M) {a : Plaq4 L (2 * M)} (h : isCr a) : ¬isUp a := by
  rintro ⟨h1, h2⟩
  have h3 := h2 h.1
  rcases h.2 with h4 | h4 <;> omega

lemma plaqTrace_theta (hM : 1 ≤ M) (a : Plaq4 L (2 * M)) (U : Config4 L (2 * M)) :
    plaqTrace a (thetaLinkPlane hM U) = plaqTrace (reflPlaq hM a) U := by
  obtain ⟨x, e⟩ := a
  by_cases h : temporal e
  · obtain ⟨μ, rfl⟩ := exists_spaceDir e h
    unfold reflPlaq
    simp only [h, ↓reduceIte]
    rw [plaqTrace_plane, plaqTrace_plane, thetaLinkPlane,
      normTrace_plaquetteHol4_linkTimeReflect_temporal (thetaLinkTime_step hM) U _ μ.isLt]
  · induction e using planeIdx_cases with
    | _ μ ν hμν =>
      have hlt := not_temporal_plane hμν h
      unfold reflPlaq
      simp only [h, ↓reduceIte]
      rw [plaqTrace_plane, plaqTrace_plane, thetaLinkPlane,
        plaquetteHol4_linkTimeReflect_spatial (thetaLinkTime hM) U _ hlt.1 hlt.2]

def crossPlaq (hM : 2 ≤ M) (j : CrossIdx L) : Plaq4 L (2 * M) :=
  (atTime j.2.1 (crossTime hM j.1), plane (spaceDir j.2.2) 3 (spaceDir_ne j.2.2))

def crossLink (hM : 2 ≤ M) (j : CrossIdx L) : Link4 L (2 * M) :=
  (atTime j.2.1 (upperTime hM j.1), spaceDir j.2.2)

def isCrossLink (e : Link4 L (2 * M)) : Prop :=
  e.2.val < 3 ∧ (e.1.2.2.2.val = M ∨ e.1.2.2.2.val = 2 * M - 1)

lemma crossLink_mem (hM : 2 ≤ M) (j : CrossIdx L) : isCrossLink (crossLink hM j) := by
  rcases j with ⟨b, s, μ⟩
  refine ⟨μ.isLt, ?_⟩
  cases b <;> simp [crossLink, atTime, upperTime]

lemma crossLink_injective (hM : 2 ≤ M) : Function.Injective (crossLink (L := L) hM) := by
  rintro ⟨b, ⟨s0, s1, s2⟩, μ⟩ ⟨b', ⟨s0', s1', s2'⟩, μ'⟩ h
  simp only [crossLink, atTime, Prod.mk.injEq] at h
  obtain ⟨⟨h0, h1, h2, h3⟩, h4⟩ := h
  subst h0 h1 h2
  have hμ : μ = μ' := spaceDir_injective h4
  subst hμ
  have hb : b = b' := by
    cases b <;> cases b' <;> simp [upperTime, Fin.ext_iff] at h3 ⊢ <;> omega
  rw [hb]

lemma crossPlaq_isCr (hM : 2 ≤ M) (j : CrossIdx L) : isCr (crossPlaq hM j) := by
  refine ⟨temporal_plane j.2.2, ?_⟩
  rcases j with ⟨b, s, μ⟩
  cases b <;> simp [crossPlaq, plaqTime, atTime, crossTime]

lemma crossPlaq_injective (hM : 2 ≤ M) : Function.Injective (crossPlaq (L := L) hM) := by
  rintro ⟨b, ⟨s0, s1, s2⟩, μ⟩ ⟨b', ⟨s0', s1', s2'⟩, μ'⟩ h
  simp only [crossPlaq, atTime, Prod.mk.injEq] at h
  obtain ⟨⟨h0, h1, h2, h3⟩, h4⟩ := h
  subst h0 h1 h2
  have hμ : μ = μ' := by
    have h5 : s(spaceDir μ, (3 : Fin 4)) = s(spaceDir μ', 3) := congrArg Subtype.val h4
    rcases Sym2.eq_iff.mp h5 with ⟨h6, _⟩ | ⟨h6, _⟩
    · exact spaceDir_injective h6
    · exact absurd h6 (spaceDir_ne μ)
  subst hμ
  have hb : b = b' := by
    cases b <;> cases b' <;> simp [crossTime, Fin.ext_iff] at h3 ⊢ <;> omega
  rw [hb]

lemma exists_crossPlaq (hM : 2 ≤ M) {a : Plaq4 L (2 * M)} (h : isCr a) : ∃ j, crossPlaq hM j = a := by
  obtain ⟨⟨x0, x1, x2, t⟩, e⟩ := a
  obtain ⟨μ, hμ⟩ := exists_spaceDir e h.1
  subst hμ
  rcases h.2 with h2 | h2
  · exact ⟨(false, (x0, x1, x2), μ), plaq_ext _ _ rfl rfl rfl h2.symm rfl⟩
  · exact ⟨(true, (x0, x1, x2), μ), plaq_ext _ _ rfl rfl rfl h2.symm rfl⟩

@[to_additive sum_cross]
lemma prod_cross {α : Type*} [CommMonoid α] (hM : 2 ≤ M) (f : Plaq4 L (2 * M) → α) :
    ∏ a ∈ Finset.univ.filter isCr, f a = ∏ j, f (crossPlaq hM j) := by
  symm
  refine Finset.prod_bij (fun j _ => crossPlaq hM j) ?_ ?_ ?_ fun _ _ => rfl
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, crossPlaq_isCr hM j⟩
  · intro j _ k _ h; exact crossPlaq_injective hM h
  · intro a ha
    obtain ⟨j, hj⟩ := exists_crossPlaq hM (Finset.mem_filter.mp ha).2
    exact ⟨j, Finset.mem_univ _, hj⟩

@[to_additive sum_plaq_split]
lemma prod_plaq_split {α : Type*} [CommMonoid α] (hM : 2 ≤ M) (f : Plaq4 L (2 * M) → α) :
    ∏ a, f a = (∏ a ∈ Finset.univ.filter isUp, f a) *
      (∏ a ∈ Finset.univ.filter isUp, f (reflPlaq (by omega : 1 ≤ M) a)) *
      ∏ a ∈ Finset.univ.filter isCr, f a := by
  classical
  have h1 := Finset.prod_filter_mul_prod_filter_not Finset.univ (isUp (L := L) (M := M)) f
  have h2 := Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun a => ¬isUp a)
    (isCr (L := L) (M := M)) f
  rw [← h1, ← h2, mul_assoc]
  congr 1
  rw [mul_comm]
  congr 1
  · refine Finset.prod_nbij' (reflPlaq (by omega : 1 ≤ M)) (reflPlaq (by omega : 1 ≤ M)) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact (isUp_refl hM a).mpr ha
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have h := (isUp_refl hM (reflPlaq (by omega : 1 ≤ M) a)).mp (by rwa [reflPlaq_involutive])
      exact h
    · intro a _; exact reflPlaq_involutive _ a
    · intro a _; exact reflPlaq_involutive _ a
    · intro a _; rw [reflPlaq_involutive]
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨not_isUp_of_isCr hM h, h⟩⟩

def crossStaple (hM : 2 ≤ M) (j : CrossIdx L) (U : Config4 L (2 * M)) : SU2 :=
  let x := atTime j.2.1 (crossTime hM j.1)
  let μ := spaceDir j.2.2
  if j.1 then U (stepSite4 x μ, 3) * (U (stepSite4 x 3, μ))⁻¹ * (U (x, 3))⁻¹
  else (U (x, μ) * U (stepSite4 x μ, 3))⁻¹ * U (x, 3)

lemma step_cross_false (hM : 2 ≤ M) (s : SpaceSite L) :
    stepSite4 (atTime s (crossTime hM false)) 3 = atTime s ⟨M, by omega⟩ := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
  change (M - 1 + 1) % (2 * M) = M
  rw [show M - 1 + 1 = M by omega, Nat.mod_eq_of_lt (by omega)]

lemma step_cross_true (hM : 2 ≤ M) (s : SpaceSite L) :
    stepSite4 (atTime s (crossTime hM true)) 3 = atTime s ⟨0, by omega⟩ := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
  change (2 * M - 1 + 1) % (2 * M) = 0
  rw [show 2 * M - 1 + 1 = 2 * M by omega, Nat.mod_self]

lemma plaqTrace_cross (hM : 2 ≤ M) (j : CrossIdx L) (U : Config4 L (2 * M)) :
    plaqTrace (crossPlaq hM j) U = SU2.normTrace (U (crossLink hM j) * crossStaple hM j U) := by
  rcases j with ⟨b, s, μ⟩
  unfold crossPlaq
  rw [plaqTrace_plane]
  cases b
  · have hl : crossLink hM (false, s, μ) =
        (stepSite4 (atTime s (crossTime hM false)) 3, spaceDir μ) := by
      rw [step_cross_false]; rfl
    unfold plaquetteHol4 crossStaple
    rw [hl, ← SU2.normTrace_inv]
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize U (atTime s (crossTime hM false), spaceDir μ) = a
    generalize U (stepSite4 (atTime s (crossTime hM false)) (spaceDir μ), 3) = b
    generalize U (stepSite4 (atTime s (crossTime hM false)) 3, spaceDir μ) = v
    generalize U (atTime s (crossTime hM false), 3) = d
    rw [show (a * b * v⁻¹ * d⁻¹)⁻¹ = d * (v * (a * b)⁻¹) by group, SU2.normTrace_mul_comm, mul_assoc]
  · have hl : crossLink hM (true, s, μ) = (atTime s (crossTime hM true), spaceDir μ) := rfl
    unfold plaquetteHol4 crossStaple
    rw [hl]
    simp only [↓reduceIte, mul_assoc]

lemma crossStaple_congr (hM : 2 ≤ M) (j : CrossIdx L) {U V : Config4 L (2 * M)}
    (h : ∀ e, ¬isCrossLink e → U e = V e) : crossStaple hM j U = crossStaple hM j V := by
  have h3 : ∀ y : Site4 L (2 * M), U (y, 3) = V (y, 3) := fun y => h _ fun hc => by
    have : (3 : Fin 4).val < 3 := hc.1
    exact absurd this (by decide)
  rcases j with ⟨b, s, μ⟩
  cases b
  · have h0 : U (atTime s (crossTime hM false), spaceDir μ) = V (atTime s (crossTime hM false), spaceDir μ) :=
      h _ fun hc => by
        have h2 : M - 1 = M ∨ M - 1 = 2 * M - 1 := hc.2
        omega
    simp only [crossStaple, Bool.false_eq_true, ↓reduceIte, h3, h0]
  · have h0 : U (stepSite4 (atTime s (crossTime hM true)) 3, spaceDir μ) =
        V (stepSite4 (atTime s (crossTime hM true)) 3, spaceDir μ) := h _ fun hc => by
        rw [step_cross_true] at hc
        have h2 : 0 = M ∨ 0 = 2 * M - 1 := hc.2
        omega
    simp only [crossStaple, ↓reduceIte, h3, h0]

lemma isUp_dep {a : Plaq4 L (2 * M)} (ha : isUp a) {U V : Config4 L (2 * M)}
    (h : ∀ e, isOpenUpperLink e → U e = V e) : plaqTrace a U = plaqTrace a V := by
  obtain ⟨x, e⟩ := a
  have ht : x.2.2.2.val < 2 * M := x.2.2.2.isLt
  by_cases he : temporal e
  · obtain ⟨μ, rfl⟩ := exists_spaceDir e he
    have h1 : M ≤ x.2.2.2.val := ha.1
    have h2 : x.2.2.2.val < 2 * M - 1 := ha.2 he
    have d3 : ¬(3 : Fin 4).val < 3 := by decide
    have hs : (stepSite4 x (spaceDir μ)).2.2.2 = x.2.2.2 := by fin_cases μ <;> rfl
    rw [plaqTrace_plane, plaqTrace_plane]
    unfold plaquetteHol4
    rw [h (x, spaceDir μ) (Or.inl ⟨μ.isLt, h1⟩),
      h (stepSite4 x (spaceDir μ), 3) (Or.inr ⟨d3, by rw [hs]; exact h1, by rw [hs]; exact h2⟩),
      h (stepSite4 x 3, spaceDir μ) (Or.inl ⟨μ.isLt, by
        change M ≤ (x.2.2.2.val + 1) % (2 * M)
        rw [Nat.mod_eq_of_lt (by omega)]; omega⟩),
      h (x, 3) (Or.inr ⟨d3, h1, h2⟩)]
  · induction e using planeIdx_cases with
    | _ μ ν hμν =>
      have hlt := not_temporal_plane hμν he
      have h1 : M ≤ x.2.2.2.val := ha.1
      have hs : ∀ κ : Fin 4, κ.val < 3 → (stepSite4 x κ).2.2.2 = x.2.2.2 := fun κ hκ => by
        fin_cases κ <;> first | rfl | exact absurd hκ (by decide)
      rw [plaqTrace_plane, plaqTrace_plane]
      unfold plaquetteHol4
      rw [h (x, μ) (Or.inl ⟨hlt.1, h1⟩), h (stepSite4 x μ, ν) (Or.inl ⟨hlt.2, by rw [hs μ hlt.1]; exact h1⟩),
        h (stepSite4 x ν, μ) (Or.inl ⟨hlt.1, by rw [hs ν hlt.2]; exact h1⟩), h (x, ν) (Or.inl ⟨hlt.2, h1⟩)]

lemma theta_congr (hM : 2 ≤ M) {U V : Config4 L (2 * M)} (h : ∀ e, ¬isCrossLink e → U e = V e)
    (e : Link4 L (2 * M)) (he : isOpenUpperLink e) :
    thetaLinkPlane (by omega : 1 ≤ M) U e = thetaLinkPlane (by omega : 1 ≤ M) V e := by
  rcases e with ⟨x, μ⟩
  have hx := x.2.2.2.isLt
  unfold thetaLinkPlane linkTimeReflect
  by_cases hμ : μ.val < 3
  · simp only [hμ, ↓reduceIte]
    refine h _ fun hc => ?_
    have h1 : 2 * M - 1 - x.2.2.2.val = M ∨ 2 * M - 1 - x.2.2.2.val = 2 * M - 1 := hc.2
    unfold isOpenUpperLink at he
    dsimp only at he
    omega
  · simp only [hμ, ↓reduceIte]
    rw [h _ fun hc => absurd hc.1 (show ¬(3 : Fin 4).val < 3 by decide)]

end ReflectionLayer

end YMMassGap.ScaleAnomaly
