module

public import SquareGap.Range.SeamTest

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Cut
variable {L t r : ℕ} {α : Type}

def upTime (r : ℕ) (b : Bool) (i : Fin t) : Fin (2 * t) :=
  if b = decide (i.val < r) then ⟨i.val, by omega⟩ else ⟨i.val + t, by omega⟩

def upSite (r : ℕ) (b : Bool) (x : Site4 L t) : Site4 L (2 * t) :=
  (x.1, x.2.1, x.2.2.1, upTime r b x.2.2.2)

def up (r : ℕ) (b : Bool) (q : Site4 L t × α) : Site4 L (2 * t) × α :=
  (upSite r b q.1, q.2)

def side (r : ℕ) (i : Fin (2 * t)) : Bool :=
  if i.val < t then decide ((projectTime i).val < r) else !decide ((projectTime i).val < r)

lemma project_up (r : ℕ) (b : Bool) (q : Site4 L t × α) : project (up r b q) = q := by
  have h (i : Fin t) : projectTime (upTime r b i) = i := by
    have hn : ¬ i.val + t < t := by omega
    by_cases h : b = decide (i.val < r) <;> simp [upTime, projectTime, i.isLt, hn, h]
  simp [project, up, upSite, h]

lemma side_up (r : ℕ) (b : Bool) (i : Fin t) : side r (upTime r b i) = b := by
  have hi := i.isLt
  have hn : ¬ i.val + t < t := by omega
  by_cases h : i.val < r <;> cases b <;> simp [upTime, side, projectTime, hi, hn, h]

lemma up_project (r : ℕ) (q : Site4 L (2 * t) × α) :
    up r (side r q.1.2.2.2) (project q) = q := by
  have h (i : Fin (2 * t)) : upTime r (side r i) (projectTime i) = i := by
    apply Fin.ext
    unfold upTime side projectTime
    split_ifs <;> simp_all
    omega
  simp [up, upSite, project, h]

def split (r : ℕ) : (Site4 L t × α) ⊕ (Site4 L t × α) ≃ Site4 L (2 * t) × α where
  toFun := Sum.elim (up r true) (up r false)
  invFun q := if side r q.1.2.2.2 then Sum.inl (project q) else Sum.inr (project q)
  left_inv := by
    rintro (q|q)
    · simp [project_up, show (up r true q).1.2.2.2 = upTime r true q.1.2.2.2 from rfl, side_up]
    · simp [project_up, show (up r false q).1.2.2.2 = upTime r false q.1.2.2.2 from rfl, side_up]
  right_inv := by
    intro q
    have h := up_project r q
    dsimp only
    cases t' : side r q.1.2.2.2 <;> rw [t'] at h <;> exact h

lemma next_val [NeZero t] (i : Fin t) :
    (finSuccMod i).val = if i.val + 1 = t then 0 else i.val + 1 := by
  change (i.val + 1) % t = _
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma next_up [NeZero t] (hr : 0 < r) (ht : r ≤ t) (b : Bool) (i : Fin t)
    (hi : i.val + 1 ≠ r) : finSuccMod (upTime r b i) = upTime r b (finSuccMod i) := by
  apply Fin.ext
  rw [next_val]
  have v (j : Fin t) : (upTime r b j).val = if b = decide (j.val < r) then j.val else j.val + t := by
    unfold upTime
    split <;> rfl
  rw [v, v, next_val]
  by_cases h : i.val + 1 = t
  · have hg : ¬ i.val < r := by omega
    cases b <;> simp [h, hg, hr] <;> omega
  · have e : decide (i.val + 1 < r) = decide (i.val < r) := by
      by_cases a : i.val < r
      · simp [a, show i.val + 1 < r by omega]
      · simp [a, show ¬ i.val + 1 < r by omega]
    rw [ite_eq_right h, e]
    split_ifs <;> omega

lemma up_step [NeZero t] [NeZero L] (hr : 0 < r) (ht : r ≤ t)
    (b : Bool) (x : Site4 L t) (i : Fin 4) (h : i = 3 → x.2.2.2.val + 1 ≠ r) :
    stepSite4 (upSite r b x) i = upSite r b (stepSite4 x i) := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · simp [stepSite4, upSite, next_up hr ht b _ (h rfl)]

lemma mem_lift {A : Finset (Plaq L t)} {q : Plaq L (2 * t)} :
    q ∈ lift A ↔ q ∈ plaqs L (2 * t) ∧ project q ∈ A := mem_filter

lemma lift_sdiff (A B : Finset (Plaq L t)) : lift (A \ B) = lift A \ lift B := by
  ext q
  rw [mem_lift, Finset.mem_sdiff, Finset.mem_sdiff, mem_lift, mem_lift]
  tauto

lemma lift_full (L t : ℕ) : lift (plaqs L t) = plaqs L (2 * t) := by
  ext q
  simp [mem_lift, plaqs, project]

lemma lift_sub (A : Finset (Plaq L t)) : lift A ⊆ plaqs L (2 * t) := filter_subset _ _

lemma lift_disjoint {A B : Finset (Plaq L t)} (h : Disjoint A B) : Disjoint (lift A) (lift B) :=
  disjoint_left.mpr fun _ hA hB => disjoint_left.mp h (mem_lift.mp hA).2 (mem_lift.mp hB).2

lemma trace_up [NeZero t] [NeZero L] (hr : 0 < r) (ht : r ≤ t)
    (b : Bool) {p : Plaq L t} (hp : p ∈ plaqs L t) (hn : p ∉ seam L t r) (U : Config4 L (2 * t)) :
    trace (up r b p) U = trace p (U ∘ up r b) := by
  have h : p.2.1 < p.2.2 := (mem_filter.mp (mem_plaqs.mp hp)).2
  have a : p.2.1 = 3 → p.1.2.2.2.val + 1 ≠ r := fun eq => by omega
  have c : p.2.2 = 3 → p.1.2.2.2.val + 1 ≠ r :=
    fun eq w => hn (mem_filter.mpr ⟨hp, w, eq⟩)
  simp only [trace, plaquetteHol4, up, Function.comp_apply,
    up_step hr ht b _ _ a, up_step hr ht b _ _ c]

lemma lift_map (r : ℕ) {A : Finset (Plaq L t)} (ha : A ⊆ plaqs L t) :
    lift A = (A.disjSum A).map (split r).toEmbedding := by
  ext q
  rw [mem_lift, Finset.mem_map]
  constructor
  · intro h
    have e := up_project r q
    cases t' : side r q.1.2.2.2 <;> rw [t'] at e
    · exact ⟨Sum.inr _, inr_mem_disjSum.mpr h.2, e⟩
    · exact ⟨Sum.inl _, inl_mem_disjSum.mpr h.2, e⟩
  · rintro ⟨p|p, hp, rfl⟩
    · have h := inl_mem_disjSum.mp hp
      change up r true p ∈ _ ∧ project (up r true p) ∈ _
      exact ⟨by simpa [up, plaqs] using ha h, by rwa [project_up]⟩
    · have h := inr_mem_disjSum.mp hp
      change up r false p ∈ _ ∧ project (up r false p) ∈ _
      exact ⟨by simpa [up, plaqs] using ha h, by rwa [project_up]⟩

lemma card_lift {A : Finset (Plaq L t)} (ha : A ⊆ plaqs L t) : (lift A).card = 2 * A.card := by
  rw [lift_map 0 ha, card_map, card_disjSum, two_mul]

lemma split_integral (r : ℕ) (F : Config4 L t → ℝ) :
    (∫ U : Config4 L (2 * t), F (U ∘ up r true) * F (U ∘ up r false) ∂piHaar (Link4 L (2 * t))) =
      (∫ U, F U ∂piHaar (Link4 L t)) ^ 2 := by
  let e : Config4 L (2 * t) ≃ᵐ (Config4 L t × Config4 L t) :=
    (piEquiv (split r)).trans (MeasurableEquiv.sumPiEquivProdPi (fun _ => SU2))
  have h : MeasurePreserving e (piHaar (Link4 L (2 * t))) ((piHaar (Link4 L t)).prod (piHaar (Link4 L t))) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Link4 L t ⊕ Link4 L t => su2Haar)).comp
      (measurePreserving_piHaar_equiv (split r))
  have a := h.integral_comp' (fun z => F z.1 * F z.2)
  rw [integral_prod_mul] at a
  rw [pow_two]
  exact a

variable [NeZero L] [NeZero t]

lemma all_lift (hr : 0 < r) (ht : r ≤ t) (b : ℝ)
    {A : Finset (Plaq L t)} (ha : A ⊆ plaqs L t) (h : Disjoint A (seam L t r))
    (U : Config4 L (2 * t)) :
    (plaquettes L (2 * t) b).all (lift A) U =
      (plaquettes L t b).all A (U ∘ up r true) * (plaquettes L t b).all A (U ∘ up r false) := by
  have eq (s : Bool) (p : Plaq L t) (hp : p ∈ A) :
      (1 + (plaquettes L (2 * t) b).f (up r s p)) U =
      (1 + (plaquettes L t b).f p) (U ∘ up r s) := by
    change 1 + (Real.exp (b * trace (up r s p) U) / Results.YMSurfaceGap.scale b - 1) = _
    rw [trace_up hr ht _ (ha hp) (disjoint_left.mp h hp)]
    rfl
  unfold Gas.all
  rw [lift_map r ha, prod_map, prod_disjSum, _root_.mul_apply]
  simp_rw [_root_.prod_apply]
  exact congrArg₂ (· * ·) (prod_congr rfl (eq true)) (prod_congr rfl (eq false))

lemma logZ_lift (hr : 0 < r) (ht : r ≤ t) (b : ℝ)
    {A : Finset (Plaq L t)} (ha : A ⊆ plaqs L t) (h : Disjoint A (seam L t r)) :
    logZ b (lift A) = 2 * logZ b A := by
  unfold logZ Gas.Z haar
  simp_rw [all_lift hr ht b ha h]
  rw [split_integral, Real.log_pow]
  norm_num

end Results.YMSquareBound.Range.Cut
