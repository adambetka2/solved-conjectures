module

public import HigherMetrics.QuotientTransfer
public import PeriodicMetrics.Density

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Set Filter Topology Metric
open Gromov Gromov.Jets Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric
open Wave3.PeriodicMetrics

namespace HigherMetrics

section PeriodicBridge

variable {n q m d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma periodicMap_iff_torus {f : R n → E} : PeriodicMap f ↔ Torus f :=
  Iff.rfl

lemma periodicGeneric_iff_generic {U : Set (R n → R q)} :
    PeriodicGeneric U ↔ Wave3.PeriodicMetrics.Generic U :=
  Iff.rfl

lemma psiM_local {X Y : R n → R q} {x : R n} (h : X =ᶠ[𝓝 x] Y) :
    PsiM m X x = PsiM m Y x := by
  funext s
  unfold PsiM
  dsimp only
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun r _ => ?_)
  rw [dTuple_congr h (leftHalf s.2 σ), dTuple_congr h (rightHalf s.2 σ)]

lemma psiM_shift (X : R n → R q) (b x : R n) :
    PsiM m (fun y => X (y + b)) x = PsiM m X (x + b) := by
  funext s
  unfold PsiM
  dsimp only
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun r _ => ?_)
  rw [dTuple_translate (leftHalf s.2 σ) X b x, dTuple_translate (rightHalf s.2 σ) X b x]

lemma psiM_periodic {X : R n → R q} (hX : PeriodicMap X) (x : R n) (z : Fin n → ℤ) :
    PsiM m X (fun i => x i + (z i : ℝ)) = PsiM m X x := by
  let sh : R n := fun i => (z i : ℝ)
  have h1 := psiM_shift (m := m) X sh x
  have hfn : (fun y => X (y + sh)) = X := funext fun y => hX.2 y z
  rw [hfn] at h1
  exact h1.symm

lemma osculatingFree_shift {k : ℕ} (X : R n → R q) (b x : R n) :
    OsculatingFree k (fun y => X (y + b)) x ↔ OsculatingFree k X (x + b) := by
  have heq : (fun idx : OscIndex n k => dTupleVec (repT idx.2) (fun y => X (y + b)) x) =
      fun idx : OscIndex n k => dTupleVec (repT idx.2) X (x + b) := by
    funext idx
    unfold dTupleVec
    rw [dTuple_translate]
  unfold OsculatingFree
  rw [heq]

lemma osculatingFree_periodic {k : ℕ} {X : R n → R q} (hX : PeriodicMap X)
    (x : R n) (z : Fin n → ℤ) :
    OsculatingFree k X (x + shift z) ↔ OsculatingFree k X x := by
  have hfn : (fun y => X (y + shift z)) = X := funext fun y => hX.2 y z
  have h1 := osculatingFree_shift (k := k) X (shift z) x
  rw [hfn] at h1
  exact h1.symm

lemma tile_solution_psiM {a : R n} {X u : R n → R q} (hx : Torus X)
    (hu : Off (outer a) u) {e : R n → TargetM n m} (he : Off (outer a) e)
    (h : PsiM m (X + u) = PsiM m X + e) :
    PsiM m (X + tile u) = PsiM m X + tile e := by
  funext x
  obtain ⟨z, hz⟩ := tile_germ a x
  have hh : X + tile u =ᶠ[𝓝 x] fun y => (X + u) (y + shift z) := by
    filter_upwards [hz u hu] with y hy
    simp [hx.2, hy]
  have hp : PsiM m X (x + shift z) = PsiM m X x := by
    rw [← psiM_shift, show (fun y => X (y + shift z)) = X from funext (hx.2 · z)]
  rw [psiM_local hh, psiM_shift, h, Pi.add_apply, hp, Pi.add_apply, (hz e he).eq_of_nhds]

lemma local_slice_targetM {a : R n} {φ : R n → ℝ} (h : Cut a φ)
    {e : R n → TargetM n m} (he : Torus e) (x : R n) :
    ∃ t : ℝ, tile (piece φ e) x = t • e x := by
  obtain ⟨z, hz⟩ := tile_germ a x
  refine ⟨φ (x + shift z), ?_⟩
  rw [(hz _ (h.off_outer e)).eq_of_nhds]
  simp [Wave3.PeriodicMetrics.piece, he.2]

private def SolvePsiM (m : ℕ) (Y : R n → R q) (s : Finset (R n)) : Prop :=
  ∀ k : ℕ, ∀ r : ℝ, 0 < r → ∃ j : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ X : R n → R q, Torus X → Small j (X - Y) ε →
      ∀ e : R n → TargetM n m, Torus e → Small j e ε →
        ∃ u : R n → R q, Torus u ∧ Small k u r ∧ ∀ x,
          (e x = 0 ∨ ∃ z : Lattice n, ∃ a ∈ s, x + Wave3.PeriodicMetrics.shift z ∈ core a) →
          PsiM m (X + u) x = PsiM m X x + e x

private lemma single_psiM {Y : R n → R q} (a : R n)
    (h : UniformCompactOpen (PsiM (n := n) (q := q) m) (fun _ => True) Y (mid a) (outer a))
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ j : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ X : R n → R q, Torus X → Small j (X - Y) ε →
        ∀ e : R n → TargetM n m, Torus e → Small j e ε →
          ∃ (u : R n → R q) (b : R n → TargetM n m), Torus u ∧ Small k u r ∧ Torus b ∧
            Small k b r ∧ PsiM m (X + u) = PsiM m X + b ∧
            (∀ x, e x = 0 → b x = 0) ∧
            (∀ x (z : Lattice n), x + Wave3.PeriodicMetrics.shift z ∈ core a → b x = e x) := by
  obtain ⟨j, δ, hδ, solve⟩ := h k r hr
  obtain ⟨φ, hφ⟩ := cutoff a
  obtain ⟨ε, hε, sm⟩ := hφ.control (TargetM n m) (max j k) (lt_min hδ hr)
  refine ⟨max j k, min ε δ, lt_min hε hδ, fun X hx hs e he hsmall => ?_⟩
  have hp : ContDiff ℝ ∞ (piece φ e) := hφ.smooth.smul he.1
  have hb := sm e he.1 fun x _ => (hsmall x).mono le_rfl (min_le_left _ _)
  obtain ⟨u, hu, ho, ht, eq⟩ := solve (fun _ _ => Reg.of_global hx.1)
    (fun x _ => (hs x).mono (le_max_left _ _) (min_le_right _ _)) hp
    (fun _ => trivial) (hφ.off_mid e) (hb.mono (le_max_left _ _) (min_le_left _ _))
  have hb' := tiled hp (hφ.off_outer e)
  refine ⟨tile u, tile (piece φ e), tiled hu ho, small_tile ho (fun x _ => ht x) hr, hb',
    small_tile (hφ.off_outer e) (fun x _ =>
      (hb x).mono (le_max_right _ _) (min_le_right _ _)) hr,
    tile_solution_psiM hx ho (hφ.off_outer e) eq, ?_, ?_⟩
  · intro x h0
    obtain ⟨t, et⟩ := local_slice_targetM hφ he x
    rw [et, h0, smul_zero]
  · intro x z hz
    rw [← hb'.2 x z, (hφ.on_core e hz).eq_of_nhds, he.2]

private lemma successive_psiM {Y : R n → R q} (hy : Torus Y)
    (h : ∀ a, UniformCompactOpen (PsiM (n := n) (q := q) m) (fun _ => True) Y (mid a) (outer a))
    (s : Finset (R n)) : SolvePsiM m Y s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k r hr
    refine ⟨0, 1, zero_lt_one, fun X _ _ e _ _ =>
      ⟨0, ⟨contDiff_const, fun _ _ => rfl⟩, ?_, ?_⟩⟩
    · intro x
      rw [control_iff, jet_zero (EventuallyEq.refl _ _), norm_zero]
      exact hr.le
    · intro x hx
      simp only [Finset.notMem_empty, false_and, exists_false, or_false] at hx
      rw [hx, add_zero, add_zero]
  | @insert a s _ ih =>
    intro k r hr
    obtain ⟨j, δ, hδ, rest⟩ := ih k (r / 2) (half_pos hr)
    obtain ⟨l, ε, hε, step⟩ := single_psiM a (h a) (max j k) (lt_min (half_pos hδ) (half_pos hr))
    refine ⟨max l j, min ε (δ / 2), lt_min hε (half_pos hδ), fun X hx hs e he hsmall => ?_⟩
    obtain ⟨u, b, hu, su, hb, sb, eq, ez, ec⟩ := step X hx
      (hs.mono (le_max_left _ _) (min_le_left _ _)) e he
      (hsmall.mono (le_max_left _ _) (min_le_left _ _))
    have cx : Small j (X + u - Y) δ := by
      rw [show X + u - Y = (X - Y) + u by abel]
      intro x
      exact (((hs x).mono (le_max_right _ _) (min_le_right _ _)).add
        ((su x).mono (le_max_left _ _) (min_le_left _ _))
        (hx.sub hy).1.contDiffAt hu.1.contDiffAt).mono le_rfl (add_halves δ).le
    have ce : Small j (e - b) δ := fun x =>
      (((hsmall x).mono (le_max_right _ _) (min_le_right _ _)).sub
        ((sb x).mono (le_max_left _ _) (min_le_left _ _))
        he.1.contDiffAt hb.1.contDiffAt).mono le_rfl (add_halves δ).le
    obtain ⟨v, hv', sv, ev⟩ := rest _ (hx.add hu) cx _ (he.sub hb) ce
    refine ⟨u + v, hu.add hv', fun x => (((su x).mono (le_max_right _ _) (min_le_right _ _)).add
      (sv x) hu.1.contDiffAt hv'.1.contDiffAt).mono le_rfl (add_halves r).le, fun x hcov => ?_⟩
    have ok : (e - b) x = 0 ∨ ∃ z : Lattice n, ∃ c ∈ s, x + shift z ∈ core c := by
      rcases hcov with h0 | ⟨z, c, hc, hz⟩
      · left; simp [ez x h0, h0]
      rcases Finset.mem_insert.mp hc with rfl | hs'
      · left; simp [ec x z hz]
      · exact Or.inr ⟨z, c, hs', hz⟩
    rw [← add_assoc, ev x ok, eq, Pi.add_apply, Pi.sub_apply]
    abel

lemma periodicOpen_psiM_of_uniform {Y : R n → R q} (hY : PeriodicMap Y)
    (h : ∀ a : R n, UniformCompactOpen (PsiM (n := n) (q := q) m) (fun _ => True) Y (mid a) (outer a)) :
    PeriodicOpen (PsiM (n := n) (q := q) m) Y := by
  obtain ⟨s, hs⟩ := cover n
  intro k r hr
  obtain ⟨j, ε, hε, H⟩ := successive_psiM (m := m) hY h s k r hr
  refine ⟨j, ε, hε, fun X hx hX e he sm => ?_⟩
  obtain ⟨u, hu, su, eq⟩ := H X hx hX e he sm
  exact ⟨u, hu, su, funext fun x => eq x (Or.inr (hs x))⟩

lemma shift_into_unit_cube (x : R n) :
    ∃ z : Lattice n, x + Wave3.PeriodicMetrics.shift z ∈ Set.Icc (0 : R n) (fun _ => 1) := by
  refine ⟨fun i => -⌊x i⌋, ?_, ?_⟩
  · intro i
    change (0 : ℝ) ≤ x i + ((-⌊x i⌋ : ℤ) : ℝ)
    rw [Int.cast_neg]
    linarith [Int.floor_le (x i)]
  · intro i
    change x i + ((-⌊x i⌋ : ℤ) : ℝ) ≤ 1
    rw [Int.cast_neg]
    linarith [Int.lt_floor_add_one (x i)]

lemma periodicOpen_omegaM_of_psiM (hn : 0 < n) {Y : R n → R q}
    (hY : PeriodicMap Y) (hfree : ∀ x : R n, OsculatingFree (m - 1) Y x)
    (hpsi : PeriodicOpen (PsiM (n := n) (q := q) m) Y) :
    PeriodicOpen (OmegaM (n := n) (q := q) m) Y := by
  let K₀ : Set (R n) := Set.Icc (0 : R n) (fun _ => 1)
  have hK₀ : IsCompact K₀ := isCompact_Icc
  intro k r hr
  obtain ⟨ρ, hρ, hfree_stab⟩ := osculatingFree_stable_compact hY.1 hK₀ (m - 1) (fun x _ => hfree x)
  obtain ⟨s_psi, ε_psi, hε_psi, H_psi⟩ := hpsi (max k (m - 1)) (min r (ρ / 2)) (lt_min hr (half_pos hρ))
  obtain ⟨s_tr, δ_tr, hδ_tr, Htr⟩ := eStage_compact_step hn hY.1 hK₀ (fun x _ => hfree x) m le_rfl
    s_psi ε_psi hε_psi
  let s := max (max s_psi s_tr) (m - 1)
  let ε := min (min ε_psi δ_tr) (ρ / 2)
  refine ⟨s, ε, lt_min (lt_min hε_psi hδ_tr) (half_pos hρ), ?_⟩
  intro X hX hXY e he hsm
  let eTilde := eStage (PsiM m X) e m
  have htr := Htr (fun _ _ => Reg.of_global hX.1)
    (fun x _ => (hXY x).mono (le_trans (le_max_right _ _) (le_max_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)))
    (fun _ _ => Reg.of_global he.1)
    (fun x _ => (hsm x).mono (le_trans (le_max_right _ _) (le_max_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)))
  have heTilde_per : ∀ x (z : Fin n → ℤ), eTilde (fun i => x i + (z i : ℝ)) = eTilde x :=
    eStage_periodic (psiM_periodic hX) he.2 m
  have heTilde_smooth : ContDiff ℝ ∞ eTilde := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    obtain ⟨z, hz⟩ := shift_into_unit_cube x
    have hfn : eTilde = fun y => eTilde (y + shift z) := funext fun y => (heTilde_per y z).symm
    rw [hfn]
    exact (htr.1 (x + shift z) hz).atPt.comp x (contDiffAt_id.add contDiffAt_const)
  have heTilde_map : PeriodicMap eTilde := ⟨heTilde_smooth, heTilde_per⟩
  have heTilde_small : Small s_psi eTilde ε_psi := by
    intro x a ha
    obtain ⟨z, hz⟩ := shift_into_unit_cube x
    have hfn : eTilde = fun y => eTilde (y + shift z) := funext fun y => (heTilde_per y z).symm
    conv_lhs => rw [hfn]
    rw [iteratedFDeriv_comp_add_right]
    exact htr.2 (x + shift z) hz a ha
  obtain ⟨u, hu, hus, heq⟩ := H_psi X hX
    (hXY.mono (le_trans (le_max_left _ _) (le_max_left _ _)) ((min_le_left _ _).trans (min_le_left _ _)))
    eTilde heTilde_map heTilde_small
  have hfree_global : ∀ {Z : R n → R q}, PeriodicMap Z → Small (m - 1) (Z - Y) ρ →
      ∀ x : R n, OsculatingFree (m - 1) Z x := by
    intro Z hZ hZY x
    obtain ⟨z, hz⟩ := shift_into_unit_cube x
    exact (osculatingFree_periodic hZ x z).mp
      (hfree_stab (x + shift z) hz (Reg.of_global hZ.1) (hZY (x + shift z)))
  have hfreeX : ∀ x : R n, OsculatingFree (m - 1) X x :=
    hfree_global hX (hXY.mono (le_max_right _ _) ((min_le_right _ _).trans (by linarith)))
  have hXu_map : PeriodicMap (X + u) := Torus.add hX hu
  have hfreeXu : ∀ x : R n, OsculatingFree (m - 1) (X + u) x := by
    refine hfree_global hXu_map fun x => ?_
    have hsub : (X + u) - Y = (X - Y) + u := by abel
    rw [hsub]
    exact (((hXY x).mono (le_max_right _ _) (min_le_right _ _)).add
      ((hus x).mono (le_max_right _ _) (min_le_right _ _))
      (hX.1.sub hY.1).contDiffAt hu.1.contDiffAt).mono le_rfl (add_halves ρ).le
  refine ⟨u, hu, hus.mono (le_max_left _ _) (min_le_left _ _), ?_⟩
  funext x s_slot
  have hOmX := (omegaCorr_euclid hn (Reg.of_global hX.1) (hfreeX x) s_slot).2
  have hOmXu := (omegaCorr_euclid hn (Reg.of_global hXu_map.1) (hfreeXu x) s_slot).2
  have hstage := eStage_eq_stage hn (PsiM m X) e x s_slot s_slot.1.isLt
  change eTilde x s_slot = e x s_slot +
    ((omegaCorr m s_slot).eval (evalBox (recordPsi m (PsiM m X) x + recordPsi m eTilde x)) -
     (omegaCorr m s_slot).eval (evalBox (recordPsi m (PsiM m X) x))) at hstage
  have heval1 : (omegaCorr m s_slot).eval (evalBox (recordPsi m (PsiM m X) x)) =
      (omegaCorr m s_slot).eval (fun s' c => dMI c (fun y => PsiM m X y s') x) :=
    PsiFormula.uses_congr (omegaCorr_uses hn s_slot) fun slot γ hγ =>
      evalBox_recordPsi (PsiM m X) x slot hγ.2
  have heval2 : (omegaCorr m s_slot).eval (evalBox (recordPsi m (PsiM m X) x + recordPsi m eTilde x)) =
      (omegaCorr m s_slot).eval (fun s' c => dMI c (fun y => PsiM m (X + u) y s') x) := by
    refine PsiFormula.uses_congr (omegaCorr_uses hn s_slot) fun slot γ hγ => ?_
    rw [← recordPsi_add_at (reg_psiM (Reg.of_global hX.1)) (Reg.of_global heTilde_smooth),
      evalBox_recordPsi _ x slot hγ.2, ← heq]
  have hpsi_pt : PsiM m (X + u) x s_slot = PsiM m X x s_slot + eTilde x s_slot :=
    congrFun (congrFun heq x) s_slot
  change OmegaM m (X + u) x s_slot = OmegaM m X x s_slot + e x s_slot
  rw [hOmXu, hOmX, hpsi_pt, hstage, heval1, heval2]
  ring

private lemma periodic_generic_of_open (D : Set (Tower n d (R q))) (hd : IsOpen D)
    (hg : StrongGeneric n q {X | ContDiff ℝ ∞ X ∧ ∀ x, jet d X x ∈ D}) :
    PeriodicGeneric {X | PeriodicMap X ∧ ∀ x, jet d X x ∈ D} := by
  refine ⟨fun _ h => h.1, fun X ⟨hx, h⟩ => ?_, fun X hx k r hr => ?_⟩
  · obtain ⟨s, hs⟩ := cover n
    have hc : IsCompact (⋃ a ∈ s, core a) :=
      s.finite_toSet.isCompact_biUnion (fun a _ => isCompact_closedBall _ _)
    obtain ⟨ε, hε, he⟩ := stable hd hc hx.1 (fun x _ => h x)
    refine ⟨d, ε, hε, fun Y hy hm => ⟨hy, fun x => ?_⟩⟩
    obtain ⟨z, a, ha, hx'⟩ := hs x
    rw [← Torus.jets hy d x z]
    exact he Y hy.1 hm _ (mem_iUnion₂.mpr ⟨a, ha, hx'⟩)
  · obtain ⟨Y, hy, h, hm⟩ := periodic_dense D hd hg X hx k r hr
    exact ⟨Y, ⟨hy, h⟩, hm⟩

theorem higher_periodic_openness : TargetPeriodicOpen := by
  intro n m q hn hm hq
  obtain ⟨d, S, U, _, hUeq, hgen, hprops⟩ := psiM_machine_with_free hn hm hq
  rw [hUeq] at hgen
  let Up : Set (R n → R q) := {X | PeriodicMap X ∧ ∀ x : R n, jet d X x ∈ S.domain}
  refine ⟨Up, periodic_generic_of_open S.domain S.isOpen hgen, ?_⟩
  rintro Y ⟨hY, hdom⟩
  have hYinU : Y ∈ U := by rw [hUeq]; exact ⟨hY.1, hdom⟩
  obtain ⟨hfree, _, _, hopen⟩ := hprops Y hYinU
  have hpsi_per : PeriodicOpen (PsiM (n := n) (q := q) m) Y :=
    periodicOpen_psiM_of_uniform hY fun a =>
      hopen (mid a) (outer a) (isCompact_closedBall _ _) (isCompact_closedBall _ _) (nested a)
  have hom_per : PeriodicOpen (OmegaM (n := n) (q := q) m) Y :=
    periodicOpen_omegaM_of_psiM hn hY
      (fun x => osculatingFree_mono (Nat.sub_le m 1) (hfree x)) hpsi_per
  exact ⟨hfree, hpsi_per, hom_per⟩

end PeriodicBridge

end HigherMetrics
end
