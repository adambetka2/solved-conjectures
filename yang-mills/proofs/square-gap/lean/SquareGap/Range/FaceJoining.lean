module

public import SquareGap.Range.LinkFrames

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

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Sheet
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {p : Plaq L T} {A X : Finset (Plaq L T)} {e : Link4 L T}
variable {G V : Config4 L T → SU2}

def glue (G : Config4 L T → SU2) (e : Link4 L T) (V : Config4 L T → SU2) (U : Config4 L T) :=
  G (Function.update U e (V U))

lemma Regular.extend (g : Regular A G) (v : Hinge p e V)
    (pn : p ∉ A) (he : e ∈ edges p) (ha : Single A e) :
    Regular (insert p A) (glue G e V) := by
  refine ⟨g.cont.comp ((_root_.continuous_update e).comp (continuous_id'.prodMk v.cont)), ?_, ?_⟩
  · intro d hd U u
    have dn := hd p (mem_insert_self _ _)
    have de : d ≠ e := fun h => dn (h.symm ▸ he)
    have da : Fresh A d := fun q h => hd q (mem_insert_of_mem h)
    rw [glue, glue, v.fixed d dn, Function.update_comm de, g.fixed d da]
  · intro d hd U
    by_cases h : d ∈ edges p
    · have da : Fresh A d := by
        obtain ⟨r, _, _, hr⟩ := hd
        intro q hq hqd
        have eq := (hr q (mem_insert_of_mem hq) hqd).trans (hr p (mem_insert_self _ _) h).symm
        exact pn (eq ▸ hq)
      have de : d ≠ e := by
        intro a
        subst d
        obtain ⟨q, hq, hqe, _⟩ := ha
        exact da q hq hqe
      unfold glue
      simp_rw [Function.update_comm de, g.fixed d da]
      exact (g.frame e ha U).comp (v.frame d h de U)
    · have da : Single A d := by
        obtain ⟨q, hq, hqd, hr⟩ := hd
        have ne : q ≠ p := fun a => h (a ▸ hqd)
        exact ⟨q, (mem_insert.mp hq).resolve_left ne, hqd,
          fun r hr' => hr r (mem_insert_of_mem hr')⟩
      have de : d ≠ e := fun a => h (a.symm ▸ he)
      unfold glue
      simp_rw [v.fixed d h, Function.update_comm de]
      exact g.frame d da _

def factors (b : ℝ) (A : Finset (Plaq L T)) : Fun (Link4 L T) := ∏ q ∈ A, excess b q

lemma factors_fixed {Y : Finset (Plaq L T)} (hy : Fresh Y e) (b : ℝ) (U : Config4 L T) (u : SU2) :
    factors b Y (Function.update U e u) = factors b Y U := by
  unfold factors
  rw [_root_.prod_apply, _root_.prod_apply]
  exact prod_congr rfl fun q hq => (plaquettes L T b).on q e (hy q hq) U u

lemma factors_split {Y : Finset (Plaq L T)} (hp : p ∈ Y)
    (h : ∀ q ∈ Y, e ∈ edges q → q = p) (v : Hinge p e V) (b : ℝ) (U : Config4 L T) (u : SU2) :
    factors b Y (Function.update U e u) = kernel b (V U) u * factors b (Y.erase p) U := by
  have fresh : Fresh (Y.erase p) e :=
    fun q hq hqe => (mem_erase.mp hq).1 (h q (mem_erase.mp hq).2 hqe)
  have f : factors b Y = excess b p * factors b (Y.erase p) := (mul_prod_erase _ _ hp).symm
  rw [f, _root_.mul_apply, v.action, factors_fixed fresh]

def Fixed (W : Fun (Link4 L T)) (e : Link4 L T) : Prop :=
  ∀ U u, W (Function.update U e u) = W U

def FreeTree (X : Finset (Plaq L T)) (W : Fun (Link4 L T)) : Prop :=
  ∀ A ⊆ X, A.Nonempty → A ≠ X → ∃ e, Single A e ∧ Single (X \ A) e ∧ Fixed W e

variable {b : ℝ} {W : Fun (Link4 L T)}

def merged (hb : 0 < b) (g : Regular A G) : Fun (Link4 L T) :=
  ⟨fun U => chain b (A.card - 1) 1 (G U), (chain_cont hb _ _).comp g.cont⟩

lemma merged_value (hb : 0 < b) (g : Regular A G) (U) :
    merged hb g U = chain b (A.card - 1) 1 (G U) := rfl

lemma eliminate (hb : 0 < b) (g : Regular A G) (ha : A.Nonempty)
    (v : Hinge p e V) (hp : p ∈ X \ A) (he : e ∈ edges p)
    (h : ∀ q ∈ X \ A, e ∈ edges q → q = p) (a : Single A e) (hw : Fixed W e) :
    haar (merged hb g * factors b (X \ A) * W) =
    haar (merged hb (g.extend v (mem_sdiff.mp hp).2 he a) * factors b (X \ insert p A) * W) := by
  unfold haar
  rw [integral_split e]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp_rw [_root_.mul_apply, merged_value, factors_split hp h v, hw U,
    card_insert_of_notMem (mem_sdiff.mp hp).2, sdiff_insert]
  have en : A.card + 1 - 1 = A.card - 1 + 1 := by have := card_pos.mpr ha; omega
  rw [en]
  simp_rw [← mul_assoc, integral_mul_const, (g.frame e a U).join]
  rfl

theorem boundary_zero : BoundaryZero := by
  rintro L T _ _ hL hT b X hx ⟨e, p, hp, he, h⟩
  obtain ⟨V, v⟩ := hinge_face hL hT (hx hp) he
  change haar (factors b X) = 0
  rw [haar, integral_split e]
  simp_rw [factors_split hp h v, integral_mul_const, kernel_integral, zero_mul, integral_zero]

lemma eliminate_all (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 < b) (hx : X ⊆ plaqs L T)
    (tree : FreeTree X W) {A : Finset (Plaq L T)} {G : Config4 L T → SU2}
    (g : Regular A G) (ha : A.Nonempty) (sub : A ⊆ X) :
    ∃ (H : Config4 L T → SU2) (k : Regular X H),
      haar (merged hb g * factors b (X \ A) * W) = haar (merged hb k * W) := by
  by_cases full : A = X
  · subst A
    exact ⟨G, g, by simp [factors]⟩
  obtain ⟨e, a, ⟨p, hp, he, h⟩, hw⟩ := tree A sub ha full
  obtain ⟨V, v⟩ := hinge_face hL hT (hx (mem_sdiff.mp hp).1) he
  rw [eliminate hb g ha v hp he h a hw]
  exact eliminate_all hL hT hb hx tree (g.extend v (mem_sdiff.mp hp).2 he a) (insert_nonempty _ _)
    (insert_subset (mem_sdiff.mp hp).1 sub)
termination_by (X \ A).card
decreasing_by rw [sdiff_insert]; exact card_erase_lt_of_mem hp

theorem merge_tree (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 < b) (hx : X ⊆ plaqs L T)
    (hn : X.Nonempty) (tree : FreeTree X W) :
    ∃ (H : Config4 L T → SU2) (k : Regular X H),
      haar (factors b X * W) = haar (merged hb k * W) := by
  obtain ⟨p, hp⟩ := hn
  obtain ⟨G, g, r⟩ := regular_face hL hT (hx hp)
  have f : factors b X = merged hb g * factors b (X \ {p}) := by
    have e : merged hb g = excess b p := by
      ext U
      rw [merged_value, card_singleton]
      exact (r _ _).symm
    rw [e, sdiff_singleton_eq_erase]
    exact (mul_prod_erase X (excess b) hp).symm
  rw [f]
  exact eliminate_all hL hT hb hx tree g (singleton_nonempty _) (singleton_subset_iff.mpr hp)

lemma merged_bound (hb : 0 < b) (g : Regular A G) (hn : 2 ≤ A.card) (U) :
    |merged hb g U| ≤ power b A.card := by
  rw [merged_value]
  have h := chain_power hb 1 (G U) (A.card - 2)
  rwa [show A.card - 2 + 1 = A.card - 1 by omega, Nat.sub_add_cancel hn] at h

omit [NeZero L] [NeZero T] in
lemma haar_bound {F : Fun (Link4 L T)} {M : ℝ} (h : ∀ U, |F U| ≤ M) :
    |haar F| ≤ M := by
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono (μ := piHaar (Link4 L T))
    (f := fun U => |F U|) (integrable F).abs (integrable_const M) h

lemma single_zero : single 0 = 1 := by simp [single, Results.YMSurfaceGap.scale]

lemma factors_zero (h : X.Nonempty) : factors 0 X = 0 := by
  obtain ⟨p, hp⟩ := h
  refine prod_eq_zero hp ?_
  ext U
  change Real.exp (0 * trace p U) / single 0 - 1 = 0
  simp [single_zero]

theorem surface_estimate : SurfaceEstimate := by
  intro L T _ _ hL hT b hb X hx hn hc
  have ne : X.Nonempty := card_pos.mp (by omega)
  change |haar (factors b X)| ≤ power b X.card
  rcases hb.eq_or_lt with h|h
  · subst b
    rw [factors_zero ne, haar_zero, abs_zero, power, mul_zero]
    change 0 ≤ (single 0 / single 0 ^ 2 - 1) * _
    simp [single_zero]
  · have t : FreeTree X 1 := by
      intro A sub ha hs
      obtain ⟨e, he, hf⟩ := hc A sub ha hs
      exact ⟨e, he, hf, fun _ _ => rfl⟩
    obtain ⟨G, g, a⟩ := merge_tree hL hT h hx ne t
    rw [mul_one, mul_one] at a
    rw [a]
    exact haar_bound (merged_bound h g hn)

end Results.YMSquareBound.Range.Sheet
