module

public import Fusion.Transport.HeatFloor
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace CellTest

abbrev Side (r : ℝ) := C(Segment r, ℝ)
abbrev Data (S : Cell) :=
  ((Side S.Q × Side S.Q) × (Side S.R × Side S.R)) × C(Rect S, ℝ)
abbrev Record (S : Cell) := ℝ × Data S

variable {S : Cell} {K : HeatLaw S} {u v : Test}

def input (S : Cell) (u : Test) : ℝ :=
  S.incident (fun x => u (x, S.sourceY x))

def covers (K : HeatLaw S) (u : Test) (p : Record S) : Prop :=
  K.intake u ≤ p.1 ∧
  (∀ y : Segment S.Q, -u (S.R, y) ≤ p.2.1.1.1 y ∧ -u (-S.R, y) ≤ p.2.1.1.2 y) ∧
  (∀ x : Segment S.R, -u (x, S.Q) ≤ p.2.1.2.1 x ∧ -u (x, -S.Q) ≤ p.2.1.2.2 x) ∧
  ∀ z, K.run u z ≤ p.2.2 z

theorem covers_pos (K : HeatLaw S) {p : Record S} (hp : 0 ≤ p) :
    covers K (fun _ => 0) p := by
  refine ⟨?_, fun y => ?_, fun x => ?_, fun z => ?_⟩
  · rw [HeatLaw.intake, Cell.incident_const]
    exact hp.1
  · simp only [neg_zero]
    exact ⟨hp.2.1.1.1 y, hp.2.1.1.2 y⟩
  · simp only [neg_zero]
    exact ⟨hp.2.1.2.1 x, hp.2.1.2.2 x⟩
  · rw [K.zero]
    exact hp.2.2 z

theorem covers_add {p q : Record S} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hp : covers K u p) (hq : covers K v q) : covers K (u + v) (p + q) := by
  refine ⟨?_, fun y => ?_, fun x => ?_, fun z => ?_⟩
  · have h := K.regular
    unfold HeatLaw.intake
    simp only [Pi.add_apply, Prod.fst_add]
    exact (S.incident_add (hu.continuous.comp h) (hv.continuous.comp h)).le.trans
      (add_le_add hp.1 hq.1)
  · simp only [Pi.add_apply, neg_add]
    exact ⟨add_le_add (hp.2.1 y).1 (hq.2.1 y).1, add_le_add (hp.2.1 y).2 (hq.2.1 y).2⟩
  · simp only [Pi.add_apply, neg_add]
    exact ⟨add_le_add (hp.2.2.1 x).1 (hq.2.2.1 x).1, add_le_add (hp.2.2.1 x).2 (hq.2.2.1 x).2⟩
  · rw [K.adds hu hv]
    exact add_le_add (hp.2.2.2 z) (hq.2.2.2 z)

theorem covers_scale {p : Record S} (hu : ContDiff ℝ 2 u) (hp : covers K u p)
    {c : ℝ} (hc : 0 ≤ c) : covers K (c • u) (c • p) := by
  refine ⟨?_, fun y => ?_, fun x => ?_, fun z => ?_⟩
  · simp only [HeatLaw.intake, Pi.smul_apply, smul_eq_mul, Cell.incident_scale]
    exact mul_le_mul_of_nonneg_left hp.1 hc
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left (hp.2.1 y).1 hc, mul_le_mul_of_nonneg_left (hp.2.1 y).2 hc⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left (hp.2.2.1 x).1 hc, mul_le_mul_of_nonneg_left (hp.2.2.1 x).2 hc⟩
  · rw [K.scales hu]
    exact mul_le_mul_of_nonneg_left (hp.2.2.2 z) hc

def cone (K : HeatLaw S) : PointedCone ℝ (Record S) where
  carrier := {p | ∃ u, ContDiff ℝ 2 u ∧ covers K u p}
  zero_mem' := ⟨_, contDiff_const, covers_pos K le_rfl⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, hp⟩ ⟨v, hv, hq⟩
    exact ⟨_, hu.add hv, covers_add hu hv hp hq⟩
  smul_mem' := by
    rintro ⟨c,hc⟩ _ ⟨u,hu,hp⟩
    exact ⟨_, cmp_scale hu c, covers_scale hu hp hc⟩

theorem cone_axis {t : ℝ} (h : (t, (0 : Data S)) ∈ cone K) : 0 ≤ t := by
  change ∃ u, ContDiff ℝ 2 u ∧ covers K u (t, 0) at h
  obtain ⟨u, hu, hp, hx, hy, hg⟩ := h
  have he : edgeFloor S u :=
    ⟨fun y => ⟨neg_nonpos.mp (hx y).1, neg_nonpos.mp (hx y).2⟩,
      fun x => ⟨neg_nonpos.mp (hy x).1, neg_nonpos.mp (hy x).2⟩⟩
  exact (input_floor hu he (K := K) hg).trans hp

private theorem data_floor {X : Type} [TopologicalSpace X] [CompactSpace X]
    (p : Data S) {f : C(X, ℝ)} (h : ‖f‖ ≤ ‖p‖) (x : X) : -‖p‖ ≤ f x :=
  (abs_le.mp (by simpa only [Real.norm_eq_abs] using (f.norm_coe_le_norm x).trans h)).1

theorem cone_dominates (K : HeatLaw S) (p : Data S) :
    ∃ t : ℝ, (t, p) ∈ cone K := by
  obtain ⟨w, hw, hw'⟩ := K.barrier
  let c := ‖p‖
  have hc : 0 ≤ c := norm_nonneg _
  have bound (z : Rect S) : -(c • w) (point z) ≤ -c :=
    neg_le_neg (le_mul_of_one_le_right hc (hw' z).1)
  have he := (norm_fst_le p.1).trans (norm_fst_le p)
  have hf := (norm_snd_le p.1).trans (norm_fst_le p)
  have hr := S.span.le
  have hq := S.depth.le
  refine ⟨K.intake (c • w), c • w, cmp_scale hw c, le_rfl, fun y => ?_, fun x => ?_, fun z => ?_⟩
  · exact ⟨(bound (⟨S.R, neg_le_self hr, le_rfl⟩, y)).trans
      (data_floor p ((norm_fst_le p.1.1).trans he) y),
      (bound (⟨-S.R, le_rfl, neg_le_self hr⟩, y)).trans
      (data_floor p ((norm_snd_le p.1.1).trans he) y)⟩
  · exact ⟨(bound (x, ⟨S.Q, neg_le_self hq, le_rfl⟩)).trans
      (data_floor p ((norm_fst_le p.1.2).trans hf) x),
      (bound (x, ⟨-S.Q, le_rfl, neg_le_self hq⟩)).trans
      (data_floor p ((norm_snd_le p.1.2).trans hf) x)⟩
  · rw [K.scales hw]
    apply le_trans _ (data_floor p (norm_snd_le p) z)
    simpa [c] using mul_le_mul_of_nonneg_left (hw' z).2 hc

theorem larger_prices (K : HeatLaw S) (D : PointedCone ℝ (Record S))
    (sub : ∀ {p}, p ∈ cone K → p ∈ D)
    (axis : ∀ {t}, (t, (0 : Data S)) ∈ D → 0 ≤ t) :
    ∃ L : Record S →ₗ[ℝ] ℝ, (∀ t : ℝ, L (t,0) = t) ∧ Monotone L ∧ ∀ p ∈ D, 0 ≤ L p := by
  let a := (LinearMap.fst ℝ ℝ (Data S)).toPMap (LinearMap.snd ℝ ℝ (Data S)).ker
  have hx (x : a.domain) (hp : (x : Record S) ∈ D) : 0 ≤ a x := by
    have e : x.val.2 = 0 := x.property
    change (x.val.1, x.val.2) ∈ D at hp
    rw [e] at hp
    exact axis hp
  have hd (p : Record S) : ∃ x : a.domain, (x : Record S) + p ∈ D := by
    obtain ⟨t, ht⟩ := cone_dominates K p.2
    refine ⟨⟨(t - p.1, 0), rfl⟩, ?_⟩
    change (t - p.1 + p.1, (0 : Data S) + p.2) ∈ D
    simpa only [sub_add_cancel, zero_add] using sub ht
  obtain ⟨L, hL, hn⟩ := riesz_extension D a hx hd
  refine ⟨L, fun t => hL ⟨(t,0),rfl⟩, ?_, hn⟩
  intro p q hpq
  have ht : 0 ≤ q - p :=
    ⟨sub_nonneg.mpr hpq.1,
      ⟨⟨⟨fun x => sub_nonneg.mpr (hpq.2.1.1.1 x), fun x => sub_nonneg.mpr (hpq.2.1.1.2 x)⟩,
      ⟨fun x => sub_nonneg.mpr (hpq.2.1.2.1 x), fun x => sub_nonneg.mpr (hpq.2.1.2.2 x)⟩⟩,
      fun z => sub_nonneg.mpr (hpq.2.2 z)⟩⟩
  have hm : q - p ∈ cone K := ⟨_, contDiff_const, covers_pos K ht⟩
  exact sub_nonneg.mp ((L.map_sub q p) ▸ hn _ (sub hm) : 0 ≤ L q - L p)

theorem cone_prices (K : HeatLaw S) :
    ∃ L : Record S →ₗ[ℝ] ℝ, (∀ t : ℝ, L (t,0) = t) ∧ Monotone L ∧ ∀ p ∈ cone K, 0 ≤ L p :=
  larger_prices K (cone K) (fun h => h) cone_axis

end CellTest

end Fusion.Transport
