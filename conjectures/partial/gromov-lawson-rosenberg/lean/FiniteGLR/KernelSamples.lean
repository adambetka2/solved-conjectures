module

public import FiniteGLR.ChartDirac

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Physics Gromov.Curved Gromov.Targets Module Set Filter Topology

namespace FiniteGLR

open Elliptic

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] {g : Metric n M} {S : SpinAtlas g}
    {i : S.Patch} {x : R n}

namespace SpinAtlas

variable {X : Type} [TopologicalSpace X] {p : X → M}

def pick (S : SpinAtlas g) (m : M) : S.Patch := (S.cover m).choose

theorem mem_pick (S : SpinAtlas g) (m : M) : m ∈ S.domain (S.pick m) :=
  (S.cover m).choose_spec

def value (S : SpinAtlas g) (p : X → M) (z : X) : S.diracKernel p →ₗ[ℝ] Cl n where
  toFun s := s.val (S.pick (p z)) z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def length (s : S.diracKernel p) (z : X) : ℝ := ‖S.value p z s‖

theorem length_at (s : S.diracKernel p) {z : X} (hz : p z ∈ S.domain i) :
    length s z = ‖s.val i z‖ := by
  have hs : S.Harmonic p s.val := s.property
  change ‖s.val (S.pick (p z)) z‖ = _
  rw [hs.2.1 _ _ _ (S.mem_pick _) hz, spin_isometry]

structure Sheet (p : X → M) (i : S.Patch) where
  U : Set (R n)
  lift : R n → X
  isOpen : IsOpen U
  inside : U ⊆ S.coordinatePatch i
  cont : ∀ x ∈ U, ContinuousAt lift x
  section_of : ∀ x ∈ U, p (lift x) = (S.chart i).val.symm x

theorem exists_sheet (hp : IsCoveringMap p) {z : X} (hz : p z ∈ S.domain i) :
    ∃ B : Sheet p i, (S.chart i).val (p z) ∈ B.U ∧
      ∀ᶠ w in 𝓝 z, B.lift ((S.chart i).val (p w)) = w := by
  obtain ⟨e,he,he'⟩ := hp.isLocalHomeomorph z
  let d := (S.chart i).val
  let U := d.target ∩ d.symm ⁻¹' (S.domain i ∩ e.target)
  have hc : ∀ x ∈ U, ContinuousAt (e.symm ∘ d.symm) x :=
    fun x hx => (e.continuousAt_symm hx.2.2).comp (d.continuousAt_symm hx.1)
  have hs : ∀ x ∈ U, p ((e.symm ∘ d.symm) x) = d.symm x := by
    intro x hx
    rw [he']
    exact e.right_inv hx.2.2
  have hi : U ⊆ S.coordinatePatch i := fun _ h => ⟨h.1,h.2.1⟩
  refine ⟨⟨U, e.symm ∘ d.symm,
    d.isOpen_inter_preimage_symm ((S.isOpen i).inter e.open_target), hi, hc, hs⟩, ?_, ?_⟩
  · have hh : p z ∈ d.source := S.inside _ hz
    refine ⟨d.map_source hh, ?_⟩
    change d.symm (d (p z)) ∈ S.domain i ∩ e.target
    rw [d.left_inv hh]
    exact ⟨hz,he'.symm ▸ e.map_source he⟩
  · filter_upwards [e.open_source.eventually_mem he,
      hp.continuous.continuousAt.eventually (d.open_source.eventually_mem (S.inside _ hz))]
      with w hw hd
    change e.symm (d.symm (d (p w))) = w
    rw [d.left_inv hd, he', e.left_inv hw]

namespace Sheet

theorem valid (B : Sheet p i) (hx : x ∈ B.U) : p (B.lift x) ∈ S.domain i := by
  rw [B.section_of _ hx]
  exact (B.inside hx).2

theorem solves (B : Sheet p i) (s : S.diracKernel p) (hx : x ∈ B.U) :
    S.DiracZeroAt i (s.val i ∘ B.lift) x := by
  have hs : S.Harmonic p s.val := s.property
  have he := hs.2.2 i (B.lift x) (B.valid hx)
  rw [B.section_of _ hx, (S.chart i).val.right_inv (B.inside hx).1] at he
  exact he B.lift rfl (B.cont x hx) ((B.isOpen.eventually_mem hx).mono B.section_of)

theorem smooth (B : Sheet p i) (s : S.diracKernel p) (hx : x ∈ B.U) :
    ContDiffAt ℝ ∞ (s.val i ∘ B.lift) x := smooth_test (B.solves s hx).1

theorem controls (B : Sheet p i) (hx : x ∈ B.U) :
    ∀ᶠ y in 𝓝 x, ∀ (s : S.diracKernel p) (N : ℝ), 0 < N →
      (∀ w, length s w ≤ N) → length s (B.lift x) = 0 → length s (B.lift y) < N := by
  have h := symbols_valid.local_control B.isOpen hx
    (fun z hz => frame_smooth (B.inside hz)) (fun z hz => zerothOrder_smooth (B.inside hz))
    (fun z _ => S.frame_spans i z)
  filter_upwards [h,B.isOpen.eventually_mem hx] with y hy hy'
  intro s N hn hb h0
  rw [length_at s (B.valid hx), norm_eq_zero] at h0
  rw [length_at s (B.valid hy')]
  exact hy (s.val i ∘ B.lift) N hn
    (fun z hz => (length_at s (B.valid hz)).symm.trans_le (hb _))
    (fun _ hz => B.smooth s hz) (fun _ hz => (B.solves s hz).frame) h0

end Sheet

theorem length_continuous (hp : IsCoveringMap p) (s : S.diracKernel p) :
    Continuous (length s) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let i := S.pick (p z)
  have hz : p z ∈ S.domain i := S.mem_pick _
  obtain ⟨B,hx,he⟩ := exists_sheet hp hz
  have hc := ((S.chart i).val.continuousAt (S.inside _ hz)).comp hp.continuous.continuousAt
  refine (((B.smooth s hx).continuousAt.norm).comp (f := (S.chart i).val ∘ p) hc).congr ?_
  filter_upwards [he,hp.continuous.continuousAt.eventually ((S.isOpen i).eventually_mem hz)]
    with w hw hm
  change ‖s.val i (B.lift ((S.chart i).val (p w)))‖ = length s w
  rw [hw,length_at s hm]

theorem length_control (S : SpinAtlas g) (hp : IsCoveringMap p) (z : X) :
    ∀ᶠ w in 𝓝 z, ∀ (s : S.diracKernel p) (N : ℝ), 0 < N →
      (∀ y, length s y ≤ N) → S.value p z s = 0 → length s w < N := by
  let i := S.pick (p z)
  have hz : p z ∈ S.domain i := S.mem_pick _
  obtain ⟨B,hx,he⟩ := exists_sheet hp hz
  have hc := ((S.chart i).val.continuousAt (S.inside _ hz)).comp hp.continuous.continuousAt
  filter_upwards [hc.eventually (B.controls hx),he] with w hw hew
  intro s N hn hb h0
  have hl : length s (B.lift ((S.chart i).val (p z))) = 0 := by
    rw [he.self_of_nhds, length, h0, norm_zero]
  have hr := hw s N hn hb hl
  change length s (B.lift ((S.chart i).val (p w))) < N at hr
  rwa [hew] at hr

theorem length_detects (s : S.diracKernel p) (hs : s ≠ 0) : ∃ z, 0 < length s z := by
  by_contra! h
  apply hs
  apply Subtype.ext
  funext j z
  by_cases hz : p z ∈ S.domain j
  · have hh := h z
    rw [length_at s hz] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  · exact (show S.Harmonic p s.val from s.property).1 _ _ hz

def sample (S : SpinAtlas g) (p : X → M) (t : Finset X) :
    S.diracKernel p →ₗ[ℝ] (t → Cl n) :=
  LinearMap.pi fun z => S.value p z.val

theorem finite_samples [CompactSpace X] (S : SpinAtlas g) (hp : IsCoveringMap p) :
    ∃ t : Finset X, Function.Injective (S.sample p t) := by
  let U := fun z : X => {w | ∀ (s : S.diracKernel p) (N : ℝ), 0 < N →
    (∀ y, length s y ≤ N) → S.value p z s = 0 → length s w < N}
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover U (fun z _ => S.length_control hp z)
  refine ⟨t, (injective_iff_map_eq_zero (S.sample p t)).mpr ?_⟩
  intro s hs
  by_contra hne
  obtain ⟨z,hz⟩ := length_detects s hne
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn ⟨z,mem_univ z⟩
    (length_continuous hp s).continuousOn
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (ht (mem_univ w))
  obtain ⟨ha',h⟩ := Set.mem_iUnion.mp ha
  exact lt_irrefl _ (h s (length s w) (hz.trans_le (hw (mem_univ _))) (fun _ => hw (mem_univ _))
    (congrFun hs ⟨a,ha'⟩))

theorem kernel_finite [CompactSpace X] (S : SpinAtlas g) (hp : IsCoveringMap p) :
    FiniteDimensional ℝ (S.diracKernel p) := by
  obtain ⟨t,ht⟩ := S.finite_samples hp
  exact FiniteDimensional.of_injective _ ht

end SpinAtlas

theorem compact_kernel : CompactKernel := by
  intro n M _ _ _ g S X _ _ proj hp
  exact S.kernel_finite hp

end FiniteGLR
end
