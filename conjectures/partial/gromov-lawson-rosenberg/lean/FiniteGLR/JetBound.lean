module

public import FiniteGLR.FrameLaplacian

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Physics Set Topology Filter

namespace FiniteGLR.Elliptic

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {x : Vec n}

variable {Y : Type} [TopologicalSpace Y] {K : Set Y}

theorem compact_sublevel (hK : IsCompact K) {f : Y → ℝ} (hf : ContinuousOn f K) :
    IsCompact {y ∈ K | f y ≤ 0} := by
  let _ := isCompact_iff_compactSpace.mp hK
  have hc := isClosed_le (continuousOn_iff_continuous_domRestrict.mp hf)
    (continuous_const (y := (0 : ℝ)))
  convert hc.isCompact.image continuous_subtypeVal using 1
  ext y
  constructor
  · intro h
    exact ⟨⟨y,h.1⟩,h.2,rfl⟩
  · rintro ⟨z,h,he⟩
    subst y
    exact ⟨z.property,h⟩

theorem positive_multiple (hK : IsCompact K) {f g : Y → ℝ} (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) (hn : ∀ y ∈ K, 0 ≤ g y)
    (hp : ∀ y ∈ K, g y = 0 → 0 < f y) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, 0 < f y + c * g y := by
  let S := {y ∈ K | f y ≤ 0}
  have hs : S ⊆ K := fun _ h => h.1
  have pos : ∀ y ∈ S, 0 < g y :=
    fun y h => (hn y h.1).lt_of_ne (fun he => (hp y h.1 he.symm).not_ge h.2)
  have hc : ContinuousOn (fun y => -f y / g y) S :=
    (hf.neg.mono hs).div (hg.mono hs) (fun y h => (pos y h).ne')
  obtain ⟨b,hb⟩ := (compact_sublevel hK hf).bddAbove_image hc
  refine ⟨|b| + 1, by positivity, ?_⟩
  intro y hy
  by_cases h : f y ≤ 0
  · have hs' : y ∈ S := ⟨hy,h⟩
    have hu : -f y / g y ≤ b := hb (mem_image_of_mem _ hs')
    have hl := (div_lt_iff₀ (pos y hs')).mp
      (hu.trans_lt ((le_abs_self b).trans_lt (lt_add_one _)))
    linarith
  · exact add_pos_of_pos_of_nonneg (lt_of_not_ge h) (mul_nonneg (by positivity) (hn y hy))

def QuadraticOn (K : Set Y) (f : Y → V → ℝ) : Prop :=
  (∀ y ∈ K, ∀ v, ContinuousAt (fun z : Y × V => f z.1 z.2) (y,v)) ∧
  ∀ y ∈ K, ∀ (r : ℝ) (v : V), f y (r • v) = r ^ 2 * f y v

theorem quadratic_bound [FiniteDimensional ℝ V] (hK : IsCompact K)
    {f g h : Y → V → ℝ} (hf : QuadraticOn K f) (hg : QuadraticOn K g) (hh : QuadraticOn K h)
    (hn : ∀ y ∈ K, ∀ v, 0 ≤ h y v)
    (hgn : ∀ y ∈ K, ∀ v, h y v = 0 → 0 ≤ g y v)
    (hfp : ∀ y ∈ K, ∀ v, h y v = 0 → g y v = 0 → v ≠ 0 → 0 < f y v) :
    ∃ a : ℝ, 0 < a ∧ ∃ c : ℝ, 0 < c ∧
      ∀ y ∈ K, ∀ v, 0 ≤ f y v + a * g y v + c * h y v := by
  let S := K ×ˢ Metric.sphere (0 : V) 1
  let F : Y × V → ℝ := fun z => f z.1 z.2
  let G : Y × V → ℝ := fun z => g z.1 z.2
  let H : Y × V → ℝ := fun z => h z.1 z.2
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hF : ContinuousOn F S := fun z hz => (hf.1 _ hz.1 _).continuousWithinAt
  have hG : ContinuousOn G S := fun z hz => (hg.1 _ hz.1 _).continuousWithinAt
  have hH : ContinuousOn H S := fun z hz => (hh.1 _ hz.1 _).continuousWithinAt
  have hz : ∀ z ∈ S, H z ≤ 0 → H z = 0 := fun _ hs hl => le_antisymm hl (hn _ hs.1 _)
  have hne : ∀ z ∈ S, z.2 ≠ 0 := by
    intro z hs he
    have : z.2 ∈ Metric.sphere (0 : V) 1 := hs.2
    simp [he] at this
  have hm : {z ∈ S | H z ≤ 0} ⊆ S := fun _ hs => hs.1
  obtain ⟨a,ha,ha'⟩ := positive_multiple (compact_sublevel hS hH) (hF.mono hm) (hG.mono hm)
    (fun z h => hgn _ h.1.1 _ (hz z h.1 h.2))
    (fun z h he => hfp _ h.1.1 _ (hz z h.1 h.2) he (hne z h.1))
  obtain ⟨c,hc,hc'⟩ := positive_multiple hS (hF.add (continuousOn_const.mul hG)) hH
    (fun _ hs => hn _ hs.1 _) (fun z hs he => ha' z ⟨hs,he.le⟩)
  refine ⟨a,ha,c,hc,?_⟩
  intro y hy v
  by_cases hv : v = 0
  · subst v
    have zero {q : Y → V → ℝ} (h : QuadraticOn K q) : q y 0 = 0 := by
      simpa using h.2 y hy 0 0
    simp [zero hf, zero hg, zero hh]
  let r := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hs : (y,r • v) ∈ S := ⟨hy,by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)⟩
  have he : 0 < f y (r • v) + a * g y (r • v) + c * h y (r • v) := hc' _ hs
  rw [hf.2 _ hy, hg.2 _ hy, hh.2 _ hy] at he
  apply (mul_nonneg_iff_of_pos_left (pow_pos hr 2)).mp
  linarith only [he]

end FiniteGLR.Elliptic
end
