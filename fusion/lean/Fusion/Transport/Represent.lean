module

public import Fusion.Transport.HeatCone
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace CellTest

open scoped CompactlySupported

variable {S : Cell} {K : Coefficients S} {L : Record S →ₗ[ℝ] ℝ}

private theorem channel {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (hl : Monotone L) (i : C(X, ℝ) → Record S)
    (ha : ∀ f g, i (f + g) = i f + i g)
    (hs : ∀ (c : ℝ) f, i (c • f) = c • i f) (hm : Monotone i) :
    ∃ μ : FiniteMeasure X, ∀ f : C(X, ℝ), L (i f) = ∫ x, f x ∂(μ : Measure X) := by
  let l : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => L (i f.toContinuousMap)
      map_add' := fun f g => (congrArg L (ha _ _)).trans (L.map_add _ _)
      map_smul' := fun c f => (congrArg L (hs c _)).trans (L.map_smul c _)
      monotone' := fun _ _ h => hl (hm h) }
  refine ⟨⟨RealRMK.rieszMeasure l, inferInstance⟩, fun f => ?_⟩
  exact (RealRMK.integral_rieszMeasure l ⟨f, HasCompactSupport.of_compactSpace _⟩).symm

def price (F : Flux S) (p : Record S) : ℝ :=
  p.1 + (∫ y, p.2.1.1.1 y ∂(F.plus : Measure (Segment S.Q))) +
    (∫ y, p.2.1.1.2 y ∂(F.minus : Measure (Segment S.Q))) +
    (∫ x, p.2.1.2.1 x ∂(F.high : Measure (Segment S.R))) +
    (∫ x, p.2.1.2.2 x ∂(F.low : Measure (Segment S.R))) +
    ∫ z, p.2.2 z ∂(F.heat : Measure (Rect S))

theorem represent (ht : ∀ t : ℝ, L (t,0) = t) (hl : Monotone L) :
    ∃ F : Flux S, ∀ p : Record S, L p = price F p := by
  let i₁ (f : Side S.Q) : Record S := (0, (((f, 0), 0), 0))
  let i₂ (f : Side S.Q) : Record S := (0, (((0, f), 0), 0))
  let i₃ (f : Side S.R) : Record S := (0, ((0, (f, 0)), 0))
  let i₄ (f : Side S.R) : Record S := (0, ((0, (0, f)), 0))
  let i₅ (f : C(Rect S, ℝ)) : Record S := (0, (0, f))
  obtain ⟨P, hp⟩ := channel hl i₁ (by simp [i₁]) (by simp [i₁])
    (fun _ _ h => ⟨le_rfl, ⟨⟨⟨h, le_rfl⟩, le_rfl⟩, le_rfl⟩⟩)
  obtain ⟨N, hn⟩ := channel hl i₂ (by simp [i₂]) (by simp [i₂])
    (fun _ _ h => ⟨le_rfl, ⟨⟨⟨le_rfl, h⟩, le_rfl⟩, le_rfl⟩⟩)
  obtain ⟨H, hh⟩ := channel hl i₃ (by simp [i₃]) (by simp [i₃])
    (fun _ _ h => ⟨le_rfl, ⟨⟨le_rfl, ⟨h, le_rfl⟩⟩, le_rfl⟩⟩)
  obtain ⟨B, hb⟩ := channel hl i₄ (by simp [i₄]) (by simp [i₄])
    (fun _ _ h => ⟨le_rfl, ⟨⟨le_rfl, ⟨le_rfl, h⟩⟩, le_rfl⟩⟩)
  obtain ⟨μ, hm⟩ := channel hl i₅ (by simp [i₅]) (by simp [i₅])
    (fun _ _ h => ⟨le_rfl, ⟨le_rfl, h⟩⟩)
  refine ⟨⟨P, N, H, B, μ⟩, ?_⟩
  rintro ⟨t, ⟨⟨f,g⟩, ⟨h,k⟩⟩, m⟩
  have he : (t, (((f,g),(h,k)),m)) = (t,0) + i₁ f + i₂ g + i₃ h + i₄ k + i₅ m := by
    ext <;> simp [i₁, i₂, i₃, i₄, i₅]
  rw [congrArg L he]
  simp only [map_add, ht, hp, hn, hh, hb, hm, price]

end CellTest

end Fusion.Transport
