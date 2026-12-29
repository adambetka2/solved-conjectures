module

public import Fusion.Transport.Drift
public import Fusion.Transport.IslandBalance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ : ℝ} {v : Island.Flow S}

namespace Island

theorem moving_const (k θ : ℝ) (v : Flow S) (c : ℝ) (z : Rect S) :
    moving k θ v (fun _ => c) z = 0 := by
  have hd (i : ℝ) : diagonal z.1 z.2 i (fun _ => c) = fun _ => c := rfl
  simp [moving,generator_const,advection,hd]

theorem tensor_advection (v : Flow S) {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (z : Rect S) :
    advection v (tensor f g) z =
      (v z).1*deriv f z.1*g z.2 + (v z).2*f z.1*deriv g z.2 := by
  have hd (i : ℝ) : diagonal z.1 z.2 i (tensor f g) = along z 1 i (tensor f g) := by
    funext t
    rw [diagonal,along,mul_one,mul_comm i t]
  simp only [advection,hd,tensor_deriv hf hg,zero_mul,add_zero]
  ring

theorem moving_label (k θ : ℝ) (v : Flow S) (z : Rect S) :
    moving k θ v (fun t => t.1*t.2) z = current k v z := by
  change moving k θ v (tensor id id) z = current k v z
  rw [moving,generator_tensor k θ contDiff_id contDiff_id,
    tensor_advection v contDiff_id contDiff_id]
  simp [operate,current]
  ring

end Island

open Island

theorem Flux.moving_const (hs : F.movingSteady k θ v) (c : ℝ) :
    F.output (fun _ => c) = c := by
  simpa only [Island.moving_const,bentInput,Cell.incident_const,integral_zero,add_zero] using
    (hs (fun _ => c) contDiff_const).2

theorem Flux.moving_total (hs : F.movingSteady k θ v) : F.total = 1 := by
  have he := F.moving_const hs 1
  simp only [output,trace_const,mul_one] at he
  rw [total,escape,← add_assoc]
  exact he

theorem Flux.moment_law (hs : F.movingSteady k θ v) :
    Integrable (current k v) (F.heat : Measure (Rect S)) ∧
    F.labelMoment - S.labelInput k = ∫ z, current k v z ∂(F.heat : Measure (Rect S)) := by
  obtain ⟨hi,h⟩ := hs (fun t => t.1*t.2) (contDiff_fst.mul contDiff_snd)
  rw [funext (moving_label k θ v)] at hi
  simp only [moving_label] at h
  exact ⟨hi,sub_eq_iff_eq_add'.mpr h⟩

theorem label_moment : MomentTarget := by
  intro S k θ v F hs
  exact ⟨F.moving_const hs 1,(F.moment_law hs).2⟩

end Fusion.Transport
