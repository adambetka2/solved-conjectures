module

public import ControlledCurvature.GlideAction
public import ControlledCurvature.SubfreeBoundary

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Gromov.Curved

lemma eta_motion (n : Index) (x v : Space) :
    eta (motion n x) (slide n v) = sign n * eta x v := by
  simp [eta,tau,motion,slide_eval]
  ring

lemma metric_motion (n : Index) (x u v : Space) :
    contract (contactMetric (motion n x)) (slide n u) (slide n v) =
      contract (contactMetric x) u v := by
  rw [metric_pair,metric_pair,eta_motion,eta_motion]
  rcases sign_cases n with h|h <;> simp [lateral,slide_eval,h]

lemma connection_motion (n : Index) (x u : Space) :
    connection (motion n x) (slide n u) = slide n (connection x u) := by
  rw [connection,eta_motion,connection]
  funext i
  rcases sign_cases n with h|h <;>
    fin_cases i <;> simp [lift,turn,axis,tau,slide_eval,motion,h] <;> ring

lemma motion_second {p : Plane → Space} {u : Plane} (n : Index)
    (hp : ContDiffAt ℝ ∞ p u) (a b : Plane) :
    second (motion n ∘ p) u a b = slide n (second p u a b) := by
  have he (f : Plane → Space) :
      second f u a b = iteratedFDeriv ℝ 2 f u ![a,b] := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [he,he,show motion n ∘ p = fun t => (slide n ∘ p) t + motion n 0 by
    funext t; exact congrFun (motion_affine n) (p t),iteratedFDeriv_add_const_apply (by decide : 1 ≤ (2:ℕ)),
    (slide n).iteratedFDeriv_comp_left hp (by simp)]
  rfl

theorem motion_slice {p : Plane → Space} {V : Set Plane} {x : Space} (n : Index)
    (h : ExponentialSlice contactMetric x p V) :
    ExponentialSlice contactMetric (motion n x) (motion n ∘ p) V := by
  obtain ⟨ho,h0,hc,hx,hp,he,hi,hr⟩ := h
  have hs (t) (ht : t ∈ V) := hp.contDiffAt (ho.mem_nhds ht)
  have hd (t) (ht : t ∈ V) : fderiv ℝ (motion n ∘ p) t = (slide n).comp (fderiv ℝ p t) :=
    ((motion_deriv n _).comp t ((hs t ht).differentiableAt (by simp)).hasFDerivAt).fderiv
  refine ⟨ho,h0,hc,by simp [hx],(motion_smooth n).comp_contDiffOn hp,
    (glide n).isEmbedding.comp he,?_,?_⟩
  · intro t ht
    rw [hd _ ht]
    exact (slide_injective n).comp (hi _ ht)
  intro t ht
  rw [contact_gamma,hd t ht,Function.comp_apply,ContinuousLinearMap.comp_apply,connection_motion,
    motion_second n (hs _ ht),← map_add]
  have h0' := hr t ht
  rw [contact_gamma] at h0'
  rw [h0',map_zero]

theorem layers_motion {D : Space → ℝ} {k : ℕ} {x : Space} (n : Index)
    (hD : ∀ y, D y ≠ 0 → D (motion n y) ≠ 0)
    (h : Layers contactMetric D k x) : Layers contactMetric D k (motion n x) := by
  induction k generalizing x with
  | zero => exact hD x h
  | succ k ih =>
    obtain ⟨p,V,hp,hh⟩ := h
    refine ⟨motion n ∘ p,V,motion_slice n hp,?_⟩
    filter_upwards [(glide n).isOpenMap.image_mem_nhds hh] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    intro hn
    apply ih
    apply hz
    rintro ⟨u,hu,rfl⟩
    exact hn ⟨u,hu,rfl⟩

end Obstruction

end Gromov.Controlled
end
