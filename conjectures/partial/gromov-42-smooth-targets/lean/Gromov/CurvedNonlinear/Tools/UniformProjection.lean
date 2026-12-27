module

public import Gromov.CurvedNonlinear.Tools.JetRestriction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Variation

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential
open Relations

variable {n q : ℕ} {K : Type} [Field K]
variable (p : Pol n q →+* K) (t T : Finset (Address n q))

def freeze : familyRing T K →+* familyRing t K :=
  eval₂Hom C (Sum.elim (fun a => vary p t (X a.val)) (fun i => X (Sum.inr i)))

lemma freeze_vary (ht : t ⊆ T) (f : Pol n q) : freeze p t T (vary p T f) = vary p t f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [vary,freeze]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X f a hf =>
    rw [map_mul,map_mul,hf,map_mul]
    by_cases ha : a ∈ T
    · simp [vary,freeze,ha]
    have hn : a ∉ t := fun h => ha (ht h)
    simp [vary,freeze,ha,hn]

lemma freeze_unfold (ht : t ⊆ T) :
    (freeze p t T).comp (unfoldJets p T) = unfoldJets p t := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [RingHom.comp_apply,unfoldJets,eval₂Hom_C,freeze_vary p t T ht]
  intro i
  simp [unfoldJets,freeze]

lemma freeze_point : (atPoint p t).comp (freeze p t T) = atPoint p T := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [atPoint,freeze]
  rintro (a|i)
  · by_cases ha : a.val ∈ t <;> simp [vary,freeze,atPoint,ha]
  simp [atPoint,freeze]

variable {ι κ : Type} [Fintype ι] (A : ι → κ → Symb n q)

def throughOrder (d : ℕ) (w : ι → familyRing T K) : Prop :=
  Fintype.linearCombination _ (Relations.change (unfoldJets p T) A) w ∈
    RingHom.ker (atPoint p T) ^ d • (⊤ : Submodule (familyRing T K) (κ → familyRing T K))

def visible (d : ℕ) : Submodule (Frame.fiberRing n K) (ι → Frame.fiberRing n K) :=
  Submodule.span _ {z | ∃ w, throughOrder p T A d w ∧ atPoint p T ∘ w = z}

def specialized : Submodule (Frame.fiberRing n K) (ι → Frame.fiberRing n K) :=
  generated (fun x : kernel A => MvPolynomial.map p ∘ x.val)

theorem specialized_le (d : ℕ) : specialized p A ≤ visible p T A d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  refine Submodule.subset_span ⟨unfoldJets p T ∘ x.val,?_,?_⟩
  · unfold throughOrder
    rw [LinearMap.mem_ker.mp (kernel_change (unfoldJets p T) x.property)]
    exact Submodule.zero_mem _
  rw [← atPoint_unfold p T]
  rfl

theorem shrink (ht : t ⊆ T) {d e : ℕ} (hd : d ≤ e) {w : ι → familyRing T K}
    (hw : throughOrder p T A e w) : throughOrder p t A d (freeze p t T ∘ w) := by
  have he : Fintype.linearCombination _ (Relations.change (unfoldJets p t) A) (freeze p t T ∘ w) =
      freeze p t T ∘ Fintype.linearCombination _ (Relations.change (unfoldJets p T) A) w := by
    rw [← freeze_unfold p t T ht]
    funext j
    simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Relations.change,Function.comp_apply,RingHom.comp_apply,map_sum,map_mul]
  unfold throughOrder
  rw [he]
  have hk : Ideal.map (freeze p t T) (RingHom.ker (atPoint p T)) ≤ RingHom.ker (atPoint p t) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change (atPoint p t).comp (freeze p t T) x = 0
    rw [freeze_point]
    exact hx
  have hm : Ideal.map (freeze p t T) (RingHom.ker (atPoint p T) ^ e) ≤ RingHom.ker (atPoint p t) ^ d := by
    rw [Ideal.map_pow]
    exact (Ideal.pow_right_mono hk _).trans (Ideal.pow_le_pow_right hd)
  refine Submodule.smul_induction_on (p := fun v => freeze p t T ∘ v ∈
    RingHom.ker (atPoint p t) ^ d • (⊤ : Submodule (familyRing t K) (κ → familyRing t K))) hw ?_ ?_
  · intro a ha x _
    rw [show freeze p t T ∘ (a • x) = freeze p t T a • (freeze p t T ∘ x)
      from funext fun _ => map_mul _ _ _]
    exact Submodule.smul_mem_smul (hm (Ideal.mem_map_of_mem _ ha)) Submodule.mem_top
  intro x y hx hy
  rw [show freeze p t T ∘ (x+y) = freeze p t T ∘ x + freeze p t T ∘ y
    from funext fun _ => map_add _ _ _]
  exact Submodule.add_mem _ hx hy

theorem visible_anti (ht : t ⊆ T) {d e : ℕ} (hd : d ≤ e) :
    visible p T A e ≤ visible p t A d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  refine Submodule.subset_span ⟨_,shrink p t T A ht hd hw,?_⟩
  change ((atPoint p t).comp (freeze p t T)) ∘ w = _
  rw [freeze_point]

theorem uniform_projection [Fintype κ] {S : Set (Address n q)}
    (hi : Independent (RingHom.ker p) S) :
    ∃ (t : Finset (Address n q)) (d : ℕ), (∀ a ∈ t, a ∉ S) ∧ 0 < d ∧
      ∀ T : Finset (Address n q), t ⊆ T → ∀ e ≥ d, visible p T A e = specialized p A := by
  obtain ⟨u,hu,ha⟩ := finite_parameters S A
  obtain ⟨d,hd,hh⟩ := projected_kernel (fixed_injective p S hi) (present S u) (unfoldJets p u)
    (atPoint p u) (unfold_present p S u hu) A (ha u le_rfl)
  rw [atPoint_unfold] at hh
  refine ⟨u,d,hu,hd,fun T ht e he => le_antisymm ((visible_anti p u T A ht he).trans ?_)
    (specialized_le p T A e)⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact hh w hw

end Gromov.CurvedNonlinear.Characteristic.Variation
end
