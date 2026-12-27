module

public import Gromov.CurvedNonlinear.Tools.ShiftRank
public import Gromov.CurvedNonlinear.Tools.Precision

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential.Relations

open MvPolynomial

variable {ι κ δ R S B : Type} [Fintype ι] [CommRing R] [CommRing S] [CommRing B]
variable {ν K : Type} [Field K]

theorem precision [IsNoetherianRing R] [Finite κ] (φ : R →+* S) (A : ι → κ → R) :
    ∃ c : ℕ, ∀ (d : ℕ) (w : ι → R),
      Fintype.linearCombination R A w ∈ RingHom.ker φ ^ (d+c) • (⊤ : Submodule R (κ → R)) →
      ∃ z ∈ kernel A, w - z ∈ RingHom.ker φ ^ d • (⊤ : Submodule R (ι → R)) := by
  let f := Fintype.linearCombination R A
  obtain ⟨c,hc⟩ := Precision.window (RingHom.ker φ) (LinearMap.range f)
    (Module.Finite.fg_top (R := R) (M := κ → R))
  refine ⟨c,fun d w hw => ?_⟩
  have hh := hc d (show f w ∈ _ ⊓ LinearMap.range f from ⟨hw,⟨w,rfl⟩⟩)
  rw [← Submodule.map_top,← Submodule.map_smul''] at hh
  obtain ⟨v,hv,he⟩ := hh
  exact ⟨w-v,LinearMap.mem_ker.mpr (by change f (w-v) = 0; rw [map_sub,he,sub_self]),
    by rwa [sub_sub_cancel]⟩

omit [Fintype ι] in
lemma point_zero (φ : R →+* S) {w : ι → R}
    (hw : w ∈ RingHom.ker φ • (⊤ : Submodule R (ι → R))) : φ ∘ w = 0 := by
  refine Submodule.smul_induction_on (p := fun v => φ ∘ v = 0) hw ?_ ?_
  · intro a ha x _
    funext i
    simp [show φ a = 0 from ha]
  · intro x y hx hy
    funext i
    exact (map_add φ (x i) (y i)).trans (by rw [show φ (x i) = 0 from congrFun hx i,
      show φ (y i) = 0 from congrFun hy i,add_zero]; rfl)

theorem repair_kernel [IsNoetherianRing R] [Finite κ] (φ : R →+* S) (A : ι → κ → R) :
    ∃ d : ℕ, 0 < d ∧ ∀ w : ι → R,
      Fintype.linearCombination R A w ∈ RingHom.ker φ ^ d • (⊤ : Submodule R (κ → R)) →
      ∃ z ∈ kernel A, φ ∘ z = φ ∘ w := by
  obtain ⟨c,hc⟩ := precision φ A
  refine ⟨1+c,by omega,fun w hw => ?_⟩
  obtain ⟨z,hz,he⟩ := hc 1 w hw
  rw [pow_one] at he
  refine ⟨z,hz,funext fun i => ?_⟩
  have hh : φ (w i - z i) = 0 := congrFun (point_zero φ he) i
  exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans hh)).symm

omit [Fintype ι] in
lemma generated_change (φ : R →+* S) {A : δ → ι → R} {H : Submodule S (ι → S)}
    (h : ∀ i, φ ∘ A i ∈ H) {z : ι → R} (hz : z ∈ generated A) : φ ∘ z ∈ H := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; exact h i
  | zero => rw [show φ ∘ (0 : ι → R) = 0 from funext fun _ => map_zero φ]; exact H.zero_mem
  | add v w _ _ hv hw =>
    rw [show φ ∘ (v + w) = φ ∘ v + φ ∘ w from funext fun _ => map_add φ _ _]
    exact H.add_mem hv hw
  | smul a v _ hv =>
    rw [show φ ∘ (a • v) = φ a • (φ ∘ v) from funext fun _ => map_mul φ _ _]
    exact H.smul_mem _ hv

theorem scalar_extension {p : R →+* K} (hp : Function.Injective p)
    (A : ι → κ → MvPolynomial ν R)
    {z : ι → MvPolynomial ν K} (hz : z ∈ kernel (change (MvPolynomial.map p) A)) :
    z ∈ generated (fun w : kernel A => MvPolynomial.map p ∘ w.val) := by
  classical
  exact shifted_lift A (Finset.univ.biUnion fun i => (z i).support) hp le_rfl hz
    (fun i a ha => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)

theorem projected_kernel [Finite ν] [Finite κ] {p : R →+* K} (hp : Function.Injective p)
    (π : MvPolynomial ν R →+* B) (χ : B →+* MvPolynomial ν K)
    (e : MvPolynomial ν K →+* S) (hχ : χ.comp π = MvPolynomial.map p)
    (A : ι → κ → B) (hA : ∀ i j, ∃ a, π a = A i j) :
    ∃ d : ℕ, 0 < d ∧ ∀ w : ι → MvPolynomial ν K,
      Fintype.linearCombination _ (change χ A) w ∈
        RingHom.ker e ^ d • (⊤ : Submodule (MvPolynomial ν K) (κ → MvPolynomial ν K)) →
      e ∘ w ∈ generated (fun x : kernel A => (e.comp χ) ∘ x.val) := by
  have : IsNoetherianRing (MvPolynomial ν K) := MvPolynomial.isNoetherianRing
  obtain ⟨d,hd,hh⟩ := repair_kernel e (change χ A)
  refine ⟨d,hd,fun w hw => ?_⟩
  obtain ⟨z,hz,he⟩ := hh w hw
  rw [← he]
  choose U hU using hA
  have hu : change π U = A := funext fun i => funext (hU i)
  have he' : change χ A = change (MvPolynomial.map p) U := by
    rw [← hu,← hχ]
    rfl
  rw [he'] at hz
  refine generated_change e ?_ (scalar_extension hp U hz)
  intro x
  have hx := kernel_change π x.property
  rw [hu] at hx
  refine Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,hx⟩,?_⟩)
  change (e.comp χ) ∘ (π ∘ x.val) = e ∘ (MvPolynomial.map p ∘ x.val)
  rw [← hχ]
  rfl

end Gromov.Differential.Relations
end
