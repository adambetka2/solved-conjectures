module

public import CliffordTorus.AnalyticJet

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus.Ordered

open scoped ContDiff
open Filter Set Topology Gromov Gromov.Universal Gromov.Jets Gromov.Targets
open Gromov.LocalDecomp Gromov.LocalDecomp.TorusThreeSeven
open Gromov.Curved.Conormal
open Gromov.Nash Gromov.Patching

variable {F : Torus 3 → R 7}

abbrev angular (F : Torus 3 → R 7) := F ∘ Torus.expMap 3

theorem same_angles {x y : R 3} (h : Torus.expMap 3 x = Torus.expMap 3 y) (k : ℕ) :
    jet k (angular F) x = jet k (angular F) y := by
  let v := x - y
  have he : angular F = fun t => angular F (t + v) := by
    funext t
    apply congrArg F
    apply Torus.ext
    funext i
    have hh : Circle.exp (x i) = Circle.exp (y i) := congrFun (congrArg Torus.coord h) i
    change Circle.exp (t i) = Circle.exp (t i + (x i - y i))
    rw [Circle.exp_add,Circle.exp_sub,hh,div_self',mul_one]
  funext j
  change iteratedFDeriv ℝ j.val (angular F) x = iteratedFDeriv ℝ j.val (angular F) y
  conv_rhs => rw [he]
  rw [iteratedFDeriv_comp_add_right]
  simp [v]

theorem common_multiplier (hf : ContDiff ℝ ω (angular F))
    (h : ∀ x, ∃ b ∈ ideal 3 7, read hf b x ≠ 0) :
    ∃ b ∈ ideal 3 7, ∀ x, read hf b x ≠ 0 := by
  classical
  let B := Icc (fun _ : Fin 3 => -Real.pi) (fun _ : Fin 3 => Real.pi)
  let U (b : ↥(ideal 3 7)) := {x | read hf b.val x ≠ 0}
  have ho (b) : IsOpen (U b) :=
    isOpen_ne_fun (read_analytic hf b.val).continuous continuous_const
  have hu : B ⊆ ⋃ b, U b := by
    intro x _
    obtain ⟨b,hb,hx⟩ := h x
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hx⟩
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U ho hu
  let a := ∑ b ∈ s, b.val ^ 2
  have ha : a ∈ ideal 3 7 := (ideal 3 7).sum_mem fun b _ =>
    Ideal.pow_mem_of_mem _ b.property 2 (by decide)
  refine ⟨a,ha,fun x => ?_⟩
  let y := Torus.centerOf (Torus.expMap 3 x)
  have hy : y ∈ B := ⟨fun i => (Complex.neg_pi_lt_arg _).le,fun i => Complex.arg_le_pi _⟩
  have hxy : Torus.expMap 3 x = Torus.expMap 3 y :=
    (Torus.ext (funext fun i => Torus.circle_exp_arg ((Torus.expMap 3 x).coord i))).symm
  have he : read hf a x = read hf a y := by
    rw [read_denom hf (le_refl (Expr.weight a)), read_denom hf (le_refl (Expr.weight a)),
      same_angles hxy]
  rw [he]
  obtain ⟨b,hb⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨hbs,hby⟩ := mem_iUnion.mp hb
  have hn : atPoint hf y b.val ≠ 0 := hby
  change atPoint hf y (∑ b ∈ s, b.val ^ 2) ≠ 0
  rw [map_sum]
  simp only [map_pow]
  exact (Finset.sum_pos' (f := fun a : ↥(ideal 3 7) => (atPoint hf y a.val)^2)
    (fun _ _ => sq_nonneg _) ⟨b,hbs,sq_pos_of_ne_zero hn⟩).ne'

theorem regular_of_local (hf : ContDiff ℝ ω (angular F))
    (hflat : ∀ x, phi (angular F) x = Torus.flatMetric 3)
    (hm : ∀ x, ∃ b ∈ ideal 3 7, read hf b x ≠ 0) :
    RegularFlatTorusImmersion 3 7 F := by
  obtain ⟨b,hb,hn⟩ := common_multiplier hf hm
  obtain ⟨A,hA⟩ := Plan.of_multiplier hb
  have hc (c : Chart 3 (Torus 3)) : localMap F c = angular F := by
    obtain ⟨a,ha⟩ := c.property
    funext x
    change F (c.val.symm x) = _
    rw [← ha]
    rfl
  refine ⟨?_,?_,Expr.budget A b,fromPlan hA,?_⟩
  · intro c
    rw [hc]
    exact (hf.of_le (by simp : (∞ : ℕ∞ω) ≤ ω)).contDiffOn
  · intro c x _
    rw [TorusPerturb.flatTorusMetric_eq_flatMetric c x]
    change phi (localMap F c) x = _
    rw [hc,hflat]
  · intro c x _
    change denom b (Expr.budget A b) (jet (Expr.budget A b) (localMap F c) x) ≠ 0
    rw [hc, ← read_denom hf (show Expr.weight b ≤ Expr.budget A b from le_max_left _ _)]
    exact hn x

theorem frame_regular (hf : ContDiff ℝ ω (angular F))
    (hflat : ∀ x, phi (angular F) x = Torus.flatMetric 3)
    (hseed : ∃ b ∈ ideal 3 7, ∃ y, read hf b y ≠ 0)
    (hframe : ∀ x, ∃ (A : Type) (z : A × MI 3 → Base),
      Nonempty (frameAt z (RingHom.ker (atPoint hf x)))) :
    RegularFlatTorusImmersion 3 7 F := by
  have hm (x) : ∃ b ∈ ideal 3 7, read hf b x ≠ 0 := by
    obtain ⟨b,hb,y,hy⟩ := hseed
    obtain ⟨A,z,⟨frame⟩⟩ := hframe x
    exact jet_regular z (RingHom.ker_isPrime _) frame ⟨b,hb,live_at_every_point hf hy x⟩
  exact regular_of_local hf hflat hm

theorem frame_perturbation (hf : ContDiff ℝ ω (angular F))
    (hflat : ∀ x, phi (angular F) x = Torus.flatMetric 3)
    (hseed : ∃ b ∈ ideal 3 7, ∃ y, read hf b y ≠ 0)
    (hframe : ∀ x, ∃ (A : Type) (z : A × MI 3 → Base),
      Nonempty (frameAt z (RingHom.ker (atPoint hf x)))) :
    TorusPerturbationProperty 3 7 F :=
  TorusPerturb.torus_perturbation_of_regular (frame_regular hf hflat hseed hframe)

end CliffordTorus.Ordered
end
