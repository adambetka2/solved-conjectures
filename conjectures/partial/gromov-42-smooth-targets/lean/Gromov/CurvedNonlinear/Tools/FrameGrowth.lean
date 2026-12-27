module

public import Gromov.CurvedNonlinear.Tools.SymbolFrame

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Frame

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}
variable {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
variable {ι : Type} [Fintype ι] {U V : ι → FV n K}

def residual (V : ι → FV n K) (h : LinearMap.range (synth U) ≤ mapped p) :=
  (LinearMap.range (obstruction V h)).comap (mapped p).mkQ

theorem mem_residual {h : LinearMap.range (synth U) ≤ mapped p} {v : FV n K} :
    v ∈ residual V h ↔ ∃ z ∈ relations U, response U V z - v ∈ mapped p := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,z.property,(Submodule.Quotient.eq _).mp hz⟩
  rintro ⟨z,hz,hv⟩
  exact ⟨⟨z,hz⟩,(Submodule.Quotient.eq _).mpr hv⟩

lemma le_residual (V : ι → FV n K) (h : LinearMap.range (synth U) ≤ mapped p) : mapped p ≤ residual V h := by
  intro v hv
  exact mem_residual.mpr ⟨0,Submodule.zero_mem _,by simpa using hv⟩

lemma response_mem (V : ι → FV n K) (h : LinearMap.range (synth U) ≤ mapped p) {z : ι → symbols n K}
    (hz : z ∈ relations U) : response U V z ∈ residual V h :=
  mem_residual.mpr ⟨z,hz,by simp⟩

def depthRank (V : ι → FV n K) (h : generates p U) (d : ℕ) :=
  Module.finrank K (Growth.sample (centre (0 : Fin n → K)) (mapped p) (residual V (included h)) d)

theorem growth (V : ι → FV n K) (h : generates p U)
    (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p) :
    ∃ c : ℕ, ∀ d : ℕ, d ≤ depthRank V h d + c := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  refine Growth.lower (centre_scalar _) (le_residual V (included h))
    (rescaled_powers (p := p) ?_ hn hq ht hi)
  exact fun _ hh => ⟨deformation h (V := V) (fun _ hz => hh _ (response_mem V (included h) hz))⟩

theorem stays_on_line (V : ι → FV n K) (h : LinearMap.range (synth U) ≤ mapped p)
    (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker p))
    {L : Type} [Field L] {j : K →+* L} {ξ : Fin n → L} (hz : ξ ≠ 0)
    (hloc : mapped p ≤ sat (LinearMap.range (synth U)) (RingHom.ker_isPrime (lineEval j ξ)))
    (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ)) :
    ∃ z ∈ relations U, ∀ f : symbols n K, f • response U V z ∈ mapped p →
      lineEval j ξ f = 0 := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  have hj := RingHom.ker_isPrime (lineEval j ξ)
  by_contra! hh
  have hl : residual V h ≤ sat (mapped p) hj := by
    intro v hv
    obtain ⟨z,hz,hv⟩ := mem_residual.mp hv
    obtain ⟨f,hf,he⟩ := hh z hz
    refine ⟨f,he,?_⟩
    have hg := (mapped p).smul_mem f hv
    rw [smul_sub] at hg
    exact ((mapped p).sub_mem_iff_right hf).mp hg
  obtain ⟨f,hf,he⟩ := clear_finite hj (IsNoetherian.noetherian _) hl
  obtain ⟨b,hb,hb'⟩ := clear_finite hj (IsNoetherian.noetherian _) hloc
  exact hj.mul_notMem hf hb (rescaled_line hn hq ht hz ha (localDeformation h (V := V)
    hb' (fun _ hz => he _ (response_mem V h hz))))

lemma response_precision (U V : ι → FV n K) (J : Ideal (symbols n K)) (d : ℕ)
    {z : ι → symbols n K} (hz : z ∈ J ^ (d+1) • (⊤ : Submodule (symbols n K) _)) :
    response U V z ∈ J ^ d • (⊤ : Submodule (symbols n K) (FV n K)) := by
  have h (i : ι) : z i ∈ J ^ (d+1) := by
    exact Submodule.smul_induction_on (p := fun v => v i ∈ J ^ (d+1)) hz
      (fun a ha x _ => Ideal.mul_mem_right _ _ ha) (fun _ _ hx hy => Submodule.add_mem _ hx hy)
  refine Submodule.sum_mem _ (fun i _ => Submodule.add_mem _
    (Submodule.smul_mem_smul (Ideal.pow_le_pow_right (Nat.le_succ d) (h i)) Submodule.mem_top) ?_)
  refine Submodule.sum_mem _ (fun k _ => Submodule.smul_mem_smul ?_ Submodule.mem_top)
  exact deriv_pow_ideal ((pderiv k).restrictScalars ℚ) J d _ (h i)

omit [CharZero K] in
theorem projected_rank {E F W : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup W]
    [Module K E] [Module K F] [Module K W] [Module.Finite K W]
    (g : E →ₗ[K] W) (f : E →ₗ[K] F) (h : LinearMap.ker g ≤ LinearMap.ker f) :
    Module.finrank K (LinearMap.range f) ≤ Module.finrank K (LinearMap.range g) := by
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective g.rangeRestrict
    g.range_rangeRestrict
  have he : LinearMap.range f ≤ LinearMap.range (f.comp s) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨g.rangeRestrict x,?_⟩
    have hu : s (g.rangeRestrict x) - x ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact congrArg Subtype.val (DFunLike.congr_fun hs (g.rangeRestrict x))
    exact sub_eq_zero.mp ((map_sub f _ _).symm.trans (h hu))
  exact (Submodule.finrank_mono he).trans (LinearMap.finrank_range_le _)

def relationRank (U : ι → FV n K) (B : Submodule (symbols n K) (ι → symbols n K))
    (d : ℕ) :=
  Module.finrank K (Growth.sample (centre (0 : Fin n → K)) B (relations U) d)

omit [CharZero K] in
theorem quotient_estimate {R E F : Type} [CommRing R] [Algebra K R] [IsNoetherianRing R]
    [AddCommGroup E] [AddCommGroup F] [Module R E] [Module R F] [Module.Finite R E]
    [Module K E] [Module K F] [IsScalarTower K R E] [IsScalarTower K R F]
    {φ : R →+* K} (hφ : ∀ t, φ (algebraMap K R t) = t)
    {B Z : Submodule R E} {N : Submodule R F}
    (u : Z →ₗ[R] F ⧸ N) (d e : ℕ)
    (hu : ∀ z : Z, z.val ∈ B ⊔ RingHom.ker φ ^ e • ⊤ →
      Submodule.factor (show N ≤ N ⊔ RingHom.ker φ ^ d • ⊤ from le_sup_left) (u z) = 0) :
    Module.finrank K (Growth.sample φ N ((LinearMap.range u).comap N.mkQ) d) ≤
      Module.finrank K (Growth.sample φ B Z e) := by
  let J := RingHom.ker φ
  let C := B ⊔ J ^ e • ⊤
  let A := N ⊔ J ^ d • ⊤
  let g := (C.mkQ.comp Z.subtype).restrictScalars K
  let π := Submodule.factor (show N ≤ A from le_sup_left)
  let f := (π.comp u).restrictScalars K
  have : Module.Finite K (E ⧸ (J ^ e • (⊤ : Submodule R E))) := Fiber.finite_jets hφ e
  have hl : J ^ e • ⊤ ≤ C := le_sup_right
  have : Module.Finite K (E ⧸ C) :=
    Module.Finite.of_surjective ((Submodule.factor hl).restrictScalars K)
      (Submodule.factor_surjective hl)
  have he : LinearMap.ker g ≤ LinearMap.ker f := fun z hz =>
    hu z ((Submodule.Quotient.mk_eq_zero C).mp (show C.mkQ z.val = 0 from hz))
  have hr : Growth.sample φ N ((LinearMap.range u).comap N.mkQ) d =
      LinearMap.range f := by
    apply le_antisymm
    · rintro _ ⟨v,⟨z,hz⟩,rfl⟩
      exact ⟨z,congrArg π hz⟩
    rintro _ ⟨z,rfl⟩
    obtain ⟨v,hv⟩ := N.mkQ_surjective (u z)
    exact ⟨v,⟨z,hv.symm⟩,congrArg π hv⟩
  have hg : Growth.sample φ B Z e = LinearMap.range g := by
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
    rintro _ ⟨z,rfl⟩
    exact ⟨_,z.property,rfl⟩
  rw [hr,hg]
  exact projected_rank g f he

theorem upper (V : ι → FV n K) (h : generates p U) (d : ℕ)
    {B : Submodule (symbols n K) (ι → symbols n K)}
    (hb : ∀ z ∈ B, response U V z ∈ mapped p) :
    depthRank V h d ≤ relationRank U B (d+1) := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  refine quotient_estimate (centre_scalar _) (obstruction V (included h)) d (d+1) ?_
  intro z hz
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hz
  change (mapped p ⊔ deep 0 d).mkQ (response U V z.val) = 0
  rw [← he,map_add]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.add_mem_sup (hb x hx) (response_precision U V _ d hy))

end Gromov.CurvedNonlinear.Characteristic.Frame
end
