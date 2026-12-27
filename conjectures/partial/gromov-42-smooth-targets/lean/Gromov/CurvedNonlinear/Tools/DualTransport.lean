module

public import Gromov.CurvedNonlinear.Tools.IndependentCorrection
public import Gromov.CurvedNonlinear.Tools.Precision

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}

open Gromov.Differential

variable {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

def graph (p : Pol n q →+* K) : Submodule (coeffRing n K) (FV n K × FV n K) where
  carrier := {e | Combination p e.1 e.2}
  zero_mem' := Combination.zero
  add_mem' := fun {x y} (hx : Combination p x.1 x.2) (hy : Combination p y.1 y.2) => hx.add hy
  smul_mem' := by
    intro a e h
    have hs (w : FV n K) : a • w = (C a : symbols n K) • w := by
      funext i
      exact MvPolynomial.smul_eq_C_mul _ _
    change Combination p (a • e.1) (a • e.2)
    rw [hs,hs]
    exact (show Combination p e.1 e.2 from h).scale _

lemma twisted_precision (J : Ideal (symbols n K)) (d : ℕ) {a : symbols n K}
    (ha : a ∈ J ^ (d+1)) (u v : FV n K) (h : Combination p u v) :
    ∃ w ∈ J ^ d • (⊤ : Submodule (symbols n K) (FV n K)), Combination p (a • u) w := by
  refine ⟨_,Submodule.add_mem _ (Submodule.smul_mem_smul
    (Ideal.pow_le_pow_right (Nat.le_succ d) ha) Submodule.mem_top) ?_, h.twist a⟩
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem_smul ?_ Submodule.mem_top)
  exact deriv_pow_ideal ((pderiv i).restrictScalars ℚ) J d a ha

abbrev deep (ξ : Fin n → K) (d : ℕ) :=
  RingHom.ker (centre ξ) ^ d • (⊤ : Submodule (symbols n K) (FV n K))

theorem uniform_precision (p : Pol n q →+* K) (ξ : Fin n → K) :
    ∃ c : ℕ, ∀ (d : ℕ) (u v : FV n K), Combination p u v → u ∈ deep ξ (d+c) →
      ∃ w ∈ vertical p, v - w ∈ deep ξ d := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  refine Precision.repair (RingHom.ker (centre ξ)) (mapped p) (Combination p)
    (fun h g => h.add g) ?_ Combination.project (fun d _ ha => twisted_precision _ d ha)
  intro x y u v h g
  exact (graph p).sub_mem (show (x,y) ∈ graph p from h) (show (u,v) ∈ graph p from g)

abbrev observation (n : ℕ) (K : Type) [Field K] := FV n K →ₗ[K] K

def reads (f : observation n K) (N : Submodule (symbols n K) (FV n K)) :=
  ∀ x ∈ N, f x = 0

def transports (p : Pol n q →+* K) (ξ : Fin n → K)
    (f : observation n K) (e : ℕ) :=
  ∃ g : observation n K, reads g (deep ξ e) ∧ ∀ u v, Combination p u v → g u = f v

theorem transport_rule (p : Pol n q →+* K) (ξ : Fin n → K) :
    ∃ c, ∀ d (f : observation n K), reads f (deep ξ d) →
      (transports p ξ f (d+c) ↔ reads f (vertical p)) := by
  obtain ⟨c,hc⟩ := uniform_precision p ξ
  refine ⟨c,fun d f hf => ⟨?_,?_⟩⟩
  · rintro ⟨g,_,hg⟩ v hv
    rw [← hg 0 v hv,map_zero]
  intro hv
  refine (Precision.dual_lift ((graph p).restrictScalars K) ((deep ξ (d+c)).restrictScalars K) f).mp ?_
  intro u v h hu
  obtain ⟨w,hw,hh⟩ := hc d u v h hu
  have he := hf _ hh
  rwa [map_sub,hv w hw,sub_zero] at he

theorem transport_failure (p : Pol n q →+* K) (ξ : Fin n → K) :
    0 < correctionRank p ξ ↔
      ∃ (d : ℕ) (f : observation n K), reads f (mapped p ⊔ deep ξ d) ∧ ∀ e, ¬transports p ξ f e := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  obtain ⟨D,hD⟩ := Precision.test (centre_scalar ξ) (vertical p)
  constructor
  · intro h
    have hl : ¬vertical p ≤ mapped p ⊔ deep ξ D := by
      intro hh
      have hs := (hD D le_rfl _ (show mapped p ≤ vertical p from fun _ hx =>
        Combination.lower hx)).mpr hh
      apply h.not_ge
      apply (minimum_corrections p ξ).2
      refine ⟨Fin.elim0,?_⟩
      simpa only [Fiber.generates,Set.range_eq_empty,Submodule.span_empty,sup_bot_eq] using hs
    obtain ⟨v,hv,he⟩ := Set.not_subset.mp hl
    let N := (mapped p ⊔ deep ξ D).restrictScalars K
    obtain ⟨f,hf,hn⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (show v ∉ N from he) inferInstance
    refine ⟨D,f,fun x hx => ?_,?_⟩
    · exact (Submodule.mem_bot K).mp (hn.le (Submodule.mem_map_of_mem hx))
    rintro e ⟨g,_,hg⟩
    exact hf ((hg 0 v hv).symm.trans (map_zero g))
  rintro ⟨d,f,hf,hh⟩
  obtain ⟨c,hc⟩ := transport_rule p ξ
  rw [positive_iff]
  by_contra! h
  have hp := RingHom.ker_isPrime (centre ξ)
  have he := Local.eliminate (S := mapped p) hp (vertical_fg p) le_rfl
    (le_sup_right.trans (le_sat _ _)) (fun x hx => le_sat _ hp (h x hx))
  exact hh _ ((hc d f (fun _ hx => hf _ (Submodule.mem_sup_right hx))).mpr
    (fun _ hx => hf _ (Precision.truncate (centre_scalar ξ) _ d (he hx))))

omit [CharZero K] in
theorem finite_observations (ξ : Fin n → K) (d : ℕ) :
    Module.Finite K (FV n K ⧸ deep ξ d) := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  exact Fiber.finite_jets (centre_scalar ξ) d

theorem transport_criterion (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) :
    ¬I n q ≤ RingHom.ker p ↔
      ∃ c, ∀ d (f : observation n K), reads f (mapped p ⊔ deep 0 d) → transports p 0 f (d+c) := by
  rw [← rank_at_zero hn hq ht,transport_failure]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := transport_rule p 0
    refine ⟨c,fun d f hf => ?_⟩
    by_contra he
    apply h
    refine ⟨d,f,hf,fun e h' => he ((hc d f (fun _ hx => hf _ (Submodule.mem_sup_right hx))).mpr ?_)⟩
    obtain ⟨g,_,hg⟩ := h'
    intro v hv
    rw [← hg 0 v hv,map_zero]
  rintro ⟨c,hc⟩ ⟨d,f,hf,he⟩
  exact he _ (hc d f hf)

end Gromov.CurvedNonlinear.Characteristic
end
