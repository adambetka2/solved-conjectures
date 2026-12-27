module

public import Gromov.CurvedNonlinear.Tools.DualTransport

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

abbrev equation (n q : ℕ) := {e : Vec n q × Vec n q // Graded.Pair e.1 e.2}

def entries (p : Pol n q →+* K) (e : equation n q) : FV n K × FV n K :=
  (transfer p ∘ e.val.1, transfer p ∘ e.val.2)

def table (p : Pol n q →+* K) (T : Finset (equation n q)) :=
  Submodule.span (coeffRing n K) (entries p '' (T : Set (equation n q)))

theorem table_mono (p : Pol n q →+* K) : Monotone (table p) :=
  fun _ _ h => Submodule.span_mono (Set.image_mono h)

lemma table_pair {T : Finset (equation n q)} {e : FV n K × FV n K} (h : e ∈ table p T) :
    Combination p e.1 e.2 := by
  have hl : table p T ≤ graph p := by
    refine Submodule.span_le.mpr ?_
    rintro e ⟨x,_,rfl⟩
    exact Combination.generator x.property
  exact hl h

lemma finite_combination {u v : FV n K} (h : Combination p u v) :
    ∃ T : Finset (equation n q), (u,v) ∈ table p T := by
  classical
  induction h with
  | @generator u v h =>
    let e : equation n q := ⟨(u,v),h⟩
    exact ⟨{e},Submodule.subset_span ⟨e,Finset.mem_singleton_self _,rfl⟩⟩
  | add _ _ hu hv =>
    obtain ⟨T,ht⟩ := hu
    obtain ⟨S,hs⟩ := hv
    exact ⟨T ∪ S,Submodule.add_mem _ (table_mono p Finset.subset_union_left ht)
      (table_mono p Finset.subset_union_right hs)⟩
  | @scale u v h a he =>
    obtain ⟨T,ht⟩ := he
    have hs (w : FV n K) : a • w = (C a : symbols n K) • w := by
      funext i
      exact MvPolynomial.smul_eq_C_mul _ _
    rw [← hs,← hs]
    exact ⟨T,Submodule.smul_mem _ a ht⟩

def heads (p : Pol n q →+* K) (T : Finset (equation n q)) :=
  Submodule.span (symbols n K) {u | ∃ v, (u,v) ∈ table p T}

def tails (p : Pol n q →+* K) (T : Finset (equation n q)) :=
  Submodule.span (symbols n K) {v | (0,v) ∈ table p T}

theorem finite_table (p : Pol n q →+* K) :
    ∃ t, ∀ T, t ⊆ T → heads p T = mapped p ∧ tails p T = vertical p := by
  classical
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  obtain ⟨a,ha⟩ := Precision.finite_cover (mapped p) (IsNoetherian.noetherian _) (heads p)
    (fun _ _ h => Submodule.span_mono (by rintro x ⟨y,hy⟩; exact ⟨y,table_mono p h hy⟩))
    (fun _ => Submodule.span_le.mpr (by rintro _ ⟨_,h⟩; exact (table_pair h).horizontal))
    (by
      intro u hu
      obtain ⟨v,hv⟩ := (Combination.project u).mp hu
      obtain ⟨T,ht⟩ := finite_combination hv
      exact ⟨T,Submodule.subset_span ⟨v,ht⟩⟩)
  obtain ⟨b,hb⟩ := Precision.finite_cover (vertical p) (vertical_fg _) (tails p)
    (fun _ _ h => Submodule.span_mono (fun _ hv => table_mono p h hv))
    (fun _ => Submodule.span_le.mpr (fun _ h => table_pair h))
    (by
      intro v hv
      obtain ⟨T,ht⟩ := finite_combination (show Combination p 0 v from hv)
      exact ⟨T,Submodule.subset_span ht⟩)
  exact ⟨a ∪ b,fun T ht => ⟨ha T (Finset.subset_union_left.trans ht),
    hb T (Finset.subset_union_right.trans ht)⟩⟩

def passes (p : Pol n q →+* K) (ξ : Fin n → K) (T : Finset (equation n q))
    (d : ℕ) (N : Submodule (symbols n K) (FV n K)) :=
  ∀ u v, (u,v) ∈ table p T → u ∈ deep ξ (2*d) →
    v ∈ (heads p T ⊔ N) ⊔ deep ξ d

theorem accurate (p : Pol n q →+* K) (ξ : Fin n → K) :
    ∃ t D, ∀ T, t ⊆ T → heads p T = mapped p ∧ tails p T = vertical p ∧
      ∀ d ≥ D, ∀ N : Submodule (symbols n K) (FV n K), N ≤ tails p T →
        (passes p ξ T d N ↔ vertical p ≤ sat (mapped p ⊔ N) (RingHom.ker_isPrime (centre ξ))) := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  obtain ⟨t,ht⟩ := finite_table p
  obtain ⟨D,hD⟩ := Precision.test (centre_scalar ξ) (vertical p)
  obtain ⟨c,hc⟩ := uniform_precision p ξ
  refine ⟨t,max c D,fun T hT => ?_⟩
  obtain ⟨ha,hb⟩ := ht T hT
  refine ⟨ha,hb,fun d hd N hn => ?_⟩
  have he : mapped p ⊔ N ≤ vertical p :=
    sup_le (fun _ hx => Combination.lower hx) (hn.trans hb.le)
  rw [hD d (le_of_max_le_right hd) _ he]
  unfold passes
  rw [ha]
  constructor
  · intro h
    rw [← hb]
    exact Submodule.span_le.mpr fun v hv => h 0 v hv (Submodule.zero_mem _)
  intro h u v hg hh
  have hu : u ∈ deep ξ (d+c) := Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_rfl hh
  obtain ⟨w,hw,he⟩ := hc d u v (table_pair hg) hu
  simpa only [sub_add_cancel] using Submodule.add_mem _ (Submodule.mem_sup_right he) (h hw)

def failureAt (p : Pol n q →+* K) (ξ : Fin n → K) (T : Finset (equation n q))
    (d : ℕ) :=
  ∃ u v, (u,v) ∈ table p T ∧ u ∈ deep ξ (2*d) ∧
    v ∉ heads p T ⊔ deep ξ d

theorem detects (p : Pol n q →+* K) (ξ : Fin n → K) :
    ∃ t D, ∀ T, t ⊆ T → ∀ d ≥ D, failureAt p ξ T d ↔ 0 < correctionRank p ξ := by
  obtain ⟨t,D,ht⟩ := accurate p ξ
  refine ⟨t,D,fun T hT d hd => ?_⟩
  have hh := (ht T hT).2.2 d hd ⊥ bot_le
  rw [sup_bot_eq] at hh
  have he : failureAt p ξ T d ↔ ¬passes p ξ T d ⊥ := by
    unfold failureAt passes
    rw [sup_bot_eq]
    push Not
    rfl
  rw [he,hh,positive_iff]
  have hp := RingHom.ker_isPrime (centre ξ)
  constructor
  · intro h
    by_contra! h'
    exact h (Local.eliminate hp (vertical_fg p) le_rfl (le_sup_right.trans (le_sat _ _))
      (fun x hx => le_sat _ hp (h' x hx)))
  rintro ⟨v,hv,he⟩ h
  have hh : 0 < correctionRank p ξ := (positive_iff _ _).mpr ⟨v,hv,he⟩
  apply hh.not_ge
  apply (minimum_corrections p ξ).2
  refine ⟨Fin.elim0,?_⟩
  simpa only [Fiber.generates,Set.range_eq_empty,Submodule.span_empty,sup_bot_eq] using h

theorem table_minimum (p : Pol n q →+* K) (ξ : Fin n → K) :
    ∃ t D, ∀ T, t ⊆ T → ∀ d ≥ D, IsLeast
      {k : ℕ | ∃ x : Fin k → tails p T,
        passes p ξ T d (Submodule.span (symbols n K) (Set.range fun i => (x i).val))}
      (correctionRank p ξ) := by
  obtain ⟨t,D,ht⟩ := accurate p ξ
  refine ⟨t,D,fun T hT d hd => ?_⟩
  obtain ⟨_,he,hD⟩ := ht T hT
  rw [he] at hD ⊢
  convert minimum_corrections p ξ using 1
  ext k
  apply exists_congr
  intro x
  exact hD d hd _ (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (x i).property))

def liftable (p : Pol n q →+* K) (ξ : Fin n → K) (T : Finset (equation n q)) (d : ℕ) :=
  ∀ f : observation n K, reads f (heads p T ⊔ deep ξ d) →
    ∃ g : observation n K, reads g (deep ξ (2*d)) ∧ ∀ u v, (u,v) ∈ table p T → g u = f v

theorem finite_dual (p : Pol n q →+* K) (ξ : Fin n → K) (T : Finset (equation n q)) (d : ℕ) :
    liftable p ξ T d ↔ ¬failureAt p ξ T d := by
  constructor
  · rintro h ⟨u,v,hh,hu,hv⟩
    let N := (heads p T ⊔ deep ξ d).restrictScalars K
    obtain ⟨f,hf,hn⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (show v ∉ N from hv) inferInstance
    obtain ⟨g,hg,he⟩ := h f (fun _ hx => (Submodule.mem_bot K).mp
      (hn.le (Submodule.mem_map_of_mem hx)))
    exact hf ((he u v hh).symm.trans (hg u hu))
  intro h f hf
  refine (Precision.dual_lift ((table p T).restrictScalars K)
    ((deep ξ (2*d)).restrictScalars K) f).mp ?_
  intro u v hh hu
  exact hf v (Classical.byContradiction fun hv => h ⟨u,v,hh,hu,hv⟩)

def cofinal (p : Pol n q →+* K) :=
  ∀ (t : Finset (equation n q)) (D : ℕ), ∃ T, t ⊆ T ∧ ∃ d ≥ D, liftable p 0 T d

theorem cofinal_criterion (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) : cofinal p ↔ ¬I n q ≤ RingHom.ker p := by
  classical
  obtain ⟨t,D,ht'⟩ := detects p 0
  rw [← rank_at_zero hn hq ht]
  constructor
  · intro h
    obtain ⟨T,hT,d,hd,he⟩ := h t D
    exact fun hh => (finite_dual p _ T d).mp he ((ht' T hT d hd).mpr hh)
  intro h s k
  refine ⟨s ∪ t,Finset.subset_union_left,max D k,le_max_right _ _,(finite_dual _ _ _ _).mpr ?_⟩
  exact fun hh => h ((ht' _ Finset.subset_union_right _ (le_max_left _ _)).mp hh)

end Gromov.CurvedNonlinear.Characteristic
end
