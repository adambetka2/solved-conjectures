module

public import Gromov.CurvedNonlinear.Tools.PresentationGap
public import Gromov.CurvedNonlinear.Tools.JetGrowth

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

theorem rescaled_powers {M : Type} [AddCommGroup M] [Module (symbols n K) M]
    [Module.Finite (symbols n K) M] {B W : Submodule (symbols n K) M}
    (lift : ∀ f : symbols n K, (∀ v ∈ W, f • v ∈ B) →
      Nonempty (FirstOrderDeform (rescale f) (original p)))
    (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p) (d : ℕ) :
    ¬RingHom.ker (centre (0 : Fin n → K)) ^ d • W ≤
      sat B (RingHom.ker_isPrime (centre (0 : Fin n → K))) := by
  intro hl
  obtain ⟨E,hE,k,z,hz,hb⟩ := lifted_direction hn hq ht hi
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have hx : (X i : symbols n K) ∈ RingHom.ker (centre (0 : Fin n → K)) := by
    rw [RingHom.mem_ker,centre,eval₂Hom_X']
    rfl
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  obtain ⟨f,hf,he⟩ := clear_finite (RingHom.ker_isPrime _) (IsNoetherian.noetherian _) hl
  have ha : ∀ v ∈ W, (f * X i ^ d) • v ∈ B := by
    intro v hv
    rw [mul_smul]
    exact he _ (Submodule.smul_mem_smul (Ideal.pow_mem_pow hx d) hv)
  obtain ⟨D⟩ := lift _ ha
  have hh := rescaled_line hn hq ht hz hb D
  have hx' : lineEval k z (X i) ≠ 0 := by
    rw [lineEval,eval₂Hom_X']
    exact mul_ne_zero Polynomial.X_ne_zero (Polynomial.C_ne_zero.mpr hi)
  rw [map_mul,map_pow] at hh
  have h0 := (mul_eq_zero.mp hh).resolve_right (pow_ne_zero d hx')
  have hg := at_line k z f 0
  rw [h0,Polynomial.eval_zero,zero_smul,show (0 : Fin n → E) = k ∘ (0 : Fin n → K)
    by ext; simp,point_map,RingHom.comp_apply] at hg
  exact hf ((map_eq_zero_iff k k.injective).mp hg.symm)

theorem line_powers (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p) (d : ℕ) :
    ¬RingHom.ker (centre (0 : Fin n → K)) ^ d • vertical p ≤ near p 0 :=
  rescaled_powers (B := mapped p) (W := vertical p)
    (fun _ h => ⟨weightedDeformation h⟩) hn hq ht hi d

theorem sample_growth (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p) :
    ∃ c : ℕ, ∀ d : ℕ, d ≤ Module.finrank K
      (Growth.sample (centre (0 : Fin n → K)) (mapped p) (vertical p) d) + c := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  exact Growth.lower (centre_scalar _) (fun _ hx => Combination.lower hx) (line_powers hn hq ht hi)

variable (p : Pol n q →+* K) (ξ : Fin n → K) (T : Finset (equation n q)) (d : ℕ)

abbrev headSpace (ξ : Fin n → K) (d : ℕ) := FV n K ⧸ deep ξ (2*d)

abbrev tailSpace := FV n K ⧸ (heads p T ⊔ deep ξ d)

def recordPair : FV n K × FV n K →ₗ[K] headSpace ξ d × tailSpace p ξ T d :=
  (((deep ξ (2*d)).mkQ.restrictScalars K).comp (LinearMap.fst K _ _)).prod
    (((heads p T ⊔ deep ξ d).mkQ.restrictScalars K).comp (LinearMap.snd K _ _))

def rowSpace : Submodule K (headSpace ξ d × tailSpace p ξ T d) :=
  ((table p T).restrictScalars K).map (recordPair p ξ T d)

def firstColumn : rowSpace p ξ T d →ₗ[K] headSpace ξ d :=
  (LinearMap.fst K _ _).comp (rowSpace p ξ T d).subtype

theorem finite_rows : Module.Finite K (rowSpace p ξ T d) := by
  have : Module.Finite K (headSpace ξ d) := finite_observations ξ (2*d)
  have := finite_observations ξ d
  have hl : deep ξ d ≤ heads p T ⊔ deep ξ d := le_sup_right
  have : Module.Finite K (tailSpace p ξ T d) :=
    Module.Finite.of_surjective ((Submodule.factor hl).restrictScalars K)
      (Submodule.factor_surjective hl)
  infer_instance

def excess := Module.finrank K (rowSpace p ξ T d) -
  Module.finrank K (LinearMap.range (firstColumn p ξ T d))

theorem excess_eq :
    excess p ξ T d = Module.finrank K (LinearMap.ker (firstColumn p ξ T d)) := by
  have := finite_rows p ξ T d
  rw [excess,← LinearMap.finrank_range_add_finrank_ker (firstColumn p ξ T d),Nat.add_sub_cancel_left]

theorem excess_pos : 0 < excess p ξ T d ↔ failureAt p ξ T d := by
  have := finite_rows p ξ T d
  have : Module.Finite K (LinearMap.ker (firstColumn p ξ T d)) :=
    Module.Finite.of_injective _ (Submodule.subtype_injective _)
  rw [excess_eq]
  refine (Module.finrank_pos_iff (R := K) (M := LinearMap.ker (firstColumn p ξ T d))).trans ?_
  constructor
  · intro hn
    obtain ⟨x,hx⟩ := exists_ne (0 : LinearMap.ker (firstColumn p ξ T d))
    obtain ⟨⟨u,v⟩,ht,he⟩ := x.val.property
    have hu : (deep ξ (2*d)).mkQ u = 0 := by
      change (recordPair p ξ T d (u,v)).1 = 0
      rw [he]
      exact x.property
    refine ⟨u,v,ht,(Submodule.Quotient.mk_eq_zero _).mp hu,fun hv => hx ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [← he]
    exact Prod.ext hu ((Submodule.Quotient.mk_eq_zero _).mpr hv)
  rintro ⟨u,v,ht,hu,hv⟩
  let y : rowSpace p ξ T d := ⟨_,(Submodule.mem_map_of_mem (f := recordPair p ξ T d)
    (show (u,v) ∈ (table p T).restrictScalars K from ht))⟩
  have hy : y ∈ LinearMap.ker (firstColumn p ξ T d) :=
    (Submodule.Quotient.mk_eq_zero _).mpr hu
  refine ⟨⟨⟨y,hy⟩,0,fun h => hv ?_⟩⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  exact congrArg (fun z : LinearMap.ker (firstColumn p ξ T d) => z.val.val.2) h

theorem excess_zero : excess p ξ T d = 0 ↔ liftable p ξ T d := by
  rw [finite_dual,← excess_pos]
  omega

def recorded : Submodule K (FV n K ⧸ (mapped p ⊔ deep ξ d)) :=
  let Z := ((table p T).restrictScalars K).comap (LinearMap.inr K _ _)
  Z.map ((mapped p ⊔ deep ξ d).mkQ.restrictScalars K)

theorem recorded_full (p : Pol n q →+* K) (ξ : Fin n → K) (d : ℕ) :
    ∃ t, ∀ T, t ⊆ T → recorded p ξ T d =
      Growth.sample (centre ξ) (mapped p) (vertical p) d := by
  let W := Growth.sample (centre ξ) (mapped p) (vertical p) d
  let B := mapped p ⊔ deep ξ d
  have := finite_observations ξ d
  have hl : deep ξ d ≤ B := le_sup_right
  have : Module.Finite K (FV n K ⧸ B) :=
    Module.Finite.of_surjective ((Submodule.factor hl).restrictScalars K)
      (Submodule.factor_surjective hl)
  have hw : W.FG := Module.Finite.iff_fg.mp (by infer_instance)
  refine Precision.finite_cover W hw (fun T => recorded p ξ T d) ?_ ?_ ?_
  · intro U T h
    exact Submodule.map_mono (Submodule.comap_mono (fun x hx =>
      show x ∈ table p T from table_mono p h hx))
  · rintro T x ⟨v,hv,rfl⟩
    exact ⟨v,table_pair (show (0,v) ∈ table p T from hv),rfl⟩
  rintro x ⟨v,hv,rfl⟩
  obtain ⟨T,ht⟩ := finite_combination (show Combination p 0 v from hv)
  exact ⟨T,v,ht,rfl⟩

theorem recorded_le {e : ℕ} (he : d ≤ e) :
    Module.finrank K (recorded p ξ T d) ≤ excess p ξ T e := by
  have := finite_rows p ξ T e
  let Z := LinearMap.ker (firstColumn p ξ T e)
  have : Module.Finite K Z := Module.Finite.of_injective _ (Submodule.subtype_injective _)
  have hh : heads p T ≤ mapped p := by
    refine Submodule.span_le.mpr ?_
    rintro u ⟨v,hv⟩
    exact (table_pair hv).horizontal
  have hl : heads p T ⊔ deep ξ e ≤ mapped p ⊔ deep ξ d :=
    sup_le_sup hh (Submodule.smul_mono (Ideal.pow_le_pow_right he) le_rfl)
  let a := (LinearMap.snd K (headSpace ξ e) (tailSpace p ξ T e)).comp
    ((rowSpace p ξ T e).subtype.comp Z.subtype)
  let f := ((Submodule.factor hl).restrictScalars K).comp a
  have hc : recorded p ξ T d ≤ LinearMap.range f := by
    rintro x ⟨v,hv,rfl⟩
    let y : rowSpace p ξ T e := ⟨recordPair p ξ T e (0,v),⟨(0,v),hv,rfl⟩⟩
    have hy : y ∈ Z := map_zero (deep ξ (2*e)).mkQ
    exact ⟨⟨y,hy⟩,rfl⟩
  rw [excess_eq]
  exact (Submodule.finrank_mono hc).trans (LinearMap.finrank_range_le f)

theorem excess_growth (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p) :
    ∃ c : ℕ, ∀ d : ℕ, ∃ t, ∀ T, t ⊆ T → ∀ e ≥ d, d ≤ excess p 0 T e + c := by
  obtain ⟨c,hc⟩ := sample_growth hn hq ht hi
  refine ⟨c,fun d => ?_⟩
  obtain ⟨t,ht'⟩ := recorded_full p 0 d
  refine ⟨t,fun T hT e he => ?_⟩
  have h := recorded_le p 0 T d he
  rw [ht' T hT] at h
  exact (hc d).trans (Nat.add_le_add_right h _)

theorem bounded_criterion (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) :
    ¬I n q ≤ RingHom.ker p ↔
      ∃ b : ℕ, ∀ (t : Finset (equation n q)) (D : ℕ), ∃ T, t ⊆ T ∧ ∃ e ≥ D, excess p 0 T e ≤ b := by
  constructor
  · intro hi
    refine ⟨0,fun t D => ?_⟩
    obtain ⟨T,hT,e,he,hl⟩ := (cofinal_criterion hn hq ht).mpr hi t D
    exact ⟨T,hT,e,he,((excess_zero _ _ _ _).mpr hl).le⟩
  rintro ⟨b,hb⟩ hi
  obtain ⟨c,hc⟩ := excess_growth p hn hq ht hi
  obtain ⟨t,ht⟩ := hc (b+c+1)
  obtain ⟨T,hT,e,he,h⟩ := hb t (b+c+1)
  exact (Nat.not_succ_le_self _) ((ht T hT e he).trans (Nat.add_le_add_right h _))

def savings (p : Pol n q →+* K) :=
  ∀ b : ℕ, ∃ d : ℕ, ∀ t : Finset (equation n q), ∃ T, t ⊆ T ∧ excess p 0 T d + b < d

theorem savings_criterion (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) : savings p ↔ ¬I n q ≤ RingHom.ker p := by
  classical
  constructor
  · intro hs hi
    obtain ⟨c,hc⟩ := excess_growth p hn hq ht hi
    obtain ⟨d,hd⟩ := hs c
    obtain ⟨t,ht⟩ := hc d
    obtain ⟨T,hT,he⟩ := hd t
    exact he.not_ge (ht T hT d le_rfl)
  intro hi b
  obtain ⟨t,D,he⟩ := detects p 0
  refine ⟨D+b+1,fun u => ⟨u ∪ t,Finset.subset_union_left,?_⟩⟩
  have hh : excess p 0 (u ∪ t) (D+b+1) = 0 := by
    rw [excess_zero,finite_dual,he _ Finset.subset_union_right _ (by omega),rank_at_zero hn hq ht]
    exact hi
  rw [hh]
  omega

def improves (P : Ideal (Pol n q)) :=
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (r : Pol n q →+* L), RingHom.ker r = P ∧ savings r

theorem rank_reduction
    (upper : ∀ n q, HigherNullity n q → ∀ P : Ideal (Pol n q), P.IsPrime →
      ¬Ambient.Tests P → Slice.Tangential (horizontal q) P → improves P) :
    Conjecture42 := by
  apply conjecture42_iff_higher_nullity.mpr
  intro n q hq
  have hn : 0 < n := by have := hq.2; omega
  by_contra h
  obtain ⟨P,hp,ht,hh,hb⟩ := blocked_general hn hq.1 h
  obtain ⟨L,hL,_,r,rfl,hr⟩ := upper n q hq _ hp ht hh
  exact (savings_criterion r hn hq.1 ht).mp hr ((blocked_iff hn hq.1 hp ht).mp hb)

theorem twelve_reduction (flat : improves (Dilation.zeroPrime 12 79))
    (moving : ∀ P : Ideal (Pol 12 79), P.IsPrime → ¬Ambient.Tests P →
      Slice.Tangential (horizontal 79) P → ¬Stable (horizontal 79) P →
      (∀ Q ∈ (I 12 79).minimalPrimes, Q ≤ P → jump P Q 2 1 ∨ jump P Q 3 1 ∨ jump P Q 3 2) →
      improves P) :
    Case42 12 79 := by
  by_contra h
  have he (P : Ideal (Pol 12 79)) (hb : blocked P) (ht : ¬Ambient.Tests P)
      (hs : improves P) : False := by
    obtain ⟨L,hL,_,r,rfl,hr⟩ := hs
    exact (savings_criterion r (by decide) (by decide) ht).mp hr
      ((blocked_iff (by decide) (by decide) (RingHom.ker_isPrime _) ht).mp hb)
  rcases blocked_twelve h with ⟨hb,_⟩|⟨_,P,hP,hb,hj⟩
  · refine he _ hb ?_ flat
    rintro ⟨a,t,ha,_⟩
    exact (ha 0).2.2.1 (Dilation.zero_mobile _ _ _ _ (ha 0).1 _ (ha 0).2.1)
  exact he P hb hP.1.1.2.2 (moving P hP.1.1.1 hP.1.1.2.2 hP.2.2.1 hP.2.2.2.1 hj)

end Gromov.CurvedNonlinear.Characteristic
end
