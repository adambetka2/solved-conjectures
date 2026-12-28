module

public import Gromov.CurvedNonlinear.Tools.TaylorReflection
public import Gromov.CurvedNonlinear.Tools.ValuedSolution

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open MvPowerSeries

variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {W : Submodule (Pol n q) (Row n q)}
    {φ : Row n q →+ K}

lemma observe_perm {l m : List (Fin n)} (h : l.Perm m) (w : Row n q) :
    wordD q l w = wordD q m w := by
  induction h generalizing w with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap i j l => simp only [wordD,AddMonoidHom.comp_apply,next_commutes i j]
  | trans _ _ ih ih' => exact (ih w).trans (ih' w)

def observation (φ : Row n q →+ K) : Row n q →+ MvPowerSeries (Fin n) K where
  toFun := fun w a => φ (wordD q (Slice.counts a).choose w) / (Slice.fact a : K)
  map_zero' := by
    ext a
    change φ (wordD q (Slice.counts a).choose 0) / (Slice.fact a : K) = coeff a 0
    simp
  map_add' := by
    intro w z
    ext a
    change φ (wordD q (Slice.counts a).choose (w+z)) / (Slice.fact a : K) =
      φ (wordD q (Slice.counts a).choose w) / (Slice.fact a : K) +
      φ (wordD q (Slice.counts a).choose z) / (Slice.fact a : K)
    rw [map_add,map_add,add_div]

omit [CharZero K] in
lemma observation_coeff (a : Slice.Power (Fin n)) (w : Row n q) :
    coeff a (observation φ w) = φ (wordD q (Slice.counts a).choose w) / (Slice.fact a : K) := rfl

omit [CharZero K] in
lemma observation_const (w : Row n q) : constantCoeff (observation φ w) = φ w := by
  rw [← coeff_zero_eq_constantCoeff_apply,observation_coeff]
  have he : (Slice.counts (0 : Slice.Power (Fin n))).choose.Perm [] :=
    List.perm_iff_count.mpr fun i => ((Slice.counts _).choose_spec i).trans (by simp)
  rw [observe_perm he]
  simp [Slice.fact,wordD]

lemma observation_shift (i : Fin n) (w : Row n q) :
    pderiv i (observation φ w) = observation φ (Ambient.next q i w) := by
  ext a
  rw [coeff_pderiv,observation_coeff,observation_coeff]
  have he : (Slice.counts (a + Slice.unit i)).choose.Perm
      (i :: (Slice.counts a).choose) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [(Slice.counts _).choose_spec]
    by_cases h : i = j
    · subst j; simp [(Slice.counts a).choose_spec,Slice.unit]
    simp [(Slice.counts a).choose_spec,Slice.unit,h,Ne.symm h]
  rw [show Finsupp.single i (1:ℕ) = Slice.unit i from rfl,observe_perm he,
    Slice.fact_step,Nat.cast_mul,Nat.cast_add,Nat.cast_one,wordD,AddMonoidHom.comp_apply]
  have h : (a i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a i)
  field_simp

lemma observation_scale (h : ∀ a w, φ (a • w) = p a * φ w)
    (a : Pol n q) (w : Row n q) :
    observation φ (a • w) = Slice.taylor commute p a * observation φ w := by
  ext d
  induction d using Slice.power_induction generalizing a w with
  | base => simp only [coeff_zero_eq_constantCoeff_apply,observation_const,map_mul,h,Slice.taylor_const]
  | step d i ih =>
    apply Slice.next_coeff i
    rw [observation_shift,next_product,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      Slice.taylor_shift,observation_shift,map_add,map_add,ih,ih]
    rw [add_comm,mul_comm (observation φ w)]

lemma observer (hm : RingHom.ker p ∈ (I n q).minimalPrimes)
    (hf : Slice.Fractions p) (hs : Stable (horizontal q) (RingHom.ker p)) :
    ∃ φ : Row n q →+ K, (∀ a w, φ (a • w) = p a * φ w) ∧
      (∀ w ∈ equations row, φ w = 0) ∧ (∃ s, φ (valueRow q s) ≠ 0) := by
  obtain ⟨W,hW⟩ := maximal_system hm.1.2
  obtain ⟨hr,hl⟩ := support hm.1.1 hW
  have he : RingHom.ker p = (scalars W).radical :=
    le_antisymm (hm.2 ⟨hr.1.1,fun a ha => hr.1.2 (fun s => hW.1.2.1 (ha s))⟩ hl) hl
  have h₀ : ¬∀ s, valueRow q s ∈ W :=
    fun ht => hm.1.1.one_notMem (hW.1.2.2 (show Clears W (valueRow q) 1 from fun s =>
      by rw [one_smul]; exact ht s))
  obtain ⟨s,h₁⟩ := not_forall.mp h₀
  choose D hD using fun i => Conormal.extend (p := p) (horizontal q i) (hs i)
  have hn : Extension.readRow p (valueRow q s) ∉ extended p W :=
    mt (horizontal_contraction hm.1.1 hW he hf D (commute_extension hf commute hD)
      (RingHom.id _) rfl hD _).mp h₁
  obtain ⟨f,hn',hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine ⟨f.toAddMonoidHom.comp (Extension.readRow p),?_,?_,s,hn'⟩
  · intro a w
    change f (Extension.readRow p (a • w)) = p a * f (Extension.readRow p w)
    rw [Extension.read_smul,map_smul,smul_eq_mul]
  intro w hw
  have hv : f (Extension.readRow p w) ∈ (extended p W).map f :=
    ⟨_,Submodule.subset_span ⟨w,hW.1.2.1 hw,rfl⟩,rfl⟩
  rw [hf'] at hv
  exact hv

lemma observation_equation (h : ∀ a w, φ (a • w) = p a * φ w)
    (hφ : ∀ w ∈ equations row, φ w = 0) (k : Fin q) :
    second (Slice.taylor commute p) (observation φ ∘ valueRow q) k +
      ∑ i, ∑ j, Slice.taylor commute p (U k j) *
        pderiv i (observation φ (valueRow q (Sym2.mk i j))) = 0 := by
  have hz : observation φ (row k) = 0 := by
    ext d
    rw [observation_coeff,hφ _ (word_mem row k _),zero_div,map_zero]
  simpa only [row,Stack.zeroth,map_add,map_sum,observation_scale h,second,Function.comp_apply,
    observation_shift] using hz

def fieldSolution (P : Ideal (Pol n q)) :=
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (u : Pol n q →+* L)
    (E : Fin n → Derivation ℚ L L) (Y : SymSlot n → L),
    RingHom.ker u = P ∧ Commutes E ∧
      (∀ i f, E i (u f) = u (horizontal q i f)) ∧ adjointSolution u E Y

def sourceShift (K : Type) [Field K] [CharZero K] (i : Fin n) :
    Derivation ℚ (MvPowerSeries (Fin n) K) (MvPowerSeries (Fin n) K) :=
  (pderiv i).restrictScalars ℚ

lemma source_commute : Commutes (sourceShift (n := n) K) := by
  intro i j f
  change pderiv i (pderiv j f) = pderiv j (pderiv i f)
  ext a
  by_cases h : i = j
  · rw [h]
  simp only [coeff_pderiv,add_apply,Finsupp.single_apply,h,Ne.symm h,ite_false,add_zero]
  rw [add_right_comm a,mul_right_comm]

lemma stable_taylor_kernel (hs : Stable (horizontal q) (RingHom.ker p)) :
    RingHom.ker (Slice.taylor commute p) = RingHom.ker p := by
  ext f
  rw [RingHom.mem_ker]
  constructor
  · intro hf
    rw [RingHom.mem_ker,← Slice.taylor_const commute p f,hf,map_zero]
  intro hf
  ext d
  rw [Slice.coeff_taylor,map_zero]
  have hz : stays (horizontal q) (RingHom.ker p) f := into_core le_rfl hs hf
  rw [Slice.iter,RingHom.mem_ker.mp (hz _),zero_div]

theorem stable_field {Q : Ideal (Pol n q)} (hm : Q ∈ (I n q).minimalPrimes)
    (hs : Stable (horizontal q) Q) : fieldSolution Q := by
  obtain ⟨K,hK,p,rfl,hf⟩ := fraction_at Q hm.1.1
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨φ,hφ,hz,s,hs'⟩ := observer hm hf hs
  obtain ⟨L,hL,r,hr,hf'⟩ := fraction_at (⊥ : Ideal (MvPowerSeries (Fin n) K))
    inferInstance
  have hinj := (RingHom.injective_iff_ker_eq_bot _).mpr hr
  have hL' : CharZero L := (RingHom.charZero_iff
    (r.comp (algebraMap ℚ (MvPowerSeries (Fin n) K))).injective).mp inferInstance
  choose E hE using fun i => Conormal.extend (p := r) (sourceShift K i)
    (fun x hx => by rw [hinj (hx.trans (map_zero r).symm),map_zero,map_zero])
  refine ⟨L,hL,hL',r.comp (Slice.taylor commute p),E,
    r ∘ observation φ ∘ valueRow q,?_,commute_extension hf' source_commute hE,?_,?_,?_⟩
  · rw [← stable_taylor_kernel hs]
    ext f
    rw [RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff _ hinj]
  · intro i f
    rw [RingHom.comp_apply,RingHom.comp_apply,hE,sourceShift,
      Derivation.restrictScalars_apply,Slice.taylor_shift]
  · intro he
    have hh := congrFun he s
    simp only [Function.comp_apply,Pi.zero_apply,map_eq_zero_iff _ hinj] at hh
    exact hs' (by rw [← observation_const,hh,map_zero])
  intro k
  simpa only [Function.comp_apply,RingHom.comp_apply,hE,sourceShift,
    Derivation.restrictScalars_apply,second,map_add,map_sum,map_mul,map_zero] using
    congrArg r (observation_equation hφ hz k)

theorem field_obstruction {Q : Ideal (Pol n q)} (h : fieldSolution Q) :
    Q.IsPrime ∧ Stable (horizontal q) Q ∧ I n q ≤ Q := by
  obtain ⟨L,hL,hC,u,E,Y,rfl,hc,hu,hy,h⟩ := h
  refine ⟨RingHom.ker_isPrime _,fun i a ha => ?_,fun a ha => ?_⟩
  · rw [RingHom.mem_ker,← hu,RingHom.mem_ker.mp ha,map_zero]
  have ht : transport u 1 0 Y (fun i s => E i (Y s)) := by
    intro k
    simpa using h k
  have hv : ∀ i j, E i ((0 : Fin n → L) j) = E j ((0 : Fin n → L) i) := by simp
  by_contra he
  apply hy
  funext s
  have hw : a • valueRow q s ∈ residue (RingHom.ker u) := Submodule.mem_sup_left (ha s)
  have hh := read_vanish hc hv hu ht hw
  rw [read_smul,read_value (covariant_commute hc hv)] at hh
  exact (mul_eq_zero.mp hh).resolve_left he

theorem stable_criterion {Q : Ideal (Pol n q)} (hm : Q ∈ (I n q).minimalPrimes) :
    Stable (horizontal q) Q ↔ fieldSolution Q :=
  ⟨stable_field hm,fun h => (field_obstruction h).2.1⟩

open IsLocalRing in
theorem field_specialization {Q P : Ideal (Pol n q)} (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (hl : Q ≤ P) (h : fieldSolution Q) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (u : Pol n q →+* L)
      (E : Fin n → Derivation ℚ L L) (Y : SymSlot n → L),
      RingHom.ker u = Q ∧ Commutes E ∧
        (∀ i f, E i (u f) = u (horizontal q i f)) ∧ adjointSolution u E Y ∧
        (∃ (V : ValuationSubring L) (ρ : Pol n q →+* V),
          V.toSubring.subtype.comp ρ = u ∧ (maximalIdeal V).comap ρ = P) ∧
        ∀ (V : ValuationSubring L) (ρ : Pol n q →+* V),
          V.toSubring.subtype.comp ρ = u → (maximalIdeal V).comap ρ = P →
          ∃ i x, x ∈ V ∧ E i x ∉ V := by
  obtain ⟨L,hL,hC,u,E,Y,he,hc,hu,hy⟩ := h
  obtain ⟨V,ρ,hρ,hr⟩ := dominate hp hl u he
  refine ⟨L,hL,hC,u,E,Y,he,hc,hu,hy,⟨V,ρ,hρ,?_⟩,?_⟩
  · rw [← hr]
    ext f
    rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff]
  intro V ρ hρ he
  by_contra! h
  exact no_valued_solution hn hq hy hc hu ρ hρ (by rwa [he]) h

theorem stationary_reduction (hn : 0 < n) (hq : slots n < q) {P : Ideal (Pol n q)}
    (ht : ¬Ambient.Tests P)
    (her : ∀ Q ∈ (I n q).minimalPrimes, Q < P → fieldSolution Q →
      ∃ (L : Type) (_ : Field L) (_ : CharZero L) (u : Pol n q →+* L)
        (E : Fin n → Derivation ℚ L L) (Y : SymSlot n → L)
        (V : ValuationSubring L) (ρ : Pol n q →+* V),
        RingHom.ker u = Q ∧ Commutes E ∧
        (∀ i f, E i (u f) = u (horizontal q i f)) ∧ adjointSolution u E Y ∧
        V.toSubring.subtype.comp ρ = u ∧ (IsLocalRing.maximalIdeal V).comap ρ = P ∧
        ∀ i x, x ∈ V → E i x ∈ V) :
    ¬Invariant P := by
  rintro ⟨Q,hm,hl,hs⟩
  have hh : Q < P := lt_of_le_of_ne hl fun h =>
    Degeneration.stable_unbounded hn hq hm hs (by rw [h]; exact no_test_bound P ht)
  obtain ⟨L,hL,hC,u,E,Y,V,ρ,_,hc,hu,hy,hρ,hP,hE⟩ := her Q hm hh (stable_field hm hs)
  exact no_valued_solution hn hq hy hc hu ρ hρ (by rwa [hP]) hE

end Gromov.CurvedNonlinear.Characteristic.Simple
end
