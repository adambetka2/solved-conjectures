module

public import Gromov.CurvedNonlinear.Tools.TaylorDenominator

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open MvPowerSeries IsLocalRing Filter
open scoped Classical Topology

variable {ι K : Type} [NormedField K] [IsUltrametricDist K]
variable {R : Type} [CommRing R] [Algebra ℚ R] [Fintype ι]
    {D : ι → Derivation ℚ R R} {p : R →+* K} {c : disc K}
variable {Q : Ideal R} {b : ι → R} {h : R} {u : R →+* discSeries ι K}
    {L : Type} [Field L] {ψ : discSeries ι K →+* L}
variable {κ : Type} [Fintype κ] {l r : κ → ι} {W : ValuationSubring L}
    {P : Ideal R} {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

def accessible (Q P : Ideal R) (h : R) :=
  ∀ (S : Finset R), (∀ s ∈ S, s ∈ P) → ∀ m : ℕ,
    ∃ (K : Type) (_ : NormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (p : R →+* K) (c : disc K), Q ≤ RingHom.ker p ∧ p h ≠ 0 ∧
        (∀ x, p x ∈ disc K) ∧ (∀ x, x ∉ P → ‖p x‖ = 1) ∧ c ≠ 0 ∧ ‖c‖ < 1 ∧
          ∀ s ∈ S, ‖p s‖ ≤ ‖c‖^m

omit [Algebra ℚ R] [Fintype κ] in
lemma discMap_C (a : R →+* disc K) (hs : ‖c‖ < 1) (d : R) :
    discMap a hs (ι := ι) (C d) = constDisc ι (a d) := by
  apply Subtype.ext
  change rescale _ (MvPowerSeries.map a (C d)) = _
  rw [map_C]
  apply MvPowerSeries.ext; intro n
  rw [scale_coeff]
  change _ = coeff n (MvPowerSeries.C (a d) : MvPowerSeries ι (disc K))
  by_cases hn : n = 0 <;> simp [hn,coeff_C]

variable [CharZero K] {hd : Commutes D}

omit [Fintype κ] in
lemma discMap_relations (hu : onDisc hd p c u) (hp : ∀ a, p a ∈ disc K)
    (hs : ‖c‖ < 1) (hl : Q ≤ RingHom.ker (ψ.comp u))
    {B : MvPowerSeries ι R} (hB : B ∈ symbolicIdeal D Q) :
    ψ (discMap (p.codRestrict (disc K).toSubring hp) hs B) = 0 := by
  let e := discMap (ι := ι) (p.codRestrict (disc K).toSubring hp) hs
  have he : symbolicIdeal D Q ≤ RingHom.ker (ψ.comp e) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    change ψ (e (universalTaylor D f)) = 0
    rw [show e _ = _ from hu.evaluate hp hs f]
    exact hl hf
  exact he hB

omit [Fintype κ] in
lemma discMap_control (hu : onDisc hd p c u) (hp : ∀ a, p a ∈ disc K)
    (hc : c ≠ 0) (hs : ‖c‖ < 1) (hl : Q ≤ RingHom.ker (ψ.comp u))
    (hv : ∀ f, ψ f ∈ W) {d f : R} {B : MvPowerSeries ι R}
    (hB : B ∈ symbolicIdeal D Q) (hd' : ‖p d‖ = 1) (m : ℕ)
    (he : ∀ n : ι →₀ ℕ, n.degree < m → ‖p (coeff n (C d * universalTaylor D f - B))‖ ≤ ‖c‖^m) :
    W.valuation (ψ (u f)) ≤ W.valuation (ψ (constDisc ι c))^m := by
  let a := p.codRestrict (disc K).toSubring hp
  obtain ⟨g,hg⟩ := discMap_dvd a hs hc (C d * universalTaylor D f - B) m he
  have hh := congrArg ψ hg
  rw [map_sub,map_mul,discMap_C,show discMap a hs (universalTaylor D f) = u f from
    hu.evaluate hp hs f,map_sub,map_mul,discMap_relations hu hp hs hl hB,sub_zero,
    map_mul,map_pow] at hh
  have hm := congrArg W.valuation hh
  rw [map_mul,unit_constant hv (a := a d) hd',one_mul,map_mul,map_pow] at hm
  rw [hm]
  exact mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff _).mpr (hv _))

variable {F : Type} [Field F] [CharZero F] {v : R →+* F}

theorem finite_bracket (hi : isotropic D l r Q) (hn : normalSystem D Q b h)
    (hd : Commutes D) (hf : Slice.Fractions v) (ha : accessible Q (RingHom.ker v) h)
    {f : R} (hG : Slice.taylor hd v f ∈ Q.map (Slice.taylor hd v)) (m : ℕ) :
    ∃ (Δ : Type) (_ : LinearOrderedCommGroupWithZero Δ) (w : Valuation R Δ) (t : Δ),
      bracketRadius D l r Q (RingHom.ker v) w t ∧ w f ≤ t^m := by
  obtain ⟨d,B,hd',hB,he⟩ := clear_taylor hd hf hG m
  let G := C d * universalTaylor D f - B
  let Z := (Finsupp.finite_of_degree_lt (σ := ι) m).toFinset
  let z (a : ι →₀ ℕ) := coeff a G
  have hh (s) (hs : s ∈ Z.image z) : s ∈ RingHom.ker v := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    exact he i (by simpa [Z] using hi)
  obtain ⟨K,hK,hU,hC,p,c,hl,hp',hp,hp'',hc,hs,hsm⟩ := ha _ hh m
  have : CharZero K := (RingHom.charZero_iff (p.comp (algebraMap ℚ R)).injective).mp inferInstance
  obtain ⟨u,hu⟩ := disc_taylor hd hp hs
  obtain ⟨L,hL,hA,hL',ψ,hψ,hψ',hn',ht⟩ := disc_kernel hu hp hn hl hp'
  let a := (p.codRestrict (disc K).toSubring hp).comp (algebraMap ℚ R)
  obtain ⟨W,hW,hs',hb⟩ := disc_smoothing a ψ hc hs
  let w := Valuation.comap (ψ.comp u) W.valuation
  let t := W.valuation (ψ (constDisc ι c))
  refine ⟨_,_,w,t,⟨W.valuation.pos_iff.mpr (mt (hn' c) hc),hs' c hs,
    fun x => (W.valuation_le_one_iff _).mpr (hW _),
    fun x hx => external_unit hu hp hc hW (hs' c hs) (hp'' x hx),?_,?_⟩,?_⟩
  · intro x hx
    rw [Valuation.mem_supp_iff,Valuation.comap_apply,RingHom.mem_ker.mp (hψ hx),map_zero]
  · intro x y
    simpa only [w,t,Valuation.comap_apply,RingHom.comp_apply,map_mul] using bracket_bound hi hn ht hψ' hu hb hψ hW x y
  apply discMap_control hu hp hc hs hψ hW hB (hp'' d hd')
  intro i hi
  exact hsm _ (Finset.mem_image_of_mem z (show i ∈ Z by simpa [Z] using hi))

end Gromov.CurvedNonlinear.Characteristic.Simple
end
