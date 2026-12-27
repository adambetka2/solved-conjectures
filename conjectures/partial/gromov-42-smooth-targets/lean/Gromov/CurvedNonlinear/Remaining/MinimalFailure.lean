module

public import Gromov.CurvedNonlinear.Remaining.CorrectionMap

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

variable {P Q : Ideal (Pol n q)}

def bad (P : Ideal (Pol n q)) := P.IsPrime ∧ I n q ≤ P ∧ ¬Ambient.Tests P

theorem minimal_below (h : bad P) : ∃ Q ≤ P, Minimal bad Q := by
  apply zorn_ge_nonempty₀ {J | bad J} _ P h
  intro c hc hch y hy
  have hn : c.Nonempty := ⟨y,hy⟩
  have hp := Ideal.sInf_isPrime_of_isChain hn hch.symm (fun J hJ => (hc hJ).1)
  refine ⟨sInf c,⟨hp,le_sInf (fun _ hJ => (hc hJ).2.1),?_⟩,fun _ => sInf_le⟩
  rintro ⟨f,t,hf,ht⟩
  have hi (i) : ∃ J : ↥c, Ambient.diff (t i) (f i) ∉ J.val := by
    by_contra! hh
    exact (hf i).2.2.1 (Ideal.mem_sInf.mpr fun J hJ => hh ⟨J,hJ⟩)
  choose J hJ using hi
  have : Nonempty ↥c := ⟨⟨y,hy⟩⟩
  obtain ⟨L,hL⟩ := hch.directedOn.directed_val.finite_le J
  apply (hc L.property).2.2
  exact ⟨f,t,fun i => ⟨(hf i).1,sInf_le L.property (hf i).2.1,
    fun he => hJ i (hL i he),by simp⟩,fun i j h => sInf_le L.property (ht i j h)⟩

variable {ξ : Fin n → K} {η : Fin n → ℚ}

theorem same_position (h : Minimal bad (RingHom.ker p)) {L : Type} [Field L] [CharZero L]
    {π : coeffRing n K →+* L}
    (hi : I n q ≤ RingHom.ker (Slice.position π p ξ η)) :
    RingHom.ker (Slice.position π p ξ η) = RingHom.ker p := by
  have hl : RingHom.ker (Slice.position π p ξ η) ≤ RingHom.ker p := by
    intro f hf
    have hh := Slice.centered (RingHom.ker_isPrime π)
      (show Slice.pull p ξ η f ∈ RingHom.ker π from hf)
    rwa [Slice.pull,Slice.base_const,← RingHom.mem_ker] at hh
  by_cases hx : ∃ i, π (MvPowerSeries.X (some i)) ≠ 0
  · exact le_antisymm hl (h.2 ⟨RingHom.ker_isPrime _,hi,Slice.Freedom.no_tests
      (Slice.freedom (ξ := ξ) (η := η) (no_test_bound _ h.1.2.2) hx)⟩ hl)
  push Not at hx
  refine le_antisymm hl ?_
  intro f hf
  change π (Slice.base commute p ξ η f) = 0
  rw [Slice.central commute η hx,RingHom.mem_ker.mp hf,map_zero,map_zero]

theorem same_radical (h : Minimal bad (RingHom.ker p)) (ξ : Fin n → K) (η : Fin n → ℚ) :
    ((I n q).map (Slice.pull p ξ η)).radical =
      ((RingHom.ker p).map (Slice.pull p ξ η)).radical := by
  refine le_antisymm (Ideal.radical_mono (Ideal.map_mono h.1.2.1)) ?_
  refine (Ideal.radical_mono ?_).trans (Ideal.radical_idem _).le
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro J ⟨hi,hj⟩
  obtain ⟨L,hL,π,hπ,_⟩ := fraction_at J hj
  have : CharZero L :=
    (RingHom.charZero_iff (π.comp (MvPowerSeries.C : K →+* coeffRing n K)).injective).mp inferInstance
  rw [← hπ,Ideal.map_le_iff_le_comap] at hi ⊢
  exact (same_position (ξ := ξ) (η := η) (π := π) h hi).ge

open MvPowerSeries

def motionVar (i : Fin n) : coeffRing n K := MvPowerSeries.X (some i)

lemma decompose {a : Pol n q} (ha : p a = 0) :
    ∃ b : Fin n → coeffRing n K, (∑ i, b i * motionVar i) = Slice.pull p ξ η a ∧
      ∀ i, constantCoeff (b i) = p (horizontal q i a) := by
  have ht : Slice.pull p ξ η a ∈ Ideal.span (Set.range motionVar) := by
    apply Slice.coordinates
    intro m hm
    have hn : m ≠ 0 := by
      intro he
      apply hm
      rw [he,coeff_zero_eq_constantCoeff_apply,Slice.pull,Slice.base_const,ha]
    obtain ⟨j,hj⟩ := DFunLike.ne_iff.mp hn
    have hv : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hj
    cases j with
    | some i => exact ⟨some i,hv,Ideal.subset_span (Set.mem_range_self i)⟩
    | none =>
      apply (hm _).elim
      have hh : Slice.unit none ≤ m := Finsupp.single_le_iff.mpr hv
      conv_lhs => rw [← tsub_add_cancel_of_le hh]
      rw [← map_zero (MvPowerSeries.coeff (m - Slice.unit none + Slice.unit none) :
        coeffRing n K →ₗ[K] K)]
      apply Slice.next_coeff none
      rw [Slice.pull,Slice.base_none,map_zero,map_zero,map_zero]
  obtain ⟨b,hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
  refine ⟨b,hb,fun i => ?_⟩
  have h := congrArg (fun F : coeffRing n K => constantCoeff (MvPowerSeries.pderiv (some i) F)) hb
  simp only [map_sum,motionVar,Derivation.leibniz,smul_eq_mul,map_add,map_mul,
    MvPowerSeries.constantCoeff_X,zero_mul,add_zero,Slice.pull,Slice.base_some,Slice.base_const,
    MvPowerSeries.pderiv_X] at h
  simpa [Pi.single_apply,apply_ite] using h

lemma coordinate_of_no_tangent (hp : P.IsPrime)
    (h : ¬Slice.Tangential (horizontal q) P) (i : Fin n) :
    ∃ a ∈ P, horizontal q i a ∉ P ∧ ∀ j, j ≠ i → horizontal q j a ∈ P := by
  obtain ⟨L,hL,r,rfl,hr⟩ := fraction_at P hp
  have he : Slice.rows r (horizontal q) = ⊤ := by
    by_contra hn
    exact h (Slice.tangible r hr hn)
  have hv : Pi.single i (1 : L) ∈ Slice.rows r (horizontal q) := by rw [he]; exact Submodule.mem_top
  obtain ⟨a,t,ha,ht,hd⟩ := Slice.realize r hr hv
  refine ⟨a,ha,?_,fun j hj => ?_⟩
  · rw [RingHom.mem_ker,hd,Pi.single_eq_same,mul_one]; exact ht
  rw [RingHom.mem_ker,hd,Pi.single_eq_of_ne hj,mul_zero]

theorem tangent_of_motion {L : Type} [Field L] (π : coeffRing n K →+* L)
    (hx : ∃ i, π (motionVar i) ≠ 0)
    (hl : RingHom.ker p ≤ RingHom.ker (Slice.position π p ξ η)) :
    Slice.Tangential (horizontal q) (RingHom.ker p) := by
  let m : Ideal (coeffRing n K) := RingHom.ker constantCoeff
  have hm : m.IsPrime := RingHom.ker_isPrime _
  let J := RingHom.ker π
  let B : Ideal (coeffRing n K) := Ideal.span (Set.range motionVar)
  have hB (i : Fin n) : motionVar i ∈ B := Ideal.subset_span (Set.mem_range_self i)
  by_contra ht
  have hcut : B ≤ sat (J ⊔ m • B) hm := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,ha,hi,ho⟩ := coordinate_of_no_tangent (RingHom.ker_isPrime p) ht i
    obtain ⟨b,hb,hc⟩ := decompose (ξ := ξ) (η := η) (p := p) ha
    refine ⟨b i,?_,?_⟩
    · change constantCoeff (b i) ≠ 0
      rwa [hc]
    have hsum : ∑ j, b j * motionVar j ∈ J := by rw [hb]; exact hl ha
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
    refine ((J ⊔ m • B).add_mem_iff_left ?_).mp (Submodule.mem_sup_left hsum)
    apply Submodule.mem_sup_right
    apply Submodule.sum_mem
    intro j hj
    have hh : b j ∈ m := by
      change constantCoeff (b j) = 0
      rw [hc]
      exact ho j (Finset.mem_erase.mp hj).1
    exact Submodule.smul_mem_smul hh (hB j)
  have hf : B.FG := Submodule.fg_span (Set.finite_range _)
  have hh : B ≤ sat J hm := Local.eliminate hm hf le_rfl (le_sup_right.trans (le_sat _ hm)) hcut
  obtain ⟨i,hi⟩ := hx
  obtain ⟨a,ha,he⟩ := hh (hB i)
  have hu : IsUnit a := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ha)
  exact (mul_ne_zero (hu.map π).ne_zero hi) ((map_mul π _ _).symm.trans he)

theorem minimal_tangent (hn : 0 < n) (hq : slots n < q) (h : Minimal bad P) :
    Slice.Tangential (horizontal q) P := by
  obtain ⟨hp,hi,ht⟩ := h.1
  obtain ⟨Q,hQ,hl⟩ := Ideal.exists_minimalPrimes_le hi
  by_cases hs : Stable (horizontal q) Q
  · obtain ⟨T,hT,hI,hle,hst,hm⟩ :=
      free_prime hn hp (no_test_bound _ ht) ⟨Q,hQ,hl,hs⟩
    have hh : ¬Ambient.Tests T := by
      rintro ⟨f,t,hf,_⟩
      exact (hf 0).2.2.1 (hm _ _ (hf 0).1 _ (hf 0).2.1)
    have he := le_antisymm hle (h.2 ⟨hT,hI,hh⟩ hle)
    subst T
    let i : Fin n := ⟨0,hn⟩
    refine ⟨Pi.single i 1,i,by rw [Pi.single_eq_same]; exact hp.one_notMem,fun f hf => ?_⟩
    simpa [Pi.single_apply,ite_mul] using hst i f hf
  unfold Stable at hs
  push Not at hs
  obtain ⟨i,f,hf,hi'⟩ := hs
  have hd := specialize hp hQ.1.1 hl hf hi'
  obtain ⟨K,hK,_,p,ξ,η,L,hL,_,π,rfl,hx,_,hv⟩ :=
    Slice.pierce commute hQ.1.1 hd (Slice.proper hn hq (Extension.size hn hq) ht hQ)
  have hc : Slice.cone (horizontal q) Q ≤
      RingHom.ker (eval₂Hom (Slice.position π p ξ η) (Slice.moved π ξ η)) := fun F hF => hv F hF
  have he := same_position (ξ := ξ) (η := η) (π := π) h (hQ.1.2.trans (under Q hc))
  exact tangent_of_motion π hx he.ge

theorem minimal_failure (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    ∃ P : Ideal (Pol n q), Minimal bad P ∧ Obstruction P ∧
      Slice.Tangential (horizontal q) P ∧ ∃ hp : P.IsPrime, obstructionMap hp ≠ 0 := by
  obtain ⟨_,_,P,hp,hi,ht,_⟩ := necessary hn hq h
  obtain ⟨Q,_,hm⟩ := minimal_below (P := P) ⟨hp,hi,ht⟩
  obtain ⟨hQ,hI,ht'⟩ := hm.1
  have hsym := supported hn hq hQ hI ht'
  exact ⟨Q,hm,⟨hQ,ht',(polynomial_criterion hn hq hQ ht').mp hI,taylor_loss hn hq ht' hsym,
    escape_orders hn hq hQ ht'⟩,minimal_tangent hn hq hm,hQ,(map_criterion hn hq hQ ht').mp hI⟩

theorem tangent_suffices (h : ∀ n q, HigherNullity n q → ∀ P : Ideal (Pol n q),
    ∀ hp : P.IsPrime, ¬Ambient.Tests P → Slice.Tangential (horizontal q) P →
      obstructionMap hp = 0) : Conjecture42 := by
  apply conjecture42_iff_higher_nullity.mpr
  intro n q hq
  by_contra he
  have hn : 0 < n := by have := hq.2; omega
  obtain ⟨P,hm,_,ht,hp,hh⟩ := minimal_failure hn hq.1 he
  exact hh (h n q hq P hp hm.1.2.2 ht)

theorem twelve_tangent (h : ¬Case42 12 79) :
    ∃ P : Ideal (Pol 12 79), Minimal bad P ∧ Obstruction P ∧
      Slice.Tangential (horizontal 79) P ∧ ∃ hp : P.IsPrime, obstructionMap hp ≠ 0 :=
  minimal_failure (by decide) (by decide) h

end Gromov.CurvedNonlinear.Characteristic
end
