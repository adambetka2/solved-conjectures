module

public import Gromov.CurvedNonlinear.Tools.BracketPosition
public import Gromov.CurvedNonlinear.Tools.FormalSolution
public import Gromov.CurvedNonlinear.Tools.PhaseTaylor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Coisotropic
open scoped Classical

variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {P Q : Ideal (Pol n q)} {J G : Ideal (Symb n q)}

theorem position_no_tests (ht : ¬Ambient.Tests (RingHom.ker p)) (π : Slice.Plane n K →+* L) :
    ¬Ambient.Tests (RingHom.ker (Slice.position π p 0 0)) := by
  by_cases hx : ∃ i, π (MvPowerSeries.X (some i)) ≠ 0
  · exact Slice.Freedom.no_tests (Slice.freedom (ξ := 0) (η := 0) (no_test_bound _ ht) hx)
  push Not at hx
  have he : RingHom.ker (Slice.position π p 0 0) = RingHom.ker p := by
    ext x
    change π (Slice.base commute p 0 0 x) = 0 ↔ p x = 0
    rw [Slice.central commute 0 hx]
    exact map_eq_zero_iff (π.comp MvPowerSeries.C) (π.comp MvPowerSeries.C).injective
  rwa [he]

lemma maximal_projection {p : Symb n q →+* K}
    (ht : ¬Ambient.Tests (baseIdeal (RingHom.ker p)))
    (hf : Slice.Fractions p)
    (hm : maximalBracket (phaseD (horizontal q)) Sum.inr Sum.inl J (RingHom.ker p)) :
    ¬Ambient.Tests (baseIdeal J) := by
  let : DecidableEq (Fin n ⊕ Fin n) := Classical.typeDecidableEq _
  obtain ⟨L,hL,π,hπ⟩ := bracket_point (phase_commute commute) hm hf
  let r := π.comp (horizontalPart (Fin n) K)
  have : CharZero L := (RingHom.charZero_iff (r.comp MvPowerSeries.C).injective).mp inferInstance
  let v : Pol n q →+* K := p.comp MvPolynomial.C
  suffices hh : baseIdeal J = RingHom.ker (Slice.position r v 0 0) by
    rw [hh]
    exact position_no_tests (p := v) ht r
  rw [← hπ]
  ext f
  change π (Slice.taylor (phase_commute commute) p (MvPolynomial.C f)) = 0 ↔ _
  rw [phase_base];rfl

theorem phase_exclusion (hn : 0 < n) (hq : slots n < q)
    (hG : G.IsPrime) (ht : ¬Ambient.Tests (baseIdeal G)) (hz : nonzero G)
    (hj : J.IsPrime) (hi : Involutive J) (hm : Contains J) (hl : J ≤ G) : False := by
  obtain ⟨K,hK,p,rfl,hf⟩ := fraction_at G hG
  have : CharZero K := (RingHom.charZero_iff (p.comp (algebraMap ℚ _)).injective).mp inferInstance
  have he : isotropic (phaseD (horizontal q)) Sum.inr Sum.inl J := hi
  obtain ⟨Z,hZ,hz'⟩ := larger_bracket hj he hl
  have hm' : Contains Z := fun c d hc => hZ (hm c d hc)
  have hh := maximal_projection ht hf hz'
  have hu := Extension.size hn hq
  obtain ⟨i,hi⟩ := hz
  have hnon : nonzero Z := ⟨i,fun h => hi (hz'.2.2.1 h)⟩
  have hpr : (baseIdeal Z).IsPrime := Ideal.comap_isPrime _ _ (H := hz'.1)
  exact unbounded hq hu hz'.1 hz'.2.1 hm' hnon
    (restricts_of hn hq hu hpr hh hm' le_rfl) (no_test_bound _ hh)

open MvPolynomial

omit [CharZero K] in
lemma nonzero_point {ξ : Fin n → K} (hz : ξ ≠ 0) :
    nonzero (RingHom.ker (eval₂Hom p ξ)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact ⟨i,by rw [RingHom.mem_ker,eval₂Hom_X'];exact hi⟩

omit [CharZero K] in
theorem no_phase_over (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) {ξ : Fin n → K} (hz : ξ ≠ 0)
    (hj : J.IsPrime) (hi : Involutive J) (hm : Contains J) (hl : J ≤ RingHom.ker (eval₂Hom p ξ)) :
    False := phase_exclusion hn hq (RingHom.ker_isPrime (eval₂Hom p ξ)) (by
      rw [← Degeneration.projection (p := p) (ξ := ξ) rfl];exact ht)
      (nonzero_point hz) hj hi hm hl

theorem system_stable_below (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P)
    {W : Submodule (Pol n q) (Row n q)}
    (hw : System (horizontal q) (Ambient.next q) W) (heq : equations row ≤ W)
    (hQ : Q ∈ (scalars W).minimalPrimes) (hl : Q ≤ P) : Stable (horizontal q) Q := by
  intro i f hf
  by_contra he
  obtain ⟨K,hK,p,ξ,rfl,hz,_,hv⟩ := Conormal.specialize hp hQ.1.1 hl hf he
  let J := Slice.cone (horizontal q) Q
  have hi : Involutive J := fun _ h _ g => Vanishes.bracket h g hQ.1.1 commute
  have hw' : Stack.Equations (horizontal q) (Ambient.next q) W U H Sym2.mk (valueRow q) :=
    ⟨hw,fun k => heq (system.row k)⟩
  have hm : Contains J := fun _ _ h => minor_vanishes hw' hQ _ _ h
  exact no_phase_over hn hq ht hz (Slice.prime _ hQ.1.1) hi hm (fun F hF => hv F hF)

theorem minimal_stable_below (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P)
    (hQ : Q ∈ (I n q).minimalPrimes) (hl : Q ≤ P) : Stable (horizontal q) Q :=
  system_stable_below hn hq hp ht system.toSystem le_rfl hQ hl

open IsLocalRing in
omit [CharZero K] in
theorem no_cone_below (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P)
    (hj : J.IsPrime) (hi : Involutive J) (hm : Contains J) (hl : RingHom.ker p ≤ P)
    {ξ : Fin n → K} (hz : ξ ≠ 0) (hc : ∀ t : K, J ≤ RingHom.ker (eval₂Hom p (t • ξ))) :
    False := by
  obtain ⟨V,ρ,hρ,hr⟩ := dominate hp hl p rfl
  obtain ⟨z,t,i,hi',he⟩ := Conormal.normalize V ξ (Function.ne_iff.mp hz)
  let r := residue V
  have hnz : (fun j => r (z j)) ≠ 0 := by
    intro h
    have hh := congrFun h i
    rw [hi',map_one,Pi.zero_apply] at hh
    exact one_ne_zero hh
  rw [← hr] at ht
  apply no_phase_over hn hq ht hnz hj hi hm
  intro F hF
  have hh : eval₂Hom ρ z F = 0 := by
    apply V.toSubring.subtype_injective
    rw [map_eval₂Hom,hρ,map_zero]
    exact (eval₂Hom_congr rfl (funext he : (fun j => V.toSubring.subtype (z j)) = t • ξ)
      rfl).trans (RingHom.mem_ker.mp (hc t hF))
  rw [RingHom.mem_ker,← map_eval₂Hom,hh,map_zero]

theorem obstruction_field (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P)
    (hQ : Q ∈ (I n q).minimalPrimes) (hl : Q ≤ P) :
    fieldSolution Q :=
  stable_field hQ (minimal_stable_below hn hq hp ht hQ hl)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
