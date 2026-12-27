module

public import Gromov.CurvedNonlinear.Remaining.ConormalSupport
public import Gromov.CurvedNonlinear.Remaining.ElevenAmbient

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

abbrev coeffRing (n : ℕ) (K : Type) [Field K] := Slice.Plane n K

abbrev symbols (n : ℕ) (K : Type) [Field K] := SymbS n (coeffRing n K)

abbrev expand (p : Pol n q →+* K) := Slice.pull p 0 0

abbrev transfer (p : Pol n q →+* K) : Symb n q →+* symbols n K :=
  MvPolynomial.map (expand p)

def shift (i : Fin n) : Derivation ℚ (coeffRing n K) (coeffRing n K) :=
  (MvPowerSeries.pderiv (some i)).restrictScalars ℚ

lemma shift_expand (i : Fin n) (a : Pol n q) :
    shift i (expand p a) = expand p (horizontal q i a) :=
  Slice.base_some commute 0 a i

lemma transfer_dx (i : Fin n) (f : Symb n q) :
    transfer p (dx (horizontal q i) f) = dx (shift i) (transfer p f) := by
  ext d
  simp only [transfer,coeff_map,dx_coeff,shift_expand]

lemma transfer_bracket (f g : Symb n q) :
    transfer p (poisson (horizontal q) f g) =
      (starDataS shift).bracket (transfer p f) (transfer p g) := by
  rw [starDataS_bracket]
  simp only [poisson,map_sum,map_sub,map_mul,transfer_dx]
  simp only [transfer,pderiv_map]

lemma no_test_bound (P : Ideal (Pol n q)) (ht : ¬Ambient.Tests P) : Bounded P := by
  by_contra h
  exact ht (Conditions.tests (many h _))

lemma position_cases (hb : Bounded (RingHom.ker p)) {L : Type} [Field L]
    (w : coeffRing n K →+* L) :
    RingHom.ker (w.comp (expand p)) = RingHom.ker p ∨ ¬Ambient.Tests (RingHom.ker (w.comp (expand p))) := by
  have : CharZero L :=
    (RingHom.charZero_iff (w.comp (MvPowerSeries.C : K →+* coeffRing n K)).injective).mp inferInstance
  by_cases hx : ∃ i, w (MvPowerSeries.X (some i)) ≠ 0
  · exact Or.inr (Slice.Freedom.no_tests (Slice.freedom (ξ := 0) (η := 0) hb hx))
  push Not at hx
  have he : RingHom.ker (w.comp (expand p)) = RingHom.ker p := by
    ext a
    rw [RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply,expand,Slice.pull,
      Slice.central commute 0 hx]
    exact map_eq_zero_iff (w.comp (MvPowerSeries.C : K →+* coeffRing n K))
      (RingHom.injective _)
  exact Or.inl he

lemma position_bound (hb : Bounded (RingHom.ker p)) {L : Type} [Field L]
    (w : coeffRing n K →+* L) : Bounded (RingHom.ker (w.comp (expand p))) := by
  rcases position_cases hb w with he|ht
  · rwa [he]
  exact no_test_bound _ ht

lemma base_bound (ht : ¬Ambient.Tests (RingHom.ker p)) {J : Ideal (symbols n K)}
    (hj : J.IsPrime) :
    Bounded (baseIdeal (J.comap (transfer p))) ∧ baseIdeal (J.comap (transfer p)) ≤ RingHom.ker p := by
  constructor
  · obtain ⟨L,hL,π,hπ,_⟩ := fraction_at J hj
    let w := π.comp (C : coeffRing n K →+* symbols n K)
    have he : baseIdeal (J.comap (transfer p)) = RingHom.ker (w.comp (expand p)) := by
      ext a
      rw [baseIdeal,Ideal.mem_comap,Ideal.mem_comap,transfer,map_C,← hπ]
      rfl
    rw [he]
    exact position_bound (no_test_bound _ ht) w
  intro a ha
  rw [baseIdeal,Ideal.mem_comap,Ideal.mem_comap,transfer,map_C] at ha
  by_contra hn
  have hv : IsUnit (expand p a) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,expand,Slice.pull,Slice.base_const]
    exact isUnit_iff_ne_zero.mpr hn
  exact hj.ne_top (J.eq_top_of_isUnit_mem ha (hv.map C))

theorem supported_zero (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) {J : Ideal (symbols n K)} (hj : J.IsPrime)
    (hm : Contains (J.comap (transfer p)))
    (hi : ∀ F ∈ J, ∀ G ∈ J, (starDataS shift).bracket F G ∈ J) (i : Fin n) : X i ∈ J := by
  obtain ⟨hb,hl⟩ := base_bound ht hj
  have hr := restricts_of hn hq hu (RingHom.ker_isPrime p) ht hm hl
  have hv : Coisotropic.Involutive (J.comap (transfer p)) := by
    intro f hf g hg
    rw [Ideal.mem_comap,transfer_bracket]
    exact hi _ hf _ hg
  by_contra he
  apply unbounded hq hu (hj.comap _) hv hm _ hr hb
  exact ⟨i,by rw [Ideal.mem_comap,transfer,map_X]; exact he⟩

theorem finite_type (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (ht : ¬Ambient.Tests (RingHom.ker p))
    {M : Type*} [AddCommGroup M] [Module (symbols n K) M] [Module.Finite (symbols n K) M]
    (D : FirstOrderDeform (starDataS (S := coeffRing n K) (n := n) shift) M)
    (hm : Contains ((Module.annihilator (symbols n K) M).comap (transfer p))) (i : Fin n) :
    ∃ d : ℕ, (X i : symbols n K) ^ d ∈ Module.annihilator (symbols n K) M := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  change X i ∈ (Module.annihilator (symbols n K) M).radical
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  rintro J ⟨hl,hj⟩
  let : J.IsPrime := hj
  obtain ⟨L,hL,hLJ⟩ := Ideal.exists_minimalPrimes_le hl
  apply hLJ
  exact supported_zero hn hq hu ht hL.1.1 (fun c d hc => hL.1.2 (hm c d hc))
    (noetherian_gabber _ D hL) i

end Gromov.CurvedNonlinear.Characteristic
end
