module

public import Gromov.CurvedNonlinear.Tools.ComponentLoss
public import Gromov.CurvedNonlinear.Tools.FiniteTable

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}

open Gromov.Differential.Specialization

theorem finite_family (ι : Type) [Finite ι] (K : ι → Type) [∀ i, Field (K i)]
    [∀ i, CharZero (K i)] (p : ∀ i, Pol n q →+* K i) :
    ∃ U : Submodule (Symb n q) (Vec n q), U.FG ∧ U ≤ Graded.leading n q ∧
      ∀ i, image (transfer (p i)) U = mapped (p i) := by
  have hf (i : ι) : (mapped (p i)).FG := by
    have : IsNoetherianRing (coeffRing n (K i)) := MvPowerSeries.isNoetherianRing _
    have : IsNoetherianRing (symbols n (K i)) := MvPolynomial.isNoetherianRing
    exact IsNoetherian.noetherian _
  choose V hV hL he using fun i => finite_image (σ := transfer (p i))
    (U := Graded.leading n q) (hf i)
  exact ⟨⨆ i, V i,Submodule.fg_iSup V hV,iSup_le hL,
    fun i => larger_image (le_iSup V i) (iSup_le hL) (he i)⟩

theorem joint_gap (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) (hi : I n q ≤ P)
    (ι : Type) [Finite ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, CharZero (K i)]
    (p : ∀ i, Pol n q →+* K i) :
    (directions P).Nonempty ∧
    ∃ U : Submodule (Symb n q) (Vec n q), U.FG ∧ U ≤ Graded.leading n q ∧
      (∀ i, image (transfer (p i)) U = mapped (p i)) ∧
      ∀ V : Submodule (Symb n q) (Vec n q), V.FG → U ≤ V → V ≤ Graded.leading n q →
        ∃ c ∈ I n q, ∀ J ∈ directions P, ∀ hj : J.IsPrime, ∃ s,
          (C c : Symb n q) • Graded.basic q s ∉ sat V hj ∧
          ∀ i, transfer (p i) ∘ ((C c : Symb n q) • Graded.basic q s) ∈ image (transfer (p i)) V := by
  obtain ⟨L,hL,r,ξ,he,hξ,ha⟩ := supported hn hq hp hi ht
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hξ
  have hh : RingHom.ker (eval₂Hom r ξ) ∈ directions P :=
    ⟨RingHom.ker_isPrime _,fun _ hf => ha _ hf,(projection (p := r) (ξ := ξ) rfl).symm.trans he,
      j,by rw [RingHom.mem_ker,eval₂Hom_X']; exact hj⟩
  obtain ⟨U,hu,hl,he⟩ := finite_family ι K p
  refine ⟨⟨_,hh⟩,U,hu,hl,he,fun V hf hle hv => ?_⟩
  obtain ⟨c,hc,hw⟩ := no_finite_list hn hq hp ht V hf hv
  refine ⟨c,hc,fun J hJ hj => ?_⟩
  obtain ⟨s,hs,hh⟩ := hw J hJ hj
  refine ⟨s,hh,fun i => ?_⟩
  rw [larger_image hle hv (show image (transfer (p i)) U =
    image (transfer (p i)) (Graded.leading n q) from he i)]
  exact Submodule.subset_span ⟨_,hs,rfl⟩

def blocked (P : Ideal (Pol n q)) :=
  ∀ (K : Type) [Field K] [CharZero K] (p : Pol n q →+* K), RingHom.ker p = P →
    ∃ t D, ∀ T, t ⊆ T → ∀ d ≥ D, ¬liftable p 0 T d

theorem blocked_iff (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) : blocked P ↔ I n q ≤ P := by
  constructor
  · intro hb
    obtain ⟨K,hK,p,rfl,_⟩ := fraction_at P hp
    have : CharZero K := (RingHom.charZero_iff
      (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
    obtain ⟨t,D,he⟩ := hb K p rfl
    by_contra hi
    obtain ⟨T,hT,d,hd,hh⟩ := (cofinal_criterion hn hq ht).mpr hi t D
    exact he T hT d hd hh
  intro hi K hK h0 p he
  subst P
  obtain ⟨t,D,hh⟩ := detects p 0
  exact ⟨t,D,fun T hT d hd h => (finite_dual p _ T d).mp h
    ((hh T hT d hd).mpr ((rank_at_zero hn hq ht).mpr hi))⟩

theorem blocked_twelve (h : ¬Case42 12 79) :
    (blocked (Dilation.zeroPrime 12 79) ∧ StationaryAt 12 79 2) ∨
    (flatMap 12 79 = 0 ∧ ∃ P : Ideal (Pol 12 79), MovingLoss P ∧ blocked P ∧
      ∀ Q ∈ (I 12 79).minimalPrimes, Q ≤ P → jump P Q 2 1 ∨ jump P Q 3 1 ∨ jump P Q 3 2) := by
  have hn : 0 < 12 := by decide
  have hq : slots 12 < 79 := by decide
  rcases twelve h with ⟨he,hs⟩|⟨he,P,hP,hj⟩
  · have hp : (Dilation.zeroPrime 12 79).IsPrime := RingHom.ker_isPrime Dilation.project
    have ht : ¬Ambient.Tests (Dilation.zeroPrime 12 79) := by
      rintro ⟨a,t,ha,_⟩
      exact (ha 0).2.2.1 (Dilation.zero_mobile _ _ _ _ (ha 0).1 _ (ha 0).2.1)
    exact .inl ⟨(blocked_iff hn hq hp ht).mpr ((map_criterion hn hq hp ht).mpr he),hs⟩
  obtain ⟨hp,hi,ht⟩ := hP.1.1
  exact .inr ⟨he,P,hP,(blocked_iff hn hq hp ht).mpr hi,hj⟩

theorem blocked_general (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    ∃ P : Ideal (Pol n q), P.IsPrime ∧ ¬Ambient.Tests P ∧
      Slice.Tangential (horizontal q) P ∧ blocked P := by
  obtain ⟨P,hm,_,hh,_⟩ := minimal_failure hn hq h
  obtain ⟨hp,hi,ht⟩ := hm.1
  exact ⟨P,hp,ht,hh,(blocked_iff hn hq hp ht).mpr hi⟩

end Gromov.CurvedNonlinear.Characteristic
end
