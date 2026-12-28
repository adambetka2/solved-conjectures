module

public import Gromov.CurvedNonlinear.Tools.AccessibleCenter
public import Gromov.CurvedNonlinear.Tools.LimitValuation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Filter MvPowerSeries
open scoped Classical

variable {ι κ R F : Type} [Fintype ι] [Fintype κ] [CommRing R] [Algebra ℚ R]
    [Field F] [CharZero F] {p : R →+* F} {D : ι → Derivation ℚ R R}
    {Q P G : Ideal R} {l r : κ → ι} {b : ι → R} {h : R}

omit [Fintype ι] in
lemma limit_bracket {f : R}
    (hs : ∀ m : ℕ, ∃ (Δ : Type) (_ : LinearOrderedCommGroupWithZero Δ)
      (w : Valuation R Δ) (t : Δ), bracketRadius D l r Q P w t ∧ w f ≤ t^m) :
    ∃ Z : Ideal R, Z.IsPrime ∧ isotropic D l r Z ∧ Q ≤ Z ∧ Z ≤ P ∧ f ∈ Z := by
  choose Δ hΔ w t hw hf using hs
  let C (x : R) (k : ℕ) := ∀ᶠ i in (radiusFilter : Filter ℕ), w i x ≤ t i^k
  let Z : Ideal R :=
    { carrier := {x | ∀ k, C x k}
      zero_mem' := fun k => Eventually.of_forall fun i => by rw [map_zero];exact zero_le
      add_mem' := by
        intro a b ha hb k
        filter_upwards [ha k,hb k] with i hi hj
        exact ((w i).map_add _ _).trans (max_le hi hj)
      smul_mem' := by
        intro a b hb k
        filter_upwards [hb k] with i hi
        rw [smul_eq_mul,map_mul]
        exact (mul_le_of_le_one_left zero_le ((hw i).bounded _)).trans hi }
  have hz : (1:R) ∉ Z := by
    intro hh
    obtain ⟨i,hi⟩ := (show C 1 1 from hh 1).exists
    rw [map_one,pow_one] at hi
    exact (hw i).small.not_ge hi
  refine ⟨Z,⟨fun h => hz (by rw [h]; trivial),?_⟩,?_,?_,?_,?_⟩
  · intro x y he
    change (∀ k, C x k) ∨ ∀ k, C y k
    by_contra! h
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
    have hu (z k) (hk : ¬C z k) : ∀ᶠ i in (radiusFilter : Filter ℕ), t i^k < w i z :=
      ((Ultrafilter.eventually_or (f := radiusFilter)).mp
        (Eventually.of_forall fun i => le_or_gt (w i z) (t i^k))).resolve_left hk
    obtain ⟨i,hi,hx,hy⟩ := ((show C (x*y) (a+b) from he _).and
      ((hu x a ha).and (hu y b hb))).exists
    rw [map_mul,pow_add] at hi
    exact (mul_lt_mul'' hx hy zero_le zero_le).not_ge hi
  · intro x hx y hy k
    filter_upwards [hx (k+1),hy (k+1)] with i hi hj
    have he := ((hw i).bracket x y).trans (max_le hi hj)
    rw [pow_succ',mul_le_mul_iff_right₀ (hw i).positive] at he
    exact he
  · intro x hx k
    exact Eventually.of_forall fun i => by
      rw [((w i).mem_supp_iff x).mp ((hw i).kernel hx)]
      exact zero_le
  · intro x hx
    by_contra hn
    obtain ⟨i,hi⟩ := (show C x 1 from hx _).exists
    rw [(hw i).external x hn,pow_one] at hi
    exact (hw i).small.not_ge hi
  intro k
  filter_upwards [radius_tail k] with i hi
  exact (hf i).trans (pow_le_pow_of_le_one zero_le (hw i).small.le hi)

def maximalBracket (D : ι → Derivation ℚ R R) (l r : κ → ι) (Q G : Ideal R) :=
  Q.IsPrime ∧ isotropic D l r Q ∧ Q ≤ G ∧
  ∀ Z : Ideal R, Z.IsPrime → isotropic D l r Z → Q ≤ Z → Z ≤ G → Z ≤ Q

theorem no_accessible_loss (hm : maximalBracket D l r Q G)
    (hn : normalSystem D Q b h) (hd : Commutes D)
    (hf : Slice.Fractions p) (ha : accessible Q (RingHom.ker p) h) (hl : RingHom.ker p ≤ G)
    {f : R} (he : Slice.taylor hd p f ∈ Q.map (Slice.taylor hd p)) :
    f ∈ Q := by
  obtain ⟨Z,hZ,hi,hQ,hP,hf⟩ := limit_bracket (finite_bracket hm.2.1 hn hd hf ha he)
  exact hm.2.2.2 Z hZ hi hQ (hP.trans hl) hf

theorem accessible_position (hm : maximalBracket D l r Q G)
    (hn : normalSystem D Q b h) (hd : Commutes D)
    (hf : Slice.Fractions p) (ha : accessible Q (RingHom.ker p) h) (hl : RingHom.ker p ≤ G) :
    (Q.map (Slice.taylor hd p)).comap (Slice.taylor hd p) = Q := by
  exact le_antisymm (fun _ hx => no_accessible_loss hm hn hd hf ha hl hx)
    (fun _ hx => Ideal.mem_map_of_mem _ hx)

omit [Fintype ι] in
lemma larger_bracket (hp : Q.IsPrime) (hi : isotropic D l r Q) (hl : Q ≤ G) :
    ∃ Z : Ideal R, Q ≤ Z ∧ maximalBracket D l r Z G := by
  let V := {Z : Ideal R | Z.IsPrime ∧ isotropic D l r Z ∧ Z ≤ G}
  have hh : ∃ Z, Q ≤ Z ∧ Maximal (· ∈ V) Z := by
    apply zorn_le_nonempty₀ V _ Q ⟨hp,hi,hl⟩
    intro c hc hch x hx
    have hn : c.Nonempty := ⟨x,hx⟩
    have hs : sSup c ≤ G := sSup_le fun _ h => (hc h).2.2
    have he := hch.directedOn
    refine ⟨sSup c,⟨?_,?_,hs⟩,fun _ => le_sSup⟩
    · refine ⟨?_,?_⟩
      · intro h
        have h1 : (1:R) ∈ sSup c := by rw [h];trivial
        obtain ⟨Z,hZ,hz⟩ := (Submodule.mem_sSup_of_directed hn he).mp h1
        exact (hc hZ).1.one_notMem hz
      intro a b hab
      obtain ⟨Z,hZ,hz⟩ := (Submodule.mem_sSup_of_directed hn he).mp hab
      exact ((hc hZ).1.mem_or_mem hz).imp (fun h => le_sSup hZ h) (fun h => le_sSup hZ h)
    intro a ha b hb
    obtain ⟨Z,hZ,hz⟩ := (Submodule.mem_sSup_of_directed hn he).mp ha
    obtain ⟨Y,hY,hy⟩ := (Submodule.mem_sSup_of_directed hn he).mp hb
    obtain ⟨T,hT,hz',hy'⟩ := he Z hZ Y hY
    exact le_sSup hT ((hc hT).2.1 a (hz' hz) b (hy' hy))
  obtain ⟨Z,hz,hZ⟩ := hh
  exact ⟨Z,hz,hZ.1.1,hZ.1.2.1,hZ.1.2.2,fun _ hp hi hz hl => hZ.2 ⟨hp,hi,hl⟩ hz⟩

def reachable (Q G : Ideal R) (h : R) (P : Ideal R) :=
  P.IsPrime ∧ Q ≤ P ∧ P ≤ G ∧ accessible Q P h

omit [Algebra ℚ R] in
lemma largest_accessible (h₀ : reachable Q G h P) :
    ∃ Y, Maximal (reachable Q G h) Y := by
  obtain ⟨P,_,hp⟩ : ∃ Y, P ≤ Y ∧ Maximal (reachable Q G h) Y := by
    apply zorn_le_nonempty₀ {Z | reachable Q G h Z} _ P h₀
    intro c hc hch x hx
    have hn : c.Nonempty := ⟨x,hx⟩
    have hh := hch.directedOn
    have he := @Submodule.mem_sSup_of_directed R R _ _ _ c
    refine ⟨sSup c,⟨?_,(hc hx).2.1.trans (le_sSup hx),
      sSup_le fun _ h => (hc h).2.2.1,?_⟩,fun _ => le_sSup⟩
    · refine ⟨?_,?_⟩
      · intro h
        obtain ⟨Z,hZ,hz⟩ := (@he 1 hn hh).mp (by rw [h];trivial)
        exact (hc hZ).1.one_notMem hz
      intro a b hab
      obtain ⟨Z,hZ,hz⟩ := (@he _ hn hh).mp hab
      exact ((hc hZ).1.mem_or_mem hz).imp (fun h => le_sSup hZ h) (fun h => le_sSup hZ h)
    intro S hS m
    have : Nonempty ↥c := ⟨⟨x,hx⟩⟩
    have hmem (i : ↥S) : ∃ Z : ↥c, i.val ∈ Z.val := by
      obtain ⟨Z,hZ,hz⟩ := (@he _ hn hh).mp (hS i i.property)
      exact ⟨⟨Z,hZ⟩,hz⟩
    choose Y hY using hmem
    obtain ⟨Z,hZ⟩ := hh.directed_val.finite_le Y
    obtain ⟨K,hK,hu,hc',p,t,hp,hp',hv,he',hz,ht,ht'⟩ :=
      (hc Z.property).2.2.2 S (fun i hi => hZ ⟨i,hi⟩ (hY _)) m
    exact ⟨K,hK,hu,hc',p,t,hp,hp',hv,fun i hi => he' i (fun h => hi (le_sSup Z.property h)),
      hz,ht,ht'⟩
  exact ⟨P,hp⟩

end Gromov.CurvedNonlinear.Characteristic.Simple
end
