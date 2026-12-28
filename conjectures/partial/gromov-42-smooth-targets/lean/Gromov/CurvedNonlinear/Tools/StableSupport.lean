module

public import Gromov.CurvedNonlinear.Tools.PhaseExclusion

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

variable {n q : ℕ} {P Q J : Ideal (Pol n q)}
    {W : Submodule (Pol n q) (Row n q)}

theorem support_stable (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (h : Maximal (admissible P) W) :
    Stable (horizontal q) (scalars W).radical ∧
      (scalars W).radical < core (horizontal q) P := by
  obtain ⟨hm,hl⟩ := support hp h
  have hs := system_stable_below hn hq hp ht h.1.1 h.1.2.1 hm hl
  refine ⟨hs,lt_of_le_of_ne (into_core hl hs) ?_⟩
  have ha := Extension.bad_component hn hq (Extension.size hn hq)
    h.1.1 h.1.2.1 hp ht hm hl
  intro he
  rw [he] at ha
  have hh : tracked (horizontal q) (RingHom.id (Pol n q))
      (fun i j => if i = j then 1 else 0) := by
    intro i f
    simp
  exact ha (no_test_bound _ (tracked_free (u := RingHom.id (Pol n q)) hp ht hh))

lemma extend_system (h : Maximal (admissible P) W) (hs : Stable (horizontal q) J)
    (hl : (scalars W).radical < J) :
    ∃ b ∉ P, b ∈ scalars (W ⊔ spread J) := by
  by_contra! he
  have hi : scalars (W ⊔ spread J) ≤ P := fun b hb => by
    by_contra hn
    exact he b hn hb
  have hh := h.2 ⟨sup_system h.1.1 (spread_system hs),h.1.2.1.trans le_sup_left,hi⟩ le_sup_left
  apply hl.not_ge
  intro a ha
  apply Ideal.le_radical
  exact fun s => hh (Submodule.mem_sup_right (all_rows ha (valueRow q s)))

def baseWord (q : ℕ) (s : SymSlot n) (l : List (Fin n)) :=
  word (Ambient.next q) l (valueRow q s)

lemma spread_le {V : Submodule (Pol n q) (Row n q)}
    (hv : ∀ a ∈ J, ∀ s l, a • baseWord q s l ∈ V) : spread J ≤ V := by
  apply iSup_le
  intro i
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,_,rfl⟩,l,_,s,rfl⟩
  exact hv _ a.property s l

theorem support_collapse (h : Maximal (admissible P) W) (hs : Stable (horizontal q) J)
    (hl : (scalars W).radical < J) (V : Submodule (Pol n q) (Row n q))
    (hw : W ≤ V) (hv : ∀ a ∈ J, ∀ s l, a • baseWord q s l ∈ V) :
    ∃ b ∉ P, ∀ s l, ∃ k : ℕ, b^k • baseWord q s l ∈ V := by
  obtain ⟨b,hb,hb'⟩ := extend_system h hs hl
  refine ⟨b,hb,fun s l => ?_⟩
  have he : b^(1+l.length) • baseWord q s l ∈ W ⊔ spread J := by
    induction l with
    | nil => rw [List.length_nil,add_zero,pow_one];exact hb' s
    | cons i l ih =>
      rw [List.length_cons,← Nat.add_assoc]
      exact nil_step (sup_system h.1.1 (spread_system hs)) ih i
  exact ⟨_,sup_le hw (spread_le hv) he⟩

lemma choose_center (hp : P.IsPrime) (hs : Stable (horizontal q) P) (hl : Q ≤ P)
    {f : Pol n q} (hf : f ∈ P) :
    ∃ J ≤ P, minimalCenter (horizontal q) Q J f := by
  apply zorn_ge_nonempty₀ {Z | Z.IsPrime ∧ Stable (horizontal q) Z ∧ Q ≤ Z ∧ f ∈ Z}
    _ P ⟨hp,hs,hl,hf⟩
  intro c hc hch y hy
  have hp := Ideal.sInf_isPrime_of_isChain ⟨y,hy⟩ hch.symm (fun J hJ => (hc hJ).1)
  refine ⟨sInf c,⟨hp,?_,le_sInf (fun _ hJ => (hc hJ).2.2.1),
    Ideal.mem_sInf.mpr fun _ hJ => (hc hJ).2.2.2⟩,fun _ => sInf_le⟩
  exact fun i x hx => Ideal.mem_sInf.mpr fun _ hJ => (hc hJ).2.1 i x (sInf_le hJ hx)

def isolated (D : Fin n → Derivation ℚ (Pol n q) (Pol n q))
    (Q P : Ideal (Pol n q)) (f : Pol n q) :=
  f ∉ Q ∧ ∀ J : Ideal (Pol n q), J.IsPrime → Stable D J → Q < J → J ≤ P → f ∈ J

theorem faithful_place (hp : P.IsPrime) (hq : Q.IsPrime)
    (hs : Stable (horizontal q) Q) (hl : Q < core (horizontal q) P)
    {f : Pol n q} (hf : isolated (horizontal q) Q P f) :
    ∃ (J : Ideal (Pol n q)) (L : Type) (_ : Field L) (_ : CharZero L)
      (u : Pol n q →+* L) (T : Fin n → Derivation ℚ L L) (V : ValuationSubring L),
      Stable (horizontal q) J ∧ Q < J ∧ J ≤ P ∧ RingHom.ker u = Q ∧
        place (horizontal q) Q J f u T V := by
  obtain ⟨J,hJ,hj⟩ := choose_center (core_prime hp) core_stable hl.le
    (hf.2 _ (core_prime hp) core_stable hl core_le)
  obtain ⟨L,hL,hC,u,T,V,hv⟩ := monotone_place hq hs hj hf.1
  have he : J ≤ P := hJ.trans core_le
  refine ⟨J,L,hL,hC,u,T,V,hj.1.2.1,lt_of_le_not_ge hj.1.2.2.1
    (fun h => hf.1 (h hj.1.2.2.2)),he,?_,hv⟩
  rcases hv.1.eq_or_lt with hh|hh
  · exact hh.symm
  have hker : RingHom.ker u ≤ J := by
    intro x hx
    rw [hv.2.2.2.2.2.2,RingHom.mem_ker.mp hx,map_zero]
    exact zero_lt_one
  exact False.elim (hv.2.1 (hf.2 _ (RingHom.ker_isPrime _) (lift_stable hv.2.2.2.1)
    hh (hker.trans he)))

end Gromov.CurvedNonlinear.Characteristic.Simple
end
