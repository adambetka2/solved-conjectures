module

public import Gromov.CurvedNonlinear.Tools.GaugeRows

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

variable {n q : ℕ} {A : Type} [CommRing A] [Algebra ℚ A]
    {u : Pol n q →+* A} {D : Fin n → Derivation ℚ A A}
    {a : A} {v : Fin n → A} {y : SymSlot n → A} {J : Ideal A}

lemma contraction_core (hu : ∀ i f, D i (u f) = u (horizontal q i f)) (J : Ideal A) :
    (core D J).comap u = core (horizontal q) (J.comap u) := by
  have he (l : List (Fin n)) (f : Pol n q) :
      repeatD D l (u f) = u (repeatD (horizontal q) l f) := by
    induction l generalizing f with
    | nil => rfl
    | cons i l ih => rw [repeatD,hu,ih,repeatD]
  ext f
  change (∀ l, repeatD D l (u f) ∈ J) ↔ (∀ l, u (repeatD (horizontal q) l f) ∈ J)
  simp only [he]

lemma core_prime (hJ : J.IsPrime) : (core D J).IsPrime := by
  obtain ⟨Q,hQ,hQJ⟩ := Ideal.exists_minimalPrimes_le (core_le (D := D) (P := J))
  have hs : Stable D Q := fun i => minimal_stable hQ _ (core_stable i)
  rw [le_antisymm hQ.1.2 (into_core hQJ hs)]
  exact hQ.1.1

lemma core_mobile (hn : 0 < n) (hu : ∀ i f, D i (u f) = u (horizontal q i f))
    (ht : ¬Ambient.Tests (J.comap u)) : mobile ((core D J).comap u) := by
  rw [contraction_core hu]
  intro l m hm f hf
  have he := core_hit hn (no_test_bound _ ht) l m hf
  rwa [hit,side_pos l hm,Derivation.restrictScalars_apply] at he

def Projective (u : Pol n q →+* A) (D : Fin n → Derivation ℚ A A)
    (a : A) (v : Fin n → A) (y : SymSlot n → A) :=
  IsLeftRegular a ∧ (a = 1 ∨ ∃ t, v t = 1) ∧ (∃ s, y s = 1) ∧
  transport u a v y (fun i s => D i (y s)) ∧
  closedPhase a v (fun i => D i a) (fun i j => D i (v j))

theorem no_projective (hn : 0 < n) (hq : slots n < q) (hJ : J.IsPrime)
    (ht : ¬Ambient.Tests (J.comap u)) (hc : Commutes D)
    (hu : ∀ i f, D i (u f) = u (horizontal q i f))
    (h : Projective u D a v y) : False := by
  obtain ⟨ha,hv,⟨s,hs⟩,h,hcl⟩ := h
  obtain ⟨K,hK,π,hπ,hf⟩ := fraction_at (core D J) (core_prime hJ)
  have : CharZero K := (RingHom.charZero_iff
    (π.comp (algebraMap ℚ A)).injective).mp inferInstance
  have he (i : Fin n) : ∀ x, π x = 0 → π (D i x) = 0 := by
    intro x hx
    apply RingHom.mem_ker.mp
    rw [hπ]
    exact core_stable i _ (hπ.le (RingHom.mem_ker.mpr hx))
  choose δ hd using fun i => Conormal.extend (D i) (he i)
  have hd' (i : Fin n) (f : Pol n q) : δ i (π (u f)) = π (u (horizontal q i f)) := by
    rw [hd,hu]
  have hm : mobile (RingHom.ker (π.comp u)) := by
    have hh := core_mobile hn hu ht
    rw [← hπ] at hh
    exact hh
  have ht' := Graded.no_tests hm
  have hb : π ∘ y ≠ 0 := by
    intro he
    have hh := congrFun he s
    simp [hs] at hh
  by_cases hz : π a = 0
  · rcases hv with rfl|⟨t,hv⟩
    · simp at hz
    exact no_phase_limit hn hq ht' h ha hz hb hcl hv
      (fun i => by rw [hv,Derivation.map_one_eq_zero]) hd' (fun i j => hd i (v j))
  have h₁ : transport (π.comp u) (π a) (π ∘ v) (π ∘ y)
      (fun i s => δ i (π (y s))) := by
    intro k
    simpa only [second,RingHom.comp_apply,Function.comp_apply,hd,map_add,map_mul,map_sum,map_zero]
      using congrArg π (h k)
  have h₂ : closedPhase (π a) (π ∘ v) (fun i => δ i (π a))
      (fun i j => δ i (π (v j))) := by
    intro i j
    simpa only [Function.comp_apply,hd,map_mul,map_sub] using congrArg π (hcl i j)
  exact hb (no_regular hn hq ht' (commute_extension hf hc hd)
    (divide_phase hz h₂) hd' (divide_transport hz h₁))

end Gromov.CurvedNonlinear.Characteristic.Simple
end
