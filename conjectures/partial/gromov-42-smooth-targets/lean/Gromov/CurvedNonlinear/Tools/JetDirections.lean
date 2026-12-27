module

public import Gromov.CurvedNonlinear.Tools.CircuitResidual

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Variation

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}
variable {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

open Relations Matrix

def remaining (E : Finset (Universal.Index n q)) : Set (Address n q) :=
  {a | ∃ t : Universal.Index n q, a = Sum.inl t ∧ t.2 ≠ 0 ∧ t ∉ E}

theorem extract {S : Set (Address n q)} (hp : P.IsPrime) (h : ¬Independent P S) :
    ∃ f ∈ P, (∀ a ∈ f.vars, a ∈ S) ∧ ∃ t ∈ S, pderiv t f ∉ P := by
  classical
  unfold Independent at h
  push Not at h
  obtain ⟨f,hv,hm,hn⟩ := h
  suffices hh : ∀ k (g : Pol n q), g.totalDegree < k → (∀ a ∈ g.vars, a ∈ S) →
      g ∈ P → g ≠ 0 → ∃ f ∈ P, (∀ a ∈ f.vars, a ∈ S) ∧ ∃ t ∈ S, pderiv t f ∉ P from
    hh _ f (Nat.lt_succ_self _) hv hm hn
  intro k
  induction k with
  | zero => intro g hg; omega
  | succ k ih =>
    intro g hg hs hm hn
    by_cases h : g.vars.Nonempty
    · obtain ⟨t,ht⟩ := h
      by_cases he : pderiv t g ∈ P
      · have := drop_total ht
        exact ih _ (by omega) (fun _ ha => hs _ (derivative_support ha)) he (used ht)
      exact ⟨g,hm,hs,t,hs t ht,he⟩
    have hc := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    rw [hc] at hm hn
    have hne : g.coeff 0 ≠ 0 := fun h => hn (by rw [h,map_zero])
    exact (hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hm ((isUnit_iff_ne_zero.mpr hne).map C))).elim

theorem independent (hp : P.IsPrime) (ht : ¬Ambient.Tests P) :
    ∃ E : Finset (Universal.Index n q), E.card ≤ n ∧ (∀ t ∈ E, t.2 ≠ 0) ∧
      Independent P (remaining E) := by
  classical
  by_contra! h
  apply ht
  suffices hh : ∀ k ≤ n+1, TowerTest P ∅ k from hh _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨g,u,hg,hu⟩ := ih (by omega)
    let E := Finset.univ.image u
    have hc : E.card ≤ n := by
      have hh : E.card ≤ k := by simpa using (Finset.card_image_le (s := Finset.univ) (f := u))
      omega
    have he : ∀ t ∈ E, t.2 ≠ 0 := by
      intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact (hg i).1
    obtain ⟨f,hf,hs,_,⟨t,rfl,ht,_⟩,hd⟩ := extract hp (h E hc he)
    refine ⟨Fin.cons f g,Fin.cons t u,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨ht,hf,hd,by simp⟩
      · simpa only [Fin.cons_succ] using hg j
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact fun h => (lt_irrefl _ h).elim
    · intro _
      have hn : (Sum.inl (u b) : Address n q) ∉ f.vars := by
        intro ha
        obtain ⟨t,hh,_,hn⟩ := hs _ ha
        exact hn ((Sum.inl.inj hh) ▸ Finset.mem_image_of_mem u (Finset.mem_univ b))
      rw [Fin.cons_succ,Fin.cons_zero,Ambient.diff,pderiv_eq_zero_of_notMem_vars hn]
      exact Ideal.zero_mem _
    · exact fun h => (Fin.not_lt_zero _ h).elim
    · simpa only [Fin.cons_succ,Fin.succ_lt_succ_iff] using hu a b

def partials (S : Set (Address n q)) (a : ↥(Sᶜ : Set (Address n q))) :
    Derivation ℚ (Pol n q) (Pol n q) :=
  (pderiv a.val : Derivation ℝ (Pol n q) (Pol n q)).restrictScalars ℚ

omit [CharZero K] in
theorem partial_detection {S : Set (Address n q)}
    (hi : Independent (RingHom.ker p) S) (f : Pol n q) (hf : f ≠ 0) :
    ∃ l, l.length ≤ f.totalDegree ∧ p (repeatD (partials S) l f) ≠ 0 := by
  classical
  by_cases hh : ∃ t ∈ f.vars, t ∉ S
  · obtain ⟨t,ht,hs⟩ := hh
    have hl := drop_total ht
    obtain ⟨l,hd,hn⟩ := partial_detection hi (pderiv t f) (used ht)
    exact ⟨⟨t,hs⟩ :: l,by simp only [List.length_cons]; omega,hn⟩
  push Not at hh
  exact ⟨[],Nat.zero_le _,fun he => hf (hi f hh he)⟩
termination_by f.totalDegree

omit [CharZero K] in
theorem bounded_directions (ht : ¬Ambient.Tests (RingHom.ker p)) :
    ∃ E : Finset (Universal.Index n q), E.card ≤ n ∧ (∀ t ∈ E, t.2 ≠ 0) ∧
      ∀ (ι κ : Type) [Fintype ι] (A : κ → ι → Pol n q),
      rowRank (Frame.genericPoint n q) A = Fintype.card ι →
      ∃ d : ℕ, ∀ w : ι → Pol n q, p ∘ w ≠ 0 → ∃ j l, l.length ≤ d ∧
        p (repeatD (partials (remaining E)) l (A j ⬝ᵥ w)) ≠ 0 := by
  obtain ⟨E,hc,he,hi⟩ := independent (RingHom.ker_isPrime _) ht
  refine ⟨E,hc,he,fun _ _ _ A hg => finite_detection ?_ A hg⟩
  intro b hb
  obtain ⟨l,_,hl⟩ := partial_detection hi b hb
  exact ⟨l,hl⟩

end Gromov.CurvedNonlinear.Characteristic.Variation
end
