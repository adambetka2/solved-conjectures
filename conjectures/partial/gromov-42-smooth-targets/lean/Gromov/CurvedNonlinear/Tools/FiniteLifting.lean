module

public import Gromov.CurvedNonlinear.Tools.JetDirections
public import Gromov.CurvedNonlinear.Tools.CircuitTest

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

variable {ι κ γ : Type} [Fintype ι] {D : γ → Derivation ℚ (Pol n q) (Pol n q)}

def approximate (p : Pol n q →+* K) (D : γ → Derivation ℚ (Pol n q) (Pol n q))
    (A : κ → ι → Pol n q) : Prop :=
  ∀ d : ℕ, ∃ w : ι → Pol n q, p ∘ w ≠ 0 ∧ ∀ j l, l.length ≤ d →
    p (repeatD D l (A j ⬝ᵥ w)) = 0

omit [CharZero K] in
lemma exact_approximate {A : κ → ι → Pol n q}
    (h : ∃ w, p ∘ w ≠ 0 ∧ annihilates A w) : approximate p D A := by
  obtain ⟨w,hw,h⟩ := h
  refine fun _ => ⟨w,hw,fun j l _ => ?_⟩
  rw [h j]
  suffices hh : repeatD D l 0 = 0 by rw [hh,map_zero]
  clear * - l D
  induction l with
  | nil => rfl
  | cons i l ih => rw [repeatD,map_zero]; exact ih

omit [CharZero K] in
theorem lift_relation (A : κ → ι → Pol n q)
    (hp : rowRank p A + 1 = Fintype.card ι)
    (hg : rowRank (Frame.genericPoint n q) A ≤ rowRank p A) :
    ∃ w, p ∘ w ≠ 0 ∧ annihilates A w := by
  obtain ⟨d,P,hd,hP,h⟩ := project_relations (IsFractionRing.injective _ _) hg
  have hm := rank_nullity p A
  have : Nontrivial (LinearMap.ker (Matrix.of (Relations.change p A)).mulVecLin) :=
    Module.finrank_pos_iff.mp (show 0 < Module.finrank K
      (LinearMap.ker (Matrix.of (Relations.change p A)).mulVecLin) by omega)
  obtain ⟨z,hz⟩ := exists_ne (0 : LinearMap.ker (Matrix.of (Relations.change p A)).mulVecLin)
  have hz' : z.val ≠ 0 := fun h => hz (Subtype.ext h)
  by_contra! hh
  have he := h z.val (fun a => congrFun (LinearMap.mem_ker.mp z.property) a)
  exact (smul_ne_zero hd hz') (he.symm.trans (Finset.sum_eq_zero fun i _ =>
    by rw [show p ∘ P i = 0 from Classical.byContradiction fun hi => hh _ hi (hP i),smul_zero]))

omit [CharZero K] in
theorem approximation_iff
    (hd : ∀ b : Pol n q, b ≠ 0 → ∃ v, p (repeatD D v b) ≠ 0)
    (A : κ → ι → Pol n q) (hp : rowRank p A + 1 = Fintype.card ι) :
    approximate p D A ↔ ∃ w, p ∘ w ≠ 0 ∧ annihilates A w := by
  refine ⟨fun h => lift_relation A hp ?_,exact_approximate⟩
  by_contra! hg
  have hr := rank_nullity (Frame.genericPoint n q) A
  have he : rowRank (Frame.genericPoint n q) A = Fintype.card ι := by omega
  obtain ⟨d,hh⟩ := finite_detection hd A he
  obtain ⟨w,hw,hx⟩ := h d
  obtain ⟨j,l,hl,hy⟩ := hh w hw
  exact hy (hx j l hl)

omit [CharZero K] in
theorem flat_approximation (hp : RingHom.ker p = Dilation.zeroPrime n q)
    (A : κ → ι → Pol n q) (hr : rowRank p A + 1 = Fintype.card ι) :
    approximate p (background n q) A ↔ ∃ w, p ∘ w ≠ 0 ∧ annihilates A w := by
  refine approximation_iff ?_ A hr
  intro b hb
  obtain ⟨v,_,he⟩ := detect b hb
  rw [← hp,RingHom.mem_ker] at he
  exact ⟨v,he⟩

def obstructed (p : Pol n q →+* K) (S : Set (Address n q)) : Prop :=
  ∃ (L : Type) (_ : Field L) (j : K →+* L) (ξ : Fin n → L), ξ ≠ 0 ∧
    ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ) ∧
    ∀ (ι : Type) [Fintype ι] (E : ι → equation n q) (T : Finset (Fin n →₀ ℕ)),
      Frame.coversLine p j ξ E → Frame.sufficient p j ξ E T →
      ∃ (α : Type) (_ : Fintype α) (u : α → ι × ↥T),
        let A := restrictColumns (shifts (Frame.principal E) T) u
        Function.Injective u ∧ rowRank p A + 1 = Fintype.card α ∧
          (∃ z, annihilates (Relations.change p A) z ∧ ∀ i, z i ≠ 0) ∧
          ¬approximate p (partials S) A

theorem finite_failure (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    ∃ (P : Ideal (Pol n q)) (E : Finset (Universal.Index n q)), P.IsPrime ∧
      ¬Ambient.Tests P ∧ Slice.Tangential (horizontal q) P ∧
      E.card ≤ n ∧ (∀ t ∈ E, t.2 ≠ 0) ∧ Independent P (remaining E) ∧
      ∀ (K : Type) [Field K] [CharZero K] (p : Pol n q →+* K),
        RingHom.ker p = P → obstructed p (remaining E) := by
  classical
  obtain ⟨P,hP,ht,hg,hb⟩ := Frame.failure hn hq h
  obtain ⟨E,hc,he,hi⟩ := independent hP ht
  refine ⟨P,E,hP,ht,hg,hc,he,hi,fun K _ _ p hp => ?_⟩
  subst P
  obtain ⟨L,hL,j,ξ,hz,ha,_⟩ := hb K p rfl
  refine ⟨L,hL,j,ξ,hz,ha,fun ι _ e T hl hs => ?_⟩
  obtain ⟨α,hα,u,z,hu,hz',_,hne,hr,hf⟩ :=
    Frame.circuit_gap p j ξ e T hn hq ht hz ha hl hs
  refine ⟨α,hα,u,hu,hr,⟨z,hz',hne⟩,fun h => ?_⟩
  have hd : ∀ b : Pol n q, b ≠ 0 → ∃ v, p (repeatD (partials (remaining E)) v b) ≠ 0 := by
    intro b hb
    obtain ⟨v,_,hv⟩ := partial_detection hi b hb
    exact ⟨v,hv⟩
  obtain ⟨d,hh⟩ := finite_detection hd _ hf
  obtain ⟨w,hw,hx⟩ := h d
  obtain ⟨i,l,hl,hy⟩ := hh w hw
  exact hy (hx i l hl)

end Gromov.CurvedNonlinear.Characteristic.Variation
end
