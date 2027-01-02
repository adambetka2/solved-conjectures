module

public import WeakMitter.QuadraticWeights

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


namespace Dilation

variable {S : Model n m} {s : Block n} (R : Dilation S s)

def First (P : S.algebra) : Prop := Highest R.H R.e 1 P ∧ S.degree P ≤ 1

structure Splitting where
  C : S.algebra
  B : S.algebra
  Q : S.algebra
  hC : Highest R.H R.e 0 C
  hB : R.First B
  hQ : Highest R.H R.e 2 Q
  order_C : S.degree C ≤ 2
  sym_C : S.sym 2 C = kinetic sᶜ
  split : S.generator + R.lower = C + B + Q

theorem splitting (hS : S.finite) : Nonempty R.Splitting := by
  let D := S.generator + R.lower
  have he : ⁅R.e, D⁆ = 0 := by
    unfold D
    rw [lie_add, R.triple.lie_e_f, ← lie_skew R.e S.generator, neg_add_cancel]
  have hD : S.degree D ≤ 2 := (S.filtration 2).add_mem S.degree_generator R.order
  have hd : S.sym 2 D = kinetic sᶜ := by
    unfold D
    rw [map_add, R.leading, S.sym_generator]
    change kinetic Finset.univ + -kinetic s = _
    rw [← kinetic_compl s]
    abel
  obtain ⟨C, B, Q, hC, hB, hQ, hsplit⟩ := highest_parts R.triple (R.bound hS) he
  have hq := R.highest_two hS hQ
  have hq' := S.sym_zero (lt_of_le_of_lt hq (by decide : 0 < 2))
  have hD' : S.degree ⁅R.H, D⁆ ≤ 1 := by
    apply S.degree_drop (d := 2) (S.degree_bracket R.order_H hD)
    have h := S.sym_bracket R.order_H hD (by decide)
    rw [R.sym_H, hd, poisson_transverse] at h
    exact h
  have hb : S.degree B ≤ 1 := by
    have H : ⁅R.H, D⁆ - (2 : ℝ) • Q = B := by
      rw [hsplit, lie_add, lie_add, hC.2, hB.2, hQ.2]
      module
    rw [← H]
    exact (S.filtration 1).sub_mem hD'
      ((S.filtration 1).smul_mem _ (hq.trans (by decide : 0 ≤ 1)))
  refine ⟨⟨C, B, Q, hC, ⟨hB, hb⟩, hQ, ?_, ?_, hsplit⟩⟩
  · have H : C = D - B - Q := by rw [hsplit]; abel
    rw [H]
    exact (S.filtration 2).sub_mem ((S.filtration 2).sub_mem hD (hb.trans (by decide : 1 ≤ 2)))
      (hq.trans (by decide : 0 ≤ 2))
  · rw [hsplit, map_add, map_add, hq', S.sym_zero (lt_of_le_of_lt hb (by decide : 1 < 2)),
      add_zero, add_zero] at hd
    exact hd

def Core (P : S.algebra) : Prop :=
  P = R.lower ∨ Highest R.H R.e 2 P ∨ R.First P

def Preserved (T : R.Splitting) : Prop :=
  ∀ P, R.First P → S.degree ⁅T.C, P⁆ ≤ 1

theorem core_stable (hS : S.finite) (T : R.Splitting) (hst : R.Preserved T) :
    ∀ P, R.Core P → R.Core ⁅T.C, P⁆ ∨ ⁅T.C, P⁆ = 0 := by
  rintro P (rfl | hp | hp)
  · right
    rw [← lie_skew, T.hC.commute_lower R.triple, neg_zero]
  · exact Or.inl (Or.inr (Or.inl (by simpa using T.hC.bracket hp)))
  · exact Or.inl (Or.inr (Or.inr ⟨by simpa using T.hC.bracket hp.1, hst P hp⟩))

theorem not_generated (hS : S.finite) (T : R.Splitting) (hst : R.Preserved T)
    (hobs : ∀ j, S.observation j ∈ relativeCentralizer (LieAlgebra.radical ℝ S.algebra) R.Core) :
    False := by
  let I := LieAlgebra.radical ℝ S.algebra
  have hl : ∀ a ∈ relativeCentralizer I R.Core, ⁅a, S.generator - T.C⁆ ∈ I := by
    intro a ha
    have he : S.generator - T.C = T.B + T.Q - R.lower := by
      have h := T.split
      rw [show S.generator = T.C + T.B + T.Q - R.lower from eq_sub_of_add_eq h]
      abel
    rw [he, lie_sub, lie_add]
    exact I.sub_mem (I.add_mem (ha T.B (Or.inr (Or.inr T.hB)))
      (ha T.Q (Or.inr (Or.inl T.hQ)))) (ha _ (Or.inl rfl))
  have he : R.Core R.e := Or.inr (Or.inl ⟨lie_self _, R.triple.lie_h_e_smul ℝ⟩)
  have he' := S.generated_centralizer I R.Core T.C (R.core_stable hS T hst)
    hl hobs he (R.triple.lie_h_e_smul ℝ)
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable ℝ I
  have hm := in_every_derived (R.triple.lie_h_e_smul ℝ) I he' k
  rw [(I.derivedSeries_eq_bot_iff k).mp hk] at hm
  exact R.triple.e_ne_zero ((LieSubmodule.mem_bot R.e).mp hm)

end Dilation

end WeakMitter
