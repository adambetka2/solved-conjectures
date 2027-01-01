module

public import Conway99.PairLinks

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Module

section Fibers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma fiber_capacity (s : Finset ι) (d : ι → ℕ) (n : s.Nonempty)
    (t : ∀ i ∈ s, d i ≤ 2) (u : ∀ i ∈ s, d i < s.card)
    (l : (∀ i ∈ s, d i = 2) → 4 ≤ s.card) :
    8 + 3 * ∑ i ∈ s, d i ≤ 8 * s.card := by
  have b := sum_le_sum t
  rw [sum_const,smul_eq_mul] at b
  have m := card_pos.mpr n
  by_cases e : 4 ≤ s.card
  · omega
  by_cases a : s.card ≤ 2
  · have c := sum_le_sum (s := s) (f := d) (g := fun _ => s.card - 1)
      (fun i h => Nat.le_sub_one_of_lt (u i h))
    rw [sum_const,smul_eq_mul] at c
    have r : s.card * (s.card - 1) ≤ 2 * (s.card - 1) := Nat.mul_le_mul_right _ a
    omega
  have w : ¬∀ i ∈ s, d i = 2 := fun q => e (l q)
  push Not at w
  obtain ⟨i,p,f⟩ := w
  have k := sum_lt_sum t ⟨i,p,lt_of_le_of_ne (t i p) f⟩
  rw [sum_const,smul_eq_mul] at k
  omega

lemma capacity_rank (S : Submodule ℚ (ι → ℚ)) (d : ι → ℕ)
    (a : ∀ i, d i ≤ 2)
    (r : ∀ s : Finset ι, s.Nonempty →
      (∀ i ∈ s, ∀ j, S.mkQ (Pi.single i 1) = S.mkQ (Pi.single j 1) → j ∈ s) →
      (∀ i ∈ s, d i < s.card) ∧ ((∀ i ∈ s, d i = 2) → 4 ≤ s.card)) :
    3 * ∑ i, d i ≤ 8 * finrank ℚ S := by
  classical
  let f := S.mkQ ∘ ⇑(Pi.basisFun ℚ ι)
  let t := univ.image f
  have z : Submodule.span ℚ (t : Set ((ι → ℚ) ⧸ S)) = ⊤ := by
    rw [show t = univ.image f from rfl,Finset.coe_image,Finset.coe_univ,Set.image_univ,
      show f = S.mkQ ∘ ⇑(Pi.basisFun ℚ ι) from rfl,Set.range_comp,Submodule.span_image,
      Module.Basis.span_eq,Submodule.map_top,LinearMap.range_eq_top.mpr S.mkQ_surjective]
  have k := finrank_span_le_card (R := ℚ) (t : Set ((ι → ℚ) ⧸ S))
  rw [z,finrank_top,Finset.toFinset_coe] at k
  have p := S.finrank_quotient_add_finrank
  rw [Module.finrank_pi] at p
  let F (b : (ι → ℚ) ⧸ S) := univ.filter (fun i => f i = b)
  have w : ∀ b ∈ t, 8 + 3 * ∑ i ∈ F b, d i ≤ 8 * (F b).card := by
    intro b m
    obtain ⟨i,h,rfl⟩ := mem_image.mp m
    have v : (F (f i)).Nonempty := ⟨i,mem_filter.mpr ⟨h,rfl⟩⟩
    have u := r (F (f i)) v (by
      intro c g j l
      have l' : f c = f j := by simp only [f,Function.comp_apply,Pi.basisFun_apply,l]
      exact mem_filter.mpr ⟨mem_univ _,l'.symm.trans (mem_filter.mp g).2⟩)
    exact fiber_capacity _ d v (fun j _ => a j) u.1 u.2
  have h := sum_le_sum w
  have u : ∀ i ∈ (univ : Finset ι), f i ∈ t := fun i m => mem_image_of_mem f m
  have y : ∑ b ∈ t, (F b).card = Fintype.card ι :=
    (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := t) u).symm.trans card_univ
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_sum,y] at h
  have j : ∑ b ∈ t, ∑ i ∈ F b, d i = ∑ i, d i := sum_fiberwise_of_maps_to u d
  rw [j] at h
  omega

end Fibers

end Conway99.Correspondence
