module

public import Gromov.CurvedNonlinear.Tools.SymbolField

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Gromov.CurvedNonlinear.Frontier
open MvPolynomial
open scoped Classical

variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} (L : Extension.Horizontal p)
    {W : Submodule (Pol n q) (Row n q)}

theorem leading_tail (hn : 0 < n) (hq : slots n < q) {P : Ideal (Pol n q)}
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (hl : RingHom.ker p ≤ P) :
    ∃ b, ∀ a : MI n, b < deg a → monomial (idx a) 1 ∈ symbolAnn L := by
  choose d hd using symbol_nilpotent L hn hq hp ht hl
  refine ⟨deg d,fun a ha => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, d i < a i := by
    by_contra! hh
    exact ha.not_ge (deg_mono hh)
  have he : Finsupp.single i (d i) ≤ idx a := Finsupp.single_le_iff.mpr (by simpa using hi.le)
  have hm := (symbolAnn L).mul_mem_left (monomial (idx a - Finsupp.single i (d i)) 1) (hd i)
  rwa [X_pow_eq_monomial,monomial_mul_monomial,tsub_add_cancel_of_le he,one_mul] at hm

omit [CharZero K] in
lemma source_le (hw : equations row ≤ W) : Extension.systemRows p ≤ extended p W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  exact Submodule.subset_span ⟨v,hw (Submodule.subset_span hv),rfl⟩

lemma high_relation (hw : equations row ≤ W) (s : SymSlot n) {a : MI n}
    (hm : monomial (idx a) 1 ∈ symbolAnn L) :
    ∃ w ∈ extended p W, ∀ t b, deg a ≤ deg b →
      w (t,b) = (Finsupp.single (s,a) 1 : RowS n K) (t,b) := by
  obtain ⟨w,h,he⟩ := (symbol_leading L).mp hm s (deg a)
  rw [source_equations] at h
  refine ⟨w,source_le hw h,fun t b hb => ?_⟩
  rw [he _ _ hb]
  by_cases ht : t = s <;> by_cases he : a = b <;>
    simp [ht,he,unitVec,coeff_monomial,idx_inj.eq_iff,
      eq_comm (a := b) (b := a)]

omit [CharZero K] in
lemma linear_cells {M : Type} [AddCommGroup M] [Module K M] (π : RowS n K →ₗ[K] M)
    (V : Submodule K M) (w : RowS n K)
    (h : ∀ s a, w (s,a) ≠ 0 → π (Finsupp.single (s,a) 1) ∈ V) :
    π w ∈ V := by
  rw [← Finsupp.sum_single w]
  rw [Finsupp.sum,map_sum]
  apply V.sum_mem
  rintro ⟨s,a⟩ hh
  have he := V.smul_mem (w (s,a)) (h s a (Finsupp.mem_support_iff.mp hh))
  rwa [← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one] at he

theorem finite_row_space (hn : 0 < n) (hq : slots n < q) {P : Ideal (Pol n q)}
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (hl : RingHom.ker p ≤ P)
    (hw : equations row ≤ W) (L : Extension.Horizontal p) :
    FiniteDimensional K (RowS n K ⧸ extended p W) := by
  obtain ⟨b,hb⟩ := leading_tail L hn hq hp ht hl
  let π := (extended p W).mkQ
  let E := (Set.univ : Set (SymSlot n)) ×ˢ Set.Iic (fun _ : Fin n => b)
  have he : E.Finite := by
    refine Set.finite_univ.prod ((Set.finite_range (fun x : Fin n → Fin (b+1) =>
      fun i => (x i).val)).subset ?_)
    exact fun x hx => ⟨fun i => ⟨x i,Nat.lt_succ_of_le (hx i)⟩,rfl⟩
  let A := (fun j => π (Finsupp.single j 1)) '' E
  let V := Submodule.span K A
  have hall (s : SymSlot n) (a : MI n) : π (Finsupp.single (s,a) 1) ∈ V := by
    induction a using (measure (deg (n := n))).wf.induction generalizing s with
    | h a ih =>
      by_cases ha : deg a ≤ b
      · apply Submodule.subset_span
        exact ⟨(s,a),⟨Set.mem_univ _,fun i =>
          (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha⟩,rfl⟩
      obtain ⟨w,hw',he'⟩ := high_relation L hw s (hb a (not_le.mp ha))
      have hz : π w = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hw'
      have hi : π (Finsupp.single (s,a) 1 - w) ∈ V := by
        apply linear_cells
        intro t d hd
        apply ih d _ t
        change deg d < deg a
        exact lt_of_not_ge (fun hh => hd (by rw [sub_apply,he' _ _ hh,sub_self]))
      rwa [map_sub,hz,sub_zero] at hi
  apply Module.Finite.of_fg_top
  rw [Submodule.fg_def]
  refine ⟨A,he.image _,eq_top_iff.mpr (fun x _ => ?_)⟩
  obtain ⟨w,rfl⟩ := (extended p W).mkQ_surjective x
  exact linear_cells π V w (fun s a _ => hall s a)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
