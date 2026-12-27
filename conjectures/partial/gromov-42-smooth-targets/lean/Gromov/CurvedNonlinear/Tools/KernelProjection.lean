module

public import Gromov.CurvedNonlinear.Remaining.DefectSupport
public import Gromov.CurvedNonlinear.Tools.Specialization
public import Gromov.CurvedNonlinear.Tools.RelationDescent
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential.Relations

open Gromov.Curved Gromov.Curved.Conormal Gromov.Curved.Descent

variable {ι κ δ R S : Type} [Fintype ι] [CommRing R] [CommRing S]

open Gromov.Differential.Specialization Gromov.CurvedNonlinear.Characteristic
open Matrix

variable {α K F : Type} [Field K] [Field F] {p : R →+* K} {r : R →+* F}

def rowRank (p : R →+* K) (A : κ → ι → R) :=
  Module.finrank K (Submodule.span K (Set.range (change p A)))

lemma dual_rows [Fintype α] [DecidableEq α] (U : α → ι → R)
    (hu : LinearIndependent K (change p U)) :
    ∃ (d : R) (G : α → ι → R), p d ≠ 0 ∧
      ∀ a b, U a ⬝ᵥ G b = if a = b then d else 0 := by
  let V := fun i a => U a i
  let H := Submodule.span R (Set.range V)
  let M := Matrix.of (change p U)
  have he : Function.Surjective M.mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card,← Matrix.finrank_span_range_row]
    exact finrank_span_eq_card hu
  have hh : ⊤ ≤ sat H (RingHom.ker_isPrime p) := by
    refine local_span (σ := p) (φ := RingHom.id K) (f := 1) (by exact one_ne_zero) ?_
    intro w
    rw [one_smul]
    obtain ⟨x,hx⟩ := he (p ∘ w)
    have hc : ∑ i, x i • (p ∘ V i) = p ∘ w := by
      rw [← hx]
      funext a
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,M,
        mulVec,dotProduct,Matrix.of_apply,V,change]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← hc]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_,Submodule.subset_span (Set.mem_range_self i),rfl⟩))
  obtain ⟨d,hd,h⟩ := clear_finite (RingHom.ker_isPrime p) Module.Finite.fg_top hh
  choose G hG using fun b : α => (Submodule.mem_span_range_iff_exists_fun R).mp
    (h (Pi.single b 1) Submodule.mem_top)
  refine ⟨d,G,hd,fun a b => ?_⟩
  have hh := congrFun (hG b) a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,V] at hh
  rw [dotProduct,Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
    mul_comm (U a i) (G b i)),hh]
  split <;> simp_all only [mul_zero,mul_one]

lemma lift_dual [Fintype α] [DecidableEq α] (hr : Function.Injective r)
    {U G : α → ι → R} {d : R} (hd : d ≠ 0)
    (h : ∀ a b, U a ⬝ᵥ G b = if a = b then d else 0) :
    LinearIndependent F (change r U) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf b
  have hh (a : α) : change r U a ⬝ᵥ (r ∘ G b) = if a = b then r d else 0 := by
    have hu := congrArg r (h a b)
    simpa only [dotProduct,map_sum,map_mul,change,Function.comp_apply,apply_ite r,map_zero] using hu
  have he := congrArg (fun x => x ⬝ᵥ (r ∘ G b)) hf
  simp only [sum_dotProduct,smul_dotProduct,hh,smul_eq_mul,zero_dotProduct,mul_ite,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  exact (mul_eq_zero.mp he).resolve_right ((map_ne_zero_iff r hr).mpr hd)

def annihilates (A : κ → ι → R) (z : ι → R) : Prop := ∀ j, A j ⬝ᵥ z = 0

lemma restrict_rows {A : κ → ι → R} (hr : Function.Injective r) {u : α → κ}
    [Fintype α] (hu : LinearIndependent F (change r (A ∘ u)))
    (hs : rowRank r A ≤ Fintype.card α) {v : ι → R} (hv : annihilates (A ∘ u) v) :
    annihilates A v := by
  have he : Submodule.span F (Set.range (change r (A ∘ u))) =
      Submodule.span F (Set.range (change r A)) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_
    · rintro _ ⟨i,rfl⟩
      exact ⟨u i,rfl⟩
    rw [finrank_span_eq_card hu]
    exact hs
  have hz : ∀ x ∈ Submodule.span F (Set.range (change r (A ∘ u))), x ⬝ᵥ (r ∘ v) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,rfl⟩ := hy
      simpa only [dotProduct,map_sum,map_mul,change,Function.comp_apply,map_zero]
        using congrArg r (hv a)
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,zero_add]
    | smul a x _ hx => rw [smul_dotProduct,hx,smul_zero]
  rw [he] at hz
  intro j
  apply hr
  simpa only [dotProduct,map_sum,map_mul,change,Function.comp_apply,map_zero]
    using hz _ (Submodule.subset_span (Set.mem_range_self j))

def projector [Fintype α] [DecidableEq ι] (U G : α → ι → R) (d : R) (i : ι) :=
  d • (Pi.single i (1 : R) : ι → R) - ∑ a, U a i • G a

lemma kills [Fintype α] [DecidableEq α] [DecidableEq ι]
    {U G : α → ι → R} {d : R} (h : ∀ a b, U a ⬝ᵥ G b = if a = b then d else 0)
    (i : ι) : annihilates U (projector U G d i) := by
  intro a
  simp only [projector,dotProduct_sub,dotProduct_smul,dotProduct_single_one,dotProduct_sum,
    h,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [mul_comm,sub_self]

lemma on_kernel [Fintype α] [DecidableEq ι]
    {U : α → ι → R} (G : α → ι → R) (d : R) {z : ι → K}
    (hz : annihilates (change p U) z) :
    ∑ i, z i • (p ∘ projector U G d i) = p d • z := by
  funext k
  simp only [projector,Function.comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Pi.single_apply,map_sub,map_sum,map_mul,apply_ite p,map_zero,
    mul_ite,mul_one,mul_zero,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have he (a : α) : ∑ i, z i * (p (U a i) * p (G a k)) = 0 := by
    have hz' : (∑ i, p (U a i) * z i) = 0 := hz a
    simp_rw [← mul_assoc,← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => mul_comm (z i) (p (U a i)),hz',zero_mul]
  rw [Finset.sum_comm,Finset.sum_eq_zero (fun a _ => he a),sub_zero,mul_comm]

theorem project_relations {A : κ → ι → R} (hr : Function.Injective r)
    (hs : rowRank r A ≤ rowRank p A) :
    ∃ (d : R) (P : ι → ι → R), p d ≠ 0 ∧ (∀ i, annihilates A (P i)) ∧
      ∀ z, annihilates (change p A) z → ∑ i, z i • (p ∘ P i) = p d • z := by
  classical
  obtain ⟨α,u,_,he,hu⟩ := exists_linearIndependent' K (change p A)
  have := hu.finite
  let _ := Fintype.ofFinite α
  obtain ⟨d,G,hd,hG⟩ := dual_rows (p := p) (A ∘ u) hu
  have hh : rowRank r A ≤ Fintype.card α := by
    rw [← finrank_span_eq_card hu,he]
    exact hs
  have hd' : d ≠ 0 := fun h => hd (h ▸ map_zero p)
  refine ⟨d,projector (A ∘ u) G d,hd,fun i =>
    restrict_rows hr (lift_dual hr hd' hG) hh (kills hG i),fun z hz => ?_⟩
  exact on_kernel G d (fun a => hz (u a))

end Gromov.Differential.Relations
end
