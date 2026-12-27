module

public import Gromov.CurvedNonlinear.Remaining.UniformCorrection
public import Gromov.CurvedNonlinear.Tools.Specialization

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}

open Gromov.Differential.Specialization

variable {K L : Type} [Field K] [CharZero K] [Field L] {p : Pol n q →+* K}
    {j : K →+* L} {ξ : Fin n → L}

def point (j : K →+* L) (ξ : Fin n → L) : symbols n K →+* L :=
  eval₂Hom (j.comp MvPowerSeries.constantCoeff) ξ

lemma point_transfer (j : K →+* L) (p : Pol n q →+* K) (ξ : Fin n → L) :
    (point j ξ).comp (transfer p) = eval₂Hom (j.comp p) ξ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,transfer,map_C,point,eval₂Hom_C,eval₂Hom_C,RingHom.comp_apply,
      expand,Slice.pull,Slice.base_const]
    rfl
  intro i
  rw [RingHom.comp_apply,transfer,map_X,point,eval₂Hom_X',eval₂Hom_X']

theorem support_iff (p : Pol n q →+* K) (j : K →+* L) (ξ : Fin n → L) :
    Module.annihilator (symbols n K) (original p) ≤ RingHom.ker (point j ξ) ↔
      ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ) := by
  rw [← point_transfer]
  constructor
  · exact fun hg _ h => hg (mapped_ann p h)
  intro ha f hf
  by_contra hn
  have hh : ∀ w : Vec n q, f • (transfer p ∘ w) ∈ mapped p := by
    intro w
    rw [← Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_smul]
    exact Module.mem_annihilator.mp hf _
  have he := local_span (σ := transfer p) (φ := point j ξ) (U := Graded.leading n q) hn hh
  exact annihilator_le (RingHom.ker_isPrime _) (e := Graded.basic q)
    (fun s => he Submodule.mem_top) (fun _ hw => ha (Graded.ann_of hw))

def lineEval (j : K →+* L) (ξ : Fin n → L) : symbols n K →+* Polynomial L :=
  eval₂Hom (Polynomial.C.comp (j.comp MvPowerSeries.constantCoeff))
    (fun i => Polynomial.X * Polynomial.C (ξ i))

omit [CharZero K] in
lemma at_line (j : K →+* L) (ξ : Fin n → L) (f : symbols n K) (z : L) :
    Polynomial.eval z (lineEval j ξ f) = point j (z • ξ) f := by
  have he : (Polynomial.evalRingHom z).comp (lineEval j ξ) = point j (z • ξ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [lineEval,point]
    intro i
    simp [lineEval,point]
    exact mul_comm _ _
  exact DFunLike.congr_fun he f

theorem rescaled_line (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ))
    {f : symbols n K} (D : FirstOrderDeform (rescale f) (original p)) :
    lineEval j ξ f = 0 := by
  have : CharZero L := (RingHom.charZero_iff j.injective).mp inferInstance
  have : Infinite L := Infinite.of_injective (algebraMap ℚ L)
    (algebraMap ℚ L).injective
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : L))).mono ?_
  rintro z ⟨_,hz'⟩
  change Polynomial.eval z (lineEval j ξ f) = 0
  rw [at_line]
  have hu : z • ξ ≠ 0 := smul_ne_zero (show z ≠ 0 from hz') hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have hx : X i ∉ RingHom.ker (point j (z • ξ)) := by
    rw [RingHom.mem_ker,point,eval₂Hom_X']
    exact hi
  exact rescaled_support hn hq ht (RingHom.ker_isPrime (point j (z • ξ)))
    ((support_iff _ _ _).mpr (fun a hh => SymbolPair.scale_ann (fun _ hw => ha hw) _ a hh)) hx D

theorem over_line (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ))
    {f : symbols n K} (h : ∀ v ∈ vertical p, f • v ∈ mapped p) :
    lineEval j ξ f = 0 :=
  rescaled_line hn hq ht hz ha (weightedDeformation h)

def dependent (p : Pol n q →+* K) (z : Fin n → K) :=
  mapped p ⊔ RingHom.ker (centre z) • vertical p

lemma vertical_fg (p : Pol n q →+* K) : (vertical p).FG := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  exact IsNoetherian.noetherian _

theorem independent_along (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ)) (t : L) :
    ∃ v ∈ vertical p, v ∉ mapped p ⊔ RingHom.ker (point j (t • ξ)) • vertical p := by
  by_contra! h
  have hj := RingHom.ker_isPrime (point j (t • ξ))
  have hl : vertical p ≤ sat (mapped p) hj := by
    refine Local.eliminate hj (vertical_fg p) le_rfl ?_ ?_
    · exact le_sup_right.trans (le_sat _ _)
    exact fun v hv => le_sat _ hj (h v hv)
  obtain ⟨f,hm,he⟩ := clear_finite hj (vertical_fg p) hl
  apply hm
  rw [RingHom.mem_ker,← at_line,over_line hn hq ht hz ha he,Polynomial.eval_zero]

omit [CharZero K] in
lemma point_map (j : K →+* L) (η : Fin n → K) :
    point j (j ∘ η) = j.comp (centre η) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [point,centre]
  intro i
  simp [point,centre]

omit [CharZero K] in
theorem lifted_direction (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p) :
    ∃ (E : Type) (_ : Field E) (k : K →+* E) (z : Fin n → E), z ≠ 0 ∧
      ann n q ≤ RingHom.ker (eval₂Hom (k.comp p) z) := by
  obtain ⟨F,hF,r,η,hr,hη,ha⟩ := supported hn hq (RingHom.ker_isPrime p) hi ht
  obtain ⟨E,hE,i,k,hik⟩ := common_field hr
  have hz : i ∘ η ≠ 0 := by
    intro he
    apply hη
    funext a
    apply i.injective
    rw [Pi.zero_apply,map_zero]
    exact congrFun he a
  have hh : eval₂Hom (k.comp p) (i ∘ η) = i.comp (eval₂Hom r η) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eval₂Hom_C,RingHom.comp_apply,RingHom.comp_apply,eval₂Hom_C,hik]
    intro a
    simp only [eval₂Hom_X',RingHom.comp_apply,Function.comp_apply]
  have hb : ann n q ≤ RingHom.ker (eval₂Hom (k.comp p) (i ∘ η)) := by
    rw [hh]
    intro a h
    rw [RingHom.mem_ker,RingHom.comp_apply,ha _ h,map_zero]
  exact ⟨E,hE,k,_,hz,hb⟩

theorem independent_at_zero (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p) :
    ∃ v ∈ vertical p, v ∉ dependent p 0 := by
  obtain ⟨E,hE,k,z,hz,hb⟩ := lifted_direction hn hq ht hi
  have he : RingHom.ker (point k ((0 : E) • z)) = RingHom.ker (centre (0 : Fin n → K)) := by
    rw [zero_smul,show (0 : Fin n → E) = k ∘ (0 : Fin n → K) by ext; simp,point_map]
    ext a
    rw [RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff k k.injective]
  have hd := independent_along hn hq ht hz hb 0
  rw [he] at hd
  exact hd

end Gromov.CurvedNonlinear.Characteristic
end
