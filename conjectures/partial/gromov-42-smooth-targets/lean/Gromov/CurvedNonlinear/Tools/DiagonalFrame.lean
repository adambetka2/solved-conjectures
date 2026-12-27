module

public import Gromov.CurvedNonlinear.Tools.RankGrowth
public import Gromov.CurvedNonlinear.Tools.MinimalRelation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Frame

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential
open Relations

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] (p : Pol n q →+* K)
variable {L : Type} [Field L] (j : K →+* L) (ξ : Fin n → L)

lemma transferred_nonzero {f : Symb n q} (hf : eval₂Hom (j.comp p) ξ f ≠ 0) :
    lineEval j ξ (transfer p f) ≠ 0 ∧ MvPolynomial.map p f ≠ 0 := by
  constructor
  · intro h
    apply hf
    have he := at_line j ξ (transfer p f) 1
    rw [h,Polynomial.eval_zero,one_smul,← RingHom.comp_apply,point_transfer] at he
    exact he.symm
  · intro h
    apply hf
    rw [← eval₂Hom_map_hom p ξ j f,h,map_zero]

lemma diagonal_frame (f : Symb n q) (ha : f ∈ ann n q) (k : ℕ) :
    ∃ E : SymSlot n → equation n q, gradedRows (fun _ => k) (principal E) ∧
      ∀ i s, principal E i s = if s = i then homogeneousComponent k f else 0 := by
  classical
  have hh (i : SymSlot n) : Lead (f • basic q i) := ha _
  choose v hv using hh
  let e (i : SymSlot n) : equation n q := ⟨(f • basic q i,v i),hv i⟩
  refine ⟨fun i => gradedPiece (e i) k,fun i s => homogeneousComponent_isHomogeneous _ _,?_⟩
  intro i s
  change homogeneousComponent k ((f • basic q i) s) = _
  by_cases he : s = i <;> simp [basic,he]

variable (E : SymSlot n → equation n q) (f : Symb n q)

theorem diagonal_cover (h : ∀ i s, principal E i s = if s = i then f else 0)
    (hf : lineEval j ξ (transfer p f) ≠ 0) : coversLine p j ξ E := by
  classical
  intro v _
  refine ⟨transfer p f,hf,v,?_⟩
  funext s
  rw [synth_apply,Finset.sum_apply,Finset.sum_eq_single s]
  · simp [rows,h,mul_comm]
  · intro i _ hi
    simp [rows,h,Ne.symm hi]
  · simp

omit [CharZero K] in
theorem diagonal_loss (h : ∀ i s, principal E i s = if s = i then f else 0)
    (hf : MvPolynomial.map p f ≠ 0) (T : Finset (Fin n →₀ ℕ)) : shiftLoss p E T = 0 := by
  classical
  let A := shifts (principal E) T
  have hh : LinearMap.ker (Matrix.of (change p A)).mulVecLin = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro z hz
    have ha : annihilates (change p (shifts (principal E) T)) z :=
      fun j => congrFun (LinearMap.mem_ker.mp hz) j
    rw [shifts_change,← assembled_kernel,LinearMap.mem_ker,Fintype.linearCombination_apply] at ha
    have he (s : SymSlot n) : assemble T z s = 0 := by
      have hw := congrFun ha s
      rw [Finset.sum_apply,Finset.sum_eq_single s] at hw
      · simp only [Pi.smul_apply,smul_eq_mul,Relations.change,h,ite_true,Pi.zero_apply] at hw
        exact (mul_eq_zero.mp hw).resolve_right hf
      · intro i _ hi
        simp [Relations.change,h,Ne.symm hi]
      · simp
    rw [Submodule.mem_bot]
    funext ⟨s,a⟩
    have hh := congrArg (fun u : MvPolynomial (Fin n) K => u.coeff a.val) (he s)
    rw [assemble_apply,coeff_sum,Finset.sum_eq_single a] at hh
    · simpa [coeff_monomial] using hh
    · intro b _ hb
      simp [coeff_monomial,Subtype.val_injective.ne (Ne.symm hb)]
    · simp
  have hs := rank_nullity p A
  rw [hh,finrank_bot,add_zero] at hs
  have hg := rank_nullity (genericPoint n q) A
  exact Nat.sub_eq_zero_of_le (show rowRank (genericPoint n q) A ≤ rowRank p A by omega)

def exactCover : Prop :=
  ∃ (E : SymSlot n → equation n q) (k : ℕ), gradedRows (fun _ => k) (principal E) ∧
    coversLine p j ξ E ∧ ∀ T, shiftLoss p E T = 0

theorem exact_of_outside (ho : ¬ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ)) :
    exactCover p j ξ := by
  obtain ⟨f,ha,hf⟩ := Set.not_subset.mp ho
  have hk : ∃ k, eval₂Hom (j.comp p) ξ (homogeneousComponent k f) ≠ 0 := by
    by_contra! h
    apply hf
    change eval₂Hom (j.comp p) ξ f = 0
    rw [← sum_homogeneousComponent f,map_sum]
    exact Finset.sum_eq_zero (fun k _ => h k)
  obtain ⟨k,hk⟩ := hk
  obtain ⟨E,hw,he⟩ := diagonal_frame f ha k
  obtain ⟨hl,hm⟩ := transferred_nonzero p j ξ hk
  exact ⟨E,k,hw,diagonal_cover p j ξ E _ he hl,diagonal_loss p E _ he hm⟩

theorem exactCover.savings (h : exactCover p j ξ) :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q) (w : ι → ℕ),
      gradedRows w (principal E) ∧ coversLine p j ξ E ∧ Frame.savings p E := by
  obtain ⟨E,k,hw,hc,he⟩ := h
  refine ⟨_,inferInstance,E,fun _ => k,hw,hc,fun b => ?_⟩
  have ht := Finsupp.finite_of_degree_le (σ := Fin n) b
  exact ⟨b,ht.toFinset,fun m hm => ht.mem_toFinset.mpr hm,by rw [he,zero_add]⟩

end Gromov.CurvedNonlinear.Characteristic.Frame
end
