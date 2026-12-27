module

public import Gromov.CurvedNonlinear.Remaining.TaylorSupport

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

def mapped (p : Pol n q →+* K) : Submodule (symbols n K) (VecS n (coeffRing n K)) :=
  Submodule.span (symbols n K) {w | ∃ v ∈ Graded.leading n q, w = transfer p ∘ v}

abbrev original (p : Pol n q →+* K) := VecS n (coeffRing n K) ⧸ mapped p

def axis (K : Type) [Field K] (s : SymSlot n) : VecS n (coeffRing n K) :=
  Pi.single s 1

lemma transfer_basic (s : SymSlot n) (f : Symb n q) :
    transfer p ∘ (f • Graded.basic q s) = transfer p f • axis K s := by
  funext t
  by_cases h : t = s <;> simp [h,axis,Graded.basic]

theorem mapped_ann (p : Pol n q →+* K) {f : Symb n q} (hf : f ∈ ann n q) :
    transfer p f ∈ Module.annihilator (symbols n K) (original p) := by
  rw [Module.mem_annihilator]
  intro x
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero]
  have hv : ∑ s, v s • axis K s = v := by
    funext t
    simp [Finset.sum_apply,axis,Pi.single_apply]
  rw [← hv,Finset.smul_sum]
  refine Submodule.sum_mem _ (fun s _ => ?_)
  rw [smul_comm]
  exact (mapped p).smul_mem _ (Submodule.subset_span
    ⟨_,hf (Graded.basic q s),(transfer_basic s f).symm⟩)

def centre (ξ : Fin n → K) : symbols n K →+* K :=
  eval₂Hom MvPowerSeries.constantCoeff ξ

variable {ξ : Fin n → K}

lemma at_centre (f : Symb n q) : centre ξ (transfer p f) = eval₂Hom p ξ f := by
  have he : (centre ξ).comp (transfer p) = eval₂Hom p ξ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,transfer,map_C,centre,eval₂Hom_C,eval₂Hom_C,expand,Slice.pull,
        Slice.base_const]
    intro i
    rw [RingHom.comp_apply,transfer,map_X,centre,eval₂Hom_X',eval₂Hom_X']
  exact DFunLike.congr_fun he f

lemma descend (hf : Slice.Fractions (eval₂Hom p ξ))
    {w : VecS n (coeffRing n K)} (hw : w ∈ mapped p) :
    ∃ d v, eval₂Hom p ξ d ≠ 0 ∧ v ∈ Graded.leading n q ∧
      ∀ s, eval₂Hom p ξ (v s) = eval₂Hom p ξ d * centre ξ (w s) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v,hv,rfl⟩ := hw
    exact ⟨1,v,by simp,hv,by simp [at_centre]⟩
  | zero => exact ⟨1,0,by simp,Submodule.zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,u,ha,hu,eu⟩ := hx
    obtain ⟨b,v,hb,hv,ev⟩ := hy
    refine ⟨a*b,b • u + a • v,by rw [map_mul]; exact mul_ne_zero ha hb,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv),fun s => ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,eu,ev]
    ring
  | smul a w _ ih =>
    obtain ⟨d,v,hd,hv,ev⟩ := ih
    obtain ⟨b,c,hb,hc⟩ := hf (centre ξ a)
    refine ⟨b*d,c • v,by rw [map_mul]; exact mul_ne_zero hb hd,Submodule.smul_mem _ _ hv,fun s => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,hc,ev]
    ring

theorem centre_support (hf : Slice.Fractions (eval₂Hom p ξ))
    (ha : ann n q ≤ RingHom.ker (eval₂Hom p ξ)) :
    Module.annihilator (symbols n K) (original p) ≤ RingHom.ker (centre ξ) := by
  intro F hF
  by_contra hn
  obtain ⟨a,b,ha',hb⟩ := hf (centre ξ F)
  let J := RingHom.ker (eval₂Hom p ξ)
  have hj : J.IsPrime := RingHom.ker_isPrime _
  have ht : (⊤ : Submodule (Symb n q) (Vec n q)) ≤ sat (Graded.leading n q) hj := by
    apply Local.eliminate (J := ⊤) hj Module.Finite.fg_top le_rfl
    · rw [sup_top_eq]; exact le_sat _ hj
    intro w _
    have hw : F • (transfer p ∘ w) ∈ mapped p := by
      rw [← Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_smul]
      exact Module.mem_annihilator.mp hF _
    obtain ⟨d,v,hd,hv,ev⟩ := descend hf hw
    have hc : d*b ∉ J := by
      rw [RingHom.mem_ker,map_mul,hb]
      exact mul_ne_zero hd (mul_ne_zero ha' hn)
    refine ⟨d*b,hc,Submodule.mem_sup.mpr ⟨a • v,Submodule.smul_mem _ _ hv,
      (d*b) • w - a • v,?_,add_sub_cancel _ _⟩⟩
    rw [← Graded.basis_sum ((d*b) • w - a • v)]
    refine Submodule.sum_mem _ (fun s _ => Submodule.smul_mem_smul ?_ Submodule.mem_top)
    rw [RingHom.mem_ker,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      map_sub,map_mul,map_mul,map_mul,ev,hb,Pi.smul_apply,smul_eq_mul,map_mul,
      Function.comp_apply,at_centre]
    ring
  exact annihilator_le hj (e := Graded.basic q)
    (fun s => ht (Submodule.mem_top : Graded.basic q s ∈ ⊤)) (fun _ h => ha (Graded.ann_of h))

theorem no_deformation (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hξ : ξ ≠ 0)
    (hf : Slice.Fractions (eval₂Hom p ξ)) (ha : ann n q ≤ RingHom.ker (eval₂Hom p ξ)) :
    IsEmpty (FirstOrderDeform (starDataS (S := coeffRing n K) (n := n) shift) (original p)) := by
  have : Module.Finite (symbols n K) (original p) :=
    Module.Finite.of_surjective (Submodule.mkQ (mapped p)) (Submodule.mkQ_surjective _)
  refine ⟨fun D => ?_⟩
  have hm : Contains ((Module.annihilator (symbols n K) (original p)).comap (transfer p)) :=
    fun c d hc => mapped_ann p (minor_mem c d hc)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
  obtain ⟨k,hk⟩ := finite_type hn hq hu ht D hm i
  have he := centre_support hf ha hk
  rw [RingHom.mem_ker,map_pow,centre,eval₂Hom_X'] at he
  exact pow_ne_zero k hi he

end Gromov.CurvedNonlinear.Characteristic
end
