module

public import Gromov.Curved.GradedCancel
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential.Fiber

open Gromov.Curved.Descent Gromov.Curved.Conormal

variable {K : Type*} {A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

def discarded (p : A →+* K) (N W : Submodule A M) : Submodule A W :=
  (N ⊔ RingHom.ker p • W).comap W.subtype

abbrev Space (p : A →+* K) (N W : Submodule A M) := W ⧸ discarded p N W

variable {p : A →+* K} {N W : Submodule A M}

def projection (h : ∀ t, p (algebraMap K A t) = t) (N W : Submodule A M) :
    W →ₛₗ[p] Space p N W where
  toFun := Submodule.Quotient.mk
  map_add' _ _ := rfl
  map_smul' a v := by
    change Submodule.Quotient.mk (a • v) = p a • Submodule.Quotient.mk v
    rw [← Submodule.Quotient.mk_smul,← sub_eq_zero,← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    change a • v.val - p a • v.val ∈ N ⊔ RingHom.ker p • W
    rw [← IsScalarTower.algebraMap_smul A (p a) v.val,← sub_smul]
    exact Submodule.mem_sup_right (Submodule.smul_mem_smul
      (by rw [RingHom.mem_ker,map_sub,h,sub_self]) v.property)

theorem finite (h : ∀ t, p (algebraMap K A t) = t) (N : Submodule A M) (hw : W.FG) :
    Module.Finite K (Space p N W) := by
  have : Module.Finite A W := Module.Finite.of_fg hw
  exact Module.Finite.of_surjective (projection h N W) (Submodule.mkQ_surjective _)

theorem positive (h : ∀ t, p (algebraMap K A t) = t) (hw : W.FG) :
    0 < Module.finrank K (Space p N W) ↔ ∃ v ∈ W, v ∉ N ⊔ RingHom.ker p • W := by
  have := finite h N hw
  rw [Module.finrank_pos_iff,Submodule.Quotient.nontrivial_iff]
  constructor
  · intro hn
    by_contra! he
    exact hn (eq_top_iff.mpr fun x _ => he x.val x.property)
  rintro ⟨v,hv,he⟩ hh
  exact he (show (⟨v,hv⟩ : W) ∈ discarded p N W from hh.symm ▸ Submodule.mem_top)

variable {ι : Type*} [Fintype ι]

def generates (p : A →+* K) (N : Submodule A M) (x : ι → W) :=
  W ≤ sat (N ⊔ Submodule.span A (Set.range fun i => (x i).val)) (RingHom.ker_isPrime p)

lemma projection_zero (h : ∀ t, p (algebraMap K A t) = t) (v : W) :
    projection h N W v = 0 ↔ v.val ∈ N ⊔ RingHom.ker p • W :=
  Submodule.Quotient.mk_eq_zero _

theorem spans_iff (h : ∀ t, p (algebraMap K A t) = t) (hw : W.FG) (x : ι → W) :
    Submodule.span K (Set.range fun i => projection h N W (x i)) = ⊤ ↔ generates p N x := by
  let f := projection h N W
  let U := Submodule.span A (Set.range fun i => (x i).val)
  let V := Submodule.span K (Set.range fun i => f (x i))
  have hs (c : ι → A) : (∑ i, c i • x i : W).val = ∑ i, c i • (x i).val := by
    rw [Submodule.coe_sum]
    rfl
  constructor
  · intro he
    have hp := RingHom.ker_isPrime p
    refine Local.eliminate hp hw le_rfl (le_sup_right.trans (le_sat _ _)) ?_
    intro v hv
    let w : W := ⟨v,hv⟩
    have hv' : f w ∈ V := by rw [show V = ⊤ from he]; exact Submodule.mem_top
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv'
    let y := ∑ i, algebraMap K A (c i) • x i
    have hy : y.val ∈ U := (Submodule.mem_span_range_iff_exists_fun A).mpr
      ⟨fun i => algebraMap K A (c i), (hs _).symm⟩
    have hz : f (w - y) = 0 := by
      rw [map_sub,sub_eq_zero]
      simpa only [y,map_sum,map_smulₛₗ,h] using hc.symm
    have hd : v - y.val ∈ N ⊔ RingHom.ker p • W := (projection_zero h _).mp hz
    refine le_sat _ hp ?_
    rw [← sub_add_cancel v y.val]
    exact Submodule.add_mem _ ((sup_le_sup_right (le_sup_left : N ≤ N ⊔ U) _) hd)
      (Submodule.mem_sup_left (Submodule.mem_sup_right hy))
  intro hg
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective (discarded p N W) z
  change f v ∈ V
  obtain ⟨a,ha,ha'⟩ := hg v.property
  obtain ⟨b,hb,d,hd,hd'⟩ := Submodule.mem_sup.mp ha'
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hd
  let y := ∑ i, c i • x i
  have hy : y.val = d := (hs c).trans hc
  have hz : f (a • v - y) = 0 := by
    apply (projection_zero h _).mpr
    change a • v.val - y.val ∈ _
    rw [hy,← hd',add_sub_cancel_right]
    exact Submodule.mem_sup_left hb
  rw [map_sub,sub_eq_zero,map_smulₛₗ] at hz
  have hk : p a ≠ 0 := ha
  rw [← inv_smul_smul₀ hk (f v),hz]
  apply V.smul_mem
  simp only [y,map_sum,map_smulₛₗ]
  exact (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i => p (c i), rfl⟩

theorem minimum (h : ∀ t, p (algebraMap K A t) = t) (hw : W.FG) :
    IsLeast {k : ℕ | ∃ x : Fin k → W, generates p N x} (Module.finrank K (Space p N W)) := by
  have := finite h N hw
  constructor
  · let b := Module.finBasis K (Space p N W)
    choose x hx using fun i => Submodule.mkQ_surjective (discarded p N W) (b i)
    refine ⟨x,(spans_iff h hw x).mp ?_⟩
    rw [show (fun i => projection h N W (x i)) = ⇑b from funext hx]
    exact b.span_eq
  rintro k ⟨x,hx⟩
  have hs := (spans_iff h hw x).mpr hx
  have hc := finrank_range_le_card (R := K) (fun i => projection h N W (x i))
  change Module.finrank K (Submodule.span K _) ≤ _ at hc
  rwa [hs,finrank_top,Fintype.card_fin] at hc

theorem finite_jets [Module.Finite A M] [IsNoetherianRing A]
    (h : ∀ t, p (algebraMap K A t) = t) (k : ℕ) :
    Module.Finite K (M ⧸ (RingHom.ker p ^ k • (⊤ : Submodule A M))) := by
  induction k with
  | zero =>
    have : Subsingleton (M ⧸ (RingHom.ker p ^ 0 • (⊤ : Submodule A M))) :=
      Submodule.Quotient.subsingleton_iff.mpr (by rw [pow_zero,one_smul])
    infer_instance
  | succ k ih =>
    let W := RingHom.ker p ^ k • (⊤ : Submodule A M)
    let N := RingHom.ker p • W
    have hl : N ≤ W := Submodule.smul_le.mpr fun r _ _ hr => W.smul_mem r hr
    have hf := finite h ⊥ (IsNoetherian.noetherian W)
    let a := N.mkQ.comp W.subtype
    have ht : discarded p ⊥ W ≤ LinearMap.ker a := by
      intro v hv
      change Submodule.Quotient.mk v.val = (0 : M ⧸ N)
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (show (⊥ : Submodule A M) ⊔ N ≤ N by simp) hv
    let f := (discarded p ⊥ W).liftQ a ht
    let g := Submodule.factor hl
    have he : Function.Exact f g := by
      intro y
      obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective N y
      constructor
      · intro hx
        have hx' : x ∈ W := (Submodule.Quotient.mk_eq_zero _).mp hx
        exact ⟨Submodule.Quotient.mk (⟨x,hx'⟩ : W),rfl⟩
      rintro ⟨v,hv⟩
      obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
      rw [← hv]
      exact (Submodule.Quotient.mk_eq_zero W).mpr w.property
    rw [pow_succ',Submodule.mul_smul]
    exact Module.Finite.of_exact (f := f.restrictScalars K) (g := g.restrictScalars K)
      he (Submodule.factor_surjective hl)

end Gromov.Differential.Fiber
end
