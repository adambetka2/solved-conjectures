module

public import Gromov.EqualMetrics.NullPlane

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Module Gromov.Pencil

structure FlatData (J : First n q) (B : Second n q) : Prop where
  inj : Function.Injective (fun u => (J u).1)
  gram : ∀ u v, splitDot (J u) (J v) = 0
  tangent : ∀ z v u, splitDot (J u) (B z v) = 0
  symm : ∀ z v, B z v = B v z
  gauss : ∀ a b u v, splitDot (B a u) (B b v) = splitDot (B b u) (B a v)

variable {J : First n q} {B : Second n q}

def slices (J : First n q) (B : Second n q) :
    (ℝ × R n) →ₗ[ℝ] (R n × R n) →ₗ[ℝ] Twin q where
  toFun z := (z.1 • J).coprod (B z.2)
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro u
    simp only [Prod.fst_add,Prod.snd_add,LinearMap.coprod_apply,map_add,LinearMap.add_apply,
      LinearMap.smul_apply,add_smul]
    abel
  map_smul' := by
    intro a y
    apply LinearMap.ext
    intro u
    simp [LinearMap.coprod_apply,smul_add,smul_smul]

lemma slice_one (J : First n q) (B : Second n q) (z : R n) (u : R n × R n) :
    slices J B (1,z) u = J u.1 + B z u.2 := by
  change (1:ℝ) • J u.1 + B z u.2 = _
  rw [one_smul]

lemma choose_slice (J : First n q) (B : Second n q) :
    ∃ z, ∀ e, slices J B (1,z) e = 0 →
      ∀ a, B a e.2 ∈ LinearMap.range (slices J B (1,z)) := by
  obtain ⟨k,⟨c,z⟩,f,hf,hm⟩ := maximal (slices J B)
  let g (i : Fin k) := (c • (f i).1,(f i).2)
  have he : slices J B (1,z) ∘ g = slices J B (c,z) ∘ f := by
    funext i
    rw [Function.comp_apply,slice_one]
    change J (c • (f i).1) + _ = c • J (f i).1 + _
    rw [map_smul]
    rfl
  have hg : LinearIndependent ℝ (slices J B (1,z) ∘ g) := he.symm ▸ hf
  refine ⟨z,fun e h a => ?_⟩
  have hh := tangent hg hm h (0,a)
  change (0:ℝ) • J e.1 + B a e.2 ∈ _ at hh
  rwa [zero_smul,zero_add] at hh

lemma FlatData.radical (p : FlatData J B) (z : R n)
    (hz : ∀ e, slices J B (1,z) e = 0 →
      ∀ a, B a e.2 ∈ LinearMap.range (slices J B (1,z))) :
    let S := nullPart (LinearMap.range (slices J B (1,z)))
    (∀ v, J v ∈ S) ∧ (∀ e, slices J B (1,z) e = 0 → ∀ a, B e.2 a ∈ S) := by
  constructor
  · intro v
    refine ⟨⟨(v,0),by simp [slice_one]⟩,?_⟩
    rintro _ ⟨u,rfl⟩
    rw [slice_one,split_comm,split_add,p.gram,split_comm,p.tangent,zero_add]
  · intro e he a
    rw [p.symm e.2 a]
    refine ⟨hz e he a,?_⟩
    rintro _ ⟨u,rfl⟩
    rw [slice_one,split_comm,split_add,p.tangent,zero_add,p.gauss,split_comm]
    rw [slice_one,add_eq_zero_iff_neg_eq] at he
    rw [← he,← neg_one_smul ℝ,split_smul,p.tangent,mul_zero]

lemma FlatData.slice_bound (p : FlatData J B) (z : R n) :
    size (slices J B (1,z)) + n ≤ q + q := by
  have h : LinearMap.range (slices J B (1,z)) ≤ LinearMap.ker (pull J) := by
    rintro _ ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext i
    change splitDot (slices J B (1,z) u) (J (basisVector i)) = 0
    rw [slice_one,split_add,p.gram,split_comm,p.tangent,zero_add]
  have ho : Function.Surjective (pull J) := by
    intro w
    obtain ⟨v,hv⟩ := left_surj J p.inj w
    exact ⟨(v,0),hv⟩
  have e := (pull J).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ho,finrank_top,finrank_fin_fun,finrank_prod,finrank_fin_fun] at e
  have he : size (slices J B (1,z)) ≤ _ := Submodule.finrank_mono h
  omega

lemma FlatData.slice_cost (p : FlatData J B) (z : R n)
    (hz : ∀ e, slices J B (1,z) e = 0 →
      ∀ a, B a e.2 ∈ LinearMap.range (slices J B (1,z))) (w : Twin q)
    (he : ∀ v ∈ nullPart (LinearMap.range (slices J B (1,z))), splitDot w v = 0) :
    pull J w = 0 ∧ size (difference B w) + n ≤ size (slices J B (1,z)) := by
  let L := slices J B (1,z)
  obtain ⟨hj,hk⟩ := p.radical z hz
  refine ⟨funext (fun i => he _ (hj (basisVector i))),?_⟩
  let D := difference B w
  let P := (LinearMap.snd ℝ (R n) (R n)).comp (LinearMap.ker L).subtype
  have hi : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro e h
    change e.val.2 = 0 at h
    have hu : slices J B (1,z) e.val = 0 := e.property
    rw [slice_one,h,map_zero,add_zero] at hu
    have hv := p.inj (a₁ := e.val.1) (a₂ := 0)
      (congrArg Prod.fst (hu.trans (map_zero J).symm))
    exact Subtype.ext (Prod.ext hv h)
  have hle : LinearMap.range P ≤ LinearMap.ker D := by
    rintro _ ⟨e,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun i => he _ (hk e.val e.property (basisVector i)))
  have hb := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hi] at hb
  have hl := L.finrank_range_add_finrank_ker
  rw [finrank_prod,finrank_fin_fun] at hl
  have hd := D.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at hd
  change size D + n ≤ size L
  unfold size at *
  omega

lemma FlatData.shift (p : FlatData J B) (b : R q) :
    ∃ t : R q, t ⬝ᵥ t ≤ b ⬝ᵥ b ∧ pull J (t,b) = 0 ∧
      size (difference B (t,b)) + 2*n ≤ 2*q := by
  obtain ⟨z,hz⟩ := choose_slice J B
  obtain ⟨t,ht,he⟩ := transport (LinearMap.range (slices J B (1,z))) b
  obtain ⟨hu,hv⟩ := p.slice_cost z hz (t,b) he
  have ha := p.slice_bound z
  exact ⟨t,ht,hu,by omega⟩

end Gromov.EqualMetrics.Normal
end
