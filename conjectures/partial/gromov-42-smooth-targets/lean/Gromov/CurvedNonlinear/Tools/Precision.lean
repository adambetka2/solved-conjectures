module

public import Gromov.CurvedNonlinear.Tools.RelationFiber
public import Mathlib.RingTheory.Filtration

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential.Precision

open Gromov.Curved.Descent Gromov.Curved.Conormal

variable {B E F : Type*} [CommRing B] [IsNoetherianRing B] [AddCommGroup E] [Module B E]
    [AddCommGroup F] [Module B F]

theorem window (I : Ideal B) (H : Submodule B E) {U : Submodule B E} (hu : U.FG) :
    ∃ c : ℕ, ∀ d : ℕ, I ^ (d+c) • U ⊓ H ≤ I ^ d • H := by
  have := Module.Finite.of_fg hu
  obtain ⟨c,hc⟩ := I.exists_pow_inf_eq_pow_smul (H.comap U.subtype)
  refine ⟨c,fun d => ?_⟩
  have he := congrArg (Submodule.map U.subtype) (hc (d+c) (by omega))
  rw [Submodule.map_inf _ U.subtype_injective,Submodule.map_smul'',Submodule.map_subtype_top,
    Submodule.map_comap_subtype,Submodule.map_smul'',Nat.add_sub_cancel] at he
  have hl : I ^ (d+c) • U ≤ U :=
    Submodule.smul_le.mpr fun a _ _ hx => U.smul_mem a hx
  rw [← inf_assoc,inf_eq_left.mpr hl] at he
  rw [he]
  refine Submodule.smul_mono le_rfl ?_
  exact (Submodule.map_mono inf_le_right).trans (by rw [Submodule.map_comap_subtype]; exact inf_le_right)

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module A M] {p : A →+* K}

theorem truncate (h : ∀ t, p (algebraMap K A t) = t) (N : Submodule A M) (d : ℕ) :
    sat N (RingHom.ker_isPrime p) ≤ N ⊔ RingHom.ker p ^ d • ⊤ := by
  intro v hv
  obtain ⟨a,ha,he⟩ := hv
  let b := algebraMap K A (p a)⁻¹
  let z := 1 - b*a
  have hz : z ∈ RingHom.ker p := by
    rw [RingHom.mem_ker,show z = 1 - algebraMap K A (p a)⁻¹ * a from rfl,map_sub,map_one,map_mul,h,inv_mul_cancel₀ ha,sub_self]
  have hw (k : ℕ) : v - z ^ k • v ∈ N := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := N.add_mem (N.smul_mem b he) (N.smul_mem z ih)
      have heq : b • a • v + z • v = v := by
        rw [show z = 1 - b*a from rfl,sub_smul,one_smul,mul_smul,add_sub_cancel]
      rw [smul_sub,← mul_smul z,← add_sub_assoc,heq,← pow_succ'] at hh
      exact hh
  exact Submodule.mem_sup.mpr ⟨_,hw d,_,Submodule.smul_mem_smul
    (Ideal.pow_mem_pow hz _) Submodule.mem_top,sub_add_cancel _ _⟩

theorem test [IsNoetherianRing A] [Module.Finite A M]
    (h : ∀ t, p (algebraMap K A t) = t) (W : Submodule A M) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ N : Submodule A M, N ≤ W →
      (W ≤ sat N (RingHom.ker_isPrime p) ↔ W ≤ N ⊔ RingHom.ker p ^ d • ⊤) := by
  obtain ⟨k,hk⟩ := window (RingHom.ker p) W (Module.Finite.fg_top (R := A) (M := M))
  refine ⟨1+k,fun d hd N hn => ⟨fun h' => h'.trans (truncate h N d),fun h' => ?_⟩⟩
  have hp := RingHom.ker_isPrime p
  refine Local.eliminate hp (IsNoetherian.noetherian W) le_rfl (le_sup_right.trans (le_sat _ _)) ?_
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (h' hv)
  have hy' : y ∈ W := by simpa using W.sub_mem hv (hn hx)
  have hu : y ∈ RingHom.ker p ^ 1 • W :=
    hk 1 ⟨Submodule.smul_mono (Ideal.pow_le_pow_right hd) le_rfl hy,hy'⟩
  rw [pow_one] at hu
  exact le_sat _ hp (Submodule.add_mem_sup hx hu)

omit [IsNoetherianRing B] in
theorem finite_cover {ι : Type*} (W : Submodule B E) (hw : W.FG)
    (T : Finset ι → Submodule B E) (ht : Monotone T) (hl : ∀ t, T t ≤ W)
    (he : ∀ x ∈ W, ∃ t, x ∈ T t) :
    ∃ t, ∀ u, t ⊆ u → T u = W := by
  classical
  obtain ⟨s,rfl⟩ := hw
  choose f hf using fun i : ↥s => he i.val (Submodule.subset_span i.property)
  refine ⟨Finset.univ.biUnion f,fun u hu => le_antisymm (hl u) (Submodule.span_le.mpr ?_)⟩
  intro v hv
  let i : ↥s := ⟨v,hv⟩
  have hh : f i ⊆ u := fun _ h => hu (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
  exact ht hh (hf i)

theorem repair [Module.Finite B E] (I : Ideal B) (H : Submodule B E)
    (G : E → F → Prop) (add : ∀ {u v x y}, G u v → G x y → G (u+x) (v+y))
    (sub : ∀ {u v x y}, G u v → G x y → G (u-x) (v-y))
    (proj : ∀ u, u ∈ H ↔ ∃ v, G u v)
    (scale : ∀ d : ℕ, ∀ a ∈ I ^ (d+1), ∀ u v, G u v →
      ∃ w ∈ I ^ d • (⊤ : Submodule B F), G (a • u) w) :
    ∃ c : ℕ, ∀ (d : ℕ) (u : E) (v : F), G u v → u ∈ I ^ (d+c) • (⊤ : Submodule B E) →
      ∃ w, G 0 w ∧ v - w ∈ I ^ d • (⊤ : Submodule B F) := by
  obtain ⟨k,hk⟩ := window I H (Module.Finite.fg_top (R := B) (M := E))
  refine ⟨1+k,fun d u v hg hu => ?_⟩
  rw [← add_assoc] at hu
  have he : u ∈ I ^ (d+1) • H := hk (d+1) ⟨hu,(proj u).mpr ⟨v,hg⟩⟩
  have hh : ∃ y ∈ I ^ d • (⊤ : Submodule B F), G u y := by
    refine Submodule.smul_induction_on he ?_ ?_
    · intro a ha x hx
      obtain ⟨y,hy⟩ := (proj x).mp hx
      exact scale d a ha x y hy
    rintro a b ⟨x,hx,h⟩ ⟨y,hy,h'⟩
    exact ⟨_,Submodule.add_mem _ hx hy,add h h'⟩
  obtain ⟨y,hy,h⟩ := hh
  exact ⟨v-y,by simpa only [sub_self] using sub hg h,by rwa [sub_sub_cancel]⟩

theorem dual_lift {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (G : Submodule K (X × Y)) (U : Submodule K X) (f : Y →ₗ[K] K) :
    (∀ x y, (x,y) ∈ G → x ∈ U → f y = 0) ↔
    ∃ g : X →ₗ[K] K, (∀ x ∈ U, g x = 0) ∧ ∀ x y, (x,y) ∈ G → g x = f y := by
  constructor
  · intro h
    let a := U.mkQ.comp ((LinearMap.fst K X Y).comp G.subtype)
    let b := f.comp ((LinearMap.snd K X Y).comp G.subtype)
    obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective a.rangeRestrict a.range_rangeRestrict
    obtain ⟨g,hg⟩ := (b.comp s).exists_extend
    refine ⟨g.comp U.mkQ,fun x hx => ?_,fun x y hxy => ?_⟩
    · rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero _ |>.mpr hx,map_zero]
    let z : G := ⟨(x,y),hxy⟩
    let t := a.rangeRestrict z
    have hu : a (s t - z) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val (DFunLike.congr_fun hs t)
    have hh : b (s t - z) = 0 :=
      h _ _ (s t - z).property ((Submodule.Quotient.mk_eq_zero _).mp hu)
    rw [map_sub,sub_eq_zero] at hh
    exact (DFunLike.congr_fun hg t).trans hh
  rintro ⟨g,hg,he⟩ x y hxy hx
  rw [← he x y hxy,hg x hx]

end Gromov.Differential.Precision
end
