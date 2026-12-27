module

public import Gromov.CurvedNonlinear.Remaining.PairDefect

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

abbrev Entry (n : ℕ) := SymSlot n × (Fin n →₀ ℕ)

def entry {R : Type} [CommRing R] (j : Entry n) (u : VecS n R) : R := (u j.1).coeff j.2

def within (T : Finset (Entry n)) (u : Vec n q) := ∀ j ∉ T, entry j u = 0

def boundedPairs (p : Pol n q →+* K) (T : Finset (Entry n)) :
    Submodule (coeffRing n K) (FV n K × FV n K) :=
  Submodule.span (coeffRing n K)
    {w | ∃ u v, Graded.Pair u v ∧ within T u ∧ w = (transfer p ∘ u, transfer p ∘ v)}

variable {T U : Finset (Entry n)}

lemma bounds_mono (p : Pol n q →+* K) (h : T ⊆ U) :
    boundedPairs p T ≤ boundedPairs p U := by
  apply Submodule.span_mono
  rintro w ⟨u,v,hu,ht,rfl⟩
  exact ⟨u,v,hu,fun j hj => ht j (fun he => hj (h he)),rfl⟩

omit [CharZero K] in
lemma scalar (c : coeffRing n K) (w : FV n K) :
    (C c : symbols n K) • w = c • w := by
  funext s
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,MvPolynomial.smul_eq_C_mul]

lemma finite_pairs {x y : FV n K} (h : Combination p x y) :
    ∃ T, (x,y) ∈ boundedPairs p T := by
  induction h with
  | @generator u v h =>
    let T := Finset.univ.biUnion (fun s => (u s).support.image (fun i => (s,i)))
    refine ⟨T,Submodule.subset_span ⟨u,v,h,fun j hj => ?_,rfl⟩⟩
    by_contra hn
    exact hj (Finset.mem_biUnion.mpr ⟨j.1,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨j.2,mem_support_iff.mpr hn,rfl⟩⟩)
  | add _ _ h g =>
    obtain ⟨T,hT⟩ := h
    obtain ⟨U,hU⟩ := g
    exact ⟨T ∪ U,Submodule.add_mem _ (bounds_mono p Finset.subset_union_left hT)
      (bounds_mono p Finset.subset_union_right hU)⟩
  | scale _ a h =>
    obtain ⟨T,hT⟩ := h
    rw [scalar,scalar]
    exact ⟨T,Submodule.smul_mem _ a hT⟩

lemma exchange_entry {R : Type} [CommRing R] (i : Entry n) (c : R)
    (u : VecS n R) : entry i ((C c : SymbS n R) • u) = c * entry i u := by
  rw [entry,Pi.smul_apply,smul_eq_mul,coeff_C_mul]
  rfl

def cancelRow (p : Pol n q →+* K) (j : Entry n) (a b : Vec n q) :
    (FV n K × FV n K) →ₗ[coeffRing n K] (FV n K × FV n K) where
  toFun w := expand p (entry j a) • w - entry j w.1 • (transfer p ∘ a,transfer p ∘ b)
  map_add' x y := by
    simp only [Prod.fst_add,entry,Pi.add_apply,AddMonoidAlgebra.coeff_add,add_apply,smul_add,add_smul]
    abel
  map_smul' c w := by
    have hc : entry j (c • w.1) = c * entry j w.1 := by rw [← scalar,exchange_entry]
    simp only [RingHom.id_apply,Prod.smul_fst,hc,smul_sub,mul_smul]
    rw [smul_comm (expand p _)]

lemma expand_sub (c d : Pol n q) (u v : Vec n q) :
    transfer p ∘ ((C c : Symb n q) • u - (C d : Symb n q) • v) =
      expand p c • (transfer p ∘ u) - expand p d • (transfer p ∘ v) := by
  rw [← scalar,← scalar]
  funext s
  simp [transfer]

lemma eliminate_entry (j : Entry n) (p : Pol n q →+* K) {a b : Vec n q}
    (h : Graded.Pair a b) (ha : within T a) [DecidableEq (Entry n)] :
    boundedPairs p T ≤ (boundedPairs p (T.erase j)).comap (cancelRow p j a b) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,v,hu,ht,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap]
  refine Submodule.subset_span ⟨_,_,(hu.const (entry j a)).sub (h.const (entry j u)),?_,?_⟩
  · intro l hl
    have hh : entry l ((C (entry j a) : Symb n q) • u - (C (entry j u) : Symb n q) • a) =
        entry j a * entry l u - entry j u * entry l a := by
      rw [← exchange_entry,← exchange_entry]
      simp only [entry,Pi.sub_apply,AddMonoidAlgebra.coeff_sub,sub_apply]
    rw [hh]
    by_cases he : l = j
    · rw [he,mul_comm,sub_self]
    have hn : l ∉ T := fun ht => hl (Finset.mem_erase.mpr ⟨he,ht⟩)
    rw [ht l hn,ha l hn,mul_zero,mul_zero,sub_zero]
  · have he : entry j (transfer p ∘ u) = expand p (entry j u) := by
      rw [entry,Function.comp_apply,transfer,coeff_map]; rfl
    rw [expand_sub,expand_sub]
    simp only [cancelRow,LinearMap.coe_mk,AddHom.coe_mk]
    rw [he]
    rfl

def silentLevel (P : Ideal (Pol n q)) (T : Finset (Entry n)) :=
  ∀ u v, Graded.Pair u v → within T u → ∀ j, entry j u ∈ P

def failsAt (p : Pol n q →+* K) (W : Submodule (symbols n K) (FV n K)) (T : Finset (Entry n)) :=
  ∃ v, ((0 : FV n K),v) ∈ boundedPairs p T ∧ v ∉ W

theorem silent_level {W : Submodule (symbols n K) (FV n K)}
    (h : ∃ v, Combination p 0 v ∧ v ∉ W) :
    ∃ T, silentLevel (RingHom.ker p) T ∧ failsAt p W T := by
  classical
  obtain ⟨v,hv,hn⟩ := h
  obtain ⟨T,ht⟩ := finite_pairs hv
  have hh : failsAt p W T := ⟨v,ht,hn⟩
  clear v hv hn ht
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hs : silentLevel (RingHom.ker p) T
    · exact ⟨T,hs,hh⟩
    unfold silentLevel at hs
    push Not at hs
    obtain ⟨a,b,hab,ha,j,hj⟩ := hs
    have hu : IsUnit (expand p (entry j a)) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff,expand,Slice.pull,Slice.base_const]
      exact isUnit_iff_ne_zero.mpr hj
    have hjT : j ∈ T := by
      by_contra hn
      exact hj (by rw [ha j hn]; exact Ideal.zero_mem _)
    apply ih (T.erase j) (Finset.erase_ssubset hjT)
    obtain ⟨v,hv,hn⟩ := hh
    have he := eliminate_entry j p hab ha hv
    rw [Submodule.mem_comap] at he
    have he' : cancelRow p j a b (0,v) = (0,expand p (entry j a) • v) := by
      simp [cancelRow,entry]
    rw [he'] at he
    refine ⟨_,he,fun hh => hn ?_⟩
    obtain ⟨z,hz⟩ := hu.exists_left_inv
    have hc := W.smul_mem (C z) hh
    rwa [scalar,← mul_smul,hz,one_smul] at hc

theorem polynomial_defect {W : Submodule (symbols n K) (FV n K)}
    (h : ∃ v, Combination p 0 v ∧ v ∉ W) :
    ∃ u v, Graded.Pair u v ∧ (∀ j, entry j u ∈ RingHom.ker p) ∧
      transfer p ∘ v ∉ W := by
  obtain ⟨T,hs,w,hw,hn⟩ := silent_level h
  by_contra! hh
  apply hn
  change ((0 : FV n K),w).2 ∈ W
  generalize ((0 : FV n K),w) = z at hw ⊢
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,v,hv,hu,rfl⟩ := hz
    exact hh u v hv (hs u v hv hu)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a _ _ ih =>
    rw [Prod.smul_snd,← scalar]
    exact Submodule.smul_mem _ _ ih

end Gromov.CurvedNonlinear.Characteristic
end
