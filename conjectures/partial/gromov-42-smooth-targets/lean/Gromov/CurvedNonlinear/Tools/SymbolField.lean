module

public import Gromov.CurvedNonlinear.Tools.PhaseExclusion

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

abbrev sourceRows (p : Pol n q →+* K) := Extension.readRow p ∘ row

def symbolAnn (L : Extension.Horizontal p) : Ideal (Symb n q) :=
  (Module.annihilator (SymbS n K) (VecS n K ⧸ leadingS L.D (sourceRows p))).comap
    (MvPolynomial.map p)

lemma source_words (w : Row n q) (l : List (Fin n)) :
    wordDS L.D l (Extension.readRow p w) = Extension.readRow p (wordD q l w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    rw [wordDS,AddMonoidHom.comp_apply]
    change wordDS L.D l (Extension.prolong L i _) = _
    rw [Extension.prolong_read,ih]
    rfl

theorem source_equations : equationsS L.D (sourceRows p) = Extension.systemRows p := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,l,rfl⟩
    rw [sourceRows,Function.comp_apply,source_words]
    exact Extension.read_mem p _ (word_mem row r l)
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨r,l,rfl⟩,rfl⟩
  rw [← source_words]
  exact wordDS_mem L.D (sourceRows p) r l

def unitVec (s : SymSlot n) : VecS n K := Pi.single s 1

theorem symbol_leading {F : Symb n q} :
    F ∈ symbolAnn L ↔ ∀ s, FirstS L.D (sourceRows p) (MvPolynomial.map p F • unitVec s) := by
  rw [symbolAnn,Ideal.mem_comap,Module.mem_annihilator]
  constructor
  · intro h s
    exact leadS_first ((Submodule.Quotient.mk_eq_zero _).mp
      (h (Submodule.Quotient.mk (unitVec s))))
  intro h x
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (MvPolynomial.map p F • u) = 0
  have he : u = ∑ s, u s • unitVec s := by
    funext j
    simp [unitVec,Finset.sum_apply,Pi.single_apply]
  rw [Submodule.Quotient.mk_eq_zero,he,Finset.smul_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [smul_comm]
  exact (leadingS _ _).smul_mem _ (firstS_lead (h s))

theorem into_symbol : ann n q ≤ symbolAnn L := by
  intro F hF
  apply (symbol_leading L).mpr
  intro s d
  obtain ⟨w,hw,he⟩ := (show Lead (F • basic q s) from hF _).first d
  rw [source_equations]
  refine ⟨_,Extension.read_mem p w hw,fun t a ha => ?_⟩
  rw [Extension.read_apply,he _ _ ha]
  by_cases ht : t = s <;> simp [basic,unitVec,ht,coeff_map,apply_ite p]

theorem symbol_layer {F : Symb n q} (h : F ∈ symbolAnn L) (j : ℕ) :
    SymbolPair.layer F j ∈ symbolAnn L := by
  apply (symbol_leading L).mpr
  intro s d
  obtain ⟨w,hw,he⟩ := (symbol_leading L).mp h s d
  refine ⟨if d = j then w else 0,by split <;> simp [hw],fun t a ha => ?_⟩
  have hh : SymbolPair.size (idx a) = deg a := by simp [SymbolPair.size,deg]
  by_cases hd : d = j
  · rw [ite_eq_left hd,he t a ha,← hd]
    by_cases ht : t = s <;> by_cases hz : deg a = d <;>
      simp [ht,hz,unitVec,coeff_map,SymbolPair.layer_coeff,hh]
  rw [ite_eq_right hd]
  by_cases ht : t = s <;> by_cases hz : deg a = d <;>
    simp [hd,ht,hz,unitVec,coeff_map,SymbolPair.layer_coeff,hh]

lemma source_poisson (f g : Symb n q) :
    MvPolynomial.map p (poisson (horizontal q) f g) =
      (starDataS L.D).bracket (MvPolynomial.map p f) (MvPolynomial.map p g) := by
  have h (i : Fin n) (F : Symb n q) :
      MvPolynomial.map p (dx (horizontal q i) F) = dx (L.D i) (MvPolynomial.map p F) := by
    ext d
    simp only [coeff_map,dx_coeff,L.read]
  rw [starDataS_bracket]
  simp only [poisson,map_sum,map_sub,map_mul,h,pderiv_map]

theorem symbol_closed : Quadratic.Closed (horizontal q) (symbolAnn L).radical := by
  have : IsNoetherianRing (SymbS n K) := MvPolynomial.isNoetherianRing
  let M := VecS n K ⧸ leadingS L.D (sourceRows p)
  have he (f : Symb n q) : f ∈ (symbolAnn L).radical ↔
      MvPolynomial.map p f ∈ (Module.annihilator (SymbS n K) M).radical := by
    change (∃ d : ℕ, f^d ∈ symbolAnn L) ↔ ∃ d : ℕ, MvPolynomial.map p f ^ d ∈ _
    simp only [symbolAnn,Ideal.mem_comap,map_pow,M]
  intro f hf g hg
  rw [he,source_poisson]
  exact noetherian_gabber_radical (starDataS L.D) (firstOrderDeformS L.D (sourceRows p))
    _ ((he f).mp hf) _ ((he g).mp hg)

theorem symbol_nilpotent (hn : 0 < n) (hq : slots n < q) {P : Ideal (Pol n q)}
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (hl : RingHom.ker p ≤ P) (i : Fin n) :
    ∃ d : ℕ, (X i : Symb n q)^d ∈ symbolAnn L := by
  let A := Module.annihilator (SymbS n K) (VecS n K ⧸ leadingS L.D (sourceRows p))
  suffices hh : X i ∈ A.radical by
    obtain ⟨d,hd⟩ := hh
    refine ⟨d,?_⟩
    rw [symbolAnn,Ideal.mem_comap,map_pow,map_X]
    exact hd
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  rintro G ⟨hg,hG⟩
  by_contra he
  obtain ⟨F,hF,v,rfl,_⟩ := fraction_at G hG
  have : CharZero F := (RingHom.charZero_iff (v.comp (algebraMap ℚ _)).injective).mp inferInstance
  let r : Pol n q →+* F := (v.comp C).comp p
  let ξ : Fin n → F := fun j => v (X j)
  have heq : eval₂Hom r ξ = v.comp (MvPolynomial.map p) := by
    apply MvPolynomial.ringHom_ext
    · intro a;rw [eval₂Hom_C,RingHom.comp_apply v,map_C];rfl
    intro j;rw [eval₂Hom_X',RingHom.comp_apply,map_X]
  have hr : RingHom.ker r ≤ P := by
    intro x hx
    apply hl
    exact (map_eq_zero_iff (v.comp C) (v.comp C).injective).mp hx
  have hz : ξ ≠ 0 := fun h => he (congrFun h i)
  have hsub : symbolAnn L ≤ rayIdeal r ξ := by
    intro f hf
    apply ray_mem.mpr
    intro t
    rw [SymbolPair.layers f,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hv : v (MvPolynomial.map p (SymbolPair.layer f j)) = 0 := hg (symbol_layer L hf j)
    rw [SymbolPair.scaled,heq,RingHom.comp_apply,hv,mul_zero]
  have hpr := ray_prime r ξ
  obtain ⟨J,hJ,hjr⟩ := Ideal.exists_minimalPrimes_le (hpr.radical_le_iff.mpr hsub)
  have hi := minimal_prime_involutive (horizontal q)
    (Ideal.radical_idem _) (symbol_closed L) hJ
  exact no_cone_below hn hq hp ht hJ.1.1 hi
    (fun c d hc => hJ.1.2 (Ideal.le_radical (into_symbol L (minor_mem c d hc))))
    hr hz (fun t _ h => ray_mem.mp (hjr h) t)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
