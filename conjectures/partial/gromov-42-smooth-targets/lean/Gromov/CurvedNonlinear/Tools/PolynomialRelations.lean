module

public import Gromov.CurvedNonlinear.Tools.RelationLoss
public import Gromov.CurvedNonlinear.Tools.SeriesDescent

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Frame

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}
variable {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
variable {ι : Type} [Fintype ι] {U V : ι → FV n K}

open Gromov.Differential.Relations

variable (p : Pol n q →+* K) (E : ι → equation n q)

abbrev fiberRing (n : ℕ) (K : Type) [Field K] := MvPolynomial (Fin n) K

def fiberRows (i : ι) : SymSlot n → fiberRing n K := MvPolynomial.map p ∘ principal E i

def known (w : universal E) : ι → fiberRing n K := MvPolynomial.map p ∘ w.val

def ray {L : Type} [Field L] (j : K →+* L) (ξ : Fin n → L) :
    fiberRing n K →+* Polynomial L :=
  eval₂Hom (Polynomial.C.comp j) (fun i => Polynomial.X * Polynomial.C (ξ i))

omit [CharZero K] in
lemma ray_comp {L : Type} [Field L] (j : K →+* L) (ξ : Fin n → L) :
    (ray j ξ).comp (specialize _ (Option (Fin n)) _) = lineEval j ξ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,Relations.specialize,map_C,ray,eval₂Hom_C,lineEval,eval₂Hom_C]
    rfl
  intro i
  rw [RingHom.comp_apply,Relations.specialize,map_X,ray,eval₂Hom_X',lineEval,eval₂Hom_X']

lemma center_transfer :
    (specialize _ (Option (Fin n)) _).comp (transfer p) = MvPolynomial.map p := by
  apply RingHom.ext
  intro u
  rw [RingHom.comp_apply,Relations.specialize,transfer,MvPolynomial.map_map]
  have he : MvPowerSeries.constantCoeff.comp (expand p) = p := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply,expand,Slice.pull,Slice.base_const]
  rw [he]

def inheritedRows (w : universal E) : ι → symbols n K := transfer p ∘ w.val

lemma generated_eq : generated (inheritedRows p E) = inherited p E := by
  unfold generated inherited
  congr 1
  ext z
  exact ⟨fun ⟨w,hw⟩ => ⟨_,w.property,hw.symm⟩,fun ⟨w,hw,he⟩ => ⟨⟨w,hw⟩,he.symm⟩⟩

omit [Fintype ι] in
lemma specialize_rows :
    Relations.change (specialize _ (Option (Fin n)) _) (rows p E) = fiberRows p E := by
  funext i s
  exact DFunLike.congr_fun (center_transfer p) (principal E i s)

lemma specialize_inherited :
    Relations.change (specialize _ (Option (Fin n)) _) (inheritedRows p E) = known p E := by
  funext w i
  exact DFunLike.congr_fun (center_transfer p) (w.val i)

theorem polynomial_gap
    (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker p))
    {L : Type} [Field L] {j : K →+* L} {ξ : Fin n → L} (hz : ξ ≠ 0)
    (h : mapped p ≤ sat (LinearMap.range (synth (rows p E))) (RingHom.ker_isPrime (lineEval j ξ)))
    (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ)) :
    ∃ z ∈ kernel (fiberRows p E), ∀ f : fiberRing n K,
      f • z ∈ generated (known p E) → ray j ξ f = 0 := by
  by_contra! hbad
  have hj := RingHom.ker_isPrime (ray j ξ)
  have he : exactAt (fiberRows p E) (known p E) hj := by
    intro z hz
    obtain ⟨f,hf,hh⟩ := hbad z hz
    exact ⟨f,hh,hf⟩
  rw [← specialize_rows,← specialize_inherited] at he
  have hu := power_series (σ := Option (Fin n)) (A := rows p E) (B := inheritedRows p E)
    hj (fun w => relation_transfer p E w.property) he
  obtain ⟨z,hz,hz'⟩ := new_relation p E hn hq ht hz h ha
  obtain ⟨f,hf,hh⟩ := hu (show z ∈ kernel (rows p E) from hz)
  rw [generated_eq] at hh
  have hl := hz' f hh
  rw [← ray_comp,RingHom.comp_apply] at hl
  exact hf hl

end Gromov.CurvedNonlinear.Characteristic.Frame
end
