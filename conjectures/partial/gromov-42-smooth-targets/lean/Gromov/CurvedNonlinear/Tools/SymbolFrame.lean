module

public import Gromov.CurvedNonlinear.Tools.TableRank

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

abbrev synth (U : ι → FV n K) := Fintype.linearCombination (symbols n K) U

def generates (p : Pol n q →+* K) (U : ι → FV n K) : Prop :=
  LinearMap.range (synth U) = mapped p

omit [CharZero K] in
lemma synth_apply (U : ι → FV n K) (z : ι → symbols n K) :
    synth U z = ∑ i, z i • U i := Fintype.linearCombination_apply _ _ _

lemma included (h : generates p U) : LinearMap.range (synth U) ≤ mapped p :=
  (show LinearMap.range (synth U) = mapped p from h).le

lemma inside (h : LinearMap.range (synth U) ≤ mapped p) (z : ι → symbols n K) : synth U z ∈ mapped p :=
  h (LinearMap.mem_range_self (synth U) z)

def response (U V : ι → FV n K) : (ι → symbols n K) →+ FV n K where
  toFun z := ∑ i, (z i • V i + crossS shift (z i) (U i))
  map_zero' := by simp [crossS_zero_left]
  map_add' x y := by
    simp only [Pi.add_apply,add_smul,crossS_add_left,Finset.sum_add_distrib]
    abel

lemma cross_total (a : symbols n K) (u : ι → FV n K) :
    crossS shift a (∑ i, u i) = ∑ i, crossS shift a (u i) := by
  let f : FV n K →+ FV n K := {
    toFun := crossS shift a
    map_zero' := crossS_zero_right _ _
    map_add' := crossS_add_right _ _ }
  exact map_sum f _ _

lemma response_smul (U V : ι → FV n K) (a : symbols n K) (z : ι → symbols n K) :
    a • response U V z + crossS shift a (synth U z) =
      response U V (a • z) + synth U (fun i => (bracketData n K).star1 a (z i)) := by
  simp only [response,AddMonoidHom.coe_mk,ZeroHom.coe_mk,synth_apply,cross_total,
    Finset.smul_sum,← Finset.sum_add_distrib,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crossS_smul,crossS_mul,smul_add,mul_smul]
  unfold bracketData
  abel

abbrev relations (U : ι → FV n K) := LinearMap.ker (synth U)

def obstruction (V : ι → FV n K) (h : LinearMap.range (synth U) ≤ mapped p) :
    relations U →ₗ[symbols n K] original p where
  toFun z := (mapped p).mkQ (response U V z.val)
  map_add' z w := by simp
  map_smul' a z := by
    have he := response_smul U V a z.val
    rw [show synth U z.val = 0 from z.property,crossS_zero_right,add_zero] at he
    change (mapped p).mkQ (response U V (a • z.val)) =
      a • (mapped p).mkQ (response U V z.val)
    rw [← map_smul,he,map_add,eq_comm,add_eq_left]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (inside h _)

def lifted (V : ι → FV n K) (h : LinearMap.range (synth U) ≤ mapped p)
    (b f : symbols n K) :
    @Submodule (StarData.DualDeform (rescale (f*b))) (PairVec n (coeffRing n K)) _ _
      (starPairModule (rescale (f*b))) := by
  let _ : Module (StarData.DualDeform (rescale (f*b))) (PairVec n (coeffRing n K)) :=
    starPairModule (rescale (f*b))
  refine { carrier := {x | x.fst ∈ mapped p ∧
             ∃ z, b • x.fst = synth U z ∧ x.snd - f • response U V z ∈ mapped p}
           zero_mem' := ⟨(mapped p).zero_mem,0,by change b • (0 : FV n K) = _; simp,
             by change (0 : FV n K) - _ ∈ _; simp⟩
           add_mem' := ?_
           smul_mem' := ?_ }
  · rintro x y ⟨hx,z,hz,hv⟩ ⟨hy,w,hw,ht⟩
    refine ⟨(mapped p).add_mem hx hy,z+w,by rw [PairVec.add_fst,smul_add,hz,hw,map_add],?_⟩
    rw [PairVec.add_snd,map_add,smul_add,add_sub_add_comm]
    exact (mapped p).add_mem hv ht
  · rintro a x ⟨hx,z,hz,hv⟩
    refine ⟨(mapped p).smul_mem a.fst hx,a.fst • z,?_,?_⟩
    · change b • a.fst • x.fst = _
      rw [smul_comm b,hz,map_smul]
    change a.fst • x.snd + a.snd • x.fst + crossStar (rescale (f*b)) a.fst x.fst -
      f • response U V (a.fst • z) ∈ mapped p
    have hh := (mapped p).add_mem ((mapped p).smul_mem a.fst hv) ((mapped p).smul_mem a.snd hx)
    have he := (mapped p).add_mem hh ((mapped p).smul_mem f
      (h (LinearMap.mem_range_self (synth U) (fun i => (bracketData n K).star1 a.fst (z i)))))
    have hd := (mapped p).sub_mem he ((mapped p).smul_mem f
      ((mapped p).smul_mem ((bracketData n K).star1 a.fst b) hx))
    rw [smul_sub,smul_comm a.fst f] at hd
    rw [rescale_cross,mul_smul,show response U V (a.fst • z) = _ from
      eq_sub_of_add_eq (response_smul U V a.fst z).symm,← hz,crossS_smul,smul_sub,smul_add,smul_add f]
    convert hd using 1
    unfold bracketData
    abel

def localDeformation (h : LinearMap.range (synth U) ≤ mapped p) {b f : symbols n K}
    (hb : ∀ u ∈ mapped p, b • u ∈ LinearMap.range (synth U))
    (drop : ∀ z ∈ relations U, f • response U V z ∈ mapped p) :
    FirstOrderDeform (rescale (f*b)) (original p) := by
  apply deformOfPairs (rescale (f*b)) (mapped p) (lifted V h b f)
  · intro u
    constructor
    · intro hu
      obtain ⟨z,hz⟩ := hb u hu
      exact ⟨f • response U V z,hu,z,hz.symm,by change f • _ - _ ∈ _; simp⟩
    exact fun ⟨_,hu,_⟩ => hu
  · intro u
    constructor
    · intro hu
      exact ⟨(mapped p).zero_mem,0,by change b • (0 : FV n K) = _; simp,
        by change u - _ ∈ _; simpa using hu⟩
    rintro ⟨_,z,hz,he⟩
    have hz' : synth U z = 0 := (show b • (0 : FV n K) = synth U z from hz).symm.trans (smul_zero _)
    exact ((mapped p).sub_mem_iff_left (drop z hz')).mp he

def deformation (h : generates p U) {f : symbols n K}
    (drop : ∀ z ∈ relations U, f • response U V z ∈ mapped p) :
    FirstOrderDeform (rescale f) (original p) := by
  have he : LinearMap.range (synth U) = mapped p := h
  have hb : ∀ u ∈ mapped p, (1 : symbols n K) • u ∈ LinearMap.range (synth U) := by
    simp [he]
  simpa only [mul_one] using localDeformation he.le hb drop

end Gromov.CurvedNonlinear.Characteristic.Frame
end
