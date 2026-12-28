module

public import Gromov.CurvedNonlinear.Tools.GaussPoint
public import Gromov.CurvedNonlinear.Tools.RootRadius

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPolynomial IsLocalRing
open scoped Classical

variable {F L ι : Type} [Field F] [Field L] [Algebra F L] {V : ValuationSubring F}
    {W : ValuationSubring L} {z : ι → L}

def conical (F : Type) [Field F] [Algebra F L] (z : ι → L) :=
  ∀ P : MvPolynomial ι F, aeval z P = 0 → ∀ t : L, aeval (t • z) P = 0

def linearEntry (V : ValuationSubring F) [Fintype ι] (z : ι → L) (x : L) :=
  ∃ c : ι → F, (∀ i, c i ∈ V) ∧ x = ∑ i, algebraMap F L (c i) * z i

lemma linear_original [Fintype ι] (V : ValuationSubring F) (z : ι → L) (i : ι) :
    linearEntry V z (z i) := by
  refine ⟨Pi.single i 1,fun j => ?_,by simp [Pi.single_apply,ite_mul]⟩
  simp only [Pi.single_apply]
  split
  · exact V.one_mem
  exact V.zero_mem

lemma linear_compose [Fintype ι] {κ : Type} [Fintype κ] {w : κ → L} {x : L}
    (hw : ∀ i, linearEntry V z (w i)) (hx : linearEntry V w x) :
    linearEntry V z x := by
  choose c hc he using hw
  obtain ⟨b,hb,hx⟩ := hx
  refine ⟨fun i => ∑ j, b j * c j i,fun i =>
    V.toSubring.sum_mem fun j _ => V.toSubring.mul_mem (hb j) (hc j i),?_⟩
  simp only [hx,he,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

lemma radial_linear [Fintype ι] {κ : Type} {w : κ → L}
    (h : conical F z) (hw : ∀ i, linearEntry V z (w i)) : conical F w := by
  choose c _ he using hw
  let g : MvPolynomial κ F →ₐ[F] MvPolynomial ι F :=
    aeval fun i => ∑ j, C (c i j) * X j
  have hh (t : L) : (aeval (t • z)).comp g = aeval (t • w) := by
    ext i
    simp only [g,AlgHom.comp_apply,aeval_X,map_sum,map_mul,aeval_C,
      Pi.smul_apply,smul_eq_mul,he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  intro P hp t
  rw [← hh]
  apply h
  have := DFunLike.congr_fun (hh 1) P
  simp only [one_smul,AlgHom.comp_apply,hp] at this
  exact this

lemma test_direction (hV : unramifiedIntegers V.valuation) {P : MvPolynomial ι V}
    (h : MvPolynomial.map (residue V) P ≠ 0) :
    ∃ b : ι → V, (∀ i, IsUnit (b i)) ∧ IsUnit (eval b P) := by
  let k := ResidueField V
  have hc : CharZero k := by
    apply charZero_of_inj_zero
    intro n hn
    cases n with
    | zero => rfl
    | succ n =>
      have hz : residue V ((n:V)+1) = 0 := by simpa using hn
      rw [residue_eq_zero_iff,V.valuation_lt_one_iff] at hz
      have hh : V.valuation (((n:V)+1:V):F) = 1 := by push_cast; exact hV n
      exact (hz.ne hh).elim
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  have hh : ∃ a : ι → k, (∀ i, a i ≠ 0) ∧ eval a (MvPolynomial.map (residue V) P) ≠ 0 := by
    by_contra! he
    apply h
    apply MvPolynomial.funext_set (fun _ => ({0} : Set k)ᶜ)
      (fun _ => (Set.finite_singleton (0:k)).infinite_compl)
    intro a ha
    rw [map_zero]
    exact he a fun i => ha i (Set.mem_univ _)
  obtain ⟨a,ha,hh⟩ := hh
  choose b hb using fun i => residue_surjective (a i)
  refine ⟨b,fun i => ?_,?_⟩
  · exact not_not.mp fun hu => ha i ((hb i).symm.trans ((residue_eq_zero_iff _).mpr hu))
  apply not_not.mp
  intro hu
  apply hh
  have hz := (residue_eq_zero_iff (eval b P)).mpr hu
  change residue V (eval₂Hom (RingHom.id _) b P) = 0 at hz
  rw [map_eval₂Hom,RingHom.comp_id,show (fun i => residue V (b i)) = a from funext hb] at hz
  rw [eval_map]
  exact hz

def directionAt (b : ι → V) (i : ι) : L := algebraMap F L (b i : F)

lemma overRing.lift (h : overRing V W) :
    ∃ r : V →+* W, ∀ x : V, (r x : L) = algebraMap F L (x : F) :=
  ⟨((algebraMap F L).comp V.toSubring.subtype).codRestrict W.toSubring
    (fun x => (h _).mpr x.property),fun _ => rfl⟩

lemma direction_eval (P : MvPolynomial ι V) {b : ι → V} (hu : IsUnit (eval b P)) :
    aeval (directionAt b : ι → L) (MvPolynomial.map V.toSubring.subtype P) ≠ 0 := by
  let j := (algebraMap F L).comp V.toSubring.subtype
  have he : aeval (directionAt b : ι → L) (MvPolynomial.map V.toSubring.subtype P) = j (eval b P) := by
    clear hu
    induction P using MvPolynomial.induction_on with
    | C a => simp [j]
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
    | mul_X p i hp => rw [map_mul,map_X,map_mul,aeval_X,hp,map_mul,eval_X,map_mul];rfl
  rw [he]
  exact (hu.map j).ne_zero

lemma direction_avoid (h : overRing V W) (P : MvPolynomial ι V) {b : ι → V}
    (hu : IsUnit (eval b P)) (hd : ∀ i, W.valuation (z i - directionAt b i) < 1) :
    aeval z (MvPolynomial.map V.toSubring.subtype P) ≠ 0 := by
  obtain ⟨r,hr⟩ := h.lift
  have he (i) : z i ∈ W := by
    have hh := (W.valuation_le_one_iff _).mp (hd i).le
    have hb : (directionAt b i : L) ∈ W := (h _).mpr (b i).property
    simpa using W.toSubring.add_mem hh hb
  let x := fun i => (⟨z i,he i⟩ : W)
  have hc : (eval₂Hom r x P : L) = aeval z (MvPolynomial.map V.toSubring.subtype P) := by
    clear hu
    induction P using MvPolynomial.induction_on with
    | C a => rw [eval₂Hom_C,map_C,aeval_C]; exact hr a
    | add p q hp hq => simp only [map_add]; exact congrArg₂ (· + ·) hp hq
    | mul_X p i hp =>
      rw [map_mul,eval₂Hom_X',map_mul,map_X,map_mul,aeval_X]
      exact congrArg (· * z i) hp
  have hh (i) : residue W (x i) = residue W (r (b i)) := by
    rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,W.valuation_lt_one_iff]
    change W.valuation (z i - (r (b i) : L)) < 1
    rw [hr]; exact hd i
  have hm : residue W (eval₂Hom r x P) = residue W (r (eval b P)) := by
    change _ = ((residue W).comp r) (eval₂Hom (RingHom.id _) b P)
    rw [map_eval₂Hom,map_eval₂Hom,RingHom.comp_id,show (fun i => residue W (x i)) =
      (fun i => ((residue W).comp r) (b i)) from funext hh]
  intro hz
  have hv : eval₂Hom r x P = 0 := Subtype.ext (hc.trans hz)
  rw [hv,map_zero] at hm
  exact ((hu.map r).map (residue W)).ne_zero hm.symm

lemma direction_integral (h : overRing V W) (hz : conical F z) (P : MvPolynomial ι V)
    {b : ι → V} (hu : IsUnit (eval b P))
    (he : aeval z (MvPolynomial.map V.toSubring.subtype P) = 0)
    {t : L} (ht : ∀ i, z i - t * directionAt b i ∈ W) :
    t ∈ W := by
  by_contra hn
  have hh : 1 < W.valuation t := lt_of_not_ge (mt (W.valuation_le_one_iff _).mp hn)
  have hc : t ≠ 0 := W.valuation.ne_zero_iff.mp (zero_lt_one.trans hh).ne'
  apply direction_avoid h _ hu _ (hz _ he t⁻¹)
  intro i
  have heq : (t⁻¹ • z) i - directionAt b i = t⁻¹ * (z i - t * directionAt b i) := by
    rw [mul_sub,← mul_assoc,inv_mul_cancel₀ hc,one_mul]; rfl
  rw [heq,map_mul,map_inv₀]
  apply lt_of_le_of_lt _ ((inv_lt_one₀ (zero_lt_one.trans hh)).mpr hh)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ((W.valuation_le_one_iff _).mpr (ht i))
    (zero_le : 0 ≤ (W.valuation t)⁻¹)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
