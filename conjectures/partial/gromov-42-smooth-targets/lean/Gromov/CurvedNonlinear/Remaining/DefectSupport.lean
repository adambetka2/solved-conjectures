module

public import Gromov.CurvedNonlinear.Remaining.ComponentJump

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

def rescale (f : symbols n K) : StarData n (symbols n K) where
  dX i := f • (bracketData n K).dX i
  dR := (bracketData n K).dR

lemma rescale_star (f a b : symbols n K) :
    (rescale f).star1 a b = f * (bracketData n K).star1 a b := by
  simp only [StarData.star1,rescale,smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

lemma rescale_cross (f a : symbols n K) (u : FV n K) :
    crossStar (rescale f) a u = f • crossS shift a u := by
  rw [← crossStar_eq]
  funext s
  exact rescale_star f a (u s)

def weighted (p : Pol n q →+* K) (f : symbols n K) :
    @Submodule (StarData.DualDeform (rescale f)) (PairVec n (coeffRing n K)) _ _
      (starPairModule (rescale f)) := by
  let _ : Module (StarData.DualDeform (rescale f)) (PairVec n (coeffRing n K)) :=
    starPairModule (rescale f)
  refine { carrier := {x | ∃ v, Combination p x.fst v ∧ x.snd - f • v ∈ mapped p}
           zero_mem' := ⟨0,Combination.zero,by simp⟩
           add_mem' := ?_
           smul_mem' := ?_ }
  · rintro x y ⟨v,hv,he⟩ ⟨w,hw,hh⟩
    refine ⟨v+w,hv.add hw,?_⟩
    rw [PairVec.add_snd,smul_add,add_sub_add_comm]
    exact (mapped p).add_mem he hh
  · rintro a x ⟨v,hv,he⟩
    refine ⟨_,hv.twist a.fst,?_⟩
    change a.fst • x.snd + a.snd • x.fst + crossStar (rescale f) a.fst x.fst -
      f • (a.fst • v + crossS shift a.fst x.fst) ∈ mapped p
    rw [rescale_cross,smul_add,add_sub_add_right_eq_sub,smul_comm f a.fst,
      add_sub_right_comm,← smul_sub]
    exact (mapped p).add_mem ((mapped p).smul_mem _ he) ((mapped p).smul_mem _ hv.horizontal)

def vertical (p : Pol n q →+* K) : Submodule (symbols n K) (FV n K) where
  carrier := {v | Combination p 0 v}
  zero_mem' := Combination.zero
  add_mem' := fun {x y} (hx : Combination p 0 x) (hy : Combination p 0 y) => by
    change Combination p 0 (x+y)
    simpa only [zero_add] using hx.add hy
  smul_mem' := fun a v (h : Combination p 0 v) => by
    change Combination p 0 (a • v)
    simpa only [smul_zero,crossS_zero_right,add_zero] using h.twist a

def weightedDeformation {f : symbols n K} (h : ∀ v ∈ vertical p, f • v ∈ mapped p) :
    FirstOrderDeform (rescale f) (original p) := by
  apply deformOfPairs (rescale f) (mapped p) (weighted p f)
  · intro u
    constructor
    · intro hu
      obtain ⟨v,hv⟩ := (Combination.project _).mp hu
      exact ⟨f • v,v,hv,by change f • v - f • v ∈ mapped p; simp⟩
    rintro ⟨_,v,hv,_⟩
    exact hv.horizontal
  · intro u
    constructor
    · intro hu
      exact ⟨0,Combination.zero,by simpa using hu⟩
    rintro ⟨v,hv,he⟩
    exact (mapped p).sub_mem_iff_left (h v hv) |>.mp he

theorem rescaled_support (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) {J : Ideal (symbols n K)} (hj : J.IsPrime)
    (ha : Module.annihilator (symbols n K) (original p) ≤ J)
    {i : Fin n} (hi : X i ∉ J)
    {f : symbols n K} (D : FirstOrderDeform (rescale f) (original p)) : f ∈ J := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  have : Module.Finite (symbols n K) (original p) :=
    Module.Finite.of_surjective (Submodule.mkQ (mapped p)) (Submodule.mkQ_surjective _)
  obtain ⟨L,hL,hl⟩ := Ideal.exists_minimalPrimes_le ha
  by_contra hf
  apply hi
  apply hl
  apply supported_zero hn hq (Extension.size hn hq) ht hL.1.1
    (fun c d hc => hL.1.2 (mapped_ann p (minor_mem c d hc)))
  intro F hF G hG
  have he := noetherian_gabber _ D hL F hF G hG
  rw [StarData.bracket,rescale_star,rescale_star,← mul_sub] at he
  exact (hL.1.1.mem_or_mem he).resolve_left (fun ht => hf (hl ht))

theorem vertical_support (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) {J : Ideal (symbols n K)} (hj : J.IsPrime)
    (ha : Module.annihilator (symbols n K) (original p) ≤ J)
    {i : Fin n} (hi : X i ∉ J)
    {f : symbols n K} (h : ∀ v ∈ vertical p, f • v ∈ mapped p) : f ∈ J :=
  rescaled_support hn hq ht hj ha hi (weightedDeformation h)

lemma clear_finite {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (hj : J.IsPrime) {A B : Submodule R M} (hA : A.FG)
    (hl : A ≤ sat B hj) : ∃ f ∉ J, ∀ v ∈ A, f • v ∈ B := by
  rw [Submodule.fg_def] at hA
  obtain ⟨s,hs,rfl⟩ := hA
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    rw [Submodule.span_empty]
    exact ⟨1,hj.one_notMem,fun x hx => by rw [one_smul]; exact (show (⊥ : Submodule R M) ≤ B from bot_le) hx⟩
  | @insert x s _ _ ih =>
    rw [Submodule.span_le,Set.insert_subset_iff] at hl
    obtain ⟨a,ha,hu⟩ := show x ∈ sat B hj from hl.1
    obtain ⟨b,hb,hv⟩ := ih (Submodule.span_le.mpr hl.2)
    refine ⟨a*b,hj.mul_notMem ha hb,fun w hw => ?_⟩
    induction hw using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl|hy
      · rw [mul_comm,mul_smul]
        exact B.smul_mem _ hu
      rw [mul_smul]
      exact B.smul_mem _ (hv _ (Submodule.subset_span hy))
    | zero => simp
    | add _ _ _ _ hx hy => rw [smul_add]; exact B.add_mem hx hy
    | smul a x _ hx => rw [smul_comm]; exact B.smul_mem _ hx

def near (p : Pol n q →+* K) (ξ : Fin n → K) :=
  sat (mapped p) (RingHom.ker_isPrime (centre ξ))

theorem defect_near (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) {ξ : Fin n → K} (hξ : ξ ≠ 0)
    (hf : Slice.Fractions (eval₂Hom p ξ)) (ha : ann n q ≤ RingHom.ker (eval₂Hom p ξ)) :
    ∃ v, Combination p 0 v ∧ v ∉ near p ξ := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
  have hx : X i ∉ RingHom.ker (centre ξ) := by
    rw [RingHom.mem_ker,centre,eval₂Hom_X']
    exact hi
  by_contra! h
  obtain ⟨_,hg,he⟩ := clear_finite (RingHom.ker_isPrime (centre ξ))
    (isNoetherian_def.mp (inferInstance : IsNoetherian (symbols n K) (FV n K)) (vertical p))
    (B := mapped p) (fun v hv => h v hv)
  exact hg (vertical_support hn hq ht (RingHom.ker_isPrime (centre ξ)) (centre_support hf ha) hx he)

def vanished (P : Ideal (Pol n q)) : Submodule (Symb n q) (Vec n q) where
  carrier := {u | zeroOver P u}
  zero_mem' := fun _ => P.zero_mem
  add_mem' := fun {x y} (hx : zeroOver P x) (hy : zeroOver P y) j => by
    rw [entry,Pi.add_apply,AddMonoidAlgebra.coeff_add,add_apply]
    exact P.add_mem (hx j) (hy j)
  smul_mem' := fun a v (h : zeroOver P v) j => by
    have hz : MvPolynomial.map (Ideal.Quotient.mk P) (v j.1) = 0 := by
      ext k : 1
      rw [coeff_map]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h (j.1,k))
    rw [entry,Pi.smul_apply,smul_eq_mul,← Ideal.Quotient.eq_zero_iff_mem,← coeff_map,
      map_mul,hz,mul_zero]
    rfl

def killed (P : Ideal (Pol n q)) {J : Ideal (Symb n q)} (hj : J.IsPrime) :=
  sat (Graded.leading n q ⊔ vanished (core (horizontal q) P)) hj

lemma killed_near {ξ : Fin n → K} {v : Vec n q}
    (h : v ∈ killed (RingHom.ker p) (RingHom.ker_isPrime (eval₂Hom p ξ))) :
    transfer p ∘ v ∈ near p ξ := by
  obtain ⟨a,ha,hh⟩ := h
  obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hh
  refine ⟨transfer p a,by rw [RingHom.mem_ker,at_centre]; exact ha,?_⟩
  have he' : transfer p a • (transfer p ∘ v) = transfer p ∘ u + transfer p ∘ w := by
    funext s
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← map_mul,← map_add]
    exact congrArg (transfer p) (congrFun he.symm s)
  rw [he',transfer_core hw,add_zero]
  exact Submodule.subset_span ⟨u,hu,rfl⟩

variable {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}

def visible (P : Ideal (Pol n q)) (hj : J.IsPrime) (d : ℕ) :=
  ∃ (u v : Vec n q), Graded.Pair u v ∧ singleDegree (d+1) u ∧ singleDegree d v ∧
    u ≠ 0 ∧ zeroOver P u ∧ v ∉ killed P hj

theorem visible_at (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests P)
    (hj : J.IsPrime) (ha : ann n q ≤ J) (hb : baseIdeal J = P) (hz : nonzero J) :
    ∃ d, visible P hj d := by
  obtain ⟨K,hK,φ,rfl,hf⟩ := fraction_at J hj
  have : CharZero K := (RingHom.charZero_iff
    (φ.comp (algebraMap ℚ (Symb n q))).injective).mp inferInstance
  let p := φ.comp (C : Pol n q →+* Symb n q)
  let ξ := fun i : Fin n => φ (X i)
  have he : φ = eval₂Hom p ξ := by
    apply MvPolynomial.ringHom_ext
    · intro a; rw [eval₂Hom_C]; rfl
    intro i; rw [eval₂Hom_X']
  revert hj
  rw [he] at hf ha hb hz ⊢
  intro hj
  have hp : RingHom.ker p = P := (projection (p := p) (ξ := ξ) rfl).trans hb
  rw [← hp] at ht ⊢
  obtain ⟨i,hi⟩ := hz
  have hξ : ξ ≠ 0 := by
    intro e
    apply hi
    rw [RingHom.mem_ker,eval₂Hom_X',e]
    rfl
  obtain ⟨d,u,v,hh,hu,hv,hn',he',hd⟩ :=
    homogeneous_defect (le_sat _ (RingHom.ker_isPrime (centre ξ))) (defect_near hn hq ht hξ hf ha)
  exact ⟨d,u,v,hh,hu,hv,hn',he',fun h => hd (killed_near h)⟩

end Gromov.CurvedNonlinear.Characteristic
end
