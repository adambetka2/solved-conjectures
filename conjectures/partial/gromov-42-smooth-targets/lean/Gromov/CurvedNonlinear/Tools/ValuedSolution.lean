module

public import Gromov.CurvedNonlinear.Tools.ProjectiveSolution

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

variable {n q : ℕ} {A K : Type} [CommRing A] [Algebra ℚ A] [Field K] [CharZero K]
    {u : Pol n q →+* A} {D : Fin n → Derivation ℚ A A}
    {a : K} {b : SymSlot n → K} {v : Fin n → K} {f : K}
    {p : Pol n q →+* K} {E : Fin n → Derivation ℚ K K} {Y : SymSlot n → K}

def adjointSolution (p : Pol n q →+* K) (E : Fin n → Derivation ℚ K K) (Y : SymSlot n → K) :=
  Y ≠ 0 ∧ ∀ k, second p Y k + ∑ i, ∑ j, p (U k j) * E i (Y (Sym2.mk i j)) = 0

lemma normalized_transport (h : adjointSolution p E Y) (hf : f ≠ 0)
    (hy : ∀ s, f * b s = Y s) (hv : ∀ i, f * v i = a * E i f) :
    transport p a v b (fun i s => E i (b s)) := by
  intro k
  apply mul_left_cancel₀ hf
  rw [mul_zero,mul_add]
  have ht : f * second p b k = second p Y k := by
    simp only [second,Finset.mul_sum,← hy,mul_left_comm f]
  have he (i : Fin n) (s : SymSlot n) :
      f * (v i * b s + a * E i (b s)) = a * E i (Y s) := by
    rw [← hy,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,← mul_assoc,hv]
    ring
  dsimp only
  rw [mul_left_comm f a,ht]
  simp only [Finset.mul_sum,mul_left_comm f (p _),he,mul_left_comm (p _) a]
  rw [← show a * 0 = 0 from mul_zero a,← h.2 k,mul_add,Finset.mul_sum]
  simp only [Finset.mul_sum]

lemma normalized_closed (hc : Commutes E) (hf : f ≠ 0)
    (hv : ∀ i, f * v i = a * E i f) :
    closedPhase a v (fun i => E i a) (fun i j => E i (v j)) := by
  intro i j
  have he (i j) := congrArg (E i) (hv j)
  simp only [Derivation.leibniz,smul_eq_mul] at he
  dsimp only
  apply mul_left_cancel₀ hf
  rw [mul_sub f (E i a * _),mul_left_comm f (E i a),mul_left_comm f (E j a),hv,hv]
  have hi := he i j
  rw [hc i j] at hi
  linear_combination a * hi - a * he j i - v i * hv j + v j * hv i

lemma pull_derivation {K : Type} [CommRing K] [Algebra ℚ K] (j : A →+* K) (hj : Function.Injective j) (d : Derivation ℚ K K)
    (h : ∀ x, ∃ y, j y = d (j x)) : ∃ T : Derivation ℚ A A, ∀ x, j (T x) = d (j x) := by
  choose T hT using h
  have hs (r : ℚ) (x : A) : j (r • x) = r • j x := by
    rw [Algebra.smul_def,Algebra.smul_def,map_mul]
    exact congrArg (· * j x) (DFunLike.congr_fun
      (RingHom.ext_rat (j.comp (algebraMap ℚ A)) (algebraMap ℚ K)) r)
  refine ⟨{ toFun := T
            map_add' := fun x y => hj (by simp [hT])
            map_smul' := fun r x => hj (by simp [hT,hs])
            map_one_eq_zero' := hj (by simp [hT])
            leibniz' := fun x y => hj (by simp [hT,Derivation.leibniz]) }, hT⟩

lemma normalized_projective [IsDomain A] (h : adjointSolution p E Y) (hc : Commutes E)
    {j : A →+* K} (hj : Function.Injective j) (hp : j.comp u = p)
    (hd : ∀ i x, j (D i x) = E i (j x))
    {c : A} {w : Fin n → A} {B : SymSlot n → A}
    (hf : f ≠ 0) (hy : ∀ s, f * j (B s) = Y s)
    (hv : ∀ i, f * j (w i) = j c * E i f)
    (ha : c ≠ 0) (hw : c = 1 ∨ ∃ t, w t = 1) (hb : ∃ s, B s = 1) :
    Projective u D c w B := by
  subst p
  refine ⟨fun _ _ hh => mul_left_cancel₀ ha hh,hw,hb,fun k => hj ?_,fun i l => hj ?_⟩
  · have hh := normalized_transport (b := j ∘ B) (v := j ∘ w) h hf hy hv k
    simpa only [map_add,map_sum,map_mul,map_zero,hd,second,RingHom.comp_apply,Function.comp_apply] using hh
  have hh := normalized_closed (v := j ∘ w) hc hf hv i l
  simpa only [map_sub,map_mul,hd,Function.comp_apply] using hh

variable {V : ValuationSubring K}

omit [CharZero K] in
lemma normalized_amplitude (V : ValuationSubring K) (h : Y ≠ 0) :
    ∃ (f : K) (B : SymSlot n → V), f ≠ 0 ∧ (∃ s, B s = 1) ∧ ∀ s, f * (B s : K) = Y s := by
  obtain ⟨B,r,s,hs,hB⟩ := Conormal.normalize V Y (Function.ne_iff.mp h)
  have he : r * Y s = 1 := by rw [← hB,hs]; rfl
  refine ⟨Y s,B,right_ne_zero_of_mul_eq_one he,⟨s,hs⟩,fun i => ?_⟩
  rw [hB,← mul_assoc,mul_comm (Y s),he,one_mul]

lemma normalized_frequency (V : ValuationSubring K) (hf : f ≠ 0)
    (E : Fin n → Derivation ℚ K K) :
    ∃ (c : V) (w : Fin n → V), c ≠ 0 ∧ (c = 1 ∨ ∃ t, w t = 1) ∧
      ∀ i, f * (w i : K) = (c : K) * E i f := by
  let z : Option (Fin n) → K
    | none => f
    | some i => E i f
  obtain ⟨B,r,s,hs,hB⟩ := Conormal.normalize V z ⟨none,hf⟩
  have he : r * z s = 1 := by rw [← hB,hs]; rfl
  refine ⟨B none,B ∘ some,?_,?_,fun i => ?_⟩
  · intro hn
    have hh := mul_ne_zero (left_ne_zero_of_mul_eq_one he) hf
    have hhq := hB none
    rw [hn] at hhq
    exact hh hhq.symm
  · cases s with
    | none => exact Or.inl hs
    | some i => exact Or.inr ⟨i,hs⟩
  simp only [Function.comp_apply,hB,z]
  ring

open IsLocalRing in
theorem no_valued_solution (hn : 0 < n) (hq : slots n < q)
    (h : adjointSolution p E Y) (hc : Commutes E)
    (hp : ∀ i f, E i (p f) = p (horizontal q i f))
    (ρ : Pol n q →+* V) (hr : V.toSubring.subtype.comp ρ = p)
    (ht : ¬Ambient.Tests ((maximalIdeal V).comap ρ))
    (hd : ∀ i x, x ∈ V → E i x ∈ V) : False := by
  let : Algebra ℚ V := (ρ.comp (algebraMap ℚ (Pol n q))).toAlgebra
  let j := V.toSubring.subtype
  have hj : Function.Injective j := V.toSubring.subtype_injective
  choose D hD using fun i => pull_derivation j hj (E i)
    (fun x => ⟨⟨E i (j x),hd i _ x.property⟩,rfl⟩)
  have he (f : Pol n q) : j (ρ f) = p f := DFunLike.congr_fun hr f
  have hc' : Commutes D := fun i l x => hj (by simp only [hD,hc i l])
  have hu (i : Fin n) (f : Pol n q) : D i (ρ f) = ρ (horizontal q i f) := by
    apply hj
    rw [hD,he,he,hp]
  obtain ⟨f,B,hf,hb,hy⟩ := normalized_amplitude V h.1
  obtain ⟨c,w,ha,hw,hv⟩ := normalized_frequency V hf E
  exact no_projective hn hq (J := maximalIdeal V) inferInstance ht hc' hu
    (normalized_projective (B := B) (w := w) (c := c) h hc hj hr hD hf hy hv ha hw hb)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
