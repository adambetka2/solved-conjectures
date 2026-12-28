module

public import Gromov.CurvedNonlinear.Tools.IntegralWords
public import Gromov.CurvedNonlinear.Tools.ValuedSolution
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open IsLocalRing

variable {A K : Type} [CommRing A] [Algebra ℚ A] [Field K] [CharZero K] {m : ℕ}
    (D : Fin m → Derivation ℚ A A) (p : A →+* K) (V : ValuationSubring K) (t : K)

def scaled (x : A) (l : List (Fin m)) := t^l.length * p (repeatD D l x)

def factorSpace (i : Fin m) : Derivation ℚ (Joined K A) (Joined K A) :=
  leftBase K A t • liftRight K (D i)

def strand (c : K) (x : A) : Joined K A := leftBase K A c * rightBase K A x

lemma factor_strand (c : K) (x : A) (i : Fin m) :
    factorSpace D t i (strand c x) = strand (t*c) (D i x) := by
  simp only [strand,factorSpace,smul_apply,Derivation.leibniz,
    right_on_left,right_on_right,smul_eq_mul,mul_zero,add_zero,map_mul,mul_assoc]

lemma factor_iterate (c : K) (x : A) (l : List (Fin m)) :
    repeatD (factorSpace D t) l (strand c x) = strand (t^l.length*c) (repeatD D l x) := by
  induction l generalizing x c with
  | nil => simp [repeatD]
  | cons i l ih => rw [repeatD,factor_strand,ih,List.length_cons,pow_succ,mul_assoc,repeatD]

def joinPoint : Joined K A →+* K := joinAt (RingHom.id K) p

lemma strand_eval (c : K) (x : A) (l : List (Fin m)) :
    joinPoint p (repeatD (factorSpace D t) l (strand c x)) = c * scaled D p t x l := by
  rw [factor_iterate]
  simp only [strand,joinPoint,map_mul,join_left,join_right,RingHom.id_apply,scaled]
  ring

def inside (B : Type) [CommRing B] (q : B →+* K) (V : ValuationSubring K) : Subring B :=
  V.toSubring.comap q

def onWords := integralWords (factorSpace D t) (inside (Joined K A) (joinPoint p) V)

def initial (x : A) (c : K) :=
  (∀ l, V.valuation (c * scaled D p t x l) ≤ 1) ∧
  ∃ l, V.valuation (c * scaled D p t x l) = 1

variable {D p V t}

lemma initial_mem {c : K} {x : A} (h : initial D p V t x c) :
    strand c x ∈ onWords D p V t := by
  apply (all_words _ _ _).mpr
  intro l
  change joinPoint p (repeatD _ _ _) ∈ V
  rw [strand_eval,← V.valuation_le_one_iff]
  exact h.1 _

lemma inside_map (hp : ∀ x, V.valuation (p x) ≤ 1) (ht : V.valuation t ≤ 1) :
    ∀ x, rightBase K A x ∈ onWords D p V t := by
  intro x
  apply (all_words _ _ _).mpr
  intro l
  have he : rightBase K A x = strand (1:K) x := by simp [strand]
  change joinPoint p (repeatD _ _ _) ∈ V
  rw [he,strand_eval,one_mul,← V.valuation_le_one_iff,scaled,map_mul,map_pow]
  simpa only [one_mul] using mul_le_mul (pow_le_one₀ (n := l.length) zero_le ht) (hp (repeatD D l x)) zero_le zero_le

set_option maxHeartbeats 600000 in
lemma initial_mul (hp : ∀ x, V.valuation (p x) ≤ 1) (ht : V.valuation t ≤ 1)
    {c d : K} {x y : A} (hx : initial D p V t x c) (hy : initial D p V t y d) :
    initial D p V t (x*y) (c*d) := by
  let C := onWords D p V t
  let r := (rightBase K A).codRestrict C (inside_map (D := D) hp ht)
  let _ : Algebra ℚ C := (r.comp (algebraMap ℚ A)).toAlgebra
  let s := (joinPoint p).comp C.subtype
  have hs (x : C) : s x ∈ V := (all_words _ _ _).mp x.property []
  let e := s.codRestrict V.toSubring hs
  choose T hT using fun i => pull_derivation C.subtype C.subtype_injective (factorSpace D t i)
    (fun z => ⟨⟨_,words_closed _ _ i z.property⟩,rfl⟩)
  let J := (maximalIdeal V).comap e
  have hj : (core T J).IsPrime := core_prime ((show (maximalIdeal V).IsPrime from inferInstance).comap e)
  have he (z : C) (l : List (Fin m)) :
      C.subtype (repeatD T l z) = repeatD (factorSpace D t) l (C.subtype z) := by
    induction l generalizing z with
    | nil => rfl
    | cons i l ih => rw [repeatD,ih,hT,repeatD]
  have hw (z : C) (a : K) (f : A) (hz : C.subtype z = strand a f) :
      z ∉ core T J ↔ initial D p V t f a := by
    have hh (l : List (Fin m)) : (e (repeatD T l z) : K) = a * scaled D p t f l := by
      change joinPoint p (C.subtype (repeatD T l z)) = _
      rw [he,hz,strand_eval]
    have hv (l : List (Fin m)) : V.valuation (a * scaled D p t f l) ≤ 1 :=
      hh l ▸ V.valuation_le_one (e (repeatD T l z))
    change (¬∀ l, e (repeatD T l z) ∈ maximalIdeal V) ↔ _
    simp only [V.valuation_lt_one_iff,hh,initial,not_forall,not_lt]
    exact ⟨fun ⟨l,hl⟩ => ⟨hv,l,le_antisymm (hv l) hl⟩,fun h => h.2.imp fun l hl => hl.ge⟩
  let u : C := ⟨strand c x,initial_mem hx⟩
  let v : C := ⟨strand d y,initial_mem hy⟩
  have hm : C.subtype (u*v) = strand (c*d) (x*y) := by
    change strand c x * strand d y = _
    simp only [strand,map_mul]
    ring
  exact (hw (u*v) _ _ hm).mp (hj.mul_notMem ((hw u _ _ rfl).mpr hx) ((hw v _ _ rfl).mpr hy))

end Gromov.CurvedNonlinear.Characteristic.Simple
end
