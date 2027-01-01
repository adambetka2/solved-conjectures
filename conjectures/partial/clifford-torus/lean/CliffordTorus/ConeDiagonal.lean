module

public import CliffordTorus.ConePoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus.Ordered.Cone

open Gromov Gromov.Curved Gromov.Curved.Conormal MvPolynomial Finset

open scoped ContDiff
open Gromov.Jets Gromov.LocalDecomp Gromov.LocalDecomp.FlatGermThree
open Gromov.LocalDecomp.TorusThreeSeven
open Gromov.Nash Gromov.Targets

variable {K : Type} [Field K] {p : Z →+* K} {e : Slot → K}

def mix (i : Axis) (l m n : Z) :=
  C (weight i) * (C (weight i)*l + C (rowOne i)*m + C (rowTwo i)*n)

theorem mix_zero (i : Axis) {l m n : Z} (hl : traceAt D p e l = 0)
    (hm : traceAt D p e m = 0) (hn : traceAt D p e n = 0) :
    traceAt D p e (mix i l m n) = 0 := by
  have hh (c : ℝ) (x : Z) := trace_scale D p e (C c) x (fun j => d_C j c)
  simp only [mix,hh,trace_add,hl,hm,hn,mul_zero,add_zero]

theorem Sound.mix_a (S : Sound p) (i : Axis) : sameJet D p (a i) (mix i u (f 3) (f 5)) := by
  apply S.equal
  intro x
  simp only [mix,map_mul,map_add,ev_a,ev_f,ev_u,ev,sample_C]
  fin_cases i <;> simp [coneTorus37Coord,u0Real,wrReal,weight,rowOne,rowTwo] <;> ring

theorem Sound.mix_b (S : Sound p) (i : Axis) : sameJet D p (b i) (mix i v (f 4) (f 6)) := by
  apply S.equal
  intro x
  simp only [mix,map_mul,map_add,ev_b,ev_f,ev_v,ev,sample_C]
  fin_cases i <;> simp [coneTorus37Coord,u1Real,wiReal,weight,rowOne,rowTwo] <;> ring

theorem Sound.trace_a (S : Sound p) (e : Slot → K) (k : Axis) :
    traceAt D p e (a k) = -p (a k) * e s(k,k) := by
  have hd (i j) : p (D i (D j (a k))) = if k = j then -(if k = i then p (a k) else 0) else 0 := by
    have hh := S.equal (g := D j (a k)) (h := if k = j then -b k else 0)
      (fun x => by rw [d_a,apply_ite (ev x),map_neg,map_zero])
    rw [hh.2.1,apply_ite (D i),map_neg,map_zero,apply_ite p,map_neg,map_zero,S.db]
  simp [traceAt,hd,ite_mul,neg_ite]

theorem Sound.trace_b (S : Sound p) (e : Slot → K) (k : Axis) :
    traceAt D p e (b k) = -p (b k) * e s(k,k) := by
  have hd (i j) : p (D i (D j (b k))) = if k = j then (if k = i then -p (b k) else 0) else 0 := by
    have hh := S.equal (g := D j (b k)) (h := if k = j then a k else 0)
      (fun x => by rw [d_b,apply_ite (ev x),map_zero])
    rw [hh.2.1,apply_ite (D i),map_zero,apply_ite p,map_zero,S.da]
  simp [traceAt,hd,ite_mul]

theorem Sound.diagonal (S : Sound p) (hf : ∀ k, traceAt D p e (f k) = 0)
    (hu : traceAt D p e u = 0) (hv : traceAt D p e v = 0) (k : Axis) :
    e s(k,k) = 0 := by
  have ha := ((S.trace_a e k).symm.trans ((S.mix_a k).trace e)).trans
    (mix_zero k hu (hf 3) (hf 5))
  have hb := ((S.trace_b e k).symm.trans ((S.mix_b k).trace e)).trans
    (mix_zero k hv (hf 4) (hf 6))
  by_contra h
  have h1 := neg_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right h)
  have h2 := neg_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right h)
  exact S.nonzero k (by rw [h1,h2]; ring)

end CliffordTorus.Ordered.Cone
end
