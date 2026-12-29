module

public import CliffordTorus.ConeFields

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus.Ordered.Cone

open Gromov Gromov.Curved Gromov.Curved.Conormal MvPolynomial Finset

open scoped ContDiff
open Gromov.Jets Gromov.LocalDecomp Gromov.LocalDecomp.FlatGermThree
open Gromov.LocalDecomp.TorusThreeSeven
open Gromov.Nash Gromov.Targets

variable {K : Type} [Field K] {p : Z →+* K}

structure Sound (p : Z →+* K) : Prop where
  equal : ∀ {g h : Z}, (∀ x, ev x g = ev x h) → sameJet D p g h
  radial : p r ≠ 0

def center (x : R 3) := (RingHom.ker (atPoint coneTorus37Coord_analytic x)).comap
  (forget (auxiliary x))

theorem sound {x : R 3} {J : Ideal (MvPolynomial Axis Z)}
    (hJ : JetPrime D (center x) J) (q : MvPolynomial Axis Z →+* K)
    (hq : RingHom.ker q = J) (hp : ∀ z, q (C z) = p z) : Sound p := by
  constructor
  · intro g h hh
    have hs := vanishes coneTorus37Coord_analytic (g-h)
      (fun z => by rw [map_sub]; exact sub_eq_zero.mpr (hh z)) x
    have he (z : Z) (hz : stays D (center x) z) : p z = 0 := by
      rw [← hp,← RingHom.mem_ker,hq]
      exact hJ.identities _ hz
    refine ⟨sub_eq_zero.mp (by rw [← map_sub]; exact he _ hs),fun i => ?_,fun i j => ?_⟩
    · simpa only [map_sub,sub_eq_zero] using he _ (hs.next i)
    · simpa only [map_sub,sub_eq_zero] using he _ ((hs.next j).next i)
  · intro hz
    have h : ev x r = 0 := hJ.below r (by rw [← hq,RingHom.mem_ker,hp,hz])
    rw [ev_r] at h
    exact rhoReal_ne_zero x h

theorem Sound.da (S : Sound p) (i j : Axis) :
    p (D i (a j)) = if j = i then -p (b j) else 0 := by
  have hh := S.equal (g := D i (a j)) (h := if j = i then -b j else 0)
    (fun x => by rw [d_a,apply_ite (ev x),map_neg,map_zero])
  simpa only [apply_ite p,map_neg,map_zero] using hh.1

theorem Sound.db (S : Sound p) (i j : Axis) :
    p (D i (b j)) = if j = i then p (a j) else 0 := by
  have hh := S.equal (g := D i (b j)) (h := if j = i then a j else 0)
    (fun x => by rw [d_b,apply_ite (ev x),map_zero])
  simpa only [apply_ite p,map_zero] using hh.1

theorem Sound.du (S : Sound p) (i : Axis) : p (D i u) = -p (b i) := by
  fin_cases i <;> simp [u,S.da]

theorem Sound.dv (S : Sound p) (i : Axis) : p (D i v) = p (a i) := by
  fin_cases i <;> simp [v,S.db]

theorem Sound.length (S : Sound p) (i : Axis) :
    p (a i)^2 + p (b i)^2 = p (C (weight i ^ 2)) := by
  have hh := S.equal (g := a i ^ 2 + b i ^ 2) (h := C (weight i ^ 2)) (fun x => by
    rw [map_add,map_pow,map_pow,ev_a,ev_b,ev,sample_C]
    linear_combination weight i ^ 2 * z_unit_sq x i)
  simpa only [map_add,map_pow] using hh.1

theorem Sound.nonzero (S : Sound p) (i : Axis) : p (a i)^2 + p (b i)^2 ≠ 0 := by
  rw [S.length]
  exact (map_ne_zero_iff _ (p.comp C).injective).mpr (by fin_cases i <;> norm_num [weight])

theorem Sound.distinct (S : Sound p) : Function.Injective fun i => p (a i)^2 + p (b i)^2 := by
  intro i j hh
  simp only [S.length] at hh
  have he : weight i ^ 2 = weight j ^ 2 := (p.comp C).injective hh
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [weight] at he

theorem Sound.radius (S : Sound p) : sameJet D p (r*r) (u*u+v*v) := by
  apply S.equal
  intro x
  rw [map_add,map_mul,map_mul,map_mul,ev_u,ev_v,ev_r]
  exact rhoReal_sq _

theorem Sound.plane (S : Sound p) : p u ^ 2 + p v ^ 2 ≠ 0 := by
  have hh := S.radius.1
  rw [map_add,map_mul,map_mul,map_mul] at hh
  rw [sq,sq,← hh]
  exact mul_ne_zero S.radial S.radial

end CliffordTorus.Ordered.Cone
end
