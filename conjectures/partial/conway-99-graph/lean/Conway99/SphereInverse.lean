module

public import Conway99.SphereFields

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {X Y Z K : Matrix V V ℤ} {x y u v : V}

def localPart (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℤ) :=
  (11 : ℤ) • inward G X + inward G (inward G X)

lemma SphereField.local_edge (p : SphereField G X) (h : G.IsSRGWith 99 14 1 2) :
    EdgeField G (localPart G X) :=
  ((p.fields h).1.scale 11).add (((p.fields h).1.fields h).1)

theorem SphereField.inverse (p : SphereField G X) (h : G.IsSRGWith 99 14 1 2) :
    (120 : ℤ) • X =
      (11 : ℤ) • transverse G X - sphere G (transverse G X) + sphere G (localPart G X) := by
  have t := restricted_square h p.2
  rw [p.1] at t
  have e := congrArg (sphere G) t
  rw [sphere_add,sphere_add,(p.fields h).1.sphere_square h,sphere_scale] at e
  have a : sphere G (sphere G X) =
      (12 : ℤ) • X - sphere G (inward G X) - sphere G X := by
    rw [← t]
    module
  have b : sphere G (sphere G (sphere G X)) =
      (12 : ℤ) • sphere G X + (sphere G (inward G (inward G X)) + sphere G (inward G X)) -
      sphere G (sphere G X) := by
    rw [← e]
    module
  rw [localPart,transverse,sphere_add,sphere_add,sphere_scale,sphere_scale,b,a]
  module

theorem transverse_rigidity (h : G.IsSRGWith 99 14 1 2) (p : SphereField G K)
    (s : Kᵀ = K) (e : Matrix.of (edge G) * K + K * Matrix.of (edge G) = -K)
    (v : transverse G K = 0) : K = 0 := by
  have t := p.inverse h
  rw [v,sphere_zero,smul_zero,sub_zero,zero_add] at t
  have r : localPart G K = 0 := by
    apply pair_rigidity h _ (p.local_edge h)
    · rw [← t,transpose_smul,s]
    rw [← t,Matrix.mul_smul,Matrix.smul_mul,← smul_add,e,smul_neg]
  rw [r,sphere_zero] at t
  exact (smul_eq_zero.mp t).resolve_left (by decide)

end Conway99.Transport

