module

public import Conway99.OuterSurfaces

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {x y z u : V} {X : Matrix V V ℚ}

def surfaceValue (S : Finset V) : Matrix V V ℚ →ₗ[ℚ] ℚ where
  toFun Y := (∑ i ∈ S, ∑ j ∈ S, Y i j) / 4
  map_add' := by intro A B; simp [sum_add_distrib, add_div]
  map_smul' := by intro a B; simp [← mul_sum, mul_div_assoc]

def outerEvaluation (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    Matrix V V ℚ →ₗ[ℚ] (outerCycles G T →ₗ[ℚ] ℚ) where
  toFun Y :=
    { toFun := fun w => ∑ f, w.val f * surfaceValue f.val Y
      map_add' := by intro a b; simp [add_mul,sum_add_distrib]
      map_smul' := by intro a b; simp [mul_assoc,mul_sum] }
  map_add' := by intro A B; ext w; simp [mul_add,sum_add_distrib]
  map_smul' := by intro a B; ext w; simp [mul_sum,mul_left_comm]

def missedPeriods (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :=
  periodSpace G ⊓ LinearMap.ker (outerEvaluation G T)

theorem missed_period_iff :
    X ∈ missedPeriods G T ↔ X ∈ periodSpace G ∧
      ∀ w : outerCycles G T, ∑ f, w.val f * surfaceValue f.val X = 0 := by
  constructor
  · intro p
    exact ⟨p.1,fun w => LinearMap.congr_fun (LinearMap.mem_ker.mp p.2) w⟩
  rintro ⟨p,r⟩
  exact ⟨p,LinearMap.mem_ker.mpr (LinearMap.ext r)⟩

lemma surface_triangle_value (h : G.IsSRGWith 99 14 1 2) (p : X ∈ periodSpace G)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    surfaceValue {x,y,z} X = 0 := by
  obtain ⟨_,d,e,_⟩ := (dual_iff h).mp p.1.1
  simp [surfaceValue,xy.ne,xz.ne,yz.ne,d,e xy,e xz,e yz,e xy.symm,e xz.symm,e yz.symm]

lemma surface_square_value (h : G.IsSRGWith 99 14 1 2) (p : X ∈ periodSpace G)
    (q : circuit G x y z u) : surfaceValue {x,y,z,u} X = X x z := by
  obtain ⟨s,d,e,f,_⟩ := (dual_iff h).mp p.1.1
  have g : X y u = X x z := (f q).symm
  obtain ⟨n,m,a,b,c,r⟩ := q
  have k : X z x = X x z := s.apply _ _
  have l : X u y = X x z := (s.apply _ _).trans g
  simp [surfaceValue,n,m,a.ne,b.ne,c.ne,r.ne.symm,d,k,l,g,e a,e b,e c,e r,e a.symm,e b.symm,
    e c.symm,e r.symm]
  ring

theorem outer_period_rank (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    finrank ℚ ((periodSpace G).map (outerEvaluation G T)) ≤ 100 := by
  have a := (periodSpace G |>.map (outerEvaluation G T)).finrank_le
  rw [finrank_linearMap ℚ ℚ, finrank_self, mul_one] at a
  exact a.trans (outer_surface_bound h T t.1 t.2)

theorem outer_square_bound (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) ≤ 398 + finrank ℚ (missedPeriods G T) := by
  have a := restrict_rank (periodSpace G) (outerEvaluation G T)
  have b := outer_period_rank h t
  have c := period_rank h
  unfold missedPeriods
  omega

theorem outer_square_four_hundred (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (m : finrank ℚ (missedPeriods G T) ≤ 2 + finrank ℚ (edgeKernel G)) :
    finrank ℚ (squareSpace G) ≤ 400 := by
  have a := outer_square_bound h t
  omega

end Conway99.Correspondence
