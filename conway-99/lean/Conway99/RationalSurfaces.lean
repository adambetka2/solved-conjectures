module

public import Conway99.QuietPeriods
public import Conway99.EdgeGap

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Module

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {i j k : V}

def SurfaceBounds : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 →
      301 ≤ finrank ℚ (squareSpace G) ∧ finrank ℚ (squareSpace G) ≤ 400

def triangleFlow (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (skewProjection G).comp ((commutator G).comp (periodEdges G))

def closedPeriods (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  periodSpace G ⊓ LinearMap.ker (triangleFlow G)

def periodLoads (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (loads V).comp (triangleFlow G)

lemma triangleFlow_mem (X : Matrix V V ℚ) : triangleFlow G X ∈ skewEdges G :=
  skew_proj.map_mem _

lemma periodEdges_close (X : Matrix V V ℚ) : periodEdges G X ∈ closeSpace G :=
  ⟨half_symm _,fun _ _ _ n => half_off _ n⟩

lemma triangleFlow_edge (X : Matrix V V ℚ) (e : G.Adj i j) :
    triangleFlow G X i j = commutator G (periodEdges G X) i j := by
  let f := periodEdges G X
  have t : f.IsSymm := (periodEdges_close X).1
  change (if G.Adj i j then (commutator G f i j - commutator G f j i) / 2 else 0) =
    commutator G f i j
  rw [ite_eq_left e,commutator_apply,Matrix.sub_apply,Matrix.sub_apply,symm_adj t,symm_adj t]
  ring

lemma triangleFlow_value (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ)
    (e : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k) :
    triangleFlow G X i j = periodEdges G X j k - periodEdges G X i k := by
  have c := periodEdges_close (G := G) X
  have d (r : V) : periodEdges G X r r = 0 := half_off _ (by simp)
  rw [triangleFlow_edge X e,commutator_apply,Matrix.sub_apply,symm_adj c.1,
    close_common c (fun _ => d j),close_common c (fun _ => d i),
    triangle_common h e.symm b a,triangle_common h e a b,sum_singleton,sum_singleton]

theorem closed_period_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ closedPeriods G ↔ X ∈ periodSpace G ∧
      ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → G.Adj j k →
        (X * G.adjMatrix ℚ) j k = (X * G.adjMatrix ℚ) i k := by
  constructor
  · intro p
    refine ⟨p.1,fun i j k e a b => ?_⟩
    have r := triangleFlow_value h X e a b
    rw [show triangleFlow G X = 0 from p.2,Matrix.zero_apply,period_edges_edge h p.1.1.1 b,
      period_edges_edge h p.1.1.1 a] at r
    exact sub_eq_zero.mp r.symm
  rintro ⟨p,q⟩
  refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
  ext i j
  by_cases e : G.Adj i j
  · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
    rw [triangleFlow_value h X e a b,period_edges_edge h p.1.1 b,period_edges_edge h p.1.1 a,
      q e a b,sub_self,Matrix.zero_apply]
  exact (triangleFlow_mem X).2 e

theorem quiet_closed (h : G.IsSRGWith 99 14 1 2) : quietPeriods G ≤ closedPeriods G := by
  intro X p
  refine ⟨quiet_periods_le h p,LinearMap.mem_ker.mpr ?_⟩
  rw [triangleFlow,LinearMap.comp_apply,LinearMap.comp_apply,show periodEdges G X = 0 from p.2,
    map_zero,map_zero]

lemma surface_pair (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ squareDual G) (q : W ∈ circulating G) :
    (X * shift G (margin G W)).trace = -2 * (triangleFlow G X * W).trace := by
  have t : margin G W ∈ thinEdges G := by
    rw [← circulating_margin h]
    exact ⟨W,q,rfl⟩
  have c := thin_characterization h t
  have b : (periodEdges G X * boundary G W).trace = 0 := by
    rw [trace_mul_comm]
    exact vanishing_pair (boundary_signs h W).diag (boundary_signs h W).edge (periodEdges_close X)
  have f : (triangleFlow G X * W).trace = (commutator G (periodEdges G X) * W).trace := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply (M := triangleFlow G X),
      Matrix.mul_apply (M := commutator G (periodEdges G X))]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : G.Adj i j
    · rw [triangleFlow_edge _ e]
    rw [q.1.2 (fun n => e n.symm),mul_zero,mul_zero]
  rw [shift_edge_pairing h p c.close c.diag,margin_apply,Matrix.mul_sub,trace_sub,
    b,sub_zero,bracket_pair,← f]
  ring

theorem period_circulation_pair (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ periodSpace G) (q : W ∈ circulating G) :
    (triangleFlow G X * W).trace = 0 := by
  have t : margin G W ∈ thinEdges G := by
    rw [← circulating_margin h]
    exact ⟨W,q,rfl⟩
  have a : (X * shift G (margin G W)).trace = 0 :=
    LinearMap.congr_fun (show pairing (edgeShifts G) X = 0 from p.2)
      ⟨_,⟨_,t,rfl⟩⟩
  rw [surface_pair h p.1.1 q] at a
  linarith

theorem closed_centered_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ closedPeriods G ↔ X ∈ centeredDual G ∧
      ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → G.Adj j k →
        (X * G.adjMatrix ℚ) j k = (X * G.adjMatrix ℚ) i k := by
  rw [closed_period_iff h]
  refine ⟨fun p => ⟨p.1.1,p.2⟩,?_⟩
  rintro ⟨p,q⟩
  have z : triangleFlow G X = 0 := by
    ext i j
    by_cases e : G.Adj i j
    · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
      rw [triangleFlow_value h X e a b,period_edges_edge h p.1 b,period_edges_edge h p.1 a,
        q e a b,sub_self,Matrix.zero_apply]
    exact (triangleFlow_mem X).2 e
  refine ⟨⟨p,LinearMap.mem_ker.mpr (LinearMap.ext ?_)⟩,q⟩
  rintro ⟨_,⟨Y,t,rfl⟩⟩
  rw [← circulating_margin h] at t
  obtain ⟨W,w,rfl⟩ := t
  change (X * shift G (margin G W)).trace = 0
  rw [surface_pair h p.1 w,z,Matrix.zero_mul,trace_zero,mul_zero]

theorem period_load_kernel (h : G.IsSRGWith 99 14 1 2) :
    periodSpace G ⊓ LinearMap.ker (periodLoads G) = closedPeriods G := by
  refine le_antisymm ?_ ?_
  · intro X p
    have u : triangleFlow G X ∈ circulating G := ⟨triangleFlow_mem _,p.2⟩
    refine ⟨p.1,LinearMap.mem_ker.mpr (eq_zero_of_trace_squares ?_)⟩
    rw [u.1.1,Matrix.mul_neg,trace_neg,period_circulation_pair h p.1 u,neg_zero]
  intro X p
  refine ⟨p.1,LinearMap.mem_ker.mpr ?_⟩
  rw [periodLoads,LinearMap.comp_apply,show triangleFlow G X = 0 from p.2,map_zero]

theorem period_load_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ((periodSpace G).map (periodLoads G)) ≤ 98 := by
  have l : (periodSpace G).map (periodLoads G) ≤ (skewEdges G).map (loads V) := by
    rintro _ ⟨X,_,rfl⟩
    exact ⟨_,triangleFlow_mem X,rfl⟩
  have a := Submodule.finrank_mono l
  have b := restrict_rank (skewEdges G) (loads V)
  rw [skew_dimension h,show skewEdges G ⊓ LinearMap.ker (loads V) = circulating G from rfl,
    circulating_rank h] at b
  omega

theorem surface_square_identity (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) =
      298 + finrank ℚ ((periodSpace G).map (periodLoads G)) + finrank ℚ (closedPeriods G) := by
  have a := restrict_rank (periodSpace G) (periodLoads G)
  rw [period_load_kernel h] at a
  have b := period_rank h
  omega

theorem closed_square_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) ≤
      396 + finrank ℚ (closedPeriods G) := by
  have a := surface_square_identity h
  have b := period_load_rank h
  omega

theorem surface_targets (h : G.IsSRGWith 99 14 1 2) :
    (301 ≤ finrank ℚ (squareSpace G) ∧ finrank ℚ (squareSpace G) ≤ 400) ↔
      (3 + finrank ℚ (edgeKernel G) ≤ finrank ℚ ((periodSpace G).map (periodLoads G)) +
        finrank ℚ (closedPeriods G) ∧
      finrank ℚ ((periodSpace G).map (periodLoads G)) + finrank ℚ (closedPeriods G) ≤
        102 + finrank ℚ (edgeKernel G)) := by
  have a := surface_square_identity h
  omega

theorem closed_square_four_hundred (h : G.IsSRGWith 99 14 1 2)
    (p : finrank ℚ (closedPeriods G) ≤ 4 + finrank ℚ (edgeKernel G)) :
    finrank ℚ (squareSpace G) ≤ 400 := by
  have a := closed_square_bound h
  omega

end Conway99.Correspondence
