module

public import Conway99.BalancedLaplacian
public import Conway99.BalancedPeriods
public import Conway99.GridPeriods
public import Conway99.ThinProjection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y B : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V

open Module

def periodEdges (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℚ →ₗ[ℚ] Matrix V V ℚ :=
  (edgeHalf G).comp (LinearMap.mulRight ℚ (G.adjMatrix ℚ))

def quietPeriods (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  squareDual G ⊓ LinearMap.ker (periodEdges G)

def balancedEdges (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  centeredClose G ⊓ LinearMap.ker (Matrix.diagLinearMap V ℚ ℚ)

lemma period_edges_apply (X : Matrix V V ℚ) : periodEdges G X = edgeHalf G (X * A) := rfl

lemma dual_product_symm (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G) :
    (X * A).IsSymm := by
  obtain ⟨s,_,_,_,c⟩ := (dual_iff h).mp p
  rw [Matrix.IsSymm,transpose_mul,s.eq,TriangleForest.adjMatrix_transpose,c]

lemma dual_product_diag (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G) (i : V) :
    (X * A) i i = 0 := by
  obtain ⟨_,_,e,_,_⟩ := (dual_iff h).mp p
  rw [_root_.SimpleGraph.mul_adjMatrix_apply]
  exact sum_eq_zero fun j m => e (by simpa using m)

lemma period_edges_edge (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G) {i j : V}
    (e : G.Adj i j) : periodEdges G X i j = (X * A) i j := by
  rw [period_edges_apply,half_edge _ e,(dual_product_symm h p).apply i j]
  ring

lemma period_edges_load (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G) (i : V) :
    ∑ j, periodEdges G X i j = 2 * (X * J) i i := by
  have a : ∑ j, periodEdges G X i j = (X * A * A) i i := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply,← sum_subset (subset_univ (G.neighborFinset i))]
    · exact sum_congr rfl fun j m => period_edges_edge h p (by simpa using m)
    intro j _ n
    exact half_off _ (by simpa using n)
  obtain ⟨_,d,_,_,_⟩ := (dual_iff h).mp p
  rw [a,Matrix.mul_assoc,adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.smul_apply,d i,dual_product_diag h p i]
  simp

lemma dual_ones_commute (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G) :
    J * X = X * J := by
  obtain ⟨_,_,_,_,c⟩ := (dual_iff h).mp p
  have t : (2 : ℚ) • J = A * A + A - (12 : ℚ) • (1 : Matrix V V ℚ) := by
    rw [adjMatrix_sq_rat h]
    module
  have u : (2 : ℚ) • (J * X) = (2 : ℚ) • (X * J) := by
    rw [← Matrix.smul_mul,← Matrix.mul_smul,t,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,
      Matrix.mul_add,Matrix.mul_assoc,c,← Matrix.mul_assoc,c,Matrix.mul_assoc,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  exact smul_right_injective _ (two_ne_zero) u

lemma unit_trace (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G) :
    (X * nonedgeUnit G).trace = (X * J).trace := by
  obtain ⟨_,d,e,_,_⟩ := (dual_iff h).mp p
  rw [nonedgeUnit,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,trace_sub,trace_sub,
    vanishing_adj e,show X.trace = 0 by simp [Matrix.trace,d],sub_zero,sub_zero]

lemma centered_rows (h : G.IsSRGWith 99 14 1 2) (p : X ∈ centeredDual G) : X * J = 0 := by
  apply constant_total h (dual_ones_commute h p.1)
  rw [← unit_trace h p.1]
  exact LinearMap.congr_fun (show pairing (Submodule.span ℚ {nonedgeUnit G}) X = 0 from p.2)
    ⟨_,Submodule.mem_span_singleton_self _⟩

lemma shift_edge_pairing (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G)
    (m : B ∈ closeSpace G) (z : ∀ i, B i i = 0) :
    (X * shift G B).trace = 2 * (periodEdges G X * B).trace := by
  obtain ⟨_,d,e,_,c⟩ := (dual_iff h).mp p
  have a : (periodEdges G X * B).trace = (X * A * B).trace := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply (M := periodEdges G X),
      Matrix.mul_apply (M := X * A)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases n : i = j
    · rw [n,z,mul_zero,mul_zero]
    by_cases k : G.Adj i j
    · rw [period_edges_edge h p k]
    rw [m.2 (Ne.symm n) (fun t => k t.symm),mul_zero,mul_zero]
  rw [a,shift_apply,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,vanishing_pair d e m,
    add_zero,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm (X * B),← Matrix.mul_assoc,c]
  ring

lemma balanced_edges_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (balancedEdges G) = 594 := by
  have t := restrict_rank (centeredClose G) (Matrix.diagLinearMap V ℚ ℚ)
  have f : (centeredClose G).map (Matrix.diagLinearMap V ℚ ℚ) = ⊤ := by
    refine eq_top_iff.mpr fun d _ => ?_
    let g : V → ℚ := ((13/170 : ℚ) • (1 : Matrix V V ℚ) - (1/170 : ℚ) • A +
      (1/2380 : ℚ) • J) *ᵥ d
    have k : (A + (14 : ℚ) • (1 : Matrix V V ℚ)) *ᵥ g = d := by
      unfold g
      rw [mulVec_mulVec,show (A + (14 : ℚ) • (1 : Matrix V V ℚ)) *
        ((13/170 : ℚ) • (1 : Matrix V V ℚ) - (1/170 : ℚ) • A + (1/2380 : ℚ) • J) = 1 from ?_,
        one_mulVec]
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_one,Matrix.one_mul,adjMatrix_sq_rat h,adjMatrix_mul_ones h]
      module
    let C : Matrix V V ℚ := Matrix.of fun i j => if G.Adj i j then g i + g j else 0
    refine ⟨diagonal d - C,⟨⟨?_,?_⟩,?_⟩,?_⟩
    · ext i j
      by_cases n : i = j
      · subst n; rfl
      simp only [transpose_apply,Matrix.sub_apply,diagonal_apply_ne _ n,
        diagonal_apply_ne _ (Ne.symm n),C,Matrix.of_apply,G.adj_comm j i,add_comm (g j)]
    · intro i j n e
      simp [diagonal_apply_ne _ n,C,e]
    · refine LinearMap.mem_ker.mpr (funext fun i => ?_)
      have q := congrFun k i
      rw [Matrix.add_mulVec,Pi.add_apply,_root_.SimpleGraph.adjMatrix_mulVec_apply,
        Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul] at q
      have r : ∑ j, C i j = 14 * g i + ∑ j ∈ G.neighborFinset i, g j := by
        simp only [C,Matrix.of_apply]
        rw [← sum_filter,sum_add_distrib,sum_const,nsmul_eq_mul]
        have w : univ.filter (fun j => G.Adj i j) = G.neighborFinset i := by
          ext j; simp
        rw [w,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular i]
        norm_num
      rw [loads_apply]
      simp only [Matrix.sub_apply,sum_sub_distrib,r,diagonal_apply,sum_ite_eq,mem_univ,ite_true,
        Pi.zero_apply]
      linarith
    funext i
    simp [C]
  rw [centered_close_rank h,f,finrank_top,finrank_pi,h.card] at t
  unfold balancedEdges
  omega

theorem quiet_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ quietPeriods G ↔ X ∈ squareDual G ∧ ∀ ⦃i j⦄, G.Adj i j → (X * A) i j = 0 := by
  refine ⟨fun p => ⟨p.1,fun i j e => ?_⟩,fun p => ⟨p.1,LinearMap.mem_ker.mpr ?_⟩⟩
  · rw [← period_edges_edge h p.1 e,show periodEdges G X = 0 from p.2,Matrix.zero_apply]
  ext i j
  by_cases e : G.Adj i j
  · rw [period_edges_edge h p.1 e,p.2 e,Matrix.zero_apply]
  exact half_off _ e

theorem quiet_periods_le (h : G.IsSRGWith 99 14 1 2) : quietPeriods G ≤ periodSpace G := by
  intro X p
  have v : periodEdges G X = 0 := p.2
  have r : X * J = 0 := by
    apply constant_total h (dual_ones_commute h p.1)
    refine sum_eq_zero fun i _ => ?_
    have t := period_edges_load h p.1 i
    rw [v] at t
    simpa using t.symm
  refine ⟨⟨p.1,LinearMap.mem_ker.mpr (LinearMap.ext ?_)⟩,LinearMap.mem_ker.mpr (LinearMap.ext ?_)⟩
  · rintro ⟨Y,q⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp q
    change (X * a • nonedgeUnit G).trace = 0
    rw [Matrix.mul_smul,trace_smul,unit_trace h p.1,r,trace_zero,smul_zero]
  rintro ⟨_,⟨B,q,rfl⟩⟩
  change (X * shift G B).trace = 0
  have t := thin_characterization h q
  rw [shift_edge_pairing h p.1 t.close t.diag,v,Matrix.zero_mul,trace_zero,mul_zero]

theorem period_split (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (periodSpace G) ≤ 230 + finrank ℚ (quietPeriods G) := by
  have a := restrict_rank (periodSpace G) (periodEdges G)
  have i : periodSpace G ⊓ LinearMap.ker (periodEdges G) = quietPeriods G :=
    le_antisymm (fun _ p => ⟨p.1.1.1,p.2⟩) fun _ p => ⟨quiet_periods_le h p,p.2⟩
  have s : thinEdges G ≤ balancedEdges G := by
    intro B p
    have t := thin_characterization h p
    refine ⟨⟨t.close,LinearMap.mem_ker.mpr (funext fun i => ?_)⟩,
      LinearMap.mem_ker.mpr (funext fun i => t.diag i)⟩
    rw [loads_apply,← sum_subset (subset_univ (G.neighborFinset i))]
    · exact t.zero i
    intro j _ n
    by_cases k : i = j
    · rw [← k,t.diag]
    exact t.close.2 k (by simpa using n)
  have m : (periodSpace G).map (periodEdges G) ≤
      balancedEdges G ⊓ LinearMap.ker (pairing (thinEdges G)) := by
    rintro _ ⟨X,p,rfl⟩
    refine ⟨⟨⟨half_close _,LinearMap.mem_ker.mpr (funext fun i => ?_)⟩,
      LinearMap.mem_ker.mpr (funext fun i => half_diag _ i)⟩,LinearMap.mem_ker.mpr (LinearMap.ext ?_)⟩
    · rw [loads_apply]
      change ∑ j, periodEdges G X i j = 0
      rw [period_edges_load h p.1.1,centered_rows h p.1]
      simp
    rintro ⟨B,q⟩
    change (periodEdges G X * B).trace = 0
    have t := thin_characterization h q
    have u : (X * shift G B).trace = 0 :=
      LinearMap.congr_fun (show pairing (edgeShifts G) X = 0 from p.2) ⟨_,⟨B,q,rfl⟩⟩
    rw [shift_edge_pairing h p.1.1 t.close t.diag] at u
    linarith
  have b := Submodule.finrank_mono m
  have c := trace_complement_dim s (show balancedEdges G ≤ symSpace V from fun _ p => p.1.1.1)
  rw [thin_rank h,balanced_edges_rank h] at c
  rw [i] at a
  omega

theorem quiet_square_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) ≤ 528 + finrank ℚ (quietPeriods G) := by
  have a := period_split h
  have b := period_rank h
  omega

theorem quiet_grid_bound (h : G.IsSRGWith 99 14 1 2)
    (t : finrank ℚ (quietPeriods G) ≤ (Diagonal.grids G).card) :
    finrank ℚ (squareSpace G) ≤ 528 + (Diagonal.grids G).card := by
  have a := quiet_square_bound h
  omega

theorem quiet_ceiling (h : G.IsSRGWith 99 14 1 2) (q : finrank ℚ (quietPeriods G) ≤ 22) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  have a := quiet_square_bound h
  omega

end Conway99.Correspondence
