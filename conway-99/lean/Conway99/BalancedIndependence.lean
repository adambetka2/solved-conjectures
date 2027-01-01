module

public import Conway99.BalancedColumns
public import Conway99.BalancedPeriods
public import Conway99.SquareExcess
public import Conway99.TurnedRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "L" => shift G
local notation "P" => signProjection G
local notation "K" => commutator G

local notation "J" => onesMatrix V

lemma negative_center (h : G.IsSRGWith 99 14 1 2) (p : X ∈ negativeForms G) :
    X * J = 0 := by
  have b := congrArg (fun M => M * J) (negative_right p)
  rw [Matrix.mul_assoc,Matrix.smul_mul,adjMatrix_mul_ones h,Matrix.mul_smul] at b
  ext i j
  have d := congrArg (fun M => M i j) b
  simp only [Matrix.smul_apply,smul_eq_mul] at d
  rw [Matrix.zero_apply]
  linarith

lemma shift_without_constant (h : G.IsSRGWith 99 14 1 2) (q : X ∈ tests G)
    (t : X.trace = 0) (a : (X * A).trace = 0) (u : (X * J).trace = 0) :
    ∃ Z ∈ closeSpace G, L Z = X := by
  obtain ⟨_,⟨Y,z,rfl⟩,_,w,e⟩ := Submodule.mem_sup.mp q
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp w
  have d := eq_sub_of_add_eq e
  have f := shift_trace (G := G) Y
  have g := shift_adj_trace h Y
  have k := shift_total h Y
  rw [d,trace_sub,trace_smul,smul_eq_mul,t,onesMatrix_trace h] at f
  rw [d,Matrix.sub_mul,Matrix.smul_mul,trace_sub,a,trace_smul,
    trace_mul_comm (onesMatrix V),adjMatrix_mul_ones h,trace_smul,onesMatrix_trace h] at g
  rw [d,Matrix.sub_mul,Matrix.smul_mul,ones_mul_ones h,trace_sub,u,trace_smul,
    trace_smul,onesMatrix_trace h] at k
  simp only [smul_eq_mul] at g k
  have y : c = 0 := by linarith [close_total z]
  rw [y,zero_smul,add_zero] at e
  exact ⟨Y,z,e⟩

lemma negative_preimage (h : G.IsSRGWith 99 14 1 2) (p : X ∈ negativeTests G)
    (y : Balanced G Y) (q : X - L Y ∈ tests G) :
    ∃ Z ∈ closeSpace G, L Z = X - L Y := by
  have v := y.toOpposed
  have t : X.trace = 0 := p.2
  apply shift_without_constant h q
  · rw [trace_sub,t,show (L Y).trace = 0 by simp [Matrix.trace,v.shift_diag],sub_zero]
  · rw [Matrix.sub_mul,trace_sub,vanishing_adj (Y := L Y) (fun _ _ => v.shift_edge h),
      negative_right p.1,trace_smul,t,smul_zero,sub_zero]
  rw [Matrix.sub_mul,trace_sub,negative_center h p.1,trace_zero,shift_total h Y,
    v.total h,mul_zero,sub_zero]

lemma negative_separate (h : G.IsSRGWith 99 14 1 2) (p : X ∈ negativeTests G)
    (y : Balanced G Y) (z : W ∈ closeSpace G) (e : L W = X - L Y) : X = 0 := by
  have v := y.toOpposed
  have r : W * J = 0 := by
    have d := shift_centered h (X := W + Y + (1/7 : ℚ) • X) (by
      rw [map_add,map_add,map_smul,e,negative_shift p.1,smul_smul]
      module)
    rwa [Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,negative_center h p.1,smul_zero,
      v.balanced h y.edge_sum,add_zero,add_zero] at d
  have m := triangle_squares h z r (by
    intro i
    have a : (L Y * A) i i = 0 := by
      rw [_root_.SimpleGraph.mul_adjMatrix_apply]
      exact sum_eq_zero fun j b => v.shift_edge h (by simpa using b)
    rw [e,Matrix.sub_mul,Matrix.sub_apply,negative_right p.1,Matrix.smul_apply,smul_eq_mul,
      a,Matrix.sub_apply,v.shift_diag,sub_zero,sub_zero])
  have t : 0 ≤ 6 * (W * L W).trace := by
    rw [m]
    exact sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have g := shift_pairing (G := G) X (W + Y)
  rw [negative_shift p.1,Matrix.smul_mul,trace_smul,smul_eq_mul,Matrix.mul_add,trace_add,
    negative_pair h p.1 (show Y ∈ signs G ⊔ mixed G from Submodule.mem_sup_left v),
    map_add,e,sub_add_cancel] at g
  rw [e,Matrix.mul_sub,trace_sub,trace_mul_comm W X,trace_mul_comm W (L Y),
    vanishing_pair v.shift_diag (fun _ _ => v.shift_edge h) z] at t
  have s : X.IsSymm := p.1.1.1
  apply eq_zero_of_trace_squares
  rw [s.eq]
  linarith only [g,t,symmetric_trace s]

theorem negative_disjoint (h : G.IsSRGWith 99 14 1 2) :
    negativeTests G ⊓ extendedTests G = ⊥ := by
  refine bot_unique ?_
  rintro X ⟨p,q⟩
  obtain ⟨Z,t,_,⟨Y,y,rfl⟩,e⟩ := Submodule.mem_sup.mp q
  have d := eq_sub_of_add_eq e
  obtain ⟨W,z,w⟩ := negative_preimage h p y (d ▸ t)
  exact (Submodule.mem_bot ℚ).mpr (negative_separate h p y z w)
theorem extended_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (extendedTests G) =
      Module.finrank ℚ (tests G) + Module.finrank ℚ (periodRadical G) := by
  obtain ⟨c⟩ := corners_exist G
  have v := restrict_rank (extendedTests G) (tests G).mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (show tests G ≤ extendedTests G from le_sup_left)] at v
  have r := restrict_rank (balancedSpace G) ((tests G).mkQ.comp L)
  rw [LinearMap.ker_comp,Submodule.ker_mkQ,residual_preimage h c,Submodule.map_comp] at r
  have a := residual_exact h c
  have b := balanced_periods h
  have d := period_rank h
  unfold extendedTests at v ⊢
  rw [Submodule.map_sup,Submodule.mkQ_map_self,bot_sup_eq] at v
  omega

lemma orthogonal_tests (h : G.IsSRGWith 99 14 1 2)
    (q : X ∈ extendedTests G) (m : Y ∈ signs G ⊔ mixed G) : (X * Y).trace = 0 := by
  obtain ⟨Z,t,_,⟨W,w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp q
  rw [trace_mul_comm,Matrix.mul_add,trace_add,perpendicular h m t,balanced_test h w m,add_zero]

theorem negative_periods (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (negativeTests G) + Module.finrank ℚ (periodRadical G) ≤
      Module.finrank ℚ (periodSpace G) := by
  have i : negativeTests G ⊔ extendedTests G ≤
      symSpace V ⊓ LinearMap.ker (pairing (signs G ⊔ mixed G)) := by
    refine sup_le ?_ ?_
    · intro X p
      refine ⟨p.1.1.1,LinearMap.mem_ker.mpr ?_⟩
      exact LinearMap.ext (fun Y => negative_pair h p.1 Y.2)
    intro X p
    refine ⟨extended_tests_symm p,LinearMap.mem_ker.mpr ?_⟩
    exact LinearMap.ext (fun Y => orthogonal_tests h p Y.2)
  have f := Submodule.finrank_mono i
  have d := trace_complement_dim (square_symm (G := G)) le_rfl
  have a := Submodule.finrank_sup_add_finrank_inf_eq (signs G) (mixed G)
  have b := Submodule.finrank_sup_add_finrank_inf_eq (negativeTests G) (extendedTests G)
  rw [sym_dimension h] at d
  rw [negative_disjoint h,finrank_bot,extended_rank h] at b
  rw [signs_dimension h,mixed_dimension h] at a
  have r := period_rank h
  have t := tests_dimension h
  unfold squareSpace at r
  omega

theorem negative_square_upper (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (negativeTests G) + 529 ≤
      2 * Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (silent G) := by
  have a := negative_periods h
  have b := balanced_periods h
  have c := period_rank h
  omega

theorem negative_paired (h : G.IsSRGWith 99 14 1 2) :
    67 + Module.finrank ℚ (silent G) + Module.finrank ℚ (negativeTests G) +
      2 * Module.finrank ℚ (pairedModes G) ≤
        Module.finrank ℚ (balancedSpace G) + 2 * Module.finrank ℚ (edgeKernel G) := by
  have a := negative_periods h
  have b := balanced_periods h
  have c := commuting_residual h
  have d := period_rank h
  rw [paired_rank h]
  omega

theorem combined_lower (h : G.IsSRGWith 99 14 1 2) :
    45 + Module.finrank ℚ (silent G) + Module.finrank ℚ (negativeTests G) +
      2 * Module.finrank ℚ (pairedModes G) ≤ Module.finrank ℚ (balancedSpace G) := by
  have a := negative_paired h
  have b := turned_kernel h
  omega

end Conway99.Correspondence
