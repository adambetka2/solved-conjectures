module

public import Conway99.OuterTest
public import Conway99.BalancedLift
public import Conway99.QuietPeriods

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T E F S : Finset V} {X Y : Matrix V V ℚ}

def outerDual (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  centeredDual G ⊓ LinearMap.ker (pairing (outerRemainder G S))

def OuterDualIdentity : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T E F : Finset V, G.IsNClique 3 T → OuterSamples G T E F →
      finrank ℚ (outerTest G T E F) + 66 = finrank ℚ (outerRemainder G (outerPoints G T \ F)) +
        finrank ℚ (outerDual G (outerPoints G T \ F))

omit [DecidableEq V] in
lemma remainder_eigen (p : Y ∈ outerRemainder G S) :
    Y * G.adjMatrix ℚ = (-4 : ℚ) • Y ∧ shift G Y = (-7 : ℚ) • Y := by
  have a : G.adjMatrix ℚ * Y = (-4 : ℚ) • Y := by
    ext i j
    have e := (mem_eigenspaceF_iff _).mp (p.2.2.2 j).1
    exact congrFun e i
  have b := congrArg transpose a
  rw [transpose_mul,TriangleForest.adjMatrix_transpose,p.1.eq,transpose_smul,p.1.eq] at b
  refine ⟨b,?_⟩
  rw [shift_apply,a,b]
  module

lemma remainder_constant (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ outerRemainder G S) :
    (Y * nonedgeUnit G).trace = 0 := by
  have d : Y.trace = 0 := by simp [Matrix.trace,p.2.1]
  rw [nonedgeUnit,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,
    eigen_center h (remainder_eigen p).1 (by norm_num),(remainder_eigen p).1,
    trace_sub,trace_sub,trace_zero,trace_smul,d,smul_zero,sub_zero,sub_zero]

omit [DecidableEq V] in
lemma outer_pair_rank (R C : Submodule ℚ (Matrix V V ℚ)) :
    finrank ℚ (R.map (pairing C)) = finrank ℚ (C.map (pairing R)) := by
  let f := (pairing C).domRestrict R
  have e : f.flip = (pairing R).domRestrict C := by
    apply LinearMap.ext
    intro X
    apply LinearMap.ext
    intro Y
    exact trace_mul_comm Y.val X.val
  rw [← LinearMap.range_domRestrict,← LinearMap.range_domRestrict]
  change finrank ℚ (LinearMap.range f) = _
  rw [← e,← LinearMap.dualAnnihilator_ker_eq_range_flip,
    ← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.finrank_range_dualMap_eq_finrank_range]

theorem outer_lift_iff (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ outerRemainder G S) :
    Y ∈ (signs G).map (shift G) ↔ Y ∈ LinearMap.ker (pairing (squareDual G)) := by
  have y := (remainder_eigen p).2
  constructor
  · rintro ⟨X,q,e⟩
    have s : Opposed G X := q
    have k : Y + (7 : ℚ) • X ∈ mixed G := by
      refine ⟨p.1.add (s.symm.smul _),LinearMap.mem_ker.mpr ?_⟩
      rw [map_add,map_smul,y,e]
      module
    have l : Y ∈ extendedSquares G ⊔ mixed G := by
      rw [← add_sub_cancel_right Y ((7 : ℚ) • X)]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right k)
        (Submodule.mem_sup_left (Submodule.mem_sup_left ((signs G).smul_mem _ q)))
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    rintro ⟨Z,z⟩
    exact (trace_mul_comm Y Z).trans (dual_orthogonal z l)
  intro k
  have r : Y ∈ symSpace V := p.1
  rw [← dual_complete h] at r
  obtain ⟨M,m,W,w,a⟩ := Submodule.mem_sup.mp r
  have z : W = 0 := by
    have b : (Y * W).trace = 0 :=
      LinearMap.congr_fun (show pairing (squareDual G) Y = 0 from k) ⟨W,w⟩
    rw [← a,Matrix.add_mul,trace_add,trace_mul_comm M,dual_orthogonal w m,zero_add] at b
    apply eq_zero_of_trace_squares
    rw [(show W.IsSymm from w.1).eq]
    exact b
  rw [z,add_zero] at a
  obtain ⟨B,b,H,u,a'⟩ := Submodule.mem_sup.mp m
  obtain ⟨D,s,Z,q,a''⟩ := Submodule.mem_sup.mp b
  have e := congrArg (shift G) (a''.symm ▸ a'.trans a : D + Z + H = Y)
  rw [map_add,map_add,show shift G H = 0 from u.2,add_zero,y] at e
  have d : Opposed G D := s
  have v : Z ∈ thinEdges G := by
    refine ⟨q,Submodule.mem_comap.mpr ((shift_dual h q.1).mpr ⟨?_,?_,closed_shift h q⟩)⟩
    · intro i
      have j := congrArg (fun M => M i i) e
      simpa only [Matrix.add_apply,d.shift_diag,zero_add,Matrix.smul_apply,p.2.1,smul_zero] using j
    intro i j ij
    have l := congrArg (fun M => M i j) e
    simpa only [Matrix.add_apply,d.shift_edge h ij,zero_add,Matrix.smul_apply,
      p.2.2.1 i j ij,smul_zero] using l
  have n := thin_characterization h v
  have l := congrArg (shift G) (section_right h n)
  rw [margin_apply,map_sub,commutator_shift h (section_mem _) (section_rows h n),zero_sub] at l
  refine ⟨(-1/7 : ℚ) • (D - boundary G (edgeSection G Z)),
    (signs G).smul_mem _ ((signs G).sub_mem s (boundary_signs h _)),?_⟩
  rw [map_smul,map_sub,sub_eq_add_neg,l,e,smul_smul]
  norm_num

lemma outer_dual_center (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    finrank ℚ (outerDual G S) + 1 =
      finrank ℚ ↥(squareDual G ⊓ LinearMap.ker (pairing (outerRemainder G S))) := by
  let C := squareDual G ⊓ LinearMap.ker (pairing (outerRemainder G S))
  have n : nonedgeUnit G ≠ 0 := by
    intro e
    have q : squareDual G ≤ centeredDual G := by
      intro X p
      refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
      apply LinearMap.ext
      rintro ⟨Y,y⟩
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp y
      change (X * (a • nonedgeUnit G)).trace = 0
      rw [e,smul_zero,Matrix.mul_zero,trace_zero]
    have := Submodule.finrank_mono q
    have := centered_dual_rank h
    omega
  have i : Submodule.span ℚ {nonedgeUnit G} ≤ C := by
    refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨nonedge_dual h,?_⟩)
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    rintro ⟨Y,p⟩
    exact (trace_mul_comm _ Y).trans (remainder_constant h p)
  have a := trace_complement_dim i (fun _ q => q.1.1)
  rw [finrank_span_singleton n] at a
  unfold outerDual centeredDual
  rwa [inf_right_comm]

theorem outer_dual_identity : OuterDualIdentity := by
  intro V _ _ G _ h T E F t e
  let S := outerPoints G T \ F
  let R := outerRemainder G S
  have k : (signs G).map (shift G) ⊓ R = R ⊓ LinearMap.ker (pairing (squareDual G)) := by
    ext Y
    exact ⟨fun p => ⟨p.2,(outer_lift_iff h p.2).mp p.1⟩,
      fun p => ⟨(outer_lift_iff h p.1).mpr p.2,p.1⟩⟩
  have a := outer_test_excess h t e.2.2.2.1 F
  rw [k] at a
  have b := restrict_rank R (pairing (squareDual G))
  have c := restrict_rank (squareDual G) (pairing R)
  rw [outer_pair_rank] at b
  have d := outer_dual_center h S
  have f := dual_square_identity h
  unfold R S at *
  omega

end Conway99.Correspondence
