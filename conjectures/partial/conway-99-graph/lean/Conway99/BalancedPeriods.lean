module

public import Conway99.BalancedSurplus
public import Conway99.BalancedRadical
public import Conway99.BalancedTarget

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

def EightyNineBalanced : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → 89 ≤ Module.finrank ℚ (balancedSpace G)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ}

def edgeShifts (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (thinEdges G).map (shift G)

def centeredDual (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  squareDual G ⊓ LinearMap.ker (pairing (Submodule.span ℚ {nonedgeUnit G}))

def periodSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  centeredDual G ⊓ LinearMap.ker (pairing (edgeShifts G))

def periodRadical (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  dualRadical G ⊓ LinearMap.ker (pairing (edgeShifts G))

lemma edge_shifts_radical (h : G.IsSRGWith 99 14 1 2) :
    edgeShifts G ≤ dualRadical G := by
  rintro _ ⟨B,p,rfl⟩
  have n := thin_characterization h p
  have q := congrArg (shift G) (section_right h n)
  rw [margin_apply,map_sub,commutator_shift h (section_mem _) (section_rows h n),
    zero_sub,← map_neg] at q
  rw [← radical_image h]
  refine ⟨_,(contact_dual h ((signs G).neg_mem (boundary_signs h _))).mpr ?_,q⟩
  rw [q]
  exact p.2

theorem edge_shifts_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (edgeShifts G) + Module.finrank ℚ (edgeKernel G) = 364 := by
  have i : thinEdges G ⊓ LinearMap.ker (shift G) = edgeKernel G := by
    refine le_antisymm (fun _ q => ⟨q.1.1,q.2⟩) ?_
    intro X p
    refine ⟨⟨p.1,Submodule.mem_comap.mpr ?_⟩,p.2⟩
    rw [show shift G X = 0 from p.2]
    exact Submodule.zero_mem _
  have s := restrict_rank (thinEdges G) (shift G)
  rwa [thin_rank h,i] at s

lemma radical_centered_dual (h : G.IsSRGWith 99 14 1 2) :
    dualRadical G ≤ centeredDual G := by
  intro X p
  refine ⟨p.1,LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  rintro ⟨Y,q⟩
  change (X * Y).trace = 0
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp q
  obtain ⟨_,d,e,_⟩ := (dual_iff h).mp p.1
  rw [Matrix.mul_smul,trace_smul,nonedgeUnit,Matrix.mul_sub,Matrix.mul_sub,radical_center h p,
    Matrix.mul_one,trace_sub,trace_sub,trace_zero,vanishing_adj e,show X.trace = 0 by
      simp [Matrix.trace,d],sub_zero,sub_zero,smul_zero]

lemma period_radical_le (h : G.IsSRGWith 99 14 1 2) :
    periodRadical G ≤ periodSpace G :=
  inf_le_inf_right _ (radical_centered_dual h)

lemma trace_complement_dim {S T : Submodule ℚ (Matrix V V ℚ)}
    (p : S ≤ T) (q : T ≤ symSpace V) :
    Module.finrank ℚ ↥(T ⊓ LinearMap.ker (pairing S)) + Module.finrank ℚ S =
      Module.finrank ℚ T := by
  let R := T ⊓ LinearMap.ker (pairing S)
  have i : R ⊓ S = ⊥ := by
    refine bot_unique (fun X t => (Submodule.mem_bot ℚ).mpr ?_)
    apply eq_zero_of_trace_squares
    rw [(show X.IsSymm from q t.1.1).eq]
    exact LinearMap.congr_fun (show pairing S X = 0 from t.1.2) ⟨X,t.2⟩
  have a := Submodule.finrank_sup_add_finrank_inf_eq R S
  rw [i,finrank_bot] at a
  have b := Submodule.finrank_mono (show R ⊔ S ≤ T from sup_le inf_le_left p)
  have c := restrict_rank T (pairing S)
  have d := (T.map (pairing S)).finrank_le
  rw [Module.finrank_linearMap,Module.finrank_self,mul_one] at d
  unfold R at *
  omega

theorem centered_dual_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (centeredDual G) + 1 = Module.finrank ℚ (squareDual G) := by
  have n : nonedgeUnit G ≠ 0 := by
    intro z
    have e := congrArg (fun M => (M * onesMatrix V).trace) z
    simp only [nonedgeUnit,Matrix.sub_mul,Matrix.one_mul,adjMatrix_mul_ones h,ones_mul_ones h,
      trace_sub,trace_smul,onesMatrix_trace h,Matrix.zero_mul,trace_zero,smul_eq_mul] at e
    norm_num at e
  have i : Submodule.span ℚ {nonedgeUnit G} ≤ squareDual G :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (nonedge_dual h))
  have a := trace_complement_dim i inf_le_left
  rwa [finrank_span_singleton n] at a

theorem period_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (periodSpace G) + 298 =
      Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (edgeKernel G) := by
  have e := edge_shifts_rank h
  have c := centered_dual_rank h
  have d := dual_square_identity h
  have r := trace_complement_dim ((edge_shifts_radical h).trans (radical_centered_dual h))
    (show centeredDual G ≤ symSpace V from fun _ p => p.1.1)
  unfold periodSpace
  omega

theorem balanced_periods (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) + 2 * Module.finrank ℚ (edgeKernel G) =
      67 + Module.finrank ℚ (periodSpace G) + Module.finrank ℚ (periodRadical G) +
        Module.finrank ℚ (silent G) := by
  have e := edge_shifts_rank h
  have d := dual_square_identity h
  have r := trace_complement_dim (edge_shifts_radical h)
    (show dualRadical G ≤ symSpace V from fun _ p => p.1.1)
  have s := balanced_radical_identity h
  have t := period_rank h
  unfold periodRadical
  omega

theorem balanced_period_lower (h : G.IsSRGWith 99 14 1 2) :
    43 + Module.finrank ℚ (periodSpace G) + Module.finrank ℚ (periodRadical G) +
      Module.finrank ℚ (silent G) ≤ Module.finrank ℚ (balancedSpace G) := by
  have s := surplus_kernel h
  have b := balanced_periods h
  omega

end Conway99.Correspondence
