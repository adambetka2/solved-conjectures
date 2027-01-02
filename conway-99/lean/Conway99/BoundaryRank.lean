module

public import Conway99.SkewCommutant

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v : V} {X W : Matrix V V ℚ} {c : Corners G}

def skewProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) where
  toFun X := Matrix.of fun i j => if G.Adj i j then (X i j - X j i) / 2 else 0
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split <;> ring
  map_smul' c X := by
    ext i j
    simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul]
    split <;> ring

omit [Fintype V] [DecidableEq V] in
lemma skew_proj : LinearMap.IsProj (skewEdges G) (skewProjection G) := by
  constructor
  · intro X
    refine ⟨?_,fun i j e => ite_eq_right e⟩
    ext i j
    change (if G.Adj j i then (X j i - X i j) / 2 else 0) =
      -(if G.Adj i j then (X i j - X j i) / 2 else 0)
    simp only [G.adj_comm j i]
    split <;> ring
  · intro X p
    ext i j
    change (if G.Adj i j then (X i j - X j i) / 2 else 0) = X i j
    rw [skew_apply p i j]
    split
    · ring
    next n => exact (p.2 n).symm

lemma skew_dimension (h : G.IsSRGWith 99 14 1 2) : Module.finrank ℚ (skewEdges G) = 693 := by
  apply rank_projector skew_proj
  have t (x y : V) : skewProjection G (Matrix.single x y 1) x y =
      (if G.Adj x y then 1 else 0) / 2 := by
    change (if G.Adj x y then ((Matrix.single x y 1 : Matrix V V ℚ) x y -
      (Matrix.single x y 1 : Matrix V V ℚ) y x) / 2 else 0) = _
    by_cases q : x = y
    · subst y; simp
    rw [Matrix.single_apply_same, Matrix.single_apply, ite_eq_right (not_and.mpr (fun p => (q p).elim))]
    split <;> ring
  have s (x : V) : (∑ y, skewProjection G (Matrix.single x y 1) x y) = 7 := by
    simp only [t, ← sum_div, sum_boole, ← _root_.SimpleGraph.neighborFinset_eq_filter,
      _root_.SimpleGraph.card_neighborFinset_eq_degree]
    rw [h.regular]
    norm_num
  rw [sum_congr rfl fun x _ => s x, sum_const, card_univ, h.card, nsmul_eq_mul]
  norm_num

theorem boundary_kernel (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ ↥(skewEdges G ⊓ LinearMap.ker (boundary G)) ≤
      Module.finrank ℚ (edgeKernel G) := by
  let S := skewEdges G ⊓ LinearMap.ker (boundary G)
  have f : S.map (commutator G) ≤ edgeKernel G := by
    rintro _ ⟨W,⟨p,e⟩,rfl⟩
    have d := boundary_close h p
    rw [show boundary G W = 0 from e] at d
    simpa only [sub_zero] using lift_remainder h p ((squareSpace G).zero_mem) d
  have n : S ⊓ LinearMap.ker (commutator G) = ⊥ := by
    refine bot_unique fun W p => ?_
    exact (Submodule.mem_bot ℚ).mpr (skew_commuting_zero h p.1.1 p.2)
  have e := restrict_rank S (commutator G)
  rw [n, finrank_bot, add_zero] at e
  exact e ▸ Submodule.finrank_mono f

theorem boundary_rank (h : G.IsSRGWith 99 14 1 2) :
    680 ≤ Module.finrank ℚ (outputs G) := by
  have a := boundary_kernel h
  have b := edge_kernel_bound h
  have s := restrict_rank (skewEdges G) (boundary G)
  rw [skew_dimension h] at s
  unfold outputs
  omega

lemma Balanced.perpendicular (h : G.IsSRGWith 99 14 1 2) (p : Balanced G X)
    (q : W ∈ skewEdges G) : (X * boundary G W).trace = 0 := by
  have t := vanishing_pair p.diag p.edge (boundary_close h q)
  have f : ((X * G.adjMatrix ℚ - G.adjMatrix ℚ * X) * W).trace = 0 := by
    unfold Matrix.trace
    refine sum_eq_zero fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine sum_eq_zero fun j _ => ?_
    by_cases e : G.Adj j i
    · rw [Matrix.sub_apply, symm_adj p.symm, p.edge_sum e, p.edge_sum e.symm, sub_self, zero_mul]
    rw [q.2 e, mul_zero]
  rw [Matrix.sub_mul, trace_sub] at f
  rw [commutator_apply, Matrix.mul_sub, trace_sub, Matrix.mul_sub, trace_sub,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle X W] at t
  linarith

lemma balanced_outputs (h : G.IsSRGWith 99 14 1 2) :
    balancedSpace G ⊓ outputs G = ⊥ := by
  apply bot_unique
  rintro _ ⟨p,⟨W,q,rfl⟩⟩
  change Balanced G (boundary G W) at p
  apply (Submodule.mem_bot ℚ).mpr
  apply eq_zero_of_trace_squares
  rw [p.symm.eq]
  exact p.perpendicular h q

lemma balanced_sup (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (outputs G) ≤ 2079 := by
  have a : balancedSpace G ⊔ outputs G ≤ signs G := by
    refine sup_le (fun _ m => (show Balanced G _ from m).toOpposed) ?_
    rintro _ ⟨W,_,rfl⟩
    exact boundary_signs h W
  have d := Submodule.finrank_sup_add_finrank_inf_eq (balancedSpace G) (outputs G)
  rw [balanced_outputs h,finrank_bot,add_zero] at d
  rw [← d, ← signs_dimension h]
  exact Submodule.finrank_mono a

theorem balanced_edge_bound (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) ≤ 1386 + Module.finrank ℚ (edgeKernel G) ∧
    Module.finrank ℚ (balancedSpace G) ≤ 1399 := by
  have a := boundary_kernel h
  have b := edge_kernel_bound h
  have s := restrict_rank (skewEdges G) (boundary G)
  rw [skew_dimension h] at s
  have d := balanced_sup h
  unfold outputs at d
  omega

end Conway99.Correspondence
