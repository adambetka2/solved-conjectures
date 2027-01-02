module

public import Conway99.BalancedPeriods
public import Conway99.HarmonicProjector
public import Conway99.ThinSchur

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ}

local notation "End'" => Module.End ℚ (Matrix V V ℚ)

def periodEdgeEquality (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Module.finrank ℚ (periodSpace G) = Module.finrank ℚ (edgeKernel G)

def squareAlgebra (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Subalgebra ℚ End' :=
  Algebra.adjoin ℚ {shift G, sandwich G, symmetrize V, closeProjection G, edgeHalf G,
    thinProjection G, opposite G, signProjection G}

def edgePenalty (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' :=
  edgeHalf G - shift G * shift G

theorem period_edge_iff (h : G.IsSRGWith 99 14 1 2) :
    periodEdgeEquality G ↔ Module.finrank ℚ (squareSpace G) = 298 := by
  have e := period_rank h
  unfold periodEdgeEquality
  omega

theorem edge_penalty_iff (h : G.IsSRGWith 99 14 1 2) :
    edgePenalty G X = X ↔ X ∈ edgeKernel G := by
  rw [edgePenalty,LinearMap.sub_apply,mul_apply_eq_comp]
  constructor
  · intro e
    have a : edgeHalf G (edgeHalf G X) = edgeHalf G X :=
      half_fixed (half_symm X) fun _ _ n => half_off X n
    have b : entryPair (edgeHalf G X) (edgeHalf G X) = entryPair X (edgeHalf G X) := by
      rw [dual_pair,half_dual,a]
    have d : entryPair (shift G X) (shift G X) = entryPair X (edgeHalf G X) - entryPair X X := by
      have u : shift G (shift G X) = edgeHalf G X - X := by
        rw [← sub_sub_cancel (edgeHalf G X) (shift G (shift G X)),e]
      rw [dual_pair,shift_dual_map,u,entry_sub_right]
    have z : entryPair (X - edgeHalf G X) (X - edgeHalf G X) + entryPair (shift G X) (shift G X) = 0 := by
      rw [entry_sub,entry_sub_right,entry_sub_right,b,d,entry_comm (edgeHalf G X) X]
      ring
    have l : shift G X = 0 := entry_zero (by
      linarith only [z,entry_nonneg (X - edgeHalf G X),entry_nonneg (shift G X)])
    rw [l,map_zero,sub_zero] at e
    exact ⟨e ▸ half_close (G := G) X,l⟩
  · intro x
    rw [thin_half_fixed (kernel_thin h x),show shift G X = 0 from x.2,map_zero,sub_zero]

private lemma selfadjoint_action {T : End'} {c : ℚ} (d : dualMap T = T)
    (t : ∀ X ∈ edgeKernel G, T X = c • X) :
    ∃ c : ℚ, ∀ X ∈ edgeKernel G, T X = c • X ∧
      ∀ Y, entryPair X (T Y) = c * entryPair X Y := by
  refine ⟨c,fun X x => ⟨t X x,fun Y => ?_⟩⟩
  rw [entry_comm,dual_pair,d,t X x,entry_smul_right,entry_comm]

theorem square_algebra_action (h : G.IsSRGWith 99 14 1 2) {T : End'} (t : T ∈ squareAlgebra G) :
    ∃ c : ℚ, ∀ X ∈ edgeKernel G, T X = c • X ∧
      ∀ Y, entryPair X (T Y) = c * entryPair X Y := by
  unfold squareAlgebra at t
  induction t using Algebra.adjoin_induction with
  | mem T t =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at t
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply selfadjoint_action (c := 0) shift_dual_map
      intro X x
      rw [zero_smul]
      exact x.2
    · apply selfadjoint_action (c := -12) sandwich_dual
      intro X x
      rw [sandwich_apply,shift_sandwich_zero h x.2]
    · apply selfadjoint_action (c := 1) symmetrize_dual
      intro X x
      rw [one_smul]
      exact symmetrize_proj.map_id X x.1.1
    · apply selfadjoint_action (c := 1) close_dual
      intro X x
      rw [one_smul]
      exact close_proj.map_id X x.1
    · apply selfadjoint_action (c := 1) half_dual
      intro X x
      rw [one_smul,thin_half_fixed (kernel_thin h x)]
    · apply selfadjoint_action (c := 1) thin_dual
      intro X x
      rw [one_smul,thin_fixed h (kernel_thin h x)]
    · apply selfadjoint_action (c := -11) opposite_dual
      intro X x
      have e := thin_sandwich_edge (kernel_thin h x)
      rw [shift_sandwich_zero h x.2,map_smul,thin_half_fixed (kernel_thin h x)] at e
      rw [← sub_add_cancel (opposite G X) X,← e]
      module
    · apply selfadjoint_action (c := 0) (sign_dual_eq h)
      intro X x
      have e := LinearMap.congr_fun (sign_comp_close h) X
      rw [LinearMap.comp_apply,close_proj.map_id X x.1,LinearMap.zero_apply] at e
      rw [zero_smul,e]
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    refine ⟨r,fun X _ => ⟨rfl,fun Y => ?_⟩⟩
    rw [LinearMap.smul_apply,one_apply_eq_self,entry_smul_right]
  | add T U _ _ a b =>
    obtain ⟨c,f⟩ := a
    obtain ⟨d,g⟩ := b
    refine ⟨c+d,fun X x => ⟨?_,fun Y => ?_⟩⟩
    · rw [LinearMap.add_apply,(f X x).1,(g X x).1,add_smul]
    · rw [LinearMap.add_apply,entry_add_right,(f X x).2,(g X x).2,add_mul]
  | mul T U _ _ a b =>
    obtain ⟨c,f⟩ := a
    obtain ⟨d,g⟩ := b
    refine ⟨c*d,fun X x => ⟨?_,fun Y => ?_⟩⟩
    · rw [mul_apply_eq_comp,(g X x).1,map_smul,(f X x).1,smul_smul,mul_comm]
    · rw [mul_apply_eq_comp,(f X x).2,(g X x).2,mul_assoc]

theorem period_pair_vanish (h : G.IsSRGWith 99 14 1 2) {T U : End'}
    (t : T ∈ squareAlgebra G) (u : U ∈ squareAlgebra G)
    (x : X ∈ edgeKernel G) (y : Y ∈ periodSpace G) :
    entryPair (T X) (U Y) = 0 := by
  obtain ⟨_,f⟩ := square_algebra_action h t
  obtain ⟨_,g⟩ := square_algebra_action h u
  have m : X ∈ mixed G := ⟨x.1.1,x.2⟩
  have e := dual_orthogonal y.1.1 (Submodule.mem_sup_right m)
  rw [(f X x).1,entry_smul,(g X x).2,entry_comm,entry_trace y.1.1.1,e,mul_zero,mul_zero]

end Conway99.Correspondence
