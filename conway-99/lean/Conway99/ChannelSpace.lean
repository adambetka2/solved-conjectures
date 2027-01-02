module

public import Conway99.ChannelMaps

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal Module

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {i j u v : V}

local notation "End'" => Module.End ℚ (Matrix V V ℚ)
local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "R" => channelRoot G
local notation "S" => channelSwap G
local notation "W" => channelTurn G
local notation "P" => channelFar G
local notation "F" => squareChannel G

lemma channel_turn_rows (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    W X * J = 0 := by
  rw [channel_turn_apply,Matrix.mul_assoc,channel_root_zero h,Matrix.mul_zero]

omit [DecidableEq V] in
lemma channel_symmetric_center (s : X.IsSymm) (c : X * J = 0) : J * X = 0 := by
  have t := congrArg transpose c
  rwa [transpose_mul,onesMatrix_transpose,s.eq,transpose_zero] at t

lemma channel_sq_right (h : G.IsSRGWith 99 14 1 2) (c : X * J = 0) : X * (R * R) = X := by
  rw [channel_root_sq h,Matrix.mul_sub,Matrix.mul_one,projOne,Matrix.mul_smul,c,smul_zero,sub_zero]

lemma channel_turn_right (h : G.IsSRGWith 99 14 1 2) (c : X * J = 0) : W X * R = R * X := by
  rw [channel_turn_apply, Matrix.mul_assoc, Matrix.mul_assoc, channel_sq_right h c]

lemma channel_root_left (c : J * X = 0) : R * X = (2/7 : ℚ) • (A * X) + (1/7 : ℚ) • X := by
  rw [channel_root_formula, Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.smul_mul, c, smul_zero, sub_zero, Matrix.one_mul]

lemma channel_root_right (c : X * J = 0) : X * R = (2/7 : ℚ) • (X * A) + (1/7 : ℚ) • X := by
  rw [channel_root_formula, Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_smul,c,smul_zero,sub_zero, Matrix.mul_one]

lemma channel_turn_equal (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) (c : X * J = 0) :
    W X = X ↔ A * X = X * A := by
  constructor
  · intro p
    have q := (channel_turn_right h c).symm
    rw [p,channel_root_left (channel_symmetric_center s c),channel_root_right c] at q
    exact smul_right_injective _ (by norm_num : (2/7 : ℚ) ≠ 0) (add_right_cancel q)
  intro p
  have t : R * X = X * R := by
    rw [channel_root_left (channel_symmetric_center s c),channel_root_right c,p]
  rw [channel_turn_apply,t,Matrix.mul_assoc,channel_sq_right h c]

lemma channel_turn_opposite (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) (c : X * J = 0) :
    W X = -X ↔ shift G X = 0 := by
  have t : R * X + X * R = (2/7 : ℚ) • shift G X := by
    rw [channel_root_left (channel_symmetric_center s c),channel_root_right c,shift_apply]
    module
  constructor
  · intro p
    rw [← channel_turn_right h c,p,Matrix.neg_mul,neg_add_cancel] at t
    exact (smul_eq_zero.mp t.symm).resolve_left (by norm_num)
  intro p
  rw [p,smul_zero] at t
  rw [channel_turn_apply,eq_neg_of_add_eq_zero_left t,Matrix.neg_mul,Matrix.mul_assoc,
    channel_sq_right h c]

lemma channel_dual_swap (h : G.IsSRGWith 99 14 1 2) (p : X ∈ centeredDual G) : S X = X := by
  obtain ⟨s,d,e,f,_⟩ := (dual_iff h).mp p.1
  ext i j
  by_cases a : j ∈ across G i
  · obtain ⟨u,v,q⟩ := circuit_of_across h a
    rw [channel_swap_circuit h _ q,s.apply u v,f q]
    ring
  rw [channel_swap_close _ a]
  by_cases n : i = j
  · subst j
    exact (d i).symm
  exact (e (by_contra fun b => a (mem_across.mpr ⟨n,b⟩))).symm

lemma channel_square_swap (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareSpace G) : S X = -X := by
  have q : Opposed G X := p.1
  rw [channelSwap,LinearMap.sub_apply,LinearMap.smul_apply,channel_far_fix q.symm q.diag q.edge,
    (sign_proj h).map_id X p.1]
  module

lemma channel_dual_fixed (h : G.IsSRGWith 99 14 1 2) (p : X ∈ centeredDual G) : F X = X := by
  have s : X.IsSymm := p.1.1
  rw [squareChannel,LinearMap.comp_apply,(channel_turn_equal h s (centered_rows h p)).mpr
    (sub_eq_zero.mp (dual_commutes h p.1)),channel_dual_swap h p]

lemma channel_square_fixed (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareSpace G) : F X = X := by
  have s : X.IsSymm := p.2.1
  rw [squareChannel, LinearMap.comp_apply,(channel_turn_opposite h s (shift_centered h p.2.2)).mpr
    p.2.2,map_neg,channel_square_swap h p,neg_neg]

lemma channel_dual_lift (h : G.IsSRGWith 99 14 1 2) (a : S X = X) (b : W X = X) :
    X ∈ centeredDual G := by
  have q : P X = X := by rw [← channel_swap_sq h,a,a]
  have z := channel_far_props (G := G) X
  rw [q] at z
  obtain ⟨s,d,e⟩ := z
  have c := channel_turn_rows (G := G) h X
  rw [b] at c
  have p : X ∈ squareDual G := by
    refine (dual_iff h).mpr ⟨s,d,e,?_,(channel_turn_equal h s c).mp b⟩
    intro i u j v g
    have f := channel_swap_circuit h X g
    rw [a,s.apply u v] at f
    linarith
  refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  rintro ⟨Y,r⟩
  change (X * Y).trace = 0
  obtain ⟨v,rfl⟩ := Submodule.mem_span_singleton.mp r
  rw [Matrix.mul_smul,trace_smul,unit_trace h p,c,trace_zero,smul_zero]

lemma channel_square_lift (h : G.IsSRGWith 99 14 1 2) (a : S X = -X) (b : W X = -X) :
    X ∈ squareSpace G := by
  have q : P X = X := by rw [← channel_swap_sq h,a,map_neg,a,neg_neg]
  have z := channel_far_props (G := G) X
  rw [q] at z
  obtain ⟨s,d,e⟩ := z
  have c := channel_turn_rows (G := G) h X
  rw [b,Matrix.neg_mul,neg_eq_zero] at c
  refine ⟨⟨s,d,e,?_⟩,s,(channel_turn_opposite h s c).mp b⟩
  intro i u j v g
  have f := channel_swap_circuit h X g
  rw [a,Matrix.neg_apply,s.apply u v] at f
  linarith

theorem channel_splitting (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.ker (F - LinearMap.id) = squareSpace G ⊔ centeredDual G := by
  apply le_antisymm
  · intro X p
    have q : F X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp p)
    obtain ⟨b,a,d⟩ := channel_fixed h q
    have t : S (W X) = X := q
    have m : X - W X ∈ squareSpace G := channel_square_lift h (by rw [map_sub,a,t,neg_sub])
      (by rw [map_sub,b,neg_sub])
    have c : X + W X ∈ centeredDual G := channel_dual_lift h (by rw [map_add,a,t,add_comm])
      (by rw [map_add,b,add_comm])
    exact Submodule.mem_sup.mpr ⟨_,(squareSpace G).smul_mem (1/2 : ℚ) m,
      _,(centeredDual G).smul_mem (1/2 : ℚ) c,by module⟩
  apply sup_le
  · exact fun X p => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (channel_square_fixed h p))
  exact fun X p => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (channel_dual_fixed h p))

theorem channel_dimension : ChannelDimension := by
  intro V _ _ G _ h
  have n : squareSpace G ⊓ centeredDual G = ⊥ := by
    refine bot_unique ?_
    rintro X ⟨p,q⟩
    have a := (channel_dual_swap h q).symm.trans (channel_square_swap h p)
    apply (Submodule.mem_bot ℚ).mpr
    ext i j
    have u := congrArg (fun M => M i j) a
    change X i j = -X i j at u
    rw [Matrix.zero_apply]
    linarith
  rw [channel_splitting h]
  have z := Submodule.finrank_sup_add_finrank_inf_eq (squareSpace G) (centeredDual G)
  rw [n,finrank_bot] at z
  have q := dual_square_identity h
  have r := centered_dual_rank h
  omega

theorem channel_targets (h : G.IsSRGWith 99 14 1 2) :
    (301 ≤ finrank ℚ (squareSpace G) ∧ finrank ℚ (squareSpace G) ≤ 400) ↔
      (668 ≤ finrank ℚ (LinearMap.ker (F - LinearMap.id)) ∧
        finrank ℚ (LinearMap.ker (F - LinearMap.id)) < 868) := by
  rw [channel_dimension h]
  omega

end Conway99.Correspondence
