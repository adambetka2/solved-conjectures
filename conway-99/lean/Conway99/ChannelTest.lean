module

public import Conway99.ChannelSpace
public import Conway99.OuterTrace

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
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def channelWord (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : List ℚ → End'
  | [] => 0
  | c :: a => c • channelFar G + squareChannel G ∘ₗ channelWord G a

noncomputable def channelTest (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : List ℚ → ℚ
  | [] => 0
  | c :: a => 4158 * c^2 + 2*c * tr (squareChannel G ∘ₗ channelWord G a) + channelTest G a

def ChannelBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ a : List ℚ,
      (2 * (finrank ℚ (squareSpace G) : ℚ) + 66) * a.sum^2 ≤ channelTest G a

lemma channel_fixed_norm (H : Submodule ℚ (Matrix V V ℚ)) (B : End') (t : ℚ)
    (p : ∀ X ∈ H, B X = t • X) : (finrank ℚ H : ℚ) * t^2 ≤ entryNorm B := by
  let L : End' := H.subtype ∘ₗ rowProject H
  have r : LinearMap.IsProj H L :=
    ⟨fun X => (rowProject H X).property, fun X e => congrArg Subtype.val
      (row_project_fix H ⟨X,e⟩)⟩
  have q (X : Matrix V V ℚ) : rowProject H (dualMap B X) = t • rowProject H X := by
    apply (rowDual H).injective
    apply LinearMap.ext
    intro Y
    change entryPair (rowProject H (dualMap B X)).val Y.val =
      entryPair (t • (rowProject H X).val) Y.val
    rw [row_project_pair,entry_comm,← dual_pair,p _ Y.property,entry_smul,entry_smul,
      row_project_pair,entry_comm]
  have z (i j : V) :
      L (Matrix.single i j 1) i j * t^2 ≤
        entryPair (dualMap B (Matrix.single i j 1)) (dualMap B (Matrix.single i j 1)) := by
    have d := row_project_bound H (dualMap B (Matrix.single i j 1))
    rw [q,Submodule.coe_smul_of_tower,entry_smul,entry_smul_right,
      row_project_pair,entry_single] at d
    change (rowProject H (Matrix.single i j 1)).val i j * t^2 ≤ _
    linarith only [d]
  rw [← r.trace, trace_entries,← norm_dual, entryNorm,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  exact sum_le_sum fun j _ => z i j

lemma channel_far_single (i j : V) :
    P (Matrix.single i j 1) i j = if j ∈ across G i then 1/2 else 0 := by
  rw [channel_far_apply]
  split
  · next a => simp [(mem_across.mp a).1,(mem_across.mp a).1.symm]
  rfl

lemma channel_far_trace (h : G.IsSRGWith 99 14 1 2) : tr P = 4158 := by
  simp only [trace_entries,channel_far_single,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,count_across h,nsmul_eq_mul,card_univ,h.card]
  norm_num

lemma channel_far_twice (X : Matrix V V ℚ) : P (P X) = P X := by
  obtain ⟨s,d,e⟩ := channel_far_props (G := G) X
  exact channel_far_fix s d e

lemma channel_far_norm (h : G.IsSRGWith 99 14 1 2) : entryNorm P = 4158 := by
  rw [norm_trace,dual_unique (channel_far_pair (G := G)),
    show P ∘ₗ P = P from LinearMap.ext channel_far_twice,channel_far_trace h]

lemma channel_word_fixed (h : G.IsSRGWith 99 14 1 2) (p : F X = X) (a : List ℚ) :
    channelWord G a X = a.sum • X := by
  induction a with
  | nil => simp [channelWord]
  | cons c a ih =>
    rw [channelWord,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,ih,
      map_smul,p,(channel_fixed h p).2.2,List.sum_cons,add_smul]

lemma channel_norm_step (h : G.IsSRGWith 99 14 1 2) (B : End') (c : ℚ) :
    entryNorm (c • P + F ∘ₗ B) ≤ 4158 * c^2 + 2*c * tr (F ∘ₗ B) + entryNorm B := by
  rw [← channel_far_norm h,trace_entries,entryNorm,entryNorm,entryNorm]
  simp only [Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let X := Matrix.single i j (1 : ℚ)
  change entryPair (c • P X + F (B X)) (c • P X + F (B X)) ≤
    entryPair (P X) (P X) * c^2 + 2*c * F (B X) i j + entryPair (B X) (B X)
  have f : P (F (B X)) = F (B X) := channel_far_swap h _
  rw [entry_add,entry_add_right,entry_add_right,entry_comm (F (B X)) (c • P X),
    entry_smul,entry_smul_right,entry_smul,channel_far_pair X (F (B X)),f]
  have z : entryPair X (F (B X)) = F (B X) i j := entry_single i j _
  rw [z]
  linarith only [channel_contraction h (B X)]

theorem channel_word_norm (h : G.IsSRGWith 99 14 1 2) (a : List ℚ) :
    entryNorm (channelWord G a) ≤ channelTest G a := by
  induction a with
  | nil => simp [entryNorm,entryPair,channelTest,channelWord]
  | cons c a ih =>
    rw [channelWord,channelTest]
    exact (channel_norm_step h _ c).trans (add_le_add le_rfl ih)

theorem channel_bound : ChannelBound := by
  intro V _ _ G _ h a
  have z := channel_fixed_norm (LinearMap.ker (squareChannel G - LinearMap.id)) (channelWord G a) a.sum
    fun _ e => channel_word_fixed h (sub_eq_zero.mp (LinearMap.mem_ker.mp e)) a
  rw [channel_dimension h] at z
  push_cast at z
  exact z.trans (channel_word_norm h a)

theorem channel_upper (h : G.IsSRGWith 99 14 1 2) (a : List ℚ)
    (p : channelTest G a < 868 * a.sum^2) : finrank ℚ (squareSpace G) ≤ 400 := by
  by_contra! e
  have z : (868 : ℚ) ≤ 2 * (finrank ℚ (squareSpace G) : ℚ) + 66 := by
    exact_mod_cast (show 868 ≤ 2 * finrank ℚ (squareSpace G) + 66 by omega)
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_right z (sq_nonneg _)).trans (channel_bound h a))) p

end Conway99.Correspondence
