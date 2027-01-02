module

public import Conway99.ChannelEdges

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
local notation "U" => channelBridge G
local notation "N" => _root_.SimpleGraph.neighborFinset (parallel G)

omit [DecidableEq V] in
lemma channel_dart_sum (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : V → V → ℚ) :
    (∑ e : G.Dart, g e.fst e.snd) = ∑ x, ∑ y ∈ G.neighborFinset x, g x y := by
  let f : (Σ x, G.neighborSet x) ≃ G.Dart :=
    { toFun := fun p => ⟨(p.fst,p.snd),p.snd.property⟩
      invFun := fun p => ⟨p.fst,p.snd,p.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp f (fun d => g d.fst d.snd),Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  exact (Finset.sum_subtype (p := fun y => y ∈ G.neighborSet x)
    (G.neighborFinset x) (fun y => by simp) (g x)).symm

lemma channel_bridge_row (h : G.IsSRGWith 99 14 1 2) (e b : G.Dart) (m : b ∈ N e) (j : V) :
    S (Matrix.single e.snd j 1 * R) e.fst b.snd = R j b.fst / 2 := by
  have q := square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
  rw [channel_swap_circuit h _ q]
  simp [Matrix.mul_apply,Matrix.single_apply,q.2.1]

lemma channel_bridge_absent (h : G.IsSRGWith 99 14 1 2) (e : G.Dart) (j y : V)
    (p : ∀ b ∈ N e, b.snd ≠ y) : S (Matrix.single e.snd j 1 * R) e.fst y = 0 := by
  by_cases a : y ∈ across G e.fst
  · obtain ⟨x,z,q⟩ := circuit_of_across h a
    have d (r s : V) (w : circuit G e.fst r y s) : e.snd ≠ r := by
      intro t
      subst r
      let b : G.Dart := ⟨(s,y),w.2.2.2.2.1.symm⟩
      have m : b ∈ N e := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr (square_iff.mpr w)
      exact p b m rfl
    rw [channel_swap_circuit h _ q]
    simp [Matrix.mul_apply,d x z q,d z x q.rev]
  exact channel_swap_close _ a

theorem channel_bridge_darts (h : G.IsSRGWith 99 14 1 2) (e : G.Dart) (j v : V) :
    U (Matrix.single e.snd j 1) e.fst v = ∑ b ∈ N e, R j b.fst / 2 * R b.snd v := by
  rw [channelBridge, LinearMap.comp_apply, LinearMap.comp_apply,channel_right_apply,
    channel_right_apply,Matrix.mul_apply]
  let g (y : V) := S (Matrix.single e.snd j 1 * R) e.fst y * R y v
  obtain ⟨z,i,k⟩ := triangle h e.adj
  have p := parallel_sum_snd (a := e) h i k g
  have u : ∑ y, g y = ∑ y ∈ exterior G e.snd e.fst z, g y := by
    symm
    refine sum_subset (subset_univ _) ?_
    intro y _ m
    have r (b : G.Dart) (n : b ∈ N e) : b.snd ≠ y := by
      intro t
      apply m
      rw [← t]
      exact parallel_mem (a := e.symm) h
        (parallel_symm ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp n)) i
    exact mul_eq_zero_of_left (channel_bridge_absent h e j y r) _
  exact u.trans (p.symm.trans (sum_congr rfl fun b m =>
    congrArg (fun x => x * R b.snd v) (channel_bridge_row h e b m j)))

lemma channel_root_columns (h : G.IsSRGWith 99 14 1 2) (i j : V) :
    ∑ y, R y i * R y j = (if i = j then 1 else 0) - 1/99 := by
  have t := congrArg (fun B => B i j)
    (show Rᵀ * R = 1 - projOne V by rw [channel_root_transpose,channel_root_sq h])
  simpa only [Matrix.mul_apply,transpose_apply, Matrix.sub_apply,Matrix.one_apply,projOne,
    Matrix.smul_apply,smul_eq_mul,onesMatrix,of_apply,mul_one] using t

lemma channel_root_rows (h : G.IsSRGWith 99 14 1 2) (i j : V) :
    ∑ y, R i y * R j y = (if i = j then 1 else 0) - 1/99 := by
  have t := congrArg (fun B => B i j)
    (show R * Rᵀ = 1 - projOne V by rw [channel_root_transpose,channel_root_sq h])
  simpa only [Matrix.mul_apply,transpose_apply, Matrix.sub_apply,Matrix.one_apply,projOne,
    Matrix.smul_apply,smul_eq_mul,onesMatrix,of_apply,mul_one] using t

lemma channel_bridge_term (h : G.IsSRGWith 99 14 1 2) (e b c : G.Dart) (m : b ∈ N e) (n : c ∈ N e) :
    (∑ j, ∑ v, (R j b.fst / 2 * R b.snd v) * (R j c.fst / 2 * R c.snd v)) =
      (if b = c then (97:ℚ)/396 else 0) + 1/39204 := by
  have t : (∑ j, ∑ v, (R j b.fst / 2 * R b.snd v) * (R j c.fst / 2 * R c.snd v)) =
      (∑ j, R j b.fst * R j c.fst) * (∑ v, R b.snd v * R c.snd v) / 4 := by
    rw [sum_mul,sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum,sum_div]
    exact sum_congr rfl fun v _ => by ring
  rw [t,channel_root_columns h,channel_root_rows h]
  by_cases a : b = c
  · subst c
    norm_num
  have f := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
  have g := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp n
  have d : b.fst ≠ c.fst := fun k => a (parallel_inj h f g k)
  have k : b.snd ≠ c.snd := by
    intro k
    have q := parallel_inj h (parallel_symm f) (parallel_symm g) k
    exact a (by simpa using congrArg _root_.SimpleGraph.Dart.symm q)
  norm_num [a,d,k]

lemma channel_dart_length (h : G.IsSRGWith 99 14 1 2) (e : G.Dart) :
    ∑ j, ∑ v, (U (Matrix.single e.snd j 1) e.fst v)^2 = 3205/1089 := by
  have a : ∑ j, ∑ v, (U (Matrix.single e.snd j 1) e.fst v)^2 =
      ∑ b ∈ N e, ∑ c ∈ N e, ((if b = c then (97:ℚ)/396 else 0) + 1/39204) := by
    simp only [channel_bridge_darts h, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext v; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun b m => ?_
    conv_lhs => arg 2; ext v; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun c n => ?_
    rw [sum_comm]
    simpa only [eq_comm (a := c)] using channel_bridge_term h e c b n m
  rw [a]
  have s (b : G.Dart) (m : b ∈ N e) :
      ∑ c ∈ N e, ((if b = c then (97:ℚ)/396 else 0) + 1/39204) =
        97/396 + 12 * (1/39204 : ℚ) := by
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left m,sum_const,nsmul_eq_mul,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,parallel_degree h]
    norm_num
  rw [sum_congr rfl s,sum_const,nsmul_eq_mul,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,parallel_degree h]
  norm_num

theorem channel_bridge_exact (h : G.IsSRGWith 99 14 1 2) : entryNorm U = 44870/11 := by
  let g (i u : V) := ∑ j, ∑ v, (U (Matrix.single i j 1) u v)^2
  have t : entryNorm U = ∑ e : G.Dart, g e.fst e.snd := by
    rw [channel_dart_sum,entryNorm]
    refine sum_congr rfl fun i _ => ?_
    simp only [entryPair,← pow_two]
    rw [sum_comm]
    symm
    refine sum_subset (subset_univ _) ?_
    intro u _ m
    have d : ¬ G.Adj u i := fun b => m ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr b.symm)
    simp only [g,channel_bridge_entry h d,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sum_const_zero]
  have z (e : G.Dart) : g e.fst e.snd = 3205/1089 := channel_dart_length h e.symm
  rw [t]
  simp only [z,sum_const,nsmul_eq_mul,card_univ,dart_count h]
  norm_num

theorem channel_trace_energy (h : G.IsSRGWith 99 14 1 2) (n : ℕ) :
    11 * (LinearMap.trace ℚ _ (F ^ (n + 2)))^2 ≤ 44870 * channelEnergy G n := by
  have q := channel_energy_bound h n
  rw [channel_bridge_exact h] at q
  linarith only [q]

end Conway99.Correspondence
