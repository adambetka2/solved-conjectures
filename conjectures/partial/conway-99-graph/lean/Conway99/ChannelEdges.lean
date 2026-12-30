module

public import Conway99.ChannelTest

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

def channelLeft (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' :=
  LinearMap.mulLeft ℚ (channelRoot G)

def channelRight (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' :=
  LinearMap.mulRight ℚ (channelRoot G)

def channelStrip (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : End' :=
  channelLeft G ∘ₗ ((squareChannel G ^ n) ∘ₗ (channelSwap G ∘ₗ channelLeft G))

def channelBridge (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' :=
  channelRight G ∘ₗ (channelSwap G ∘ₗ channelRight G)

def channelEnergy (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : ℚ :=
  ∑ i, ∑ j, ∑ u, ∑ v,
    if G.Adj u i then (channelStrip G n (Matrix.single i j 1) u v)^2 else 0

def ChannelEnergyBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ n : ℕ,
    (LinearMap.trace ℚ _ (squareChannel G ^ (n + 2)))^2 ≤
      channelEnergy G n * entryNorm (channelBridge G)

local notation "L" => channelLeft G
local notation "D" => channelRight G
local notation "U" => channelBridge G

lemma channel_legs : L ∘ₗ D = W ∧ D ∘ₗ L = W := by
  constructor
  · apply LinearMap.ext
    intro X
    exact (Matrix.mul_assoc R X R).symm
  rfl

lemma channel_right_apply (X : Matrix V V ℚ) : D X = X * R := rfl

lemma channel_right_pair (X Y : Matrix V V ℚ) : entryPair (D X) Y = entryPair X (D Y) := by
  change entryPair (X * R) Y = entryPair X (Y * R)
  rw [entry_right,channel_root_transpose]

lemma channel_right_cube (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : D (D (D X)) = D X := by
  change X * R * R * R = X * R
  rw [Matrix.mul_assoc,channel_root_sq h,Matrix.mul_sub,Matrix.mul_one,projOne,
    Matrix.mul_smul,Matrix.mul_assoc,channel_root_zero h,Matrix.mul_zero,smul_zero,sub_zero]

lemma channel_bridge_pair (h : G.IsSRGWith 99 14 1 2) (X Y : Matrix V V ℚ) :
    entryPair (U X) Y = entryPair X (U Y) := by
  simp only [channelBridge, LinearMap.comp_apply, channel_right_pair, channel_swap_pair h]

lemma channel_bridge_entry (h : G.IsSRGWith 99 14 1 2) (p : ¬ G.Adj u i) (j v : V) :
    U (Matrix.single i j 1) u v = 0 := by
  rw [channelBridge, LinearMap.comp_apply, LinearMap.comp_apply,channel_right_apply,
    channel_right_apply,Matrix.mul_apply]
  refine sum_eq_zero fun y _ => ?_
  by_cases a : y ∈ across G u
  · obtain ⟨x,z,q⟩ := circuit_of_across h a
    have d : i ≠ x := fun t => p (t.symm ▸ q.2.2.1)
    have e : i ≠ z := fun t => p (t.symm ▸ q.rev.2.2.1)
    rw [channel_swap_circuit h _ q]
    simp [Matrix.mul_apply,d,e]
  rw [channel_swap_close _ a,zero_mul]

lemma channel_bridge_norm (h : G.IsSRGWith 99 14 1 2) : entryNorm U ≤ 4158 := by
  have t (B : End') : entryNorm (D ∘ₗ B) ≤ entryNorm B := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have q := channel_loss D channel_right_pair (channel_right_cube h) (B (Matrix.single i j 1))
    exact (le_add_of_nonneg_right (entry_nonneg _)).trans_eq q
  have s : entryNorm S = 4158 := by
    rw [norm_trace,dual_unique (channel_swap_pair h),
      show S ∘ₗ S = P from LinearMap.ext (channel_swap_sq h),channel_far_trace h]
  refine (t (S ∘ₗ D)).trans ?_
  rw [← norm_dual,dual_comp,dual_unique (channel_swap_pair h),
    dual_unique (channel_right_pair (G := G)),← s]
  exact t S

omit [DecidableEq V] in
lemma channel_rotation (C B M N : End') (p : M ∘ₗ N = N ∘ₗ M) :
    tr (C ∘ₗ ((B ∘ₗ (M ∘ₗ N)) ∘ₗ (B ∘ₗ (M ∘ₗ N)))) =
      tr ((N ∘ₗ (B ∘ₗ N)) ∘ₗ (M ∘ₗ (C ∘ₗ (B ∘ₗ M)))) := by
  rw [LinearMap.trace_comp_comm' (M ∘ₗ (C ∘ₗ (B ∘ₗ M))) (N ∘ₗ (B ∘ₗ N))]
  simp only [LinearMap.comp_assoc]
  rw [LinearMap.trace_comp_comm' _ M]
  simp only [LinearMap.comp_assoc]
  rw [p]

lemma channel_cyclic (n : ℕ) : tr (F ^ (n+2)) = tr (U ∘ₗ channelStrip G n) := by
  have v := channel_legs (G := G)
  have f : F = S ∘ₗ (L ∘ₗ D) := by rw [v.1]; rfl
  rw [pow_add,pow_two,Module.End.mul_eq_comp,Module.End.mul_eq_comp,channelBridge,channelStrip]
  exact (congrArg (fun M => tr ((F ^ n) ∘ₗ (M ∘ₗ M))) f).trans
    (channel_rotation (F ^ n) S L D (v.1.trans v.2.symm))

theorem channel_edge_trace (h : G.IsSRGWith 99 14 1 2) (n : ℕ) :
    tr (F ^ (n+2)) =
      ∑ i, ∑ j, ∑ u, ∑ v, (if G.Adj u i then channelStrip G n (Matrix.single i j 1) u v else 0) *
        U (Matrix.single i j 1) u v := by
  rw [channel_cyclic,trace_entries]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [LinearMap.comp_apply,← entry_single i j (U (channelStrip G n (Matrix.single i j 1))),
    ← channel_bridge_pair h,entry_comm,entryPair]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split
  · rfl
  next b => rw [channel_bridge_entry h b,mul_zero,mul_zero]

theorem channel_energy_bound : ChannelEnergyBound := by
  intro V _ _ G _ h n
  let f (z : V × V × V × V) := if G.Adj z.2.2.1 z.1 then
    channelStrip G n (Matrix.single z.1 z.2.1 1) z.2.2.1 z.2.2.2 else 0
  let g (z : V × V × V × V) :=
    channelBridge G (Matrix.single z.1 z.2.1 1) z.2.2.1 z.2.2.2
  have q := sum_mul_sq_le_sq_mul_sq univ f g
  simp only [Fintype.sum_prod_type,f,g,ite_pow,zero_pow (by decide : 2 ≠ 0)] at q
  rw [channel_edge_trace h,entryNorm,channelEnergy]
  simpa only [entryPair,pow_two] using q

theorem channel_trace_square (h : G.IsSRGWith 99 14 1 2) (n : ℕ) :
    (tr (F ^ (n+2)))^2 ≤ 4158 * channelEnergy G n := by
  rw [mul_comm]
  exact (channel_energy_bound h n).trans (mul_le_mul_of_nonneg_left (channel_bridge_norm h)
    (by unfold channelEnergy; positivity))

end Conway99.Correspondence
