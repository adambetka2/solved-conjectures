module

public import SquareGap.Range.ReducedPairs

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

namespace Results.YMSquareBound.Range

def firstDrop (B R : ℝ) : ℝ := B * R * highMean (R ^ 2 + B ^ 2)

def nextDrop (B R S : ℝ) : ℝ := firstDrop B R * (S * highMean (S ^ 2))

def firstError (B R : ℝ) : ℝ := peakCurve B R * (B * R) ^ 2

def upperCost (B R : ℝ) : ℝ := sideCurve B R * R ^ 2

def nextError (B T R S : ℝ) : ℝ :=
  firstError B R * (1 - 15/4 * lowMean ((S + T)^2)) + 7/10 * (firstDrop B R ^ 2 * upperCost T S)

lemma upperCost_nonneg (B R : ℝ) : 0 ≤ upperCost B R := by
  have a := upperCurve_pos (sq_nonneg R)
  have c := upperCurve_pos (sq_nonneg (max (R - B) 0))
  unfold upperCost sideCurve averageCurve
  positivity

lemma lowMean_range (s : ℝ) (hs : 0 ≤ s) : 0 ≤ lowMean s ∧ lowMean s ≤ 1 / 4 := by
  have h := lowMean_anti (le_refl 0) hs hs
  rw [show lowMean 0 = 1 / 4 by norm_num [lowMean]] at h
  exact ⟨by unfold lowMean; positivity, h⟩

structure Cell (B T V x R s₂ s₃ s₄ p q : ℝ) : Prop where
  radius : R ≤ 13/4
  rt₂ : root (max (x - B) 0) ≤ s₂
  rt₃ : root (max (x - T) 0) ≤ s₃
  rt₄ : root (max (x - V) 0) ≤ s₄
  rate : PriceLimit (firstDrop B R) (3/4 * firstError B R) T p q

variable {b B r R s S T : ℝ}

lemma width_max (hb : 0 ≤ b) (hbB : b ≤ B) (hB : B ≤ 13/20) (hr : 0 ≤ r)
    (hrR : r ≤ R) (hR : R ≤ 13/4) : Direction.width b r ≤ firstError B R :=
  peak_product hb hbB (by linarith) hr hrR (by linarith)

lemma double_price (hb : 0 ≤ b) (hbB : b ≤ B) (hB : B ≤ 13/20) (hr : 0 ≤ r)
    (hrR : r ≤ R) (hR : R ≤ 13/4) (hs : 0 ≤ s) (hsS : s ≤ S) (hS : S ≤ 13/4)
    (hf : firstDrop B R ≤ T) (hT : T ≤ 2/5) :
    doubleCost b r s (S + T) ≤ nextError B T R S := by
  let H := Direction.width b r
  let t := lowMean ((S+T)^2)
  have w : 0 ≤ H := Direction.width_nn _ _
  have small : H ≤ 1/100 := (Direction.first_fit hb (hbB.trans hB) hr (hrR.trans hR)).2.1
  obtain ⟨p,q⟩ := lowMean_range _ (sq_nonneg (S+T))
  have a : dampedError (77/100 * H) H (S + T) ≤ H * (1 - 15/4 * t) := by
    change 0 ≤ t at p
    have d : 3/4 ≤ 77/100 * (1 - 2 * (77/100 * H)) := by linarith only [small]
    unfold dampedError
    change H * (1 - 3 * t) - _ * t ≤ _
    linarith only [mul_le_mul_of_nonneg_right d (mul_nonneg w p)]
  have l := a.trans (mul_le_mul_of_nonneg_right (width_max hb hbB hB hr hrR hR)
    (show 0 ≤ 1 - 15/4 * t by unfold t; linarith only [q]))
  have θ0 := drop_nonneg hb hr
  have θ1 : drop b r ≤ firstDrop B R := drop_max hb hr hbB hrR
  have f := side_product θ0 (θ1.trans hf) (by linarith) hs hsS (by linarith)
  refine add_le_add l (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 7/10))
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ θ0 θ1 2) (upperCost_nonneg T S))
  unfold upperCost Direction.width
  linarith only [mul_le_mul_of_nonneg_left f (sq_nonneg (drop b r))]

def unitRate (n : ℕ) : ℝ := n / N

lemma unitRate_nonneg (n : ℕ) : 0 ≤ unitRate n := div_nonneg (Nat.cast_nonneg _) N_pos.le

lemma round_sum (a b c d : ℕ) :
    unitRate a * (unitRate c * unitRate d) + unitRate b ≤ unitRate (a * (c * d) / N ^ 2 + b + 1) := by
  rw [show a * (c * d) / N ^ 2 + b + 1 = a * (c * d) / N ^ 2 + 1 + b by omega]
  unfold unitRate
  rw [Nat.cast_add, add_div]
  exact add_le_add (Table.round a c d) le_rfl

variable {n : ℕ}

structure Ratings (τ : Table n) : Prop where
  beta : unitRate τ.β ≤ 13/20
  single : unitRate τ.T ≤ 2/5
  cell : ∀ i, Cell (unitRate τ.β) (unitRate τ.T) (unitRate τ.U) (τ.lo i) (τ.hi i)
    (unitRate (τ.s₂ i)) (unitRate (τ.s₃ i)) (unitRate (τ.s₄ i)) (unitRate (τ.p i)) (unitRate (τ.q i))
  both : ∀ i j, PriceLimit (nextDrop (unitRate τ.β) (τ.hi i) (τ.hi j))
    (nextError (unitRate τ.β) (unitRate τ.T) (τ.hi i) (τ.hi j))
    (unitRate τ.U) (unitRate (τ.pp i j)) (unitRate (τ.qq i j))

variable {τ : Table n} {h : Fin 4 → Fin 4 → ℝ} (g : Ratings τ) {c : Fin 4 → Fin n}
  (hb : 0 ≤ b) (hbB : b ≤ unitRate τ.β)
  (lo : ∀ i, ((τ.lo (c i) : ℚ) : ℝ) ≤ size h i) (hi : ∀ i, size h i ≤ (τ.hi (c i) : ℚ))

include g hb hbB lo hi

theorem Ratings.empty {i j k l : Fin 4} (ij : i ≠ j) (kl : k ≠ l)
    (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j)
    (all : ∀ a, a = i ∨ a = j ∨ a = k ∨ a = l) :
    (layers (squareAction b h)).Bound ∅ i j (unitRate (τ.twin c i j k l)) := by
  let B := unitRate τ.β
  let T := unitRate τ.T
  let R : ℝ := τ.hi (c k)
  let S : ℝ := τ.hi (c l)
  have k0 : 0 ≤ size h k := Real.sqrt_nonneg _
  have l0 : 0 ≤ size h l := Real.sqrt_nonneg _
  have s0 := l0.trans (hi l)
  have θ0 := drop_nonneg hb k0
  have θ1 := drop_max hb k0 hbB (hi k)
  have cost := g.cell (c k)
  have t1 : firstDrop B R ≤ T := cost.rate.1
  have hs (a) : size h a ≤ 13/4 := (hi a).trans (g.cell (c a)).radius
  have near := reduced_double ij kl ki kj li lj all hb (hbB.trans g.beta) hs
    (add_le_add (hi l) (θ1.trans t1))
  have err := double_price hb hbB g.beta k0 (hi k) cost.radius l0 (hi l) (g.cell (c l)).radius t1 g.single
  have phi := (drop_linear θ0 l0 (hi l)).trans (mul_le_mul_of_nonneg_right θ1
    (show 0 ≤ S * highMean (S ^ 2) by have hS : 0 ≤ S := s0; unfold highMean; positivity))
  have p := near.estimate (notMem_empty _) (notMem_empty _) (drop_nonneg θ0 l0) phi
    (show PriceLimit (nextDrop B R S) _ _ _ _ from
      ⟨(g.both (c k) (c l)).1,(g.both (c k) (c l)).2.1,err.trans (g.both (c k) (c l)).2.2⟩) lo (fun a => (g.cell (c a)).rt₄)
  exact p.weaken (round_sum _ _ _ _)

theorem Ratings.pairs :
    (layers (squareAction b h)).Pairs (fun i j => unitRate (mirror (τ.a c) i j))
      (fun i j => unitRate (mirror (τ.d c) i j)) (fun i j l => unitRate (τ.b c i j (last i j l))) := by
  refine ⟨fun _ _ => unitRate_nonneg _, fun _ _ _ => unitRate_nonneg _, fun _ _ => unitRate_nonneg _, ?_, ?_, ?_⟩
  · intro i j ij
    have d := bound_two (h := h) hb (k := fun i => max ((τ.lo (c i) : ℝ) - unitRate τ.β) 0)
      (fun i => le_max_right _ _) (fun i => gate hbB (lo i)) ij (root_lt hb ((hbB.trans g.beta).trans (by norm_num)))
    rw [mirror_of (τ.a_comm c) ij]
    exact d.weaken ((prod_le hb hbB (g.cell (c i)).rt₂ (g.cell (c j)).rt₂).trans (Table.round _ _ _))
  · intro i j l ij il jl
    let k := last i j l
    have a := g.cell (c k)
    have d := reduced_single ij il jl hb (hbB.trans g.beta) (fun u => (hi u).trans (g.cell (c u)).radius)
    have h0 : 0 ≤ size h k := Real.sqrt_nonneg _
    have w := width_max hb hbB g.beta h0 (hi k) a.radius
    have p := d.estimate (by simpa using il) (by simpa using jl) (drop_nonneg hb h0)
      (drop_max hb h0 hbB (hi k)) (show PriceLimit (firstDrop (unitRate τ.β) (τ.hi (c k))) _ _ _ _ from
        ⟨a.rate.1,a.rate.2.1,(mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 3/4)).trans a.rate.2.2⟩) lo (fun a => (g.cell (c a)).rt₃)
    exact p.weaken (round_sum _ _ _ _)
  · intro i j ij
    obtain ⟨kl, ki, kj, li, lj, all⟩ := rest_spec i j ij
    rw [mirror_of (τ.d_comm c) ij]
    unfold Table.d
    rcases min_choice (τ.twin c i j (fst i j) (snd i j)) (τ.twin c i j (snd i j) (fst i j)) with e|e <;> rw [e]
    · exact g.empty hb hbB lo hi ij kl ki kj li lj all
    · exact g.empty hb hbB lo hi ij kl.symm li lj ki kj (fun a => by
        exact (all a).imp_right fun z => z.imp_right Or.symm)

end Results.YMSquareBound.Range
