module

public import Conway99.EdgeMarks

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b c k r g : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "M" => edgeHalf G
local notation "Q" => trim G
local notation "O" => opposite G
local notation "ℓ" => loads V
local notation "N" => _root_.SimpleGraph.neighborFinset G

lemma side_count (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z)
    (a : V) : (∑ b, A b a * (if circuit G a i j b then (1 : ℚ) else 0)) =
      A a i - (if a = j then 1 else 0) - if a = z then 1 else 0 := by
  have drop (b : V) : A b a * (if circuit G a i j b then (1 : ℚ) else 0) =
      if circuit G a i j b then 1 else 0 := by
    split
    · next w => rw [show A b a = 1 by simp [w.2.2.2.2.2]]; ring
    · ring
  simp only [drop]
  by_cases ai : G.Adj a i
  · by_cases aj : a = j
    · subst a
      rw [sum_eq_zero fun b _ => ite_eq_right fun w => w.1 rfl]
      simp [ij.symm,jz.ne]
    by_cases az : a = z
    · subst a
      rw [sum_eq_zero fun b _ => ite_eq_right fun w => w.2.1
        (Diagonal.unique h jz ij.symm iz.symm w.2.2.2.2.1 w.2.2.2.2.2.symm)]
      simp [iz.symm,jz.ne.symm]
    have n : ¬ G.Adj a j := fun e => az (Diagonal.unique h ij ai.symm e.symm iz jz)
    obtain ⟨b,w⟩ := fourth h aj n ai ij
    rw [sum_eq_single b,ite_eq_left w]
    · simp [ai,aj,az]
    · intro c _ m
      exact ite_eq_right fun q => m (fourth_unique h w q)
    · simp
  · have ne1 : a ≠ j := fun e => ai (e ▸ ij.symm)
    have ne2 : a ≠ z := fun e => ai (e ▸ iz.symm)
    rw [sum_eq_zero fun b _ => ite_eq_right fun w => ai w.2.2.1]
    simp [ai,ne1,ne2]

lemma edge_loads (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z)
    (a : V) : ℓ (Q (O (Matrix.single i j (1 : ℚ)))) a =
      (1/2 * (A a i + A a j - (if a = i then 1 else 0) - (if a = j then 1 else 0) -
        2 * if a = z then 1 else 0) - hubCount G i j a) / 3 := by
  have s : (O (Matrix.single i j (1 : ℚ))).IsSymm := by
    rw [← opposite_half]; exact half_symm _
  have first : (O (Matrix.single i j (1 : ℚ)) * A) a a = 1/2 * (A a i + A a j -
      (if a = i then 1 else 0) - (if a = j then 1 else 0) - 2 * if a = z then 1 else 0) := by
    have t (b : V) : O (Matrix.single i j (1 : ℚ)) a b * A b a =
        1/2 * (A b a * (if circuit G a i j b then 1 else 0)) +
          1/2 * (A b a * (if circuit G a j i b then 1 else 0)) := by
      by_cases e : G.Adj a b
      · rw [opposite_single ij e]; ring
      · simp [e,G.adj_comm b a]
    rw [Matrix.mul_apply]
    simp only [t,sum_add_distrib,← mul_sum]
    rw [side_count h ij iz jz,side_count h ij.symm jz iz]
    ring
  have second : (∑ b, ∑ c, A a b * A a c * A b c * O (Matrix.single i j (1 : ℚ)) b c) =
      hubCount G i j a := by
    have t (b c : V) : A a b * A a c * A b c * O (Matrix.single i j (1 : ℚ)) b c =
        1/2 * (A a b * A a c * A b c * (if circuit G b i j c then 1 else 0)) +
          1/2 * (A a b * A a c * A b c * (if circuit G b j i c then 1 else 0)) := by
      by_cases e : G.Adj b c
      · rw [opposite_single ij e]; ring
      · simp [e]
    simp only [t,sum_add_distrib,← mul_sum]
    change 1/2 * hubCount G i j a + 1/2 * hubCount G j i a = _
    rw [hub_swap]
    ring
  rw [trim_corner h s,first,second]

lemma trim_single (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z) :
    Q (Matrix.single i j (1 : ℚ)) = (2/3 : ℚ) • M (Matrix.single i j 1) -
      (1/3 : ℚ) • M (Matrix.single j z 1) - (1/3 : ℚ) • M (Matrix.single i z 1) := by
  refine entry_ext fun W => ?_
  have m (p q : V) : entryPair W (M (Matrix.single p q 1)) = M W p q := by
    rw [entry_comm,dual_pair,half_dual,entry_single]
  have t : entryPair W (Q (Matrix.single i j 1)) = Q W i j := by
    rw [entry_comm,dual_pair,trim_dual,entry_single]
  have s (X Y : Matrix V V ℚ) : entryPair W (X - Y) = entryPair W X - entryPair W Y := by
    simp only [entryPair,Matrix.sub_apply,mul_sub,sum_sub_distrib]
  rw [t,s,s,entry_smul_right,entry_smul_right,entry_smul_right,m,m,m,trim_apply h W ij iz jz]
  ring

lemma opposite_right : O ∘ₗ M = O := by
  have t := congrArg dualMap (half_opposite (G := G))
  rwa [dual_comp,half_dual,opposite_dual] at t

lemma image_loads (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z) :
    ℓ (Q (O (Q (Matrix.single i j (1 : ℚ))))) =
      (2/3 : ℚ) • ℓ (Q (O (Matrix.single i j 1))) - (1/3 : ℚ) • ℓ (Q (O (Matrix.single j z 1))) -
        (1/3 : ℚ) • ℓ (Q (O (Matrix.single i z 1))) := by
  have t (X : Matrix V V ℚ) : O (M X) = O X := by
    rw [← LinearMap.comp_apply,opposite_right]
  let R : Matrix V V ℚ →ₗ[ℚ] (V → ℚ) := loads V ∘ₗ trim G ∘ₗ opposite G
  have r (X : Matrix V V ℚ) : R (M X) = R X := by
    change ℓ (Q (O (M X))) = ℓ (Q (O X))
    rw [t]
  change R (Q (Matrix.single i j 1)) = (2/3 : ℚ) • R (Matrix.single i j 1) -
    (1/3 : ℚ) • R (Matrix.single j z 1) - (1/3 : ℚ) • R (Matrix.single i z 1)
  rw [trim_single h ij iz jz,map_sub,map_sub,map_smul,map_smul,map_smul,r,r,r]

end Conway99.Correspondence
