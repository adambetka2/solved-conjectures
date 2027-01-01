module

public import Conway99.NeighborModeBridge

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "Γ" => pairCutOperator G
local notation "H" => pairCutPair
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "L₊" => pairCutFiber G 33
local notation "O" => Diagonal.across G
local notation "N" => G.neighborFinset
local notation "U" => advances G

variable {B D S T : Finset V} {x y z a₁ a₂ b₁ b₂ : V}
variable {r s : ℚ}
local notation "M₀" => neighborModeRoot G
local notation "D₀" => neighborMode G
local notation "T₀" => neighborModeSites G

lemma neighborMode_on_sites (p : ∀ i ∉ S, a i = 0) (i : V) :
    (A *ᵥ a) i = ∑ j ∈ N i ∩ S, a j := by
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
  exact (sum_subset inter_subset_left fun j m k => p _ fun u => k (mem_inter.mpr ⟨m,u⟩)).symm

lemma neighborMode_union_sum (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (f : G.Adj x z) (g : G.Adj y z) (p : ∀ i ∉ T₀ x y, a i = 0) :
    (A *ᵥ a) x + (A *ᵥ a) y = (∑ i, a i) + a z := by
  have b : N x ∩ N y = {z} := by
    rw [show N x ∩ N y = Diagonal.common G x y by ext; simp,triangle_common h e f g]
  have c : ∑ i ∈ N x ∪ N y, a i = ∑ i, a i :=
    sum_subset (subset_univ _) fun j _ n => p _ fun t => n (mem_sdiff.mp t).1
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,_root_.SimpleGraph.adjMatrix_mulVec_apply,
    ← sum_union_inter,c,b,sum_singleton]

lemma neighborMode_supported_zero (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (p : ∀ i ∉ T₀ x y, a i = 0) (t : r = 3 ∨ r = -4)
    (b : ∀ i, (A *ᵥ a) i = r * a i) : a = 0 := by
  obtain ⟨i,_,d⟩ := exists_max_image univ (fun j => |a j|) ⟨x,mem_univ _⟩
  have k : |a i| = 0 := by
    by_cases m : i ∈ T₀ x y
    · have w : |r| * |a i| ≤ 2 * |a i| := by
        rw [← abs_mul,← b,neighborMode_on_sites p]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        apply (sum_le_sum (g := fun _ => |a i|) fun j _ => d j (mem_univ _)).trans
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact_mod_cast neighborMode_degree h e m
      rcases t with rfl|rfl <;> norm_num at w <;> linarith [abs_nonneg (a i)]
    rw [p _ m,abs_zero]
  funext j
  apply abs_eq_zero.mp
  exact le_antisymm ((d j (mem_univ _)).trans_eq k) (abs_nonneg _)

lemma neighborMode_bridge_zero (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (p : ∀ i ∉ T₀ x y, a i = 0) {c : ℚ}
    (t : (r = 3 ∧ c = (1/9) * ∑ i, a i) ∨ (r = -4 ∧ c = (2/11) * ∑ i, a i))
    (b : ∀ i, (A *ᵥ a) i = r * a i + c) : a = 0 := by
  obtain ⟨z,f,g⟩ := pairCut_mate h e
  have u := neighborMode_union_sum h e f g p
  have v := b z
  rw [neighborMode_on_sites p,neighborMode_isolated h e f g,sum_empty] at v
  rw [b,b,p x (by simp [neighborMode_mem_sites]),p y (by simp [neighborMode_mem_sites])] at u
  have w : c = 0 := by
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
  apply neighborMode_supported_zero h e p (t.imp And.left And.left)
  intro j
  rw [b,w,add_zero]

lemma neighborMode_projection_zero (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (p : ∀ i ∉ T₀ x y, a i = 0)
    (b : projE G *ᵥ a = 0 ∨ projF G *ᵥ a = 0) : a = 0 := by
  have c (i : V) : (J *ᵥ a) i = ∑ j, a j := by
    simp [mulVec,dotProduct,TriangleForest.onesMatrix]
  rcases b with b|b
  · apply neighborMode_bridge_zero h e p (Or.inr ⟨rfl,rfl⟩)
    intro i
    have d := congrFun b i
    rw [projE,smul_mulVec,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
      Pi.smul_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,c,Pi.zero_apply,
      smul_eq_mul,smul_eq_mul,smul_eq_mul] at d
    linarith
  apply neighborMode_bridge_zero h e p (Or.inl ⟨rfl,rfl⟩)
  intro i
  have d := congrFun b i
  rw [projF,smul_mulVec,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
    Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,c,Pi.zero_apply,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at d
  linarith

end Conway99.Correspondence
