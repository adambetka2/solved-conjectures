module

public import Conway99.SquareSyzygySquareFibers

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}


local notation "L₀" => SquareSyzygyLevel G g t
local notation "R₀" => squareSyzygyRootPairs G g t
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
local notation "Z₀" => squareSyzygySignature G
variable {c d e f w l : V}

local notation "τ₀" => Diagonal.turn G
local notation "F₀" => SquareSyzygyOffGrids G g t

open scoped Classical
local notation "s₀" => squareSyzygyTurnRows G g t
local notation "n₀" => squareSyzygyLoad G g t
local notation "m₀" => squareSyzygyTurnCost G g t
local notation "φ₀" => fun z : V × V => squareSyzygySignature G (Prod.fst z) (Prod.snd z)

noncomputable def squareSyzygyShare (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (i j k : V) : ℤ :=
  if G.Adj i j then (if ∃ x ∈ common G j k, G.Adj i x then 2 else 4) else 0

local notation "w₀" => squareSyzygyShare G

lemma SquareSyzygyLevel.shares (h : G.IsSRGWith 99 14 1 2)
    (s : (L₀) i j k) : ∑ b ∈ common G i j, (w₀) i b k = 8 - 2 * (τ₀) i j k := by
  let T := tips G i k ∩ G.neighborFinset j
  have v : ∀ b ∈ common G i j, (w₀) i b k =
      4 - (if b ∈ T then (2:ℤ) else 0) := by
    intro b a
    obtain ⟨ib,jb⟩ := mem_common.mp a
    have e : b ∈ T ↔ ∃ x ∈ common G b k, G.Adj i x := by
      simp only [T,mem_inter,mem_tips,ib,true_and,_root_.SimpleGraph.mem_neighborFinset,
        jb,and_true,mem_common]
      grind
    rw [squareSyzygyShare,ite_eq_left ib]
    by_cases j : b ∈ T
    · rw [ite_eq_left j,ite_eq_left (e.mp j)]
      norm_num
    rw [ite_eq_right j,ite_eq_right (e.not.mp j)]
    norm_num
  have r : T ⊆ common G i j := by
    intro b m
    obtain ⟨l,w⟩ := mem_inter.mp m
    exact mem_common.mpr ⟨(mem_tips.mp l).1,by simpa using w⟩
  rw [sum_congr rfl v,sum_sub_distrib,sum_const,two h s.1,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr r,sum_const,Diagonal.turn_symm h i j k,
    Diagonal.turn,hit_eq,nsmul_eq_mul,nsmul_eq_mul]
  dsimp only [T]
  ring

lemma SquareSyzygyLevel.share_pair (h : G.IsSRGWith 99 14 1 2)
    (s : (L₀) a j k) (v : G.Adj i a) (q : circuit G j x k y) :
    (w₀) i j k + (w₀) i k j =
      if G.Adj i j ∨ G.Adj i k then (if G.Adj i x ∨ G.Adj i y then 2 else 4) else 0 := by
  have t : ¬ (G.Adj i j ∧ G.Adj i k) := fun r =>
    (mem_far.mp s.2.1).2.2 i (mem_common.mpr ⟨v.symm,r.1.symm⟩) r.2.symm
  simp only [squareSyzygyShare,common_symm G k j,q.parents h,exists_mem_insert,mem_singleton,exists_eq_left]
  split_ifs <;> grind

theorem squareSyzygy_square_shares (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (v : G.Adj i a) :
    ∑ z ∈ (R₀) a, (w₀) i z.1 z.2 ≤ (n₀) a := by
  apply squareSyzygy_square_sum h p
  intro j k x y s q
  have b := s.diagonal h p q
  dsimp only
  rw [add_assoc (_ + _),s.share_pair h v q,b.share_pair h v q.rot]
  split_ifs <;> grind

end Conway99.Correspondence
