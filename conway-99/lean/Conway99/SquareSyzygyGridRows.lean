module

public import Conway99.SquareSyzygyGridLabels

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
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
variable {l w : V}
local notation "R₀" => squareSyzygyRootPairs G g t

local notation "r₀" => squareSyzygyRepeat G g t
local notation "d₀" => squareSyzygyShortfall G g t

open TriangleForest
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "p₀" => (Finset.card (squareSyzygyLabels G g t) : ℤ)
local notation "δ₀" => squareSyzygyExtend G

variable {S : Finset V}

noncomputable def squareSyzygyGridRow (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (i : V) :=
  ∑ z ∈ squareSyzygyRootPairs G g t i, squareSyzygyClosed G i z.1 z.2

lemma squareSyzygy_closed_bounds (i j k : V) :
    0 ≤ squareSyzygyClosed G i j k ∧ squareSyzygyClosed G i j k ≤ 1 := by
  unfold squareSyzygyClosed Diagonal.closed
  split <;> simp

lemma squareSyzygy_grid_rows (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :
    squareSyzygyGridSize G g t = ∑ i, squareSyzygyGridRow G g t i := by
  classical
  unfold squareSyzygyGridSize squareSyzygyLevelWeight
  apply sum_congr rfl
  intro i _
  symm
  simp only [squareSyzygyGridRow,squareSyzygyRootPairs,sum_filter,Fintype.sum_prod_type]
  rw [← sum_subset (subset_univ (across G i)) (f:=fun j => ∑ k,
    if SquareSyzygyLevel G g t i j k then squareSyzygyClosed G i j k else 0) (by
      intro j _ m
      exact sum_eq_zero fun _ _ => ite_eq_right fun l => m l.1)]
  refine sum_congr rfl fun j m => ?_
  rw [← sum_subset (subset_univ (far G i j)) (f:=fun k =>
    if SquareSyzygyLevel G g t i j k then squareSyzygyClosed G i j k else 0) (by
      intro k _ n
      exact ite_eq_right fun l => n l.2.1)]
  exact sum_congr rfl fun k n => by simp only [SquareSyzygyLevel,m,n,true_and]

lemma squareSyzygy_grid_le_order (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :
    squareSyzygyGridSize G g t ≤ squareSyzygyOrderedSize G g t := by
  rw [squareSyzygy_grid_rows]
  apply sum_le_sum
  intro i _
  have l := sum_le_sum (s:=squareSyzygyRootPairs G g t i) (fun z _ =>
    (squareSyzygy_closed_bounds (G:=G) i z.1 z.2).2)
  simpa only [squareSyzygyGridRow,sum_const,nsmul_eq_mul,mul_one] using l

theorem squareSyzygy_grid_row_four (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (m : S ∈ Diagonal.grids G) (a : i ∈ S)
    (l : SquareSyzygySeen G g t S i) :
    4 ≤ squareSyzygyGridRow G g t i := by
  obtain ⟨j,b,k,c,s⟩ := l
  obtain ⟨u,v,q⟩ := circuit_of_across h s.flip.swap.1
  have n := Diagonal.grid_closure h m b c q.1
  rw [q.parents h] at n
  have e : u ∈ S := n (by simp)
  have f : v ∈ S := n (by simp)
  have d := s.diagonal h p q
  have y (z : V × V) (w : z ∈ squareSyzygyFour j u k v) :
      squareSyzygyClosed G i z.1 z.2 = 1 := by
    simp only [squareSyzygyFour,mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl
    · exact s.in_grid h m a b c
    · exact s.swap.in_grid h m a c b
    · exact d.in_grid h m a e f
    exact d.swap.in_grid h m a f e
  have z := sum_le_sum_of_subset_of_nonneg (s.orbit h p q)
    (fun z _ _ => (squareSyzygy_closed_bounds (G:=G) i z.1 z.2).1)
  rw [sum_congr rfl y,sum_const,squareSyzygy_four_count q,nsmul_eq_mul,mul_one] at z
  exact z

theorem squareSyzygy_grid_level (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (n : ¬ SquareSyzygyOffGrids G g t) :
    36 ≤ squareSyzygyGridSize G g t := by
  unfold SquareSyzygyOffGrids at n
  push Not at n
  obtain ⟨i,j,k,s,m⟩ := n
  have e := sum_le_sum (s:=Diagonal.frame G i j k) fun x l =>
    squareSyzygy_grid_row_four h p m l (s.seen_grid h p m l)
  have v := sum_le_sum_of_subset_of_nonneg (subset_univ (Diagonal.frame G i j k))
    (f:=squareSyzygyGridRow G g t) (fun x _ _ => sum_nonneg fun z _ =>
      (squareSyzygy_closed_bounds (G:=G) x z.1 z.2).1)
  rw [sum_const,(Diagonal.mem_grids.mp m).1,nsmul_eq_mul] at e
  rw [squareSyzygy_grid_rows]
  exact e.trans v

end Conway99.Correspondence
