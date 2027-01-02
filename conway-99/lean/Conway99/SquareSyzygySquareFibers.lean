module

public import Conway99.SquareSyzygyTurnCost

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

lemma squareSyzygy_square_fiber (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k) (v : circuit G j u k w) :
    ((R₀) i).filter (fun z => (φ₀) z = (Z₀) j k) = squareSyzygyFour j u k w := by
  ext ⟨x,y⟩
  rw [mem_filter]
  constructor
  · intro l
    have m := (mem_across.mp (squareSyzygy_root_pair.mp l.1).flip.swap.1).1
    rcases squareSyzygy_same_square l.2 v.1 m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|e
    · simp [squareSyzygyFour]
    · simp [squareSyzygyFour]
    have a : x ∈ common G j k := by rw [e.parents h]; simp
    have b : y ∈ common G j k := by rw [e.parents h]; simp
    rw [v.parents h,mem_insert,mem_singleton] at a b
    simp only [squareSyzygyFour,mem_insert,mem_singleton,Prod.mk.injEq]
    grind
  exact fun l => ⟨s.orbit h p v l,squareSyzygy_four_signature h v l⟩

lemma squareSyzygy_single_size (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k) (v : (D₀) i j k) : (n₀) i = 4 := by
  obtain ⟨x,y,c⟩ := circuit_of_across h s.flip.swap.1
  have e : (R₀) i = squareSyzygyFour j x k y := by
    refine Subset.antisymm ?_ (s.orbit h p c)
    rintro ⟨a,b⟩ m
    rcases v _ _ (squareSyzygy_root_pair.mp m) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|q
    · simp [squareSyzygyFour]
    · simp [squareSyzygyFour]
    have l : a ∈ common G j k := by rw [q.parents h]; simp
    have r : b ∈ common G j k := by rw [q.parents h]; simp
    rw [c.parents h,mem_insert,mem_singleton] at l r
    have t := q.2.1
    simp only [squareSyzygyFour,mem_insert,mem_singleton,Prod.mk.injEq]
    grind
  rw [squareSyzygyLoad,e,squareSyzygy_four_count c]
  norm_num

theorem squareSyzygy_square_sum (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (i : V) (w : V × V → ℤ)
    (e : ∀ j k a b, (L₀) i j k → circuit G j a k b →
      w (j,k) + w (k,j) + w (a,b) + w (b,a) ≤ 4) :
    ∑ z ∈ (R₀) i, w z ≤ (n₀) i := by
  have v : ∀ z ∈ (R₀) i, (φ₀) z ∈ ((R₀) i).image (φ₀) := fun z l => mem_image_of_mem _ l
  have f : (n₀) i = ∑ _ ∈ (R₀) i, (1:ℤ) := by simp [squareSyzygyLoad]
  rw [f,← sum_fiberwise_of_maps_to v w,← sum_fiberwise_of_maps_to v (fun _ => (1:ℤ))]
  refine sum_le_sum ?_
  intro S l
  obtain ⟨⟨j,k⟩,m,rfl⟩ := mem_image.mp l
  have s := squareSyzygy_root_pair.mp m
  obtain ⟨a,b,c⟩ := circuit_of_across h s.flip.swap.1
  rw [squareSyzygy_square_fiber h p s c,sum_const,squareSyzygy_four_count c,nsmul_eq_mul]
  have z := c.2.1
  have u := c.2.2.1.ne
  have d := c.2.2.2.1.ne.symm
  have o := c.2.2.2.2.1.ne
  have y := c.2.2.2.2.2.ne.symm
  have n := c.1
  simp [squareSyzygyFour,u,d,o,y,z,n]
  linarith [e j k a b s c]

end Conway99.Correspondence
