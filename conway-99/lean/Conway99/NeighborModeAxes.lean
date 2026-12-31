module

public import Conway99.NeighborModePins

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
local notation "D₁" => neighborModePinned G

structure NeighborModeAxes (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (S : Finset V) (n : ℕ) : Prop where
  size : S.card = 2*n
  near : S ⊆ G.neighborFinset x
  paired : ∀ i ∈ S, ∃ j ∈ S, G.Adj i j

variable {n : ℕ}

lemma NeighborModeAxes.mate (h : G.IsSRGWith 99 14 1 2)
    (q : NeighborModeAxes G x S n) (m : i ∈ S) (e : G.Adj i j) (a : G.Adj x j) :
    j ∈ S := by
  obtain ⟨k,t,d⟩ := q.paired _ m
  have b := Diagonal.unique h ((G.mem_neighborFinset _ _).mp (q.near m))
    a e ((G.mem_neighborFinset _ _).mp (q.near t)) d
  exact b.symm ▸ t

lemma neighborMode_axes_add (q : NeighborModeAxes G x S n)
    (e : G.Adj x y) (f : G.Adj x z) (g : G.Adj y z) (m : y ∉ S) (l : z ∉ S) :
    NeighborModeAxes G x (insert z (insert y S)) (n+1) := by
  constructor
  · have a : z ∉ insert y S := fun k => (mem_insert.mp k).elim g.ne.symm l
    rw [card_insert_of_notMem a,card_insert_of_notMem m,q.size]
    omega
  · exact insert_subset ((G.mem_neighborFinset _ _).mpr f)
      (insert_subset ((G.mem_neighborFinset _ _).mpr e) q.near)
  intro i t
  rcases mem_insert.mp t with rfl|u
  · exact ⟨y,by simp,g.symm⟩
  rcases mem_insert.mp u with rfl|v
  · exact ⟨z,by simp,g⟩
  obtain ⟨j,w,a⟩ := q.paired _ v
  exact ⟨j,mem_insert_of_mem (mem_insert_of_mem w),a⟩

theorem neighborMode_axes_exist (h : G.IsSRGWith 99 14 1 2)
    (x : V) (k : n ≤ 7) : ∃ S, NeighborModeAxes G x S n := by
  induction n with
  | zero => exact ⟨∅,by constructor <;> simp⟩
  | succ n ih =>
    obtain ⟨S,t⟩ := ih (by omega)
    have d : S.card < (N x).card := by rw [t.size,neighborMode_neighbors h]; omega
    obtain ⟨y,m,l⟩ := exists_mem_notMem_of_card_lt_card d
    have e := (G.mem_neighborFinset _ _).mp m
    obtain ⟨z,f,g⟩ := pairCut_mate h e
    exact ⟨_,neighborMode_axes_add t e f g l (fun w => l (t.mate h w g.symm e))⟩

lemma neighborMode_axes_erase (h : G.IsSRGWith 99 14 1 2)
    (q : NeighborModeAxes G x S (n+1)) :
    ∃ B y z, NeighborModeAxes G x B n ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      S = insert z (insert y B) := by
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < S.card by rw [q.size]; omega)
  obtain ⟨z,l,g⟩ := q.paired _ m
  have e := (G.mem_neighborFinset _ _).mp (q.near m)
  have f := (G.mem_neighborFinset _ _).mp (q.near l)
  have d : y ∈ S.erase z := mem_erase.mpr ⟨g.ne,m⟩
  refine ⟨(S.erase z).erase y,y,z,?_,e,f,g,?_⟩
  · constructor
    · rw [card_erase_of_mem d,card_erase_of_mem l,q.size]
      omega
    · exact (erase_subset _ _).trans ((erase_subset _ _).trans q.near)
    intro i p
    obtain ⟨u,v⟩ := mem_erase.mp p
    obtain ⟨w,t⟩ := mem_erase.mp v
    obtain ⟨j,a,b⟩ := q.paired _ t
    have c := (G.mem_neighborFinset _ _).mp (q.near t)
    have s : j ≠ y := by
      rintro rfl
      exact w (Diagonal.unique h e c b.symm f g)
    have z' : j ≠ z := by
      rintro rfl
      exact u (Diagonal.unique h f c b.symm e g.symm)
    exact ⟨j,mem_erase.mpr ⟨s,mem_erase.mpr ⟨z',a⟩⟩,b⟩
  rw [insert_erase d,insert_erase l]

theorem neighborMode_axes_cost (h : G.IsSRGWith 99 14 1 2)
    (t : r = 3 ∨ r = -4) (q : NeighborModeAxes G x S n) :
    finrank ℚ (D₀ x r) ≤ n * (if r = 3 then 69 else 49) + finrank ℚ (D₁ x r S) := by
  induction n generalizing S with
  | zero =>
    have d := q.size
    rw [Nat.mul_zero,card_eq_zero] at d
    rw [d,neighborMode_pin_empty,zero_mul,zero_add]
  | succ n ih =>
    obtain ⟨B,y,z,w,e,f,g,rfl⟩ := neighborMode_axes_erase h q
    have a := neighborMode_pair_cost h t e f g B
    have b := ih w
    rw [Nat.succ_mul,add_assoc]
    exact b.trans (Nat.add_le_add_left a _)

end Conway99.Correspondence
