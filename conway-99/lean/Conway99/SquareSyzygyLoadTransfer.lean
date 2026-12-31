module

public import Conway99.SquareSyzygySquareShares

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
local notation "w₀" => squareSyzygyShare G

lemma squareSyzygy_circuit_through (h : G.IsSRGWith 99 14 1 2)
    (s : j ∈ across G i) (m : b ∈ common G i j) : ∃ a, circuit G i b j a := by
  obtain ⟨x,y,q⟩ := circuit_of_across h s
  rw [q.parents h,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact ⟨_,q⟩
  exact ⟨_,q.rev⟩

lemma SquareSyzygyLevel.transfer (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k) (v : circuit G i a j b) :
    (L₀) a b k :=
  (s.swap.flip.diagonal h p v).flip.swap

theorem squareSyzygy_load_transfer (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (i : V) (w : V → V → ℤ) :
    ∑ z ∈ (R₀) i, ∑ b ∈ common G i z.1, w b z.2 =
      ∑ a ∈ G.neighborFinset i, ∑ z ∈ (R₀) a with G.Adj i z.1, w z.1 z.2 := by
  let S := ((R₀) i).sigma (fun z => common G i z.1)
  have f : ∀ z ∈ S, ∃ a, circuit G i a z.1.1 z.2 := by
    rintro ⟨⟨j,k⟩,b⟩ m
    obtain ⟨v,u⟩ := mem_sigma.mp m
    obtain ⟨a,q⟩ := squareSyzygy_circuit_through h (squareSyzygy_root_pair.mp v).1 u
    exact ⟨a,q.rev⟩
  have : Nonempty V := ⟨i⟩
  choose! F d using f
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun z _ => ⟨F z,(z.2,z.1.2)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨j,k⟩,b⟩ m
    have q := d _ m
    have s := squareSyzygy_root_pair.mp (mem_sigma.mp m).1
    exact mem_sigma.mpr ⟨by simpa using q.2.2.1,mem_filter.mpr
      ⟨squareSyzygy_root_pair.mpr (s.transfer h p q),q.2.2.2.2.2.symm⟩⟩
  · rintro ⟨⟨j,k⟩,b⟩ m ⟨⟨x,y⟩,a⟩ n e
    have l := d _ m
    have r := d _ n
    have t := congrArg Sigma.fst e
    have u := congrArg (fun z : Σ _ : V, V × V => z.2) e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
    dsimp only at t
    rw [t] at l
    have v : j = x := squareSyzygy_last_corner h l.rot.rev r.rot.rev
    rw [v]
  rintro ⟨a,⟨b,k⟩⟩ m
  obtain ⟨u,n⟩ := mem_sigma.mp m
  obtain ⟨v,l⟩ := mem_filter.mp n
  have s := squareSyzygy_root_pair.mp v
  obtain ⟨j,q⟩ := squareSyzygy_circuit_through h s.1 (mem_common.mpr
    ⟨(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp u |>.symm,l.symm⟩)
  have b : (⟨(j,k),b⟩ : Σ _ : V × V, V) ∈ S := mem_sigma.mpr
    ⟨squareSyzygy_root_pair.mpr (s.transfer h p q),mem_common.mpr ⟨l,q.2.2.2.2.1.symm⟩⟩
  refine ⟨_,b,?_⟩
  have e := squareSyzygy_last_corner h (d _ b).rev q.rot
  dsimp only at e ⊢
  rw [e]

end Conway99.Correspondence
