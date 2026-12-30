module

public import Conway99.PairCutRows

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
local notation "P" => pairCutPinned G
local notation "d₊" => fun S : Finset V => finrank ℚ (pairCutPinned G S)

def pairCutRow (i : V) (D : Finset V) : Matrix V V ℚ →ₗ[ℚ] (↥D → ℚ) where
  toFun X y := X i y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pairCut_row_bound (h : G.IsSRGWith 99 14 1 2)
    (t : ∀ X ∈ P S, (∀ y ∈ D, X i y = 0) → ∀ y ∈ O i, X i y = 0) :
    d₊ S ≤ D.card + d₊ (insert i S) := by
  let f := pairCutRow i D
  have a : P S ⊓ LinearMap.ker f ≤ P (insert i S) := by
    rintro X ⟨p,q⟩
    refine ⟨p.1,fun j m y => ?_⟩
    rcases mem_insert.mp m with rfl|m
    · exact pairCut_full_row h p.1.1 (t X p fun z n =>
        congrFun (show f X = 0 from q) ⟨z,n⟩) y
    exact p.2 j m y
  have e := restrict_rank (P S) f
  have c := ((P S).map f).finrank_le
  rw [Module.finrank_pi,Fintype.card_coe] at c
  change finrank ℚ (P S) ≤ _
  rw [← e]
  exact Nat.add_le_add c (Submodule.finrank_mono a)

lemma pairCut_remove (h : G.IsSRGWith 99 14 1 2)
    (n : i ∉ B) (r : B.card ≤ 6) (t : T ⊆ B)
    (s : ∀ y ∈ O i, (∀ j ∈ B, G.Adj j y → j ∈ T) → y ∈ D)
    (f : ∀ X ∈ P S, ∀ y ∈ O i, y ∉ D → X i y = 0)
    (w : ∀ X ∈ P S, (∀ j ∈ B, j ∉ T → ∀ y ∈ U i j, X i y = 0) →
      ∀ j ∈ T, ∑ y ∈ U i j, X i y = 0) :
    d₊ S + T.card + 1 ≤ D.card + d₊ (insert i S) := by
  obtain ⟨z,e,a⟩ := pairCut_vacant h n r
  have v : ∀ j ∈ T, ∃ y ∈ U i j, ∀ l ∈ B, G.Adj l y → l = j :=
    fun j m => pairCut_private h n r (t m)
  choose! g m c using v
  let W := insert z (T.image g)
  have k : z ∉ T.image g := by
    rintro y
    obtain ⟨j,b,rfl⟩ := mem_image.mp y
    exact a j (t b) (mem_advances.mp (m j b)).1
  have l : Set.InjOn g ↑T := by
    intro x h₁ y h₂ u
    exact c y h₂ x (t h₁) (by rw [← u]; exact (mem_advances.mp (m x h₁)).1)
  have y : W ⊆ D := by
    intro x p
    rcases mem_insert.mp p with rfl|b
    · exact s _ e (fun j u q => (a j u q).elim)
    obtain ⟨j,u,rfl⟩ := mem_image.mp b
    exact s _ (mem_advances.mp (m j u)).2 fun b m' q => (c j u b m' q).symm ▸ u
  have card : W.card = T.card + 1 := by
    rw [show W = insert z (T.image g) from rfl,card_insert_of_notMem k,card_image_iff.mpr l]
  have u : d₊ S ≤ (D \ W).card + d₊ (insert i S) := by
    apply pairCut_row_bound h
    intro X p d
    have q (x : V) (o : x ∈ O i) (j : x ∉ W) : X i x = 0 := by
      by_cases b : x ∈ D
      · exact d x (mem_sdiff.mpr ⟨b,j⟩)
      exact f X p x o b
    have b (j : V) (u : j ∈ B) (x : V) (r' : x ∈ U i j) (b' : x ∈ W) :
        j ∈ T ∧ x = g j := by
      have h' := (mem_advances.mp r').1
      rcases mem_insert.mp b' with rfl|d'
      · exact (a j u h').elim
      obtain ⟨j',u',rfl⟩ := mem_image.mp d'
      have z' := c _ u' _ u h'
      subst j'
      exact ⟨u',rfl⟩
    have a' : ∀ j ∈ B, j ∉ T → ∀ x ∈ U i j, X i x = 0 :=
      fun j u u' x o => q _ (mem_advances.mp o).2 (fun r' => u' (b _ u _ o r').1)
    have d' (j : V) (u : j ∈ T) : X i (g j) = 0 := by
      have z' := w X p a' j u
      rw [sum_eq_single_of_mem (g j) (m j u) (fun x e' ne =>
        q _ (mem_advances.mp e').2 fun h' => ne (b _ (t u) _ e' h').2)] at z'
      exact z'
    have one (x : V) (o : x ∈ O i) (ne : x ≠ z) : X i x = 0 := by
      by_cases r' : x ∈ W
      · obtain ⟨j,u,rfl⟩ := mem_image.mp ((mem_insert.mp r').resolve_left ne)
        exact d' j u
      exact q _ o r'
    intro x o
    by_cases ne : x = z
    · subst x
      have total := pairCut_site_total (show PairCutLocal G X from p.1.1) i
      rwa [sum_eq_single_of_mem z e one] at total
    exact one x o ne
  have x := card_le_card y
  rw [card_sdiff_of_subset y] at u
  omega

end Conway99.Correspondence
