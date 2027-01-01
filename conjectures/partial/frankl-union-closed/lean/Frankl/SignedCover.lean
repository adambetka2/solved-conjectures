module

public import Frankl.MarkerCover
public import Frankl.Frame

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}


variable {β : Type u} [DecidableEq β] {H K S W : Finset (Finset β)}

theorem EqualPair.product (h : EqualPair F G) (h' : EqualPair H K) :
    EqualPair (tensor F H) (tensor G K) := by
  refine ⟨Phase.tensor_holds h.left h'.left, Phase.tensor_holds h.right h'.right,
    tensor_closed h.first h'.first, tensor_closed h.second h'.second, ?_, ?_⟩
  · rw [tensor_card, tensor_card, h.size, h'.size]
  intro x hx
  have he := mem_union.mp (union_subset_union (tensor_ground F H) (tensor_ground G K) hx)
  cases x with
  | inl i =>
    have hi := mem_union.mpr (he.imp inl_mem_disjSum.mp inl_mem_disjSum.mp)
    rw [tensor_left,tensor_left,tensor_card,← h'.size,← Nat.add_mul,h.equal i hi]
  | inr i =>
    have hi := mem_union.mpr (he.imp inr_mem_disjSum.mp inr_mem_disjSum.mp)
    rw [tensor_right,tensor_right,tensor_card,← h.size,← Nat.mul_add,h'.equal i hi]

def SignedCover (F G : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ e : ↥F ↪ (↥(F ⊻ G) × Fin k), ∀ A : ↥F,
    A.val ⊆ (e A).1.val ∨ (ground F ∪ ground G) \ A.val ⊆ (e A).1.val

def Limits (F G U V : Finset (Finset α)) : Prop :=
  ∀ A ∈ U, ∀ X ∈ F ⊻ G, (A ⊆ X ∨ ground F \ A ⊆ X) → X ∈ V

theorem Limits.capacity (hv : Limits F G U V) (hu : U ⊆ F) (h : SignedCover F G k) :
    U.card ≤ V.card * k := by
  obtain ⟨e, he⟩ := h
  let f : ↥U → ↥F := fun a => ⟨a.val, hu a.property⟩
  have hh (a : ↥U) : (e (f a)).1.val ∈ V := by
    refine hv a.val a.property _ (e (f a)).1.property ((he (f a)).imp id ?_)
    exact fun ht => (sdiff_subset_sdiff subset_union_left (Subset.refl _)).trans ht
  let g : ↥U → ↥V × Fin k := fun a => (⟨(e (f a)).1.val, hh a⟩, (e (f a)).2)
  have hi : Function.Injective g := by
    intro a b hab
    have hh : e (f a) = e (f b) := Prod.ext
      (Subtype.ext (congrArg (fun z => z.1.val) hab)) (congrArg (fun z : ↥V × Fin k => z.2) hab)
    exact Subtype.ext (congrArg (fun y : ↥F => y.val) (e.injective hh))
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective g hi

theorem Limits.power (hv : Limits F G U V) (n : ℕ) :
    Limits (copies F n) (copies G n) (copies U n) (copies V n) := by
  intro A ha X hx h
  obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
  obtain ⟨b, hb, rfl⟩ := mem_image.mp (Phase.power_sups F G n hx)
  refine mem_image.mpr ⟨b, Fintype.mem_piFinset.mpr fun i => hv _
    (Fintype.mem_piFinset.mp ha' i) _ (Fintype.mem_piFinset.mp hb i) ?_, rfl⟩
  rw [copies_ground] at h
  exact h.imp (fun hs x hx => mem_flatten.mp (hs (mem_flatten.mpr hx)))
    (fun hs x hx => mem_flatten.mp (hs (mem_sdiff.mpr
      ⟨mem_product.mpr ⟨mem_univ i,(mem_sdiff.mp hx).1⟩,
       fun he => (mem_sdiff.mp hx).2 (mem_flatten.mp he)⟩)))

theorem Limits.obstruction (hv : Limits F G U V) (hu : U ⊆ F) (hg : V.card < U.card)
    (hp : EqualPair F G) (k : ℕ) :
    ∃ n : ℕ, EqualPair (copies F (n+1)) (copies G (n+1)) ∧
      ¬ SignedCover (copies F (n+1)) (copies G (n+1)) k := by
  obtain ⟨n, hn⟩ := label_gap hg k
  exact ⟨n, hp.power n, fun h => hn.not_ge ((hv.power _).capacity (copies_subset hu _) h)⟩

end Frankl
