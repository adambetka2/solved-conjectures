module

public import Conway99.RayCounts

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary.Star

open Finset Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z a b u v w : V} {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W]

variable (F : Star G x W)


omit [Fintype W] in
lemma by_direction (S : Finset V) (closed : ∀ y ∈ S, F.dir y ⊆ S) :
    S.card = ∑ D ∈ S.image F.dir, D.card := by
  have p : (↑(S.image F.dir) : Set (Finset V)).PairwiseDisjoint id := by
    intro D m E n q
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    obtain ⟨w,_,rfl⟩ := mem_image.mp n
    exact F.disjoint q
  have b : (S.image F.dir).biUnion id = S := by
    ext y
    constructor
    · intro h
      obtain ⟨D,m,r⟩ := mem_biUnion.mp h
      obtain ⟨z,n,rfl⟩ := mem_image.mp m
      exact closed z n r
    · intro r
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem F.dir r,F.self_dir y⟩
  exact (congrArg card b).symm.trans (card_biUnion p)

omit [Fintype W] in
lemma active_even : 2 ∣ F.active.card := by
  rw [F.by_direction F.active (fun _ m => F.dir_sub m)]
  refine dvd_sum fun D h => ?_
  obtain ⟨z,n,rfl⟩ := mem_image.mp h
  exact ⟨_,F.size_dir n⟩

lemma four_dvd (large : 4 ≤ Module.finrank (ZMod 3) W) (t : W) :
    4 ∣ (univ.filter fun y => F.ev y t ≠ 0).card := by
  let S := univ.filter fun y => F.ev y t ≠ 0
  have s (y : V) (h : y ∈ S) : y ∈ F.active := F.mem_active.mpr
    (fun q => (mem_filter.mp h).2 (DFunLike.congr_fun q t))
  have b (y : V) (h : y ∈ S) : F.dir y ⊆ S := by
    intro z k
    exact mem_filter.mpr ⟨mem_univ _, fun e => (mem_filter.mp h).2
      (F.dir_zero t e y (F.dir_eq.mpr (F.dir_eq.mp k).symm))⟩
  rw [F.by_direction S b]
  refine dvd_sum fun D h => ?_
  obtain ⟨z,n,rfl⟩ := mem_image.mp h
  rw [F.all_four large (s z n)]

include F in
theorem dimension : Module.finrank (ZMod 3) W ≤ 3 := by
  classical
  by_contra! h
  have g : 4 ≤ Module.finrank (ZMod 3) W := h
  have w (t : W) (m : t ≠ 0) : 2 * 30 ≤ (univ.filter fun y => F.ev y t ≠ 0).card := by
    have := F.four_dvd g t
    have := F.weights m
    omega
  have z := F.plotkin 30 w F.active ⊤ (fun t _ y n =>
    F.mem_active.mpr fun e => n (DFunLike.congr_fun e t))
  have b : 81 ≤ Fintype.card (⊤ : Submodule (ZMod 3) W) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, finrank_top]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) g
  have := Nat.mul_le_mul_left (Fintype.card (⊤ : Submodule (ZMod 3) W)) F.active_max
  omega

end Conway99.Ternary.Star
