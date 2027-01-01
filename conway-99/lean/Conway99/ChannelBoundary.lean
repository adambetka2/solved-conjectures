module

public import Conway99.ChannelSpace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal Module

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def channelBoundary (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  ((across G x) ×ˢ G.neighborFinset x).filter fun e => ¬ G.Adj e.1 e.2

def boundaryIncidence (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Matrix ↥(channelBoundary G x) V ℚ :=
  Matrix.of fun e i => (if e.val.1 = i then 1 else 0) - (if e.val.2 = i then 1 else 0)

def boundaryRead (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Matrix V V ℚ →ₗ[ℚ] (↥(channelBoundary G x) → ℚ) where
  toFun X e := X e.val.1 e.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def BoundaryBudget : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ x : V,
    finrank ℚ (LinearMap.ker (boundaryIncidence G x)ᵀ.mulVecLin) = 911

lemma boundary_count (h : G.IsSRGWith 99 14 1 2) (x : V) :
    (channelBoundary G x).card = 1008 := by
  have d : (G.neighborFinset x).card = 14 := by rw [G.card_neighborFinset_eq_degree,h.regular x]
  calc
    _ = ∑ _e ∈ channelBoundary G x, 1 := by simp
    _ = ∑ _p ∈ across G x, 12 := by
      rw [channelBoundary,sum_filter,sum_product]
      refine sum_congr rfl fun p hp => ?_
      rw [← sum_filter]
      have a : (G.neighborFinset x).filter (fun j => ¬G.Adj p j) =
          G.neighborFinset x \ G.neighborFinset p := by ext; simp
      simp only [sum_const,smul_eq_mul,mul_one,a]
      have b := card_sdiff_add_card_inter (G.neighborFinset x) (G.neighborFinset p)
      rw [← common,two h hp,d] at b
      omega
    _ = _ := by simp [count_across h]

lemma boundary_constant (h : G.IsSRGWith 99 14 1 2) (x : V)
    (f : LinearMap.ker (boundaryIncidence G x).mulVecLin) {p : V} (hp : p ∈ across G x)
    (i : V) (n : x ≠ i) : f.val i = f.val p := by
  have d (j : V) : (G.neighborFinset j).card = 14 := by rw [G.card_neighborFinset_eq_degree,h.regular j]
  have eq (a b : V) (ha : a ∈ across G x) (hb : b ∈ G.neighborFinset x)
      (e : ¬G.Adj a b) : f.val a = f.val b := by
    let j : ↥(channelBoundary G x) := ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,e⟩⟩
    have t := congrFun (LinearMap.mem_ker.mp f.property) j
    simpa [mulVec, dotProduct, boundaryIncidence,j,sub_mul,sum_sub_distrib,sub_eq_zero] using t
  have sites (a : V) (ha : a ∈ across G x) : f.val a = f.val p := by
    have t := card_union_le (common G x a) (common G x p)
    rw [two h ha,two h hp] at t
    obtain ⟨b,hb,u⟩ := exists_mem_notMem_of_card_lt_card
      (t.trans_lt (by rw [d]; decide : 2 + 2 < (G.neighborFinset x).card))
    have xb := (G.mem_neighborFinset _ _).mp hb
    exact (eq a b ha hb fun e => u (mem_union_left _ (mem_common.mpr ⟨xb,e⟩))).trans
      (eq p b hp hb fun e => u (mem_union_right _ (mem_common.mpr ⟨xb,e⟩))).symm
  by_cases e : G.Adj x i
  · obtain ⟨a,ha,u⟩ := exists_mem_notMem_of_card_lt_card
      (show (G.neighborFinset i).card < (across G x).card by rw [d,count_across h]; decide)
    exact (eq a i ha ((G.mem_neighborFinset _ _).mpr e) fun b => u ((G.mem_neighborFinset _ _).mpr b.symm)).symm.trans
      (sites a ha)
  exact sites i (mem_across.mpr ⟨n,e⟩)

theorem boundary_budget : BoundaryBudget := by
  intro V _ _ G _ h x
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (across G x).card by rw [count_across h]; decide)
  let M := boundaryIncidence G x
  let L : LinearMap.ker M.mulVecLin →ₗ[ℚ] ℚ × ℚ :=
    { toFun := fun f => (f.val x,f.val p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective L := by
    intro f g t
    apply Subtype.ext
    funext i
    by_cases n : x = i
    · subst i; exact congrArg Prod.fst t
    rw [boundary_constant h x f hp i n,boundary_constant h x g hp i n]
    exact congrArg Prod.snd t
  have sur : Function.Surjective L := by
    rintro ⟨a,b⟩
    let f : V → ℚ := fun i => if x = i then a else b
    have z : f ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker]
      funext e
      obtain ⟨s,_⟩ := mem_filter.mp e.property
      obtain ⟨u,v⟩ := mem_product.mp s
      simp [M,mulVec,dotProduct,boundaryIncidence,sub_mul,sum_sub_distrib]
      simp [f,
        (mem_across.mp u).1,((G.mem_neighborFinset _ _).mp v).ne]
    exact ⟨⟨f,z⟩,Prod.ext (ite_eq_left rfl) (ite_eq_right (mem_across.mp hp).1)⟩
  have k := (LinearEquiv.ofBijective L ⟨inj,sur⟩).finrank_eq
  rw [finrank_prod,finrank_self] at k
  have a := M.mulVecLin.finrank_range_add_finrank_ker
  have b := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,k,finrank_pi,h.card] at a
  rw [finrank_range_mulVecLin,rank_transpose,finrank_pi,Fintype.card_coe,boundary_count h] at b
  change finrank ℚ (LinearMap.ker Mᵀ.mulVecLin) = 911
  omega

lemma boundary_margins {x : V} {X : Matrix V V ℚ}
    (e : ∀ ⦃i j⦄, G.Adj i j → X i j = 0)
    (r : ∀ i, ∑ j ∈ G.neighborFinset x, X i j = 0)
    (c : ∀ j ∈ G.neighborFinset x, ∑ i ∈ across G x, X i j = 0) :
    boundaryRead G x X ∈ LinearMap.ker (boundaryIncidence G x)ᵀ.mulVecLin := by
  rw [LinearMap.mem_ker]
  funext k
  let f : V × V → ℚ := fun a =>
    ((if a.1 = k then 1 else 0) - (if a.2 = k then 1 else 0)) * X a.1 a.2
  change (∑ a : ↥(channelBoundary G x), f a.val) = 0
  rw [← sum_subtype (channelBoundary G x) (fun _ => Iff.rfl) f,channelBoundary,
    sum_filter_of_ne]
  · rw [sum_product]
    simp only [f,sub_mul,sum_sub_distrib]
    apply sub_eq_zero.mpr
    trans (0 : ℚ)
    · refine sum_eq_zero fun i _ => ?_
      by_cases t : i = k <;> simp [t,r]
    rw [sum_comm]
    symm
    refine sum_eq_zero fun j hj => ?_
    by_cases t : j = k <;> simp [t]
    subst k
    exact c j hj
  · intro a _ n b
    exact n (by simp [f,e b])

end Conway99.Correspondence
