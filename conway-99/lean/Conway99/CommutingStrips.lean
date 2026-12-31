module

public import Conway99.CommutingLimit
public import Conway99.DiagonalLiftBinary
public import Conway99.FarVertices

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


variable {R : Type*} [CommRing R] {X Y : Matrix V V R}

structure RootPair (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (X Y : Matrix V V R) : Prop where
  signed : DiagonalLiftSigned G X
  other : DiagonalLiftEqual G Y
  supported : ∀ j ∉ across G x, ∀ i, (X + Y) i j = 0
  centered : ∀ j, ∑ i, (X + Y) i j = 0
  incidence : ∀ a b, G.Adj x a → G.Adj x b →
    (∑ i ∈ G.neighborFinset a, ∑ j ∈ G.neighborFinset b, (X + Y) i j) = 0
  opposite : ∀ p ∈ across G x, ∀ a ∈ tips G x p, X a p = 0

lemma commuting_fourth (h : G.IsSRGWith 99 14 1 2)
    (e : p ∈ across G x) (t : a ∈ tips G x p) :
    ∃ b q, G.Adj x b ∧ circuit G a b p q := by
  obtain ⟨xa,b,m,ab⟩ := mem_tips.mp t
  obtain ⟨xb,pb⟩ := mem_common.mp m
  have n : p ∈ across G a :=
    mem_across.mpr ⟨fun d => (mem_across.mp e).2 (d ▸ xa),fun d => tip_private h e t d.symm⟩
  obtain ⟨q,hq,nq⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b} : Finset V).card < (common G a p).card by rw [card_singleton,two h n]; decide)
  obtain ⟨aq,pq⟩ := mem_common.mp hq
  exact ⟨b,q,xb,(mem_across.mp n).1,Ne.symm (by simpa using nq),ab,pb.symm,pq,aq.symm⟩

lemma commuting_incidence (h : G.IsSRGWith 99 14 1 2) {W : Matrix V V ℚ}
    (m : W ∈ commutingPairs G x) (xa : G.Adj x a) (xb : G.Adj x b) :
    (∑ i ∈ G.neighborFinset a, ∑ j ∈ G.neighborFinset b, W i j) = 0 := by
  have z (i : V) : W i b = 0 := m.2 b (fun t => (mem_across.mp t).2 xb) i
  have r (i : V) : W a i = 0 := ((fixed_data h m.1).1.apply i a).trans
    (m.2 a (fun t => (mem_across.mp t).2 xa) i)
  have f : channelSwap G W a b = 0 := by
    by_cases c : b ∈ across G a
    · obtain ⟨q,hq,nq⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x} : Finset V).card < (common G a b).card by rw [card_singleton,two h c]; decide)
      obtain ⟨aq,bq⟩ := mem_common.mp hq
      have l : circuit G a q b x :=
        ⟨(mem_across.mp c).1,by simpa using nq,aq,bq.symm,xb.symm,xa⟩
      rw [channel_swap_circuit h _ l,(fixed_data h m.1).1.apply q x,m.2 x (by simp)]
      norm_num
    exact channel_swap_close _ c
  have d := congrFun (congrFun (channel_reflection h m.1) a) b
  rw [Matrix.mul_assoc] at d
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,f,
    _root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply,
    z,r,sum_const_zero] at d
  linarith

theorem commuting_integral (h : G.IsSRGWith 99 14 1 2) {w : Matrix V V ℤ}
    (m : diagonalLiftCast w ∈ commutingPairs G x) :
    ∃ X Y : Matrix V V ℤ, RootPair G x X Y ∧ X + Y = w := by
  obtain ⟨⟨U,B⟩,⟨l,r,c,_,_⟩,_⟩ := (pair_recovery h x _).mp m
  have t : -U + B = diagonalLiftCast w := by change diagonalLiftCast w = B - U at c; rw [c]; abel
  have s := (squareSpace G).neg_mem l
  obtain ⟨⟨X,d⟩,⟨Y,f⟩⟩ := diagonalLift_integral h s r.1 ⟨w,t⟩
  change -U = diagonalLiftCast X at d
  change B = diagonalLiftCast Y at f
  rw [d,f] at t
  rw [d] at s
  have o : diagonalLiftCast Y ∈ squareDual G := f ▸ (show B ∈ squareDual G from r.1)
  have k : DiagonalLiftSystem G ∅ (fun _ => (x,x)) ∅ X Y := by
    apply diagonalLift_descend
    refine ⟨diagonalLift_signed_rules s,diagonalLift_equal_rules h o,?_,by simp⟩
    intro _ _
    rw [s.1.diag,((dual_iff h).mp o).2.1,add_zero]
  have sum : X + Y = w := by
    ext i j
    have e := congrFun (congrFun t i) j
    simp only [Matrix.add_apply,diagonalLiftCast,Matrix.of_apply] at e
    rw [Matrix.add_apply]
    exact_mod_cast e
  have z (j : V) (n : j ∉ across G x) (i : V) : (X + Y) i j = 0 := by
    rw [sum]
    simpa [diagonalLiftCast] using m.2 j n i
  refine ⟨X,Y,⟨k.signed,k.other,z,?_,?_,?_⟩,sum⟩
  · intro j
    rw [sum]
    have e := channel_total (fixed_data h m.1).2.2.2.1 j
    simp only [diagonalLiftCast,Matrix.of_apply] at e
    exact_mod_cast e
  · intro a b xa xb
    rw [sum]
    have e := commuting_incidence h m xa xb
    simp only [diagonalLiftCast,Matrix.of_apply] at e
    exact_mod_cast e
  intro p hp a ha
  obtain ⟨b,q,xb,l⟩ := commuting_fourth h hp ha
  have u := z a (fun n => (mem_across.mp n).2 (mem_tips.mp ha).1) p
  have v := z b (fun n => (mem_across.mp n).2 xb) q
  rw [Matrix.add_apply,k.signed.symm p a,k.other.symm p a,k.signed.square l,k.other.square l] at u
  rw [Matrix.add_apply,k.signed.symm q b,k.other.symm q b] at v
  rw [k.signed.square l]
  omega


lemma RootPair.map {T : Type*} [CommRing T] (f : R →+* T) (m : RootPair G x X Y) :
    RootPair G x (X.map f) (Y.map f) := by
  refine ⟨m.signed.map f,m.other.map f,?_,?_,?_,?_⟩
  · intro j n i
    simpa only [Matrix.add_apply,Matrix.map_apply,map_add,map_zero] using congrArg f (m.supported j n i)
  · intro j
    simpa only [Matrix.add_apply,Matrix.map_apply,map_add,map_sum,map_zero] using congrArg f (m.centered j)
  · intro a b xa xb
    simpa only [Matrix.add_apply,Matrix.map_apply,map_add,map_sum,map_zero] using
      congrArg f (m.incidence a b xa xb)
  intro p hp a ha
  simp [m.opposite p hp a ha]

lemma RootPair.add {U B : Matrix V V R} (m : RootPair G x X Y) (n : RootPair G x U B) :
    RootPair G x (X+U) (Y+B) := by
  refine ⟨m.signed.add n.signed,m.other.add n.other,?_,?_,?_,?_⟩
  · intro j h i
    rw [add_add_add_comm,Matrix.add_apply,m.supported j h,n.supported j h,add_zero]
  · intro j
    rw [add_add_add_comm]
    simp only [Matrix.add_apply (X+Y) (U+B),sum_add_distrib,m.centered,n.centered,add_zero]
  · intro a b xa xb
    rw [add_add_add_comm]
    simp only [Matrix.add_apply (X+Y) (U+B),sum_add_distrib,m.incidence a b xa xb,
      n.incidence a b xa xb,add_zero]
  intro p hp a ha
  rw [Matrix.add_apply,m.opposite p hp a ha,n.opposite p hp a ha,add_zero]

end Conway99.Correspondence
