module

public import Conway99.CommutingShortening

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


variable {W : Matrix V V ℚ}
local notation "A" => G.adjMatrix ℚ
local notation "Z" => channelSwap G W
local notation "O" => across G x
local notation "N" => G.neighborFinset

def swapColumn (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (p : V) :=
  (channelColumn p).comp (channelSwap G)

lemma commuting_mirror (h : G.IsSRGWith 99 14 1 2) (c : W ∈ commutingPairs G x)
    (n : j ∉ O) (p : V) : 2 * (A * Z) j p + Z j p = 0 := by
  obtain ⟨_,_,_,_,u⟩ := fixed_data h c.1
  obtain ⟨_,_,_,v,_⟩ := fixed_data h (fixed_swap h c.1)
  have t := channel_fixed h c.1
  have q : channelTurn G Z = W := by rw [t.2.1,t.1]
  have r := channel_turn_right h (fixed_data h (fixed_swap h c.1)).2.2.2.2
  rw [q,channel_root_right u,channel_root_left v] at r
  have s (i : V) : W j i = 0 := ((fixed_data h c.1).1.apply i j).trans (c.2 j n i)
  have w := congrFun (congrFun r j) p
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    _root_.SimpleGraph.mul_adjMatrix_apply,s,sum_const_zero] at w
  linarith

lemma commuting_mirror_zero (h : G.IsSRGWith 99 14 1 2) (c : W ∈ commutingPairs G x)
    (d : circuit G i a p b) (n : a ∉ O) : Z i p = 0 := by
  rw [channel_swap_circuit h _ d,(fixed_data h c.1).1.apply b a,c.2 a n]
  norm_num

lemma commuting_mirror_tip (h : G.IsSRGWith 99 14 1 2) (c : W ∈ commutingPairs G x)
    (m : p ∈ O) (t : a ∈ tips G x p) : Z a p = 0 := by
  obtain ⟨b,q,xb,d⟩ := commuting_fourth h m t
  exact commuting_mirror_zero h c d (fun n => (mem_across.mp n).2 xb)

lemma commuting_mirror_root (h : G.IsSRGWith 99 14 1 2) (c : W ∈ commutingPairs G x)
    (m : p ∈ O) : Z x p = 0 := by
  obtain ⟨a,b,d⟩ := circuit_of_across h m
  exact commuting_mirror_zero h c d (fun n => (mem_across.mp n).2 d.2.2.1)

lemma commuting_mirror_far (h : G.IsSRGWith 99 14 1 2) (c : W ∈ commutingPairs G x)
    (m : i ∈ O) (t : Z i p ≠ 0) : i ∈ far G x p := by
  have r : p ∈ across G i := by_contra fun n => t (channel_swap_close W n)
  refine mem_far.mpr ⟨m,Diagonal.reverse r,fun a k e => ?_⟩
  obtain ⟨b,d,s⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset V).card < (common G i p).card by rw [card_singleton,two h r]; decide)
  obtain ⟨ib,pb⟩ := mem_common.mp d
  exact t (commuting_mirror_zero h c
    ⟨(mem_across.mp r).1,Ne.symm (by simpa using s),e,(mem_common.mp k).2.symm,pb,ib.symm⟩
    (fun u => (mem_across.mp u).2 (mem_common.mp k).1))

theorem commuting_mirror_rank (h : G.IsSRGWith 99 14 1 2) (m : p ∈ O) :
    finrank ℚ ((commutingPairs G x).map (swapColumn G p)) ≤ 48 := by
  obtain ⟨a,b,e,f⟩ := card_eq_two.mp (tips_card h m)
  have t : a ∈ tips G x p := by rw [f]; simp
  have u : b ∈ tips G x p := by rw [f]; simp
  let S := siteRemainder G x p p
  let E := boundaryTurnWeight S
  let L := (siteSums G a b).comp E
  have z := L.finrank_range_add_finrank_ker
  have g : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr (commuting_sum_rank h m m t u e)
  rw [g,finrank_top,finrank_prod,finrank_prod,finrank_self,finrank_pi,Fintype.card_coe,
    show S.card = 51 by rw [show S = far G x p from commuting_site_self _ _ _,far_size h m]] at z
  refine le_trans (b := finrank 𝔽 ((LinearMap.ker L).map E)) ?_
    ((Submodule.finrank_map_le E (LinearMap.ker L)).trans (by omega))
  refine reduction_dimension 2 _ _ ?_
  rintro y ⟨W,c,d⟩
  have r (i : V) : channelSwap G W i p = (y i : ℚ) := congrFun d i
  have s (j : V) (n : j ∉ O) :
      2 * (∑ i ∈ N j, y i) + y j = 0 := by
    have q := commuting_mirror h c n p
    simp only [_root_.SimpleGraph.adjMatrix_mul_apply,r] at q
    exact_mod_cast q
  have w (j : V) (l : j ∈ tips G x p) : (∑ i ∈ N j, (y i : 𝔽)) = 0 := by
    have q := s j (fun n => (mem_across.mp n).2 (mem_tips.mp l).1)
    have v : y j = 0 := by exact_mod_cast (r j).symm.trans (commuting_mirror_tip h c m l)
    have o : ∑ i ∈ N j, y i = 0 := by omega
    rw [← Int.cast_sum,o,Int.cast_zero]
  have v : ∑ i, y i = 0 := by
    have q := channel_total (fixed_data h (fixed_swap h c.1)).2.2.2.1 p
    simp only [r] at q
    exact_mod_cast q
  let Y : ↥S → 𝔽 := fun i => y i.val
  have b₁ : E Y = fun i => (y i : 𝔽) := by
    funext j
    change (if n : j ∈ S then (y j : 𝔽) else 0) = (y j : 𝔽)
    split
    · rfl
    rename_i n
    by_cases o : j ∈ O
    · have l : channelSwap G W j p = 0 := by_contra fun k =>
        n (by rw [show S = far G x p from commuting_site_self _ _ _]; exact commuting_mirror_far h c o k)
      have i : y j = 0 := by exact_mod_cast (r j).symm.trans l
      rw [i,Int.cast_zero]
    have i := congrArg (Int.cast : ℤ → 𝔽) (s j o)
    simpa [show (2 : 𝔽) = 0 by decide] using i.symm
  refine ⟨Y,LinearMap.mem_ker.mpr ?_,b₁⟩
  rw [show L = (siteSums G a b).comp E from rfl,LinearMap.comp_apply,b₁]
  exact Prod.ext (by change ∑ i, (y i : 𝔽) = 0; rw [← Int.cast_sum,v,Int.cast_zero])
    (Prod.ext (w a t) (w b u))

end Conway99.Correspondence
