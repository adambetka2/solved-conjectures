module

public import Conway99.ColumnClasses

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Diagonal Module

def pairSites (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  across G x ∩ across G y

def secondColumn (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Matrix V V ℚ →ₗ[ℚ] (↥(pairSites G x y) → ℚ) where
  toFun Y i := Y i y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zeroPair (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  zeroColumn G x ⊓ LinearMap.ker (secondColumn G x y)

def pairClasses (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  (zeroPair G x y).map (rotations G).mkQ

def pairMoves (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  (zeroColumn G x ⊓ rotations G).map (secondColumn G x y)

def PairGeneration : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∃ x y, G.Adj x y ∧ zeroPair G x y ≤ rotations G

lemma twelve_side (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (b : G.Adj x z) (d : G.Adj y z) : (exterior G y x z).card = 12 := by
  have m : x ∈ G.neighborFinset y := by simpa using e.symm
  have n : z ∈ (G.neighborFinset y).erase x := mem_erase.mpr ⟨b.ne.symm,by simpa using d⟩
  rw [exterior,card_erase_of_mem n,card_erase_of_mem m,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]

lemma side_apart (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (b : G.Adj x z) (d : G.Adj y z) (m : i ∈ exterior G y x z) : i ∈ across G x := by
  simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at m
  exact mem_across.mpr ⟨m.2.1.symm,fun a => m.1 (unique h e a m.2.2 b d)⟩

lemma pair_card (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    (pairSites G x y).card = 72 := by
  obtain ⟨z,b,d⟩ := triangle h e
  have q : pairSites G x y = across G x \ exterior G y x z := by
    ext i
    rw [pairSites,mem_inter,mem_sdiff]
    refine and_congr_right fun m => ?_
    have t := mem_across.mp m
    have l : i ≠ y := by rintro rfl; exact t.2 e
    have r : i ≠ z := by rintro rfl; exact t.2 b
    simp [exterior,l.symm,r,t.1.symm]
  rw [q,card_sdiff_of_subset (fun _ m => side_apart h e b d m),
    count_across h,twelve_side h e b d]

lemma second_off (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ zeroColumn G x)
    (e : G.Adj x y) (m : i ∉ pairSites G x y) : Y i y = 0 := by
  have s : Opposed G Y := p.1.1
  by_cases a : x = i
  · rw [← a,s.edge e]
  by_cases b : y = i
  · rw [← b,s.diag]
  by_cases r : G.Adj x i
  · exact column_block h p r e
  by_cases t : G.Adj y i
  · exact s.edge t.symm
  exact False.elim (m (mem_inter.mpr ⟨mem_across.mpr ⟨a,r⟩,mem_across.mpr ⟨b,t⟩⟩))

lemma zero_pair_iff (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    zeroPair G x y = zeroColumn G x ⊓ zeroColumn G y := by
  apply le_antisymm
  · rintro Y ⟨p,q⟩
    refine ⟨p,p.1,LinearMap.mem_ker.mpr ?_⟩
    have r : secondColumn G x y Y = 0 := q
    funext i
    by_cases v : i.val ∈ pairSites G x y
    · exact congrFun r ⟨_,v⟩
    exact second_off h p e v
  rintro Y ⟨p,q⟩
  exact ⟨p,LinearMap.mem_ker.mpr (funext fun i => column_vanish q i)⟩

lemma second_column_rank (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ ((zeroColumn G x).map (secondColumn G x y)) ≤ 71 := by
  have w : (zeroColumn G x).map (secondColumn G x y) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun k => ?_
    have a : (fun _ => (1 : ℚ)) ∈ (zeroColumn G x).map (secondColumn G x y) := by
      rw [k]
      trivial
    obtain ⟨Y,p,t⟩ := a
    have z := congrArg (fun M => M x y) (left_zero h p.1.2)
    simp only [Matrix.mul_apply,onesMatrix,Matrix.of_apply,one_mul,Matrix.zero_apply] at z
    have d : ∑ i, secondColumn G x y Y i = 0 := by
      change ∑ i : ↥(pairSites G x y), Y i y = 0
      rw [sum_coe_sort (pairSites G x y) (fun i => Y i y),← z]
      exact sum_subset (subset_univ _) fun _ _ n => second_off h p e n
    rw [t,sum_const,card_univ,Fintype.card_coe,pair_card h e] at d
    norm_num at d
  have t := Submodule.finrank_lt_finrank_of_lt w
  rw [finrank_top,finrank_pi,Fintype.card_coe,pair_card h e] at t
  omega

end Conway99.Correspondence
