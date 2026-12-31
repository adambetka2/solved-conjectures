module

public import Conway99.NeighborModeTests

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

def NeighborModeExterior : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj], G.IsSRGWith 99 14 1 2 → ∀ x : V,
    finrank ℚ (squareSpace G) ≤
      643 + finrank ℚ (neighborModePinned G x 3 (G.neighborFinset x))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
  [DecidableRel G.Adj] {S : Finset V} {x y z i : V} {X : Matrix V V ℚ}

local notation "N" => G.neighborFinset
local notation "D" => neighborModePinned G

lemma neighborMode_exterior_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ D x 3 (N x) ↔ X ∈ extendedSquares G ⊓ mixed G ∧
      ∀ i, i = x ∨ G.Adj x i → ∀ j, X j i = 0 := by
  constructor
  · intro p
    refine ⟨p.1.1,fun i t => ?_⟩
    rcases t with rfl|e
    · exact neighborMode_root_entry (neighborMode_root h (by norm_num) (by norm_num) _ p.1)
    exact p.2 _ ((G.mem_neighborFinset _ _).mpr e)
  rintro ⟨q,b⟩
  refine ⟨neighborMode_iff.mpr ⟨q,fun i e j => ?_⟩,fun i m =>
    b i (.inr ((G.mem_neighborFinset _ _).mp m))⟩
  rw [_root_.SimpleGraph.adjMatrix_mul_apply,b i (.inr e),mul_zero]
  exact sum_eq_zero fun j _ => b _ (.inr e) j

lemma neighborMode_last_pair (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ D x 3 S) (n : N x = insert z (insert y S))
    (g : G.Adj y z) (m : y ∉ S) (l : z ∉ S) (i : V) :
    X i z + X i y = 0 := by
  have a := neighborMode_root_sum
    (neighborMode_root h (by norm_num) (by norm_num) _ p.1) i
  have k : z ∉ insert y S := fun u => (mem_insert.mp u).elim g.ne.symm l
  rw [_root_.SimpleGraph.mul_adjMatrix_apply,n,sum_insert k,sum_insert m,
    sum_eq_zero (fun j t => p.2 j t i),add_zero] at a
  exact a

lemma neighborMode_last_support (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ D x 3 S) (e : G.Adj x y) (f : G.Adj x z) (g : G.Adj y z)
    (b : ∀ i, X i z + X i y = 0) (a : ∀ i ∈ N y, X i y = 0) :
    X.col y ∈ siteModes (eigenspaceE G) (outerPoints G {x,y,z}) := by
  have u := neighborMode_column h (.inl rfl) p.1 e
  have v (i : V) (w : G.Adj x i) : X i y = 0 :=
    congrFun (show atNeighbors G x (X.col y) = 0 from u.2)
      ⟨i,(G.mem_neighborFinset _ _).mpr w⟩
  have j (i : V) (w : G.Adj y i) : X i y = 0 := a _ ((G.mem_neighborFinset _ _).mpr w)
  refine ⟨u.1,fun i o => ?_⟩
  change X i y = 0
  by_contra q
  apply o
  rw [outer_mem]
  constructor
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact q (j _ e.symm)
    · exact q (v _ e)
    exact q (v _ f)
  simp only [mem_insert,mem_singleton]
  rintro r (rfl|rfl|w) d
  · exact q (v _ d.symm)
  · exact q (j _ d.symm)
  subst r
  have k : i ≠ y := by rintro rfl; exact q (v _ e)
  have t := Diagonal.two h (Diagonal.mem_across.mpr ⟨k,fun w => q (j _ w.symm)⟩)
  obtain ⟨r,m,l⟩ := Finset.exists_mem_ne (s := Diagonal.common G i y)
    (show 1 < (Diagonal.common G i y).card by omega) z
  obtain ⟨c,w⟩ := Diagonal.mem_common.mp m
  have s : circuit G i r y z := ⟨k,l,c,w.symm,g,d.symm⟩
  apply q
  rw [(neighborMode_extended h p.1.1).2.2.2 s]
  linarith only [b r,j _ w]

lemma neighborMode_last_rank (h : G.IsSRGWith 99 14 1 2)
    (n : N x = insert z (insert y S)) (e : G.Adj x y) (f : G.Adj x z)
    (g : G.Adj y z) (m : y ∉ S) (l : z ∉ S) :
    finrank ℚ ((D x 3 S).map (pairCutColumn y)) ≤ 29 := by
  let W := (D x 3 S).map (pairCutColumn y)
  let B := ((N y).erase x).erase z
  have mx := (G.mem_neighborFinset _ _).mpr e.symm
  have mz := mem_erase.mpr ⟨f.ne.symm,(G.mem_neighborFinset _ _).mpr g⟩
  have c : B.card = 12 := by
    rw [show B = ((N y).erase x).erase z from rfl,card_erase_of_mem mz,
      card_erase_of_mem mx,neighborMode_neighbors h]
  obtain ⟨u,b⟩ := card_pos.mp (show 0 < B.card by omega)
  let F := pairCutPointEval (B.erase u)
  have a : W ⊓ LinearMap.ker F ≤ siteModes (eigenspaceE G) (outerPoints G {x,y,z}) := by
    rintro _ ⟨⟨X,p,rfl⟩,q⟩
    have v := neighborMode_root h (by norm_num) (by norm_num) _ p.1
    have vx : X x y = 0 := by
      rw [(neighborMode_extended h p.1.1).1.apply y x,neighborMode_root_entry v]
    have vz := neighborMode_zero_block h v ((G.mem_neighborFinset _ _).mpr f)
      ((G.mem_neighborFinset _ _).mpr e)
    apply neighborMode_last_support h p e f g (neighborMode_last_pair h p n g m l)
    have t := neighborMode_adjacent_total h p.1.1 y
    rw [← add_sum_erase _ _ mx,← add_sum_erase _ _ mz,vx,vz,zero_add,zero_add] at t
    have k := neighborMode_erase b t (fun i r =>
      congrFun (show F (pairCutColumn y X) = 0 from q) ⟨i,r⟩)
    intro i r
    by_cases w : i = x
    · exact w.symm ▸ vx
    by_cases d : i = z
    · exact d.symm ▸ vz
    exact k _ (mem_erase.mpr ⟨d,mem_erase.mpr ⟨w,r⟩⟩)
  have t : G.IsNClique 3 {x,y,z} :=
    _root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,g⟩
  have s := (Submodule.finrank_mono a).trans_eq (outer_mode_ranks h _ t).2.1
  have r := (W.map F).finrank_le
  rw [finrank_pi,Fintype.card_coe,card_erase_of_mem b,c] at r
  have d := restrict_rank W F
  change finrank ℚ W ≤ 29
  omega

theorem neighborMode_last_axis (h : G.IsSRGWith 99 14 1 2)
    (q : NeighborModeAxes G x S 6) :
    finrank ℚ (D x 3 S) ≤ 29 + finrank ℚ (D x 3 (N x)) := by
  have d : S.card < (N x).card := by rw [q.size,neighborMode_neighbors h]; omega
  obtain ⟨y,m,l⟩ := exists_mem_notMem_of_card_lt_card d
  have e := (G.mem_neighborFinset _ _).mp m
  obtain ⟨z,f,g⟩ := pairCut_mate h e
  have k : z ∉ S := fun w => l (q.mate h w g.symm e)
  have a := neighborMode_axes_add q e f g l k
  have n : N x = insert z (insert y S) :=
    (eq_of_subset_of_card_le a.near (by rw [a.size,neighborMode_neighbors h])).symm
  have b : D x 3 (insert y S) ≤ D x 3 (N x) := by
    intro X p
    have v : X ∈ D x 3 S := ⟨p.1,fun i t => p.2 _ (mem_insert_of_mem t)⟩
    refine ⟨p.1,fun i t j => ?_⟩
    rw [n] at t
    rcases mem_insert.mp t with w|w
    · rw [w]
      have u := neighborMode_last_pair h v n g l k j
      rwa [p.2 y (mem_insert_self _ _) j,add_zero] at u
    exact p.2 i w j
  have r := Submodule.finrank_mono b
  have s := neighborMode_last_rank h n e f g l k
  have c := neighborMode_split (G := G) x 3 S y
  omega

theorem neighborMode_exterior : NeighborModeExterior := by
  intro V _ _ G _ h x
  obtain ⟨S,q⟩ := neighborMode_axes_exist h x (show 6 ≤ 7 by decide)
  have a := (neighborMode_pins h q).1
  have b := neighborMode_last_axis h q
  omega

end Conway99.Correspondence
