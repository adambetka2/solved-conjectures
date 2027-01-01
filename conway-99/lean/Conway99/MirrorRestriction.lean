module

public import Conway99.MirrorColumns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


open Conway99.Ternary.Star (common_bound)

local notation "N" => G.neighborFinset

variable {B : Finset V}

lemma mirror_spare (h : G.IsSRGWith 99 14 1 2) (d : B.card ≤ 6) :
    ∃ r : V, ∀ j ∈ B, j ≠ r ∧ ¬G.Adj j r := by
  let U := B.biUnion fun i => insert i (N i)
  have f : U.card < (univ : Finset V).card := by
    rw [card_univ,h.card]
    refine lt_of_le_of_lt (card_biUnion_le.trans
      (sum_le_card_nsmul B _ 15 (fun i _ => ?_))) ?_
    · have t := card_insert_le i (N i)
      rwa [G.card_neighborFinset_eq_degree,h.regular] at t
    rw [smul_eq_mul]
    omega
  obtain ⟨r,_,t⟩ := exists_mem_notMem_of_card_lt_card f
  simp only [U,mem_biUnion,mem_insert,_root_.SimpleGraph.mem_neighborFinset,
    not_exists,not_and,not_or] at t
  exact ⟨r,fun j n => ⟨Ne.symm (t j n).1,(t j n).2⟩⟩

lemma mirror_private (h : G.IsSRGWith 99 14 1 2) (d : B.card ≤ 6) (m : i ∈ B) :
    ∃ r : V, G.Adj i r ∧ ∀ j ∈ B.erase i, j ≠ r ∧ ¬G.Adj j r := by
  let U := fun j => insert j (N j) ∩ N i
  have t (j : V) (n : j ∈ B.erase i) : (U j).card ≤ 2 := by
    by_cases e : G.Adj i j
    · have a : U j ⊆ insert j (common G j i) := by
        intro v k
        obtain ⟨p,q⟩ := mem_inter.mp k
        rcases mem_insert.mp p with r|r
        · exact mem_insert.mpr (Or.inl r)
        exact mem_insert_of_mem (mem_common.mpr ⟨(G.mem_neighborFinset _ _).mp r,
          (G.mem_neighborFinset _ _).mp q⟩)
      have r := (card_le_card a).trans (card_insert_le _ _)
      rwa [Diagonal.one h e.symm] at r
    refine le_trans (b := (common G j i).card) (card_le_card ?_) (common_bound h (mem_erase.mp n).1)
    intro v k
    obtain ⟨p,q⟩ := mem_inter.mp k
    rcases mem_insert.mp p with r|r
    · subst v; exact (e ((G.mem_neighborFinset _ _).mp q)).elim
    exact mem_common.mpr ⟨(G.mem_neighborFinset _ _).mp r,(G.mem_neighborFinset _ _).mp q⟩
  have f : ((B.erase i).biUnion U).card < (N i).card := by
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 t)) ?_
    rw [G.card_neighborFinset_eq_degree,h.regular,card_erase_of_mem m,smul_eq_mul]
    omega
  obtain ⟨r,a,b⟩ := exists_mem_notMem_of_card_lt_card f
  refine ⟨r,(G.mem_neighborFinset _ _).mp a,fun j n => ?_⟩
  have g : r ∉ insert j (N j) := fun c => b (mem_biUnion.mpr ⟨j,n,mem_inter.mpr ⟨c,a⟩⟩)
  simp only [mem_insert,_root_.SimpleGraph.mem_neighborFinset,not_or] at g
  exact ⟨Ne.symm g.1,g.2⟩

def mirrorRestriction (B : Finset V) : (V → ℚ) →ₗ[ℚ] (↥B → ℚ) :=
  LinearMap.funLeft ℚ ℚ Subtype.val

theorem mirror_free (h : G.IsSRGWith 99 14 1 2) (d : B.card ≤ 6) :
    (eigenspaceF G).map (mirrorRestriction B) = ⊤ := by
  obtain ⟨r,t⟩ := mirror_spare h d
  have a (v : V) : (projF G).col v ∈ eigenspaceF G := by
    rw [← range_projF_eq_eigenspaceF h]
    exact ⟨Pi.single v 1,mulVec_single_one _ _⟩
  have b (i : ↥B) : Pi.single i (1 : ℚ) ∈ (eigenspaceF G).map (mirrorRestriction B) := by
    obtain ⟨v,e,q⟩ := mirror_private h d i.property
    refine ⟨(7 : ℚ) • ((projF G).col r - (projF G).col v),
      Submodule.smul_mem _ _ (Submodule.sub_mem _ (a r) (a v)),?_⟩
    funext j
    obtain ⟨n,k⟩ := t j j.property
    change 7 * (projF G j r - projF G j v) = (Pi.single i (1 : ℚ) : ↥B → ℚ) j
    by_cases z : j = i
    · subst j
      norm_num [projF,Matrix.one_apply,_root_.SimpleGraph.adjMatrix_apply,n,k,e,e.ne,onesMatrix]
    obtain ⟨u,w⟩ := q j (mem_erase.mpr ⟨fun g => z (Subtype.ext g),j.property⟩)
    simp [projF,_root_.SimpleGraph.adjMatrix_apply,n,k,u,w,z,onesMatrix]
  refine top_unique ?_
  intro f _
  have g : ∑ i : ↥B, f i • Pi.single i (1 : ℚ) = f := by
    funext j
    simp [Pi.single_apply]
  exact g ▸ Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (f i) (b i))


def mirrorZeros (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x q : V) :=
  insert q (insert x (common G x q ∪ tips G x q))

lemma mirror_card (h : G.IsSRGWith 99 14 1 2) (m : q ∈ across G x) :
    (mirrorZeros G x q).card = 6 := by
  have t (j : V) (w : j ∈ common G x q ∪ tips G x q) : G.Adj x j :=
    (mem_union.mp w).elim (fun k => (mem_common.mp k).1) (fun k => (mem_tips.mp k).1)
  have f : q ∉ insert x (common G x q ∪ tips G x q) := fun s =>
    (mem_insert.mp s).elim (fun k => (mem_across.mp m).1 k.symm)
      (fun k => (mem_across.mp m).2 (t q k))
  have g : x ∉ common G x q ∪ tips G x q := fun s => (t x s).ne rfl
  rw [mirrorZeros,card_insert_of_notMem f,card_insert_of_notMem g,
    card_union_of_disjoint (common_tips h m),two h m,tips_card h m]

variable {W : Matrix V V ℚ}
local notation "A" => G.adjMatrix ℚ
local notation "Z" => channelSwap G W

def mirrorProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (q : V) :=
  (projF G).mulVecLin.comp (swapColumn G q)

lemma mirror_project (h : G.IsSRGWith 99 14 1 2) (c : W ∈ commutingPairs G x) (q i : V) :
    mirrorProjection G q W i = (3 * Z i q - (A * Z) i q) / 7 := by
  change (projF G * Z) i q = _
  rw [projF,Matrix.smul_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.smul_mul,(fixed_data h (fixed_swap h c.1)).2.2.2.1,smul_zero,add_zero]
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  ring

lemma mirror_zero (h : G.IsSRGWith 99 14 1 2) (m : q ∈ across G x)
    (c : W ∈ commutingPairs G x) (w : i ∈ mirrorZeros G x q) :
    mirrorProjection G q W i = 0 := by
  rw [mirror_project h c]
  obtain ⟨_,d,e,_⟩ := fixed_data h (fixed_swap h c.1)
  rcases mem_insert.mp w with l|l
  · subst i
    have r : (A * Z) q q = 0 := by
      rw [_root_.SimpleGraph.adjMatrix_mul_apply]
      exact sum_eq_zero fun j k => e ((G.mem_neighborFinset _ _).mp k).symm
    rw [d,r]; norm_num
  have t : i ∉ across G x ∧ Z i q = 0 := by
    rcases mem_insert.mp l with a|a
    · subst i; exact ⟨by simp,commuting_mirror_root h c m⟩
    rcases mem_union.mp a with r|r
    · exact ⟨fun n => (mem_across.mp n).2 (mem_common.mp r).1,e (mem_common.mp r).2.symm⟩
    exact ⟨fun n => (mem_across.mp n).2 (mem_tips.mp r).1,commuting_mirror_tip h c m r⟩
  have r := commuting_mirror h c t.1 q
  linarith [t.2]

theorem mirror_rank (h : G.IsSRGWith 99 14 1 2) (m : q ∈ across G x) :
    finrank ℚ ((commutingPairs G x).map (mirrorProjection G q)) ≤ 38 := by
  let L := mirrorRestriction (mirrorZeros G x q)
  have a : (commutingPairs G x).map (mirrorProjection G q) ≤ eigenspaceF G ⊓ LinearMap.ker L := by
    rintro _ ⟨W,c,rfl⟩
    rw [← range_projF_eq_eigenspaceF h]
    exact ⟨⟨_,rfl⟩,LinearMap.mem_ker.mpr (funext fun i => mirror_zero h m c i.property)⟩
  have t := image_dimension (eigenspaceF G) L
  have r : (eigenspaceF G).map L = ⊤ := mirror_free h (mirror_card h m).le
  rw [r,finrank_top,finrank_pi,Fintype.card_coe,mirror_card h m,finrank_eigenspaceF h] at t
  exact (Submodule.finrank_mono a).trans (by omega)

end Conway99.Correspondence
