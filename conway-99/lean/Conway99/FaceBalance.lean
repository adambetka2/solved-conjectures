module

public import Conway99.FaceComplex
public import Conway99.BoundaryTurnTriangles
public import Conway99.BinaryRemainder

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix 𝔽
local notation "C₂" => (evenSpace G ⊓ LinearMap.ker (bracket G))

def faceRowMap (V : Type*) [Fintype V] : Matrix V V 𝔽 →ₗ[𝔽] (V → 𝔽) where
  toFun := faceRows
  map_add' X Y := by ext i; simp [faceRows,sum_add_distrib]
  map_smul' c X := by ext i; simp [faceRows,mul_sum]

def faceTotal (V : Type*) [Fintype V] : (V → 𝔽) →ₗ[𝔽] 𝔽 where
  toFun f := ∑ i, f i
  map_add' f g := by simp [sum_add_distrib]
  map_smul' c f := by simp [mul_sum]

def faceRowSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  LinearMap.ker (G.adjMatrix 𝔽).mulVecLin ⊓ LinearMap.ker (faceTotal V)

def faceEdgePart (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (Y : Matrix V V 𝔽) :
    Matrix V V 𝔽 := Matrix.of fun i j => if G.Adj i j then Y i j else 0

def faceSection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → 𝔽) :
    Matrix V V 𝔽 := faceLift G f - perimeter G (faceEdgePart G (faceLift G f))

variable {Y : Matrix V V 𝔽} {f : V → 𝔽}

omit [DecidableEq V] in
lemma face_row_vec (Y : Matrix V V 𝔽) : faceRows Y = Y *ᵥ (1 : V → 𝔽) := by
  ext i
  simp [faceRows,mulVec,dotProduct]

omit [DecidableEq V] in
lemma face_row_sum (s : Y.IsSymm) (d : ∀ i, Y i i = 0) : ∑ i, faceRows Y i = 0 := by
  unfold faceRows
  rw [symmetric_total s]
  simp [d]

omit [DecidableEq V] in
lemma face_adj_one (h : G.IsSRGWith 99 14 1 2) : A *ᵥ (1 : V → 𝔽) = 0 := by
  ext i
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
  simp only [Pi.one_apply,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular i,
    nsmul_eq_mul,Pi.zero_apply,mul_one]
  decide

omit [DecidableEq V] in
lemma face_row_condition (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ C₂) :
    faceRows Y ∈ faceRowSpace G := by
  have b : A * Y + Y * A = 0 := p.2
  have e : A * Y = Y * A := (eq_neg_of_add_eq_zero_left b).trans
    (eq_neg_of_add_eq_zero_left (matrix_same (Y * A))).symm
  refine ⟨LinearMap.mem_ker.mpr ?_,face_row_sum (Matrix.IsSymm.ext (fun i j => p.1.1 j i)) p.1.2.1⟩
  rw [mulVecLin_apply,face_row_vec,mulVec_mulVec,e,← mulVec_mulVec,face_adj_one h,mulVec_zero]

theorem face_lift_balance (h : G.IsSRGWith 99 14 1 2) (p : f ∈ faceRowSpace G) :
    A * faceLift G f = faceLift G f * A ∧ faceRows (faceLift G f) = f := by
  have z : A *ᵥ f = 0 := p.1
  have t : ∑ i, f i = 0 := p.2
  have d : ((14 : ℕ) : 𝔽) = 0 := by decide
  have n : ((99 : ℕ) : 𝔽) = 1 := by decide
  constructor
  · rw [← sub_eq_zero,face_lift_commute h,faceOperator,d,z,zero_smul,add_zero]
    ext i j
    simp [faceFar,faceDiff]
  rw [face_row_vec,faceLift,show (2 : 𝔽) = 0 from CharTwo.two_eq_zero,z,zero_smul,add_zero,
    show diagonal (0 : V → 𝔽) = 0 from diagonal_zero,sub_zero,
    add_mulVec,← mulVec_mulVec,face_adj_one h,mulVec_zero,add_zero]
  ext i
  simp only [mulVec,dotProduct,Matrix.of_apply,Pi.one_apply,mul_one,sum_add_distrib,
    t,sum_const,card_univ,h.card,nsmul_eq_mul]
  rw [n,one_mul,add_zero]

lemma face_edge_rows (h : G.IsSRGWith 99 14 1 2) (s : Y.IsSymm) (d : ∀ i, Y i i = 0)
    (e : A * Y = Y * A) : faceRows (faceEdgePart G Y) = 0 := by
  have a : A * Y * A = Y * A := by rw [e,Matrix.mul_assoc,binaryAdj_sq h]
  ext i
  have b : faceRows (faceEdgePart G Y) i = (Y * A) i i := by
    rw [faceRows,Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    simp [faceEdgePart,_root_.SimpleGraph.adjMatrix_apply,G.adj_comm]
  rw [b,← a,_root_.SimpleGraph.mul_adjMatrix_apply]
  simp only [_root_.SimpleGraph.adjMatrix_mul_apply]
  rw [sum_comm,symmetric_total s]
  simp [d]

omit [DecidableEq V] in
lemma face_perimeter_rows (h : G.IsSRGWith 99 14 1 2) (p : faceRows Y = 0) :
    faceRows (perimeter G Y) = 0 := by
  rw [face_row_vec] at p
  rw [face_row_vec]
  change (Y + (A * Y + Y * A)) *ᵥ (1 : V → 𝔽) = 0
  rw [add_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,p,face_adj_one h,
    mulVec_zero,mulVec_zero,zero_add,zero_add]

theorem face_balance_section (h : G.IsSRGWith 99 14 1 2) (p : f ∈ faceRowSpace G) :
    faceSection G f ∈ C₂ ∧ faceRows (faceSection G f) = f := by
  let L := faceLift G f
  let W := faceEdgePart G L
  have a : FaceEntries G L := face_lift_entries h f
  obtain ⟨e,b⟩ := face_lift_balance h p
  have w : W ∈ edgeChains G := by
    refine ⟨fun i j => ?_,fun i j n => by simp [W,faceEdgePart,n]⟩
    simp only [W,faceEdgePart,of_apply,G.adj_comm i j,a.symm.apply i j]
  have r := perimeter_face h w
  have s (i j : V) (q : G.Adj i j) : perimeter G W i j = L i j := by
    obtain ⟨u,t,v⟩ := Diagonal.triangle h q
    rw [triangle_perimeter h w q t v]
    simp only [W,faceEdgePart,of_apply,ite_eq_left q,ite_eq_left t,ite_eq_left v.symm,
      a.triangle t v.symm q.symm,two_same,add_zero]
  have z : bracket G L = 0 := by
    change A * faceLift G f + faceLift G f * A = 0
    rw [e,matrix_same]
  change L - perimeter G W ∈ C₂ ∧ faceRows (L - perimeter G W) = f
  constructor
  · refine ⟨⟨fun i j => ?_,fun i => ?_,fun i j q => ?_,fun i u j v q => ?_⟩,
      LinearMap.mem_ker.mpr ?_⟩
    · rw [Matrix.sub_apply,Matrix.sub_apply,a.symm.apply i j,r.1 i j]
    · rw [Matrix.sub_apply,a.diag,r.2.1,sub_zero]
    · rw [Matrix.sub_apply,s i j q,sub_self]
    · rw [Matrix.sub_apply,Matrix.sub_apply,a.paired q,r.2.2.2 i u j v q]
    rw [map_sub,z,perimeter_closed h,sub_zero]
  have c : faceRows (perimeter G W) = 0 :=
    face_perimeter_rows h (face_edge_rows h a.symm a.diag e)
  change faceRowMap V (L - perimeter G W) = f
  rw [map_sub,show faceRowMap V L = f from b,show faceRowMap V (perimeter G W) = 0 from c,sub_zero]

theorem face_row_range (h : G.IsSRGWith 99 14 1 2) :
    (C₂).map (faceRowMap V) = faceRowSpace G := by
  apply le_antisymm
  · rintro _ ⟨Y,p,rfl⟩
    exact face_row_condition h p
  intro f p
  exact ⟨_,face_balance_section h p⟩

theorem face_row_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (faceRowSpace G) = 44 := by
  have a := LinearMap.finrank_range_add_finrank_ker (A).mulVecLin
  change finrank 𝔽 (binaryImage G) + _ = _ at a
  rw [finrank_binaryImage h,finrank_pi,h.card] at a
  have b := image_dimension (LinearMap.ker (A).mulVecLin) (faceTotal V)
  have c : (LinearMap.ker (A).mulVecLin).map (faceTotal V) = ⊤ := by
    refine top_unique fun r _ => ⟨r • (1 : V → 𝔽),?_,?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [mulVecLin_apply,mulVec_smul,face_adj_one h,smul_zero]
    rw [map_smul]
    have d : faceTotal V 1 = 1 := by
      change ∑ _i : V, (1 : 𝔽) = 1
      rw [sum_const,card_univ,h.card,nsmul_eq_mul,mul_one]
      decide
    rw [d,smul_eq_mul,mul_one]
  rw [c,finrank_top,finrank_self] at b
  unfold faceRowSpace
  omega

theorem face_centered_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 ↥(C₂ ⊓ LinearMap.ker (faceRowMap V)) = finrank 𝔽 (paritySpace G) + 67 := by
  have e := image_dimension (C₂) (faceRowMap V)
  rw [face_row_range h,face_row_rank h,boundaryTurn_commuting h] at e
  omega

end Conway99.Correspondence
