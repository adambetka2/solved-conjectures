module

public import Conway99.OuterFaces
public import Conway99.ExteriorRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Rigidity Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {x : V}

def siteValues (W : Submodule ℚ (V → ℚ)) (S : Finset V) :
    W →ₗ[ℚ] (↥S → ℚ) where
  toFun w i := w.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def siteModes (W : Submodule ℚ (V → ℚ)) (S : Finset V) : Submodule ℚ (V → ℚ) where
  carrier := {w | w ∈ W ∧ ∀ x ∉ S, w x = 0}
  zero_mem' := ⟨W.zero_mem,by simp⟩
  add_mem' := fun p q => ⟨W.add_mem p.1 q.1,fun i hi => by simp [p.2 i hi,q.2 i hi]⟩
  smul_mem' := fun a _ p => ⟨W.smul_mem a p.1,fun i hi => by simp [p.2 i hi]⟩

def fringeConstants (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    Submodule ℚ (↥(triangleFringe G T) → ℚ) where
  carrier := {f | ∑ i, f i = 0 ∧ ∀ i j, G.Adj i.val j.val → f i = f j}
  zero_mem' := by simp
  add_mem' := by
    intro f g p q
    exact ⟨by simp only [Pi.add_apply, sum_add_distrib, p.1, q.1, add_zero],fun i j a => by simp [p.2 i j a,q.2 i j a]⟩
  smul_mem' := by
    intro a f p
    exact ⟨by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, p.1, mul_zero],fun i j h => by simp [p.2 i j h]⟩

def OuterModeRanks : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T : Finset V, G.IsNClique 3 T →
      Function.Surjective (siteValues (eigenspaceE G) (triangleFringe G T)) ∧
      finrank ℚ (siteModes (eigenspaceE G) (outerPoints G T)) = 18 ∧
      finrank ℚ (siteModes (eigenspaceF G) (outerPoints G T)) =
        8 + finrank ℚ (fringeConstants G T)

lemma fringe_cubic (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hx : x ∈ triangleFringe G T) : hit G (triangleFringe G T) x = 3 := by
  have n := (fringe_mem.mp hx).1
  have q := PrismRank.few_near h (T := T) n
  have c (S : Finset V) : ∑ y ∈ G.neighborFinset x, mark S y = hit G S x := by
    simp only [mark,sum_boole,hit_eq,filter_mem_eq_inter,inter_comm]
  simp_rw [fringe_mark h t] at q
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,c,c,t.2,fringe_mark h t] at q
  simp [mark,n,hx] at q
  omega

omit [DecidableEq V] in
lemma sites_gram_rank (P : Matrix V V ℚ) (sym : Pᵀ = P) (idem : P * P = P) (S : Finset V) :
    finrank ℚ (LinearMap.range (siteValues (LinearMap.range P.mulVecLin) S)) =
      (P.submatrix (fun i : ↥S => i.val) (fun i : ↥S => i.val)).rank := by
  let e : ↥S → V := fun i => i.val
  have a : LinearMap.range (siteValues (LinearMap.range P.mulVecLin) S) =
      LinearMap.range (P.submatrix e id).mulVecLin := by
    ext y
    constructor
    · rintro ⟨⟨z,⟨w,rfl⟩⟩,rfl⟩
      exact ⟨w,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨⟨_,⟨w,rfl⟩⟩,rfl⟩
  have b : P.submatrix e e = (P.submatrix id e)ᵀ * P.submatrix id e := by
    rw [transpose_submatrix,sym,← submatrix_mul P P e id e Function.bijective_id,idem]
  rw [a,finrank_range_mulVecLin,b,rank_transpose_mul_self,← rank_transpose (P.submatrix id e),
    transpose_submatrix,sym]

def fringeGraph (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    _root_.SimpleGraph ↥(triangleFringe G T) :=
  G.induce (↑(triangleFringe G T) : Set V)

instance fringeDec (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    DecidableRel (fringeGraph G T).Adj := fun i j => inferInstanceAs (Decidable (G.Adj i.val j.val))

lemma fringe_regular (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (i : ↥(triangleFringe G T)) : ((fringeGraph G T).neighborFinset i).card = 3 := by
  let U := triangleFringe G T
  have c := fringe_cubic h t i.property
  rw [hit_eq] at c
  have a : ((fringeGraph G T).neighborFinset i).image Subtype.val = U ∩ G.neighborFinset i.val := by
    ext y
    simp only [mem_image, _root_.SimpleGraph.mem_neighborFinset,mem_inter]
    exact ⟨fun ⟨j,hj,e⟩ => e ▸ ⟨j.property,hj⟩,fun p => ⟨⟨y,p.1⟩,p.2,rfl⟩⟩
  rw [← card_image_of_injective _ Subtype.val_injective,a]
  exact_mod_cast c

lemma fringe_sum (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (w : ↥(triangleFringe G T) → ℚ) :
    ∑ i, ∑ j ∈ (fringeGraph G T).neighborFinset i, w j = 3 * ∑ i, w i := by
  let B := fringeGraph G T
  have a (i) : ∑ j ∈ B.neighborFinset i, w j = ∑ j, if B.Adj i j then w j else 0 := by
    rw [← sum_filter]
    congr 1
    ext
    simp
  rw [sum_congr rfl fun i _ => a i, sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : univ.filter (fun i => B.Adj i j) = B.neighborFinset j := by
    ext i
    simp [_root_.SimpleGraph.adj_comm]
  rw [← sum_filter,e,sum_const,fringe_regular h t]
  simp

lemma fringe_positive_block (w : ↥(triangleFringe G T) → ℚ) (i : ↥(triangleFringe G T)) :
    7 * ((projE G).submatrix (fun j : ↥(triangleFringe G T) => j.val)
        (fun j : ↥(triangleFringe G T) => j.val) *ᵥ w) i =
      (∑ j ∈ (fringeGraph G T).neighborFinset i, w j) + 4 * w i - 2 / 11 * ∑ j, w j := by
  let e : ↥(triangleFringe G T) → V := fun j => j.val
  have a : (G.adjMatrix ℚ).submatrix e e = (fringeGraph G T).adjMatrix ℚ := by
    ext j k
    simp only [submatrix_apply, _root_.SimpleGraph.adjMatrix_apply]
    exact if_congr Iff.rfl rfl rfl
  have j : ((onesMatrix V).submatrix e e *ᵥ w) i = ∑ k, w k := by
    simp only [mulVec_apply,dotProduct,row_apply,submatrix_apply,onesMatrix,of_apply,one_mul]
  have u : Function.Injective e := Subtype.val_injective
  simp only [projE, submatrix_smul, submatrix_add, submatrix_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
  rw [submatrix_one e u,a,smul_mulVec,sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,
    Pi.smul_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply, j,
    _root_.SimpleGraph.adjMatrix_mulVec_apply]
  simp only [smul_eq_mul]
  rw [← mul_assoc, show (7 : ℚ) * (1 / 7) = 1 by norm_num, one_mul]

lemma fringe_negative_block (w : ↥(triangleFringe G T) → ℚ) (i : ↥(triangleFringe G T)) :
    7 * ((projF G).submatrix (fun j : ↥(triangleFringe G T) => j.val)
        (fun j : ↥(triangleFringe G T) => j.val) *ᵥ w) i =
      3 * w i - (∑ j ∈ (fringeGraph G T).neighborFinset i, w j) + 1 / 9 * ∑ j, w j := by
  let e : ↥(triangleFringe G T) → V := fun j => j.val
  have a : (G.adjMatrix ℚ).submatrix e e = (fringeGraph G T).adjMatrix ℚ := by
    ext j k
    simp only [submatrix_apply, _root_.SimpleGraph.adjMatrix_apply]
    exact if_congr Iff.rfl rfl rfl
  have j : ((onesMatrix V).submatrix e e *ᵥ w) i = ∑ k, w k := by
    simp only [mulVec_apply,dotProduct,row_apply,submatrix_apply,onesMatrix,of_apply,one_mul]
  have u : Function.Injective e := Subtype.val_injective
  simp only [projF, submatrix_smul, submatrix_add, submatrix_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
  rw [submatrix_one e u,a,smul_mulVec,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,
    Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply, j,
    _root_.SimpleGraph.adjMatrix_mulVec_apply]
  simp only [smul_eq_mul]
  rw [← mul_assoc, show (7 : ℚ) * (1 / 7) = 1 by norm_num, one_mul]

lemma fringe_energy (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (w : ↥(triangleFringe G T) → ℚ) (a : ℚ) (b : ℚ)
    (e : ∀ i, ∑ j ∈ (fringeGraph G T).neighborFinset i, w j = a * w i) :
    ∑ i, ∑ j ∈ (fringeGraph G T).neighborFinset i, (w i - b * w j)^2 =
      (3 - 2*b*a + 3*b^2) * ∑ i, (w i)^2 := by
  let B := fringeGraph G T
  have p (i : ↥(triangleFringe G T)) :
      ∑ j ∈ B.neighborFinset i, (w i - b * w j)^2 =
      (3 - 2*b*a) * (w i)^2 + b^2 * ∑ j ∈ B.neighborFinset i, (w j)^2 := by
    have d (j : ↥(triangleFringe G T)) :
        (w i - b * w j)^2 = (w i)^2 - (2*b*w i)*w j + b^2*(w j)^2 := by ring
    rw [sum_congr rfl fun j _ => d j,sum_add_distrib,sum_sub_distrib,sum_const,fringe_regular h t,
      ← mul_sum, ← mul_sum,e i]
    simp only [nsmul_eq_mul,Nat.cast_ofNat]
    ring
  rw [sum_congr rfl fun i _ => p i,sum_add_distrib,← mul_sum,← mul_sum,fringe_sum h t (fun i => (w i)^2)]
  ring!

lemma fringe_positive_kernel (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    LinearMap.ker ((projE G).submatrix (fun j : ↥(triangleFringe G T) => j.val)
        (fun j : ↥(triangleFringe G T) => j.val)).mulVecLin = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker, mulVecLin_apply] at hw
  have a (i) := fringe_positive_block w i
  simp only [hw,Pi.zero_apply,mul_zero] at a
  have s := sum_congr (s₁ := univ) rfl fun i _ => a i
  rw [sum_const_zero,sum_sub_distrib,sum_add_distrib,fringe_sum h t,← mul_sum,sum_const,
    card_univ,Fintype.card_coe,fringe_size h t,nsmul_eq_mul] at s
  have d : ∑ i, w i = 0 := by push_cast at s; linarith only [s]
  have e (i) : ∑ j ∈ (fringeGraph G T).neighborFinset i, w j = -4 * w i := by
    have q := a i
    rw [d] at q
    linarith only [q]
  have z := fringe_energy h t w (-4) (-1) e
  have b := sum_nonneg (s := univ) fun i _ =>
    sum_nonneg (s := (fringeGraph G T).neighborFinset i) fun j _ => sq_nonneg (w i - -1 * w j)
  rw [z] at b
  have f := sum_nonneg (s := univ) fun i _ => sq_nonneg (w i)
  have f0 : ∑ i, (w i)^2 = 0 := by linarith
  rw [Submodule.mem_bot]
  funext i
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (w j)).mp f0 i (mem_univ i))

lemma fringe_negative_kernel (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    LinearMap.ker ((projF G).submatrix (fun j : ↥(triangleFringe G T) => j.val)
        (fun j : ↥(triangleFringe G T) => j.val)).mulVecLin = fringeConstants G T := by
  ext w
  rw [LinearMap.mem_ker, mulVecLin_apply]
  have a (i) := fringe_negative_block w i
  constructor
  · intro hw
    simp only [hw,Pi.zero_apply,mul_zero] at a
    have s := sum_congr (s₁ := univ) rfl fun i _ => a i
    rw [sum_const_zero,sum_add_distrib,sum_sub_distrib,fringe_sum h t,← mul_sum,sum_const,
      card_univ,Fintype.card_coe,fringe_size h t,nsmul_eq_mul] at s
    have d : ∑ i, w i = 0 := by push_cast at s; linarith only [s]
    have e (i) : ∑ j ∈ (fringeGraph G T).neighborFinset i, w j = 3 * w i := by
      have q := a i
      rw [d] at q
      linarith only [q]
    have z := fringe_energy h t w 3 1 e
    rw [show (3 : ℚ) - 2*1*3 + 3*1^2 = 0 by norm_num, zero_mul] at z
    refine ⟨d,fun i j ij => ?_⟩
    have r := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ =>
        sq_nonneg (w i - 1 * w j)).mp z i (mem_univ i)
    have m : j ∈ (fringeGraph G T).neighborFinset i :=
      ((fringeGraph G T).mem_neighborFinset i j).mpr ij
    have k := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (w i - 1 * w j)).mp r j m
    simpa using sub_eq_zero.mp (sq_eq_zero_iff.mp k)
  · intro p
    funext i
    have e (j) (m : j ∈ (fringeGraph G T).neighborFinset i) : w j = w i :=
      (p.2 i j (((fringeGraph G T).mem_neighborFinset i j).mp m)).symm
    have b := a i
    rw [sum_congr rfl e,sum_const,fringe_regular h t,nsmul_eq_mul,p.1] at b
    push_cast at b
    rw [Pi.zero_apply]
    linarith only [b]

lemma pole_zero (t : G.IsNClique 3 T) (w : V → ℚ) {c : ℚ} (p : c = 3 ∨ c = -4)
    (e : G.adjMatrix ℚ *ᵥ w = c • w) (z : ∀ i ∈ triangleFringe G T, w i = 0) :
    ∀ x ∈ T, w x = 0 := by
  have a (x) (hx : x ∈ T) : ∑ i ∈ T, w i = (c + 1) * w x := by
    have b : T.erase x ⊆ G.neighborFinset x := by
      intro i hi
      obtain ⟨n,m⟩ := mem_erase.mp hi
      exact (G.mem_neighborFinset _ _).mpr (t.1 hx m n.symm)
    have u : ∑ i ∈ T.erase x, w i = ∑ i ∈ G.neighborFinset x, w i := by
      refine sum_subset b fun i hi ni => z i ?_
      have ix := (G.mem_neighborFinset _ _).mp hi
      exact fringe_mem.mpr ⟨fun m => ni (mem_erase.mpr ⟨ix.ne.symm,m⟩),x,hx,ix.symm⟩
    have s := congrFun e x
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul,← u] at s
    rw [← sum_erase_add _ _ hx,s]
    ring
  have d := sum_congr rfl a
  rw [sum_const,t.2,nsmul_eq_mul,← mul_sum] at d
  push_cast at d
  intro i hi
  have b := a i hi
  rcases p with rfl | rfl <;> linarith only [b,d]

lemma site_mode_dimension (t : G.IsNClique 3 T) (W : Submodule ℚ (V → ℚ)) {c : ℚ}
    (p : c = 3 ∨ c = -4) (q : ∀ w ∈ W, G.adjMatrix ℚ *ᵥ w = c • w) :
    finrank ℚ (LinearMap.range (siteValues W (triangleFringe G T))) +
      finrank ℚ (siteModes W (outerPoints G T)) = finrank ℚ W := by
  let r := siteValues W (triangleFringe G T)
  let s := W.subtype.comp (LinearMap.ker r).subtype
  have inj : Function.Injective s := W.subtype_injective.comp (LinearMap.ker r).subtype_injective
  have a : LinearMap.range s = siteModes W (outerPoints G T) := by
    ext w
    constructor
    · rintro ⟨⟨⟨w,m⟩,b⟩,rfl⟩
      change w ∈ siteModes W (outerPoints G T)
      have z (i) (mi : i ∈ triangleFringe G T) : w i = 0 :=
        congrFun (LinearMap.mem_ker.mp b) ⟨i,mi⟩
      refine ⟨m,fun i hi => ?_⟩
      by_cases it : i ∈ T
      · exact pole_zero t w p (q w m) z i it
      apply z
      rw [outer_mem] at hi
      apply fringe_mem.mpr
      exact ⟨it,by by_contra! h; exact hi ⟨it,h⟩⟩
    · intro m
      refine ⟨⟨⟨w,m.1⟩,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
      funext i
      exact m.2 i.val fun e => disjoint_left.mp outer_disjoint e i.property
  rw [← a,LinearMap.finrank_range_of_inj inj]
  exact r.finrank_range_add_finrank_ker

lemma fringe_positive_rank (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    finrank ℚ (LinearMap.range (siteValues (eigenspaceE G) (triangleFringe G T))) = 36 := by
  rw [← range_projE_eq_eigenspaceE h,sites_gram_rank _ projE_transpose (projE_mul_self h)]
  have a := ((projE G).submatrix (fun j : ↥(triangleFringe G T) => j.val)
        (fun j : ↥(triangleFringe G T) => j.val)).mulVecLin.finrank_range_add_finrank_ker
  rwa [fringe_positive_kernel h t,finrank_bot,add_zero,finrank_range_mulVecLin,
    finrank_pi,Fintype.card_coe,fringe_size h t] at a

lemma fringe_negative_rank (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    finrank ℚ (LinearMap.range (siteValues (eigenspaceF G) (triangleFringe G T))) +
      finrank ℚ (fringeConstants G T) = 36 := by
  rw [← range_projF_eq_eigenspaceF h,sites_gram_rank _ projF_transpose (projF_mul_self h)]
  have a := ((projF G).submatrix (fun j : ↥(triangleFringe G T) => j.val)
        (fun j : ↥(triangleFringe G T) => j.val)).mulVecLin.finrank_range_add_finrank_ker
  rwa [fringe_negative_kernel h t,finrank_range_mulVecLin,
    finrank_pi,Fintype.card_coe,fringe_size h t] at a

theorem outer_mode_ranks : OuterModeRanks := by
  intro V _ _ G _ h T t
  have d := fringe_positive_rank h t
  have b := fringe_negative_rank h t
  have e := site_mode_dimension t (eigenspaceE G) (c := 3) (.inl rfl)
    (fun w hw => (mem_eigenspaceE_iff w).mp hw)
  have f := site_mode_dimension t (eigenspaceF G) (c := -4) (.inr rfl)
    (fun w hw => (mem_eigenspaceF_iff w).mp hw)
  rw [finrank_eigenspaceE h] at e
  rw [finrank_eigenspaceF h] at f
  refine ⟨LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_), by omega, by omega⟩
  rw [d,finrank_pi,Fintype.card_coe,fringe_size h t]

end Conway99.Correspondence
