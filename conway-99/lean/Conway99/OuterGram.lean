module

public import Conway99.OuterColumns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport Diagonal Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {x y u v : V} {X : Matrix V V ℚ}

def fringeGram (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x y : V) : ℚ :=
  ∑ i ∈ triangleFringe G T, G.adjMatrix ℚ i x * G.adjMatrix ℚ i y

def OuterGramBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T : Finset V, G.IsNClique 3 T →
      finrank ℚ (siteSquares G (outerPoints G T)) ≤ 45

def OuterCoordinateBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T : Finset V, G.IsNClique 3 T →
      ∀ X ∈ siteSquares G (outerPoints G T), ∀ x y, 39 * X x y ^ 2 ≤ 14 * ∑ z, X x z ^ 2

lemma fringe_gram_count (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x y : V) :
    fringeGram G T x y = ((triangleFringe G T ∩ common G x y).card : ℚ) := by
  have a (i) : G.adjMatrix ℚ i x * G.adjMatrix ℚ i y =
      if i ∈ common G x y then (1 : ℚ) else 0 := by
    simp only [_root_.SimpleGraph.adjMatrix_apply,mem_common]
    by_cases p : G.Adj i x
    · simp [p.symm,_root_.SimpleGraph.adj_comm]
    have n : ¬ G.Adj x i := fun e => p e.symm
    simp [p,n]
  rw [fringeGram,sum_congr rfl fun i _ => a i,← sum_filter,filter_mem_eq_inter,
    sum_const,nsmul_eq_mul,mul_one]

lemma fringe_gram_diagonal (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hy : y ∈ outerPoints G T) : fringeGram G T y y = 6 := by
  have c : common G y y = G.neighborFinset y := by ext; simp [mem_common]
  rw [fringe_gram_count,c]
  exact_mod_cast fringe_label_size h t hy

lemma fringe_gram_entry (h : G.IsSRGWith 99 14 1 2) (T : Finset V) (n : x ≠ y) :
    (fringeGram G T x y - 1)^2 ≤ 1 := by
  have a : (common G x y).card ≤ 2 := by
    by_cases e : G.Adj x y
    · rw [one h e]; omega
    exact (two h (mem_across.mpr ⟨n,e⟩)).le
  have k := (card_le_card (inter_subset_right (s₁ := triangleFringe G T))).trans a
  have b : fringeGram G T x y ≤ 2 := by rw [fringe_gram_count]; exact_mod_cast k
  have c : 0 ≤ fringeGram G T x y := by rw [fringe_gram_count]; positivity
  nlinarith

lemma fringe_column_zero
    (p : X ∈ siteSquares G (outerPoints G T)) (i : V) (m : i ∈ triangleFringe G T) (x : V) :
    ∑ y, G.adjMatrix ℚ i y * X x y = 0 := by
  have z : i ∉ outerPoints G T := fun a => disjoint_left.mp outer_disjoint a m
  have b : shift G X = 0 := p.1.2.2
  have a := congrArg (fun M => M i x) b
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,Matrix.zero_apply,p.2 i z,
    Matrix.mul_apply,Matrix.mul_apply] at a
  simp only [p.2 i z,zero_mul,sum_const_zero,add_zero] at a
  exact (sum_congr rfl fun y _ => by rw [p.1.1.symm.apply y x]).trans a

lemma fringe_gram_zero (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ siteSquares G (outerPoints G T)) (x y : V) :
    ∑ z, (fringeGram G T y z - 1) * X x z = 0 := by
  have e : X * onesMatrix V = 0 := shift_centered h p.1.2.2
  have b := congrArg (fun M => M x x) e
  simp only [Matrix.mul_apply,onesMatrix,of_apply,mul_one,Matrix.zero_apply] at b
  simp only [sub_mul,one_mul,sum_sub_distrib,b,sub_zero,fringeGram,sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_eq_zero fun i m => by rw [← mul_sum,fringe_column_zero p i m x,mul_zero]

theorem outer_coordinate_bound : OuterCoordinateBound := by
  intro V _ _ G _ h T t X p x y
  let D := squareSites G (outerPoints G T) x
  have n : D.card ≤ 15 := outer_square_sites h t x
  have b : 0 ≤ ∑ z, X x z ^ 2 := sum_nonneg fun z _ => sq_nonneg _
  by_cases e : X x y = 0
  · rw [e]; nlinarith
  have my : y ∈ D := square_site_support h p e
  have m := fringe_gram_diagonal h t (mem_filter.mp my).1
  let g := fun z => fringeGram G T y z - 1
  have a : ∑ z ∈ D, g z * X x z = 0 := by
    refine Eq.trans ?_ (fringe_gram_zero h p x y)
    exact sum_subset (subset_univ D) fun z _ l => by
      rw [not_not.mp (mt (square_site_support h p) l),mul_zero]
  have v : ∑ z ∈ D.erase y, g z * X x z = -5 * X x y := by
    rw [← sum_erase_add _ _ my] at a
    have d : g y = 5 := by unfold g; rw [m]; norm_num
    rw [d] at a
    linarith only [a]
  have u : ∑ z ∈ D.erase y, (g z)^2 ≤ 14 := by
    refine le_trans (sum_le_sum fun z mz => fringe_gram_entry h T (mem_erase.mp mz).1.symm) ?_
    rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem my]
    exact_mod_cast (show D.card - 1 ≤ 14 by omega)
  have f := sum_mul_sq_le_sq_mul_sq (D.erase y) g (X x)
  rw [v] at f
  have c := mul_le_mul_of_nonneg_right u (sum_nonneg (s := D.erase y) fun j _ => sq_nonneg (X x j))
  have s : ∑ z ∈ D, X x z ^ 2 ≤ ∑ z, X x z ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ D) fun z _ _ => sq_nonneg _
  rw [← sum_erase_add _ _ my] at s
  nlinarith only [c,s,f]

variable {f : ↥(outerFaces G T)}

lemma outer_anchor_exists (f : ↥(outerFaces G T)) : ∃ a, a ∈ f.val := by
  apply card_pos.mp
  have b := corner_size f
  omega

noncomputable def outerAnchor (f : ↥(outerFaces G T)) := Classical.choose (outer_anchor_exists f)

noncomputable def outerSigns (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    Matrix V V ℚ →ₗ[ℚ] (↥(outerFaces G T) → ℚ) where
  toFun X f := ∑ y ∈ f.val, X (outerAnchor f) y
  map_add' X Y := by ext; simp only [Matrix.add_apply,sum_add_distrib,Pi.add_apply]
  map_smul' a X := by ext; simp only [Matrix.smul_apply,Pi.smul_apply,Finset.smul_sum,RingHom.id_apply]

lemma outer_sign_pair (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X)
    (fx : x ∈ f.val) (fy : y ∈ f.val) (n : x ≠ y) (a : ¬ G.Adj x y) :
    (outerSigns G T X f)^2 = X x y ^ 2 := by
  obtain ⟨i,j,c⟩ := circuit_of_across h (mem_across.mpr ⟨n,a⟩)
  have e : f.val = {x,y,i,j} := by rw [corner_diagonal h fx fy n a,Diagonal.square,c.parents h]
  have z : outerAnchor f ∈ f.val := Classical.choose_spec (outer_anchor_exists f)
  rw [e,mem_insert,mem_insert,mem_insert,mem_singleton] at z
  change (∑ k ∈ f.val, X (outerAnchor f) k)^2 = _
  rw [e,sum_insert (by simp [n,c.2.2.1.ne,c.2.2.2.2.2.ne.symm]),
      sum_insert (by simp [c.2.2.2.1.ne.symm,c.2.2.2.2.1.ne]),sum_pair c.2.1]
  have b : X i j = -X x y := by rw [p.square c, neg_neg]
  rcases c with ⟨_,_,xi,iy,yj,jx⟩
  rcases z with z|z|z|z <;>
    simp [z,p.diag,p.edge xi,p.edge xi.symm,p.edge iy,p.edge iy.symm,p.edge yj,p.edge yj.symm,
      p.edge jx,p.edge jx.symm,p.symm.apply x y,p.symm.apply i j,b]

lemma outer_sign_zero (p : Opposed G X) (c : f.val.card = 3) : outerSigns G T X f = 0 := by
  have m : outerAnchor f ∈ f.val := Classical.choose_spec (outer_anchor_exists f)
  change ∑ z ∈ f.val, X (outerAnchor f) z = 0
  refine sum_eq_zero fun i mi => ?_
  by_cases n : outerAnchor f = i
  · rw [n,p.diag]
  apply p.edge
  by_contra a
  have b := (corner_nonedge m mi n a).1
  omega

lemma corner_opposite (fx : x ∈ f.val) (c : f.val.card = 4) :
    ∃ y ∈ f.val, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra! p
  have b : f.val.erase x ⊆ cornerLabels x f := by
    intro i mi
    obtain ⟨n,m⟩ := mem_erase.mp mi
    exact mem_filter.mpr ⟨m,p i m n.symm⟩
  have a := card_le_card b
  rw [card_erase_of_mem fx,corner_pair fx,c] at a
  omega

lemma site_outer_face (h : G.IsSRGWith 99 14 1 2)
    (m : y ∈ squareSites G (outerPoints G T) x) :
    ∃ f : ↥(outerFaces G T), x ∈ f.val ∧ y ∈ f.val ∧ x ≠ y ∧ ¬G.Adj x y := by
  obtain ⟨oy,ox,i,oi,j,oj,c⟩ := mem_filter.mp m
  exact ⟨⟨_,outer_square h ox oi oj oy c.2.2.1 c.2.2.2.2.2.symm
    c.2.2.2.1.symm c.2.2.2.2.1 c.2.1 c.1⟩,by simp,by simp,c.1,c.missing h⟩

lemma outer_sign_injective (h : G.IsSRGWith 99 14 1 2) (T : Finset V) :
    Function.Injective ((outerSigns G T).domRestrict (siteSquares G (outerPoints G T))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X e
  change outerSigns G T X.val = 0 at e
  apply Subtype.ext
  ext i j
  change X.val i j = 0
  by_contra n
  obtain ⟨f,fi,fj,a,b⟩ := site_outer_face h (square_site_support h X.property n)
  have q := outer_sign_pair h X.property.1.1 fi fj a b
  rw [e,Pi.zero_apply] at q
  exact n (sq_eq_zero_iff.mp (by simpa using q.symm))

def cornerMask (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :
    Module.End ℚ (↥(outerFaces G T) → ℚ) where
  toFun := faceSlice (fun f => f.val) x
  map_add' u v := by ext f; simp only [faceSlice,Pi.add_apply]; split <;> simp
  map_smul' c u := by ext f; simp only [faceSlice,Pi.smul_apply,RingHom.id_apply]; split <;> simp

noncomputable def localSigns (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :=
  (siteSquares G (outerPoints G T)).map ((cornerMask G T x).comp (outerSigns G T))

lemma corner_mask_apply (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (x : V) (w : ↥(outerFaces G T) → ℚ) (f : ↥(outerFaces G T)) :
    cornerMask G T x w f = if x ∈ f.val then w f else 0 := rfl

lemma outer_row_energy (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ siteSquares G (outerPoints G T)) (x : V) :
    ∑ y, X x y ^ 2 ≤ ∑ f, (cornerMask G T x (outerSigns G T X) f)^2 := by
  classical
  let D := squareSites G (outerPoints G T) x
  let v := fun f => cornerMask G T x (outerSigns G T X) f
  have a : ∑ y ∈ D, X x y ^ 2 = ∑ y, X x y ^ 2 := by
    refine sum_subset (subset_univ D) fun i _ m => ?_
    rw [not_not.mp (mt (square_site_support h p) m)]
    norm_num
  rw [← a]
  have z (y : ↥D) := site_outer_face h y.property
  choose g e using z
  have b : Function.Injective g := by
    intro i j eq
    obtain ⟨mx,mi,ni,ai⟩ := e i
    obtain ⟨_,mj,nj,aj⟩ := e j
    rw [← eq] at mj
    apply Subtype.ext
    by_contra n
    have l := (corner_nonedge mx mi ni ai).2
    have k : j.val ∈ ((g i).val.erase x).erase i.val :=
      mem_erase.mpr ⟨Ne.symm n,mem_erase.mpr ⟨nj.symm,mj⟩⟩
    rw [← l] at k
    exact aj (mem_filter.mp k).2
  have r (y : ↥D) : (v (g y))^2 = X x y.val ^ 2 := by
    obtain ⟨mx,my,n,b⟩ := e y
    unfold v
    rw [corner_mask_apply,ite_eq_left mx]
    exact outer_sign_pair h p.1.1 mx my n b
  calc
    _ = ∑ y : ↥D, X x y.val ^ 2 := (sum_coe_sort D (fun y => X x y ^ 2)).symm
    _ = ∑ f ∈ univ.image g, (v f)^2 := by
      rw [sum_image b.injOn]
      exact sum_congr rfl fun y _ => (r y).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

lemma local_sign_energy (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (x : V) (w : localSigns G T x) (f : ↥(outerFaces G T)) :
    39 * w.val f ^ 2 ≤ 14 * ∑ g, w.val g ^ 2 := by
  obtain ⟨u,⟨X,p,rfl⟩⟩ := w
  change 39 * (cornerMask G T x (outerSigns G T X) f)^2 ≤
    14 * ∑ g, (cornerMask G T x (outerSigns G T X) g)^2
  rw [corner_mask_apply]
  by_cases fx : x ∈ f.val
  · rw [ite_eq_left fx]
    rcases corner_size f with c|c
    · rw [outer_sign_zero p.1.1 c, zero_pow (by decide : 2 ≠ 0), mul_zero]
      positivity
    obtain ⟨y,fy,n,a⟩ := corner_opposite fx c
    rw [outer_sign_pair h p.1.1 fx fy n a]
    exact (outer_coordinate_bound h T t X p x y).trans
      (mul_le_mul_of_nonneg_left (outer_row_energy h p x) (by norm_num))
  rw [ite_eq_right fx, zero_pow (by decide : 2 ≠ 0), mul_zero]
  positivity

lemma local_sign_mass (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (x : V) (f : ↥(outerFaces G T)) : faceMass (localSigns G T x) f ≤ 14 / 39 := by
  let L := localSigns G T x
  have a := local_sign_energy h t x (faceColumn L f) f
  rw [faceMass_energy] at a
  change 39 * faceMass L f ^ 2 ≤ 14 * faceMass L f at a
  change faceMass L f ≤ _
  nlinarith [sq_nonneg (faceMass L f - 14/39)]

lemma local_sign_zero (x : V) (f : ↥(outerFaces G T)) (e : x ∉ f.val ∨ f.val.card = 3) :
    faceMass (localSigns G T x) f = 0 := by
  let L := localSigns G T x
  obtain ⟨X,p,b⟩ := (faceColumn L f).property
  change (faceColumn L f).val f = 0
  rw [← b,LinearMap.comp_apply,corner_mask_apply]
  rcases e with n|c
  · rw [ite_eq_right n]
  · rw [outer_sign_zero p.1.1 c,ite_self]

lemma local_sign_rank (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hx : x ∈ outerPoints G T) : finrank ℚ (localSigns G T x) ≤ 5 := by
  let L := localSigns G T x
  have a : ∑ f ∈ cornerFaces G T x, faceMass L f = ∑ f, faceMass L f := by
    refine sum_subset (subset_univ _) fun f _ n => local_sign_zero _ _ (.inl ?_)
    exact fun m => n (corner_mem.mpr m)
  have k := sum_le_sum (s := cornerFaces G T x) fun f _ => local_sign_mass h t x f
  rw [a,faceMass_sum,sum_const,nsmul_eq_mul] at k
  have b : ((cornerFaces G T x).card : ℚ) ≤ 16 := by exact_mod_cast (outer_face_counts h t hx).1
  have c : (finrank ℚ L : ℚ) < 6 := by linarith only [k,b]
  exact Nat.le_of_lt_succ (by exact_mod_cast c)

lemma local_sign_charge (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hx : x ∈ outerPoints G T) :
    ∑ f ∈ cornerFaces G T x, cornerCharge f.val.card (faceMass (localSigns G T x) f) ≤
      195 / 256 := by
  let L := localSigns G T x
  have a (f : ↥(outerFaces G T)) : cornerCharge f.val.card (faceMass L f) ≤ 39/256 * faceMass L f := by
    rcases corner_size f with c|c
    · have d : faceMass L f = 0 := local_sign_zero x f (.inr c)
      simp [d,cornerCharge]
    have b : faceMass L f ≤ 14/39 := local_sign_mass h t x f
    have d := faceMass_nonneg L f
    rw [cornerCharge,c]
    push_cast
    rw [div_le_iff₀ (by linarith only [b])]
    nlinarith only [mul_le_mul_of_nonneg_right b d]
  refine (sum_le_sum (s := cornerFaces G T x) fun f _ => a f).trans ?_
  rw [← mul_sum]
  have k : ∑ f ∈ cornerFaces G T x, faceMass L f ≤ ∑ f, faceMass L f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => faceMass_nonneg _ _
  rw [faceMass_sum] at k
  have b : (finrank ℚ L : ℚ) ≤ 5 := by exact_mod_cast local_sign_rank h t hx
  linarith

theorem outer_gram_bound : OuterGramBound := by
  intro V _ _ G _ h T t
  let H := (siteSquares G (outerPoints G T)).map (outerSigns G T)
  have l (x : V) (_ : x ∈ outerPoints G T) (w : H) :
      faceSlice (fun f : ↥(outerFaces G T) => f.val) x w.val ∈ localSigns G T x := by
    obtain ⟨w,⟨X,p,rfl⟩⟩ := w
    exact ⟨X,p,rfl⟩
  have a := projected_face_bound H (fun f : ↥(outerFaces G T) => f.val)
    (localSigns G T) (outerPoints G T) (fun _ => 195/256) corner_sub
    (fun f => by have r := corner_size f; omega) (outer_overlap h) l
    (fun _ hx => local_sign_charge h t hx)
  have b := LinearMap.finrank_range_of_inj (outer_sign_injective h T)
  rw [LinearMap.range_domRestrict] at b
  rw [sum_const,nsmul_eq_mul,outer_size h t,b] at a
  have c : (finrank ℚ (siteSquares G (outerPoints G T)) : ℚ) < 46 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast c)

theorem fringe_rank_interval (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    244 ≤ fringeRank G T ∧ fringeRank G T ≤ finrank ℚ (squareSpace G) ∧
      finrank ℚ (squareSpace G) ≤ fringeRank G T + 45 := by
  have a := fringe_rank_exact h t
  have b := outer_gram_bound h T t
  have c := square_lower_nine h
  omega

theorem fringe_beyond_rotations (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    13 + finrank ℚ ((rotations G).map (readColumns (triangleFringe G T))) ≤ fringeRank G T := by
  have a := restrict_rank (rotations G) (readColumns (triangleFringe G T))
  have b : finrank ℚ (rotations G) = 231 := turns_boundary h
  have c := (fringe_rank_interval h t).1
  omega

theorem fringe_rank_targets (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (lo : 301 ≤ fringeRank G T) (hi : fringeRank G T ≤ 355) :
    301 ≤ finrank ℚ (squareSpace G) ∧ finrank ℚ (squareSpace G) ≤ 400 := by
  have a := fringe_rank_interval h t
  omega

end Conway99.Correspondence
