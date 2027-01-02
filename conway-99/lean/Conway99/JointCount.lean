module

public import Conway99.StarLayers

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs prism_count)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b e f k p r s t : V} {X Y W : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G
local notation "Z" => doubleMove G
local notation "d" => impulse x y u v
local notation "N" => _root_.SimpleGraph.neighborFinset G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma adj_cases (i j : V) : ¬ G.Adj i j ∧ A i j = 0 ∨ G.Adj i j ∧ A i j = 1 := by
  rw [_root_.SimpleGraph.adjMatrix_apply]
  by_cases a : G.Adj i j
  · exact Or.inr ⟨a,ite_eq_left a⟩
  · exact Or.inl ⟨a,ite_eq_right a⟩

lemma adj_le_one (i j : V) : A i j ≤ 1 := by
  rcases adj_cases (G := G) i j with c|c <;> rw [c.2] <;> norm_num

lemma double_near (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v)
    (ur : G.Adj u r) (yr : G.Adj y r) (vs : G.Adj v s) (ys : G.Adj y s)
    (uf : G.Adj u f) (xf : G.Adj x f) (ve : G.Adj v e) (xe : G.Adj x e) (yb : G.Adj y b) :
    2 * Z d x b ≤ (if b = r then -2 else 0) + (if b = s then -2 else 0) + A f b * A e b := by
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have nuv : ¬ G.Adj u v := w.rot.missing h
  have rv : ¬ G.Adj r v := fun g => uv (Diagonal.unique h yr uy.symm ur.symm yv g)
  have su : ¬ G.Adj s u := fun g => uv (Diagonal.unique h ys uy.symm g yv vs.symm)
  have pos : 0 ≤ A f b * A e b := mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _)
  have q := double_signs h d
  by_cases xb : G.Adj x b
  · have br : b ≠ r := fun g => xy (Diagonal.unique h ur xu.symm (g ▸ xb.symm) uy yr.symm)
    have bs : b ≠ s := fun g => xy (Diagonal.unique h vs vx (g ▸ xb.symm) yv.symm ys.symm)
    rw [q.edge xb,ite_eq_right br,ite_eq_right bs]
    linarith only [pos]
  have ne : x ≠ b := fun g => w.missing h (g ▸ yb.symm)
  obtain ⟨i,j,m⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨ne,xb⟩)
  have ⟨_,ij,xi,ib,bj,jx⟩ := m
  have sy : (A * d * A).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,adjMatrix_transpose,(impulse_symm _ _ _ _).eq,
      Matrix.mul_assoc]
  have val : 2 * Z d x b = -(A b v + A b u) - A i y - A j y + A i u * A j v + A i v * A j u := by
    rw [double_apply,(sign_proj h).map_id _ (impulse_signs h w),sign_circuit h _ m,
      sy.apply x b,sy.apply i j,sandwich_impulse,sandwich_impulse]
    rw [show A x x = 0 by simp,show A x y = 0 by simp [w.missing h],show A x u = 1 by simp [xu],
      show A x v = 1 by simp [vx.symm],show A i x = 1 by simp [xi.symm],show A x j = 1 by simp
          [jx.symm],
      adj_flip_rat y j,adj_flip_rat v b,adj_flip_rat u b,adj_flip_rat v j,adj_flip_rat u j]
    ring
  have parents := m.parents h
  have cross {t p : V} (xt : G.Adj x t) (tb : G.Adj t b) : t = i ∨ t = j := by
    have o : t ∈ Diagonal.common G x b := Diagonal.mem_common.mpr ⟨xt,tb.symm⟩
    rw [parents,mem_insert,mem_singleton] at o
    exact o
  have side {p q' t : V} (xp : G.Adj x p) (pt : G.Adj p t) (xt : G.Adj x t)
      (xq : G.Adj x q') (g : G.Adj q' p) : q' = t :=
    Diagonal.unique h xp xq g.symm xt pt
  have n1 : 0 ≤ A i y := adj_nonneg_rat _ _
  have n2 : 0 ≤ A j y := adj_nonneg_rat _ _
  have n3 : 0 ≤ A b v := adj_nonneg_rat _ _
  have n4 : 0 ≤ A b u := adj_nonneg_rat _ _
  have au : A u u = 0 := by simp
  have av : A v v = 0 := by simp
  have auv : A u v = 0 := by simp [nuv]
  have avu : A v u = 0 := by rw [adj_flip_rat]; exact auv
  rw [val]
  by_cases br : b = r
  · subst b
    have bs : r ≠ s := fun g => su (g ▸ ur.symm)
    have one : A r u = 1 := by simp [ur.symm]
    rw [ite_eq_left rfl,ite_eq_right bs,one]
    rcases cross (p := x) xu ur with g|g
    · subst i
      rw [au,auv,show A u y = 1 by simp [uy]]
      linarith only [n1,n2,n3,pos]
    · subst j
      rw [au,auv,show A u y = 1 by simp [uy]]
      linarith only [n1,n2,n3,pos]
  by_cases bs : b = s
  · subst b
    have one : A s v = 1 := by simp [vs.symm]
    rw [ite_eq_right br,ite_eq_left rfl,one]
    rcases cross (p := x) vx.symm vs with g|g
    · subst i
      rw [av,avu,show A v y = 1 by simp [yv.symm]]
      linarith only [n1,n2,n4,pos]
    · subst j
      rw [av,avu,show A v y = 1 by simp [yv.symm]]
      linarith only [n1,n2,n4,pos]
  rw [ite_eq_right br,ite_eq_right bs]
  have key : A i u * A j v + A i v * A j u ≤ A f b * A e b := by
    rcases adj_cases (G := G) i u with ⟨_,c⟩|⟨c,c'⟩
    · rcases adj_cases (G := G) i v with ⟨_,g⟩|⟨g,g'⟩
      · rw [c,g]; linarith only [pos]
      · rcases adj_cases (G := G) j u with ⟨_,l⟩|⟨l,l'⟩
        · rw [c,l]; linarith only [pos]
        · have ie : i = e := side vx.symm ve xe xi g
          have jf : j = f := side xu uf xf jx.symm l
          rw [c,g',l',← ie,← jf,show A j b = 1 by simp [bj.symm],show A i b = 1 by simp [ib]]
          norm_num
    · have iv : ¬ G.Adj i v := fun g => by
        have o : i ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨c.symm,g.symm⟩
        rw [w.rot.parents h,mem_insert,mem_singleton] at o
        rcases o with rfl|rfl
        · exact w.missing h xi
        · exact G.loopless.irrefl _ xi
      rcases adj_cases (G := G) j v with ⟨_,l⟩|⟨l,l'⟩
      · rw [l,show A i v = 0 by simp [iv]]; linarith only [pos]
      · have jf : i = f := side xu uf xf xi c
        have ie : j = e := side vx.symm ve xe jx.symm l
        rw [c',l',show A i v = 0 by simp [iv],← ie,← jf,show A j b = 1 by simp [bj.symm],
          show A i b = 1 by simp [ib]]
        norm_num
  linarith only [key,n1,n2,n3,n4]

lemma double_row (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    (Z d * A) x y ≤ -2 + cornerWalk G y u x v / 2 := by
  obtain ⟨r,ur,yr⟩ := Diagonal.triangle h w.2.2.2.1
  obtain ⟨s,vs,ys⟩ := Diagonal.triangle h w.2.2.2.2.1.symm
  obtain ⟨f,uf,xf⟩ := Diagonal.triangle h w.2.2.1.symm
  obtain ⟨e,ve,xe⟩ := Diagonal.triangle h w.2.2.2.2.2
  have c : cornerWalk G y u x v = ∑ b ∈ N y, A f b * A e b := by
    rw [cornerWalk,apex_sum h w.2.2.1.symm uf xf,apex_sum h w.2.2.2.2.2 ve xe]
  have t := sum_le_sum (s := N y) fun b m =>
    double_near h w ur yr vs ys uf xf ve xe (by simpa using m)
  rw [_root_.SimpleGraph.mul_adjMatrix_apply,c]
  simp only [sum_add_distrib,sum_ite_eq',← mul_sum] at t
  rw [ite_eq_left (by simpa using yr),ite_eq_left (by simpa using ys)] at t
  linarith only [t]

omit [Fintype V] in
lemma impulse_flip (x y u v : V) : impulse y x u v = impulse x y u v := by
  unfold impulse; abel

lemma double_shift (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    L (Z d) x y ≤ -6 + (cornerWalk G y u x v + cornerWalk G x u y v) / 2 := by
  have a := double_row h w
  have b := double_row h w.rot.rot.rev
  rw [impulse_flip] at b
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj (double_signs h _).symm,
    double_local h w]
  linarith only [a,b]

lemma double_contact (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    4 * T (Z (Matrix.single x y 1)) x y ≤ -6 + (cornerWalk G y u x v + cornerWalk G x u y v +
      cornerWalk G v y u x + cornerWalk G u y v x) / 4 := by
  have a := double_shift h w
  have b := double_shift h w.rot
  rw [impulse_turn,map_neg,map_neg,Matrix.neg_apply] at b
  have s := shift_symm (G := G) (double_signs h d).symm
  have t : T (Z d) x y = (L (Z d) x y - L (Z d) u v) / 2 := by
    rw [contact_apply,(sign_proj h).map_id _ (double_signs h _),sign_circuit h _ w,s.apply x y,
      s.apply u v]
    ring
  have q : 4 * T (Z (Matrix.single x y 1)) x y = T (Z d) x y := by
    rw [← impulse_projection h w,map_smul,map_smul,double_factor h,Matrix.smul_apply,smul_eq_mul]
  rw [q,t]
  linarith only [a,b]

theorem joint_count (h : G.IsSRGWith 99 14 1 2) :
    tr (Z ∘ₗ T) ≤ -22869/2 - 3/4 * ((prismPairs G).card : ℚ) := by
  have a := around_diagonal h fun x y => 4 * T (Z (Matrix.single x y 1)) x y
  have b := around_mono (G := G) (F := fun x _ y _ => 4 * T (Z (Matrix.single x y 1)) x y)
    (H := fun x u y v => (-6) * 1 + 1/4 * (cornerWalk G y u x v + cornerWalk G x u y v +
      cornerWalk G v y u x + cornerWalk G u y v x)) fun x u y v w => by
        linarith only [double_contact h w]
  have r1 := around_rot (G := G) fun x u y v => cornerWalk G x v y u
  have r2 := around_rot (G := G) fun x u y v => cornerWalk G u x v y
  have r3 := around_rot (G := G) fun x u y v => cornerWalk G y u x v
  have r4 := around_rot (G := G) (cornerWalk G)
  have r5 := around_rev (G := G) (cornerWalk G)
  have r6 := around_rot (G := G) fun x u y v => cornerWalk G v y u x
  have r7 := around_rot (G := G) fun x u y v => cornerWalk G y v x u
  have r8 := around_rot (G := G) fun x u y v => cornerWalk G u y v x
  have t : tr (T ∘ₗ Z) = ∑ x, ∑ y ∈ Diagonal.across G x, T (Z (Matrix.single x y 1)) x y :=
    trace_across fun X _ _ => (contact_signs h (Z X)).out
  rw [LinearMap.trace_comp_comm',t]
  simp only [← mul_sum] at a
  rw [a,around_add,around_scale (-6) fun _ _ _ _ => 1,around_scale (1/4) fun x u y v =>
    cornerWalk G y u x v + cornerWalk G x u y v + cornerWalk G v y u x + cornerWalk G u y v x,
    around_add,around_add,around_add,around_count h] at b
  linarith only [b,r1,r2,r3,r4,r5,r6,r7,r8,corner_total_walk h]

lemma impulse_mul (i j : V) :
    (d * A) i j = (if i = x then A y j else 0) + (if i = y then A x j else 0) -
      (if i = u then A v j else 0) - (if i = v then A u j else 0) := by
  have t (a b : V) : (Matrix.single a b (1 : ℚ) * A) i j = if i = a then A b j else 0 := by
    by_cases e : i = a
    · subst i; rw [ite_eq_left rfl,single_mul_apply_same,one_mul]
    · rw [ite_eq_right e,single_mul_apply_of_ne _ _ _ _ _ e]
  simp only [impulse,Matrix.add_mul,Matrix.sub_mul,Matrix.add_apply,Matrix.sub_apply,t]

lemma contact_near (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v)
    (ur : G.Adj u r) (yr : G.Adj y r) (vs : G.Adj v s) (ys : G.Adj y s)
    (uf : G.Adj u f) (xf : G.Adj x f) (ve : G.Adj v e) (xe : G.Adj x e) (yb : G.Adj y b) :
    2 * T d x b ≤ 1 + (if b = u then -1 else 0) + (if b = v then -1 else 0) +
      (if b = r then A e r else 0) + (if b = s then A f s else 0) := by
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have rv : ¬ G.Adj r v := fun g => uv (Diagonal.unique h yr uy.symm ur.symm yv g)
  have su : ¬ G.Adj s u := fun g => uv (Diagonal.unique h ys uy.symm g yv vs.symm)
  have q := contact_signs h d
  have p1 := adj_nonneg_rat (G := G) e r
  have p2 := adj_nonneg_rat (G := G) f s
  have o1 : 0 ≤ (if b = r then A e r else 0) := by split; exact p1; exact le_rfl
  have o2 : 0 ≤ (if b = s then A f s else 0) := by split; exact p2; exact le_rfl
  by_cases xb : G.Adj x b
  · rw [q.edge xb]
    have o : b ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨xb,yb⟩
    rw [w.parents h,mem_insert,mem_singleton] at o
    rcases o with g|g
    · rw [ite_eq_left g,ite_eq_right (g ▸ uv)]
      linarith only [o1,o2]
    · rw [ite_eq_left g,ite_eq_right (g ▸ uv.symm)]
      linarith only [o1,o2]
  have ne : x ≠ b := fun g => w.missing h (g ▸ yb.symm)
  have m0 := (Diagonal.mem_across (G := G)).mpr ⟨ne,xb⟩
  obtain ⟨i,j,m⟩ := circuit_of_across h m0
  have ⟨_,ij,xi,ib,bj,jx⟩ := m
  have bu : b ≠ u := fun g => xb (g ▸ xu)
  have bv : b ≠ v := fun g => xb (g ▸ vx.symm)
  have sy := shift_symm (G := G) (impulse_symm x y u v)
  have ix : i ≠ x := xi.ne.symm
  have jx' : j ≠ x := jx.ne
  have iy : i ≠ y := fun g => w.missing h (g ▸ xi)
  have jy : j ≠ y := fun g => w.missing h (g ▸ jx.symm)
  have val : 2 * T d x b = 1 - L d i j := by
    rw [contact_apply,(sign_proj h).map_id _ (impulse_signs h w),sign_circuit h _ m,sy.apply x b,
      sy.apply i j,impulse_shift w m0,show A y b = 1 by simp [yb],ite_eq_right yb.ne]
    ring
  have ent : L d i j = -(if i = u then A v j else 0) - (if i = v then A u j else 0) -
      (if j = u then A v i else 0) - (if j = v then A u i else 0) + d i j := by
    rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj (impulse_symm _ _ _ _),
      impulse_mul,impulse_mul,ite_eq_right ix,ite_eq_right iy,ite_eq_right jx',ite_eq_right jy]
    ring
  have none : ¬ (i = u ∧ j = v) := fun g =>
    uv (Diagonal.unique h yb uy.symm (g.1 ▸ ib.symm) yv (g.2 ▸ bj))
  have none' : ¬ (i = v ∧ j = u) := fun g =>
    uv (Diagonal.unique h yb uy.symm (g.2 ▸ bj) yv (g.1 ▸ ib.symm))
  have dz : d i j = 0 := by
    simp only [impulse,Matrix.sub_apply,Matrix.add_apply,Matrix.single_apply]
    rw [ite_eq_right fun g => ix g.1.symm,ite_eq_right fun g => iy g.1.symm,
      ite_eq_right fun g => none ⟨g.1.symm,g.2.symm⟩,ite_eq_right fun g => none'
          ⟨g.1.symm,g.2.symm⟩]
    norm_num
  have near {k : V} (g : k = u) (kb : G.Adj k b) : b = r :=
    Diagonal.unique h uy (g ▸ kb) yb ur yr
  have far {k : V} (g : k = v) (kb : G.Adj k b) : b = s :=
    Diagonal.unique h yv.symm (g ▸ kb) yb vs ys
  have hit {k : V} (xk : G.Adj x k) (kb : G.Adj k b) (br : b = r) : A v k ≤ A e r := by
    rcases adj_cases (G := G) v k with ⟨_,g⟩|⟨g,g'⟩
    · rw [g]; exact p1
    · have ke : k = e := Diagonal.unique h vx g xk ve xe
      rw [g',← ke,← br,show A k b = 1 by simp [kb]]
  have hit' {k : V} (xk : G.Adj x k) (kb : G.Adj k b) (bs : b = s) : A u k ≤ A f s := by
    rcases adj_cases (G := G) u k with ⟨_,g⟩|⟨g,g'⟩
    · rw [g]; exact p2
    · have kf : k = f := Diagonal.unique h xu.symm g xk uf xf
      rw [g',← kf,← bs,show A k b = 1 by simp [kb]]
  have rs : r ≠ s := fun g => su (g ▸ ur.symm)
  have a1 : (if i = u then A v j else 0) + (if j = u then A v i else 0) ≤
      if b = r then A e r else 0 := by
    by_cases g : i = u
    · have ju : j ≠ u := fun l => ij (g.trans l.symm)
      rw [ite_eq_left g,ite_eq_right ju,ite_eq_left (near g ib),add_zero]
      exact hit jx.symm bj.symm (near g ib)
    · by_cases l : j = u
      · rw [ite_eq_right g,ite_eq_left l,ite_eq_left (near l bj.symm),zero_add]
        exact hit xi ib (near l bj.symm)
      · rw [ite_eq_right g,ite_eq_right l,add_zero]; exact o1
  have a2 : (if i = v then A u j else 0) + (if j = v then A u i else 0) ≤
      if b = s then A f s else 0 := by
    by_cases g : i = v
    · have jv : j ≠ v := fun l => ij (g.trans l.symm)
      rw [ite_eq_left g,ite_eq_right jv,ite_eq_left (far g ib),add_zero]
      exact hit' jx.symm bj.symm (far g ib)
    · by_cases l : j = v
      · rw [ite_eq_right g,ite_eq_left l,ite_eq_left (far l bj.symm),zero_add]
        exact hit' xi ib (far l bj.symm)
      · rw [ite_eq_right g,ite_eq_right l,add_zero]; exact o2
  rw [val,ent,dz,ite_eq_right bu,ite_eq_right bv]
  linarith only [a1,a2]

lemma contact_row (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    (T d * A) x y ≤ 6 + (prismWalk G x u y v + prismWalk G x v y u) / 2 := by
  obtain ⟨r,ur,yr⟩ := Diagonal.triangle h w.2.2.2.1
  obtain ⟨s,vs,ys⟩ := Diagonal.triangle h w.2.2.2.2.1.symm
  obtain ⟨f,uf,xf⟩ := Diagonal.triangle h w.2.2.1.symm
  obtain ⟨e,ve,xe⟩ := Diagonal.triangle h w.2.2.2.2.2
  have t := sum_le_sum (s := N y) fun b m =>
    contact_near h w ur yr vs ys uf xf ve xe (by simpa using m)
  rw [_root_.SimpleGraph.mul_adjMatrix_apply,prism_walk h w ur yr xe ve,
    prism_walk h w.rev vs ys xf uf]
  simp only [sum_add_distrib,sum_ite_eq',← mul_sum,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular y,nsmul_eq_mul] at t
  rw [ite_eq_left (by simpa using w.2.2.2.1.symm),ite_eq_left (by simpa using w.2.2.2.2.1),
    ite_eq_left (by simpa using yr),ite_eq_left (by simpa using ys)] at t
  push_cast at t
  linarith only [t]

lemma prism_turn (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    prismWalk G y v x u = prismWalk G x u y v ∧ prismWalk G u y v x = prismWalk G x v y u := by
  obtain ⟨r,ur,yr⟩ := Diagonal.triangle h w.2.2.2.1
  obtain ⟨s,vs,ys⟩ := Diagonal.triangle h w.2.2.2.2.1.symm
  obtain ⟨f,uf,xf⟩ := Diagonal.triangle h w.2.2.1.symm
  obtain ⟨e,ve,xe⟩ := Diagonal.triangle h w.2.2.2.2.2
  constructor
  · rw [prism_walk h w ur yr xe ve,prism_walk h w.rot.rot ve xe yr ur,adj_flip_rat]
  · rw [prism_walk h w.rev vs ys xf uf,prism_walk h w.rot ys vs uf xf]

lemma contact_shift (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    L (T d) x y ≤ 13 + (prismWalk G x u y v + prismWalk G x v y u) := by
  have a := contact_row h w
  have b := contact_row h w.rot.rot.rev
  have c := (prism_turn h w).1
  have e := (prism_turn h w.rev).1
  rw [impulse_flip] at b
  have one : T d x y = 1 := by
    rw [contact_apply,(sign_proj h).map_id _ (impulse_signs h w)]
    exact self_contact h w
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj (contact_signs h _).symm,one]
  linarith only [a,b,c,e]

lemma contact_double (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    4 * T (T (Matrix.single x y 1)) x y ≤ 13 + (prismWalk G x u y v + prismWalk G x v y u) := by
  have a := contact_shift h w
  have b := contact_shift h w.rot
  have c := (prism_turn h w).2
  have e : prismWalk G u x v y = prismWalk G x u y v := by
    have t := prism_turn h w.rev
    have k := (prism_turn h w.rot).1
    have l := (prism_turn h w.rot.rev).1
    linarith only [t.2,l,k]
  rw [impulse_turn,map_neg,map_neg,Matrix.neg_apply] at b
  have s := shift_symm (G := G) (contact_signs h d).symm
  have t : T (T d) x y = (L (T d) x y - L (T d) u v) / 2 := by
    rw [contact_apply (T d),(sign_proj h).map_id _ (contact_signs h _),sign_circuit h _ w,
      s.apply x y,s.apply u v]
    ring
  have q : 4 * T (T (Matrix.single x y 1)) x y = T (T d) x y := by
    rw [← impulse_projection h w,map_smul,map_smul,contact_factor h,Matrix.smul_apply,smul_eq_mul]
  rw [q,t]
  linarith only [a,b,c,e]

theorem contact_count (h : G.IsSRGWith 99 14 1 2) :
    tr (T ∘ₗ T) ≤ 27027 + 3 * ((prismPairs G).card : ℚ) := by
  have a := around_diagonal h fun x y => 4 * T (T (Matrix.single x y 1)) x y
  have b := around_mono (G := G) (F := fun x _ y _ => 4 * T (T (Matrix.single x y 1)) x y)
    (H := fun x u y v => 13 * 1 + (prismWalk G x u y v + prismWalk G x v y u))
      fun x u y v w => by linarith only [contact_double h w]
  have t : tr (T ∘ₗ T) = ∑ x, ∑ y ∈ Diagonal.across G x, T (T (Matrix.single x y 1)) x y :=
    trace_across fun X _ _ => (contact_signs h (T X)).out
  rw [t]
  simp only [← mul_sum] at a
  rw [a,around_add,around_scale 13 fun _ _ _ _ => 1,around_add,around_rev (prismWalk G),
    around_count h,prism_around h] at b
  linarith only [b]

end Conway99.Correspondence
