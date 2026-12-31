module

public import Conway99.OuterPeriods
public import Conway99.ThinProjection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport TriangleForest Rigidity Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T S : Finset V} {x y z u v : V} {B : Matrix V V ℚ}

def triangleEdges (G : _root_.SimpleGraph V) : Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X.IsSymm ∧ (∀ ⦃i j⦄, ¬ G.Adj i j → X i j = 0) ∧
    ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → G.Adj j k → X i j + X j k + X k i = 0}
  zero_mem' := by exact ⟨Matrix.isSymm_zero, by simp⟩
  add_mem' := by
    intro X Y p q
    refine ⟨p.1.add q.1,fun i j a => by simp [p.2.1 a,q.2.1 a],?_⟩
    intro i j k a b c
    simp only [Matrix.add_apply]
    linarith only [p.2.2 a b c,q.2.2 a b c]
  smul_mem' := by
    intro r X p
    refine ⟨p.1.smul r,fun i j a => by simp [p.2.1 a],?_⟩
    intro i j k a b c
    simp [← mul_add,p.2.2 a b c]

def outerChanges (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X ∈ triangleEdges G ∧ ∀ i ∈ outerPoints G T, ∀ j ∈ outerPoints G T, X i j = 0}
  zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
  add_mem' := by
    intro X Y p q
    exact ⟨Submodule.add_mem _ p.1 q.1,fun i hi j hj => by simp [p.2 i hi j hj,q.2 i hi j hj]⟩
  smul_mem' := by
    intro r X p
    exact ⟨Submodule.smul_mem _ r p.1,fun i hi j hj => by simp [p.2 i hi j hj]⟩

def outerLoads (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :=
  (outerChanges G T).map (loads V)

def OuterLoadBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T : Finset V, G.IsNClique 3 T →
      97 ≤ finrank ℚ (outerLoads G T)

def OuterExtensionBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T : Finset V, G.IsNClique 3 T →
      finrank ℚ (triangleEdges G) ≤ finrank ℚ ↥(thinEdges G ⊔ outerChanges G T) + 1

lemma outer_degree (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hx : x ∈ outerPoints G T) : hit G (outerPoints G T) x = 8 := by
  rw [hit_eq,← outerLabels,outer_label_size h t hx]
  norm_num

omit [Fintype V] [DecidableEq V] in
lemma mass_constant {U : Finset V} {n : ℤ} (e : ∀ i ∈ S, hit G U i = n) :
    mass G U S = S.card * n := by
  rw [mass_symm,mass,sum_congr rfl e,sum_const,nsmul_eq_mul]

lemma outer_mass (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) (s : S ⊆ outerPoints G T) :
    12 * mass G S S ≤ 36 * (S.card : ℤ) + (S.card : ℤ)^2 := by
  let O := outerPoints G T
  let U := triangleFringe G T
  let r (i : V) := 12 * hit G S i - 36 * mark S i
  have a : ∑ i ∈ O, hit G S i = (S.card : ℤ) * 8 :=
    mass_constant (fun i hi => outer_degree h t (s hi))
  have b : ∑ i ∈ U, hit G S i = (S.card : ℤ) * 6 :=
    mass_constant (fun i hi => fringe_degree h t (s hi))
  have c : ∑ i ∈ O, mark S i = (S.card : ℤ) := by
    simp [mark,sum_ite_mem,show O ∩ S = S from inter_eq_right.mpr s]
  have d : ∑ i ∈ U, mark S i = 0 := by
    exact sum_eq_zero fun i hi => mark_zero S fun m => disjoint_left.mp outer_disjoint (s m) hi
  have e : ∑ i ∈ O, r i = 60 * (S.card : ℤ) := by
    unfold r
    rw [sum_sub_distrib,← mul_sum,← mul_sum,a,c]
    ring
  have f : ∑ i ∈ U, r i = 72 * (S.card : ℤ) := by
    unfold r
    rw [sum_sub_distrib,← mul_sum,← mul_sum,b,d]
    ring
  have u : 60 * (S.card : ℤ)^2 ≤ ∑ i ∈ O, r i ^ 2 := by
    have q := sum_mul_sq_le_sq_mul_sq O (fun _ => (1 : ℤ)) r
    simp only [one_mul,e,one_pow,sum_const,nsmul_eq_mul,mul_one,show O.card = 60 from outer_size h t] at q
    push_cast at q
    linarith
  have v : 144 * (S.card : ℤ)^2 ≤ ∑ i ∈ U, r i ^ 2 := by
    have q := sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℤ)) r
    simp only [one_mul,f,one_pow,sum_const,nsmul_eq_mul,mul_one,show U.card = 36 from fringe_size h t] at q
    push_cast at q
    linarith
  have z : 60 * (S.card : ℤ)^2 + 144 * (S.card : ℤ)^2 ≤ ∑ i, r i ^ 2 := by
    refine le_trans (add_le_add u v) ?_
    rw [← sum_union (show Disjoint O U from outer_disjoint)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have g : ∑ i, hit G S i ^ 2 = 12 * (S.card : ℤ) + 2 * (S.card : ℤ)^2 - mass G S S := by
    have p := moment h S S
    rw [inter_self] at p
    simp_rw [sq]
    linarith
  have w : ∑ i, mark S i ^ 2 = (S.card : ℤ) := by
    have a (i : V) : mark S i ^ 2 = mark S i := by unfold mark; split <;> norm_num
    simp_rw [a,mark_sum]
  have k (i : V) : r i ^ 2 = 144 * hit G S i ^ 2 + 1296 * mark S i ^ 2 -
      864 * (mark S i * hit G S i) := by unfold r; ring
  simp_rw [k, sum_sub_distrib, sum_add_distrib, ← mul_sum, g, w, sum_mark_hit] at z
  linarith

lemma transfer_impulse (h : G.IsSRGWith 99 14 1 2)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    impulse x z y z ∈ triangleEdges G := by
  refine ⟨impulse_symm _ _ _ _,?_,?_⟩
  · intro i j n
    simp only [impulse,Matrix.sub_apply,Matrix.add_apply,Matrix.single_apply]
    have a := xz.symm
    have b := yz.symm
    grind
  have r {i j : V} (zi : G.Adj z i) (zj : G.Adj z j) (ij : G.Adj i j) :
      impulse x z y z z i + impulse x z y z i j + impulse x z y z j z = 0 := by
    by_cases ix : i = x
    · subst i
      have jy := Diagonal.unique h zi zj ij yz.symm xy
      subst j
      simp [impulse,xy.ne,xz.ne,yz.ne,xy.ne.symm,xz.ne.symm,yz.ne.symm]
    by_cases iy : i = y
    · subst i
      have jx := Diagonal.unique h zi zj ij xz.symm xy.symm
      subst j
      simp [impulse,xy.ne,xz.ne,yz.ne,xy.ne.symm,xz.ne.symm,yz.ne.symm]
    have jx : j ≠ x := by
      rintro rfl
      exact iy (Diagonal.unique h zj zi ij.symm yz.symm xy)
    have jy : j ≠ y := by
      rintro rfl
      exact ix (Diagonal.unique h zj zi ij.symm xz.symm xy.symm)
    simp [impulse,Ne.symm ix,Ne.symm iy,jx.symm,jy.symm,xz.ne,yz.ne]
  intro i j k ij ik jk
  by_cases a : i = z
  · subst i; exact r ij ik jk
  by_cases b : j = z
  · subst j; linarith only [r jk ij.symm ik.symm]
  by_cases c : k = z
  · subst k; linarith only [r ik.symm jk.symm ij]
  simp [impulse,Ne.symm a,Ne.symm b,Ne.symm c]

def loadLinked (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x y : V) :=
  Pi.single x 1 - Pi.single y 1 ∈ outerLoads G T

lemma loadLinked.refl (x : V) : loadLinked G T x x := by
  unfold loadLinked
  rw [sub_self]
  exact Submodule.zero_mem _

lemma loadLinked.symm (e : loadLinked G T x y) : loadLinked G T y x := by
  simpa only [loadLinked,neg_sub] using (outerLoads G T).neg_mem e

lemma loadLinked.trans (e : loadLinked G T x y) (f : loadLinked G T y z) :
    loadLinked G T x z := by
  simpa only [loadLinked,sub_add_sub_cancel] using (outerLoads G T).add_mem e f

lemma transfer_link (h : G.IsSRGWith 99 14 1 2)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (a : x ∉ outerPoints G T ∨ z ∉ outerPoints G T)
    (b : y ∉ outerPoints G T ∨ z ∉ outerPoints G T) : loadLinked G T x y := by
  refine ⟨impulse x z y z,⟨transfer_impulse h xy xz yz,?_⟩,?_⟩
  · intro i hi j hj
    simp only [impulse,Matrix.sub_apply,Matrix.add_apply,Matrix.single_apply]
    grind
  rw [impulse_load]
  abel

lemma load_edge (h : G.IsSRGWith 99 14 1 2) (xy : G.Adj x y)
    (a : x ∉ outerPoints G T) (b : y ∉ outerPoints G T) : loadLinked G T x y := by
  obtain ⟨z,xz,yz,_⟩ := one_parent h xy
  exact transfer_link h xy xz yz (.inl a) (.inl b)

lemma load_root (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (xu : u ∈ T) (a : x ∉ outerPoints G T) : loadLinked G T u x := by
  have n {i : V} (hi : i ∈ T) : i ∉ outerPoints G T := fun m => (outer_mem.mp m).1 hi
  have c {i : V} (hi : i ∈ T) : loadLinked G T u i := by
    by_cases q : u = i
    · subst i; exact loadLinked.refl _
    exact load_edge h (t.1 xu hi q) (n xu) (n hi)
  by_cases m : x ∈ T
  · exact c m
  rw [outer_mem] at a
  push Not at a
  obtain ⟨y,hy,xy⟩ := a m
  exact (c hy).trans (load_edge h xy.symm (n hy) (fun d => (outer_mem.mp d).2 y hy xy))

noncomputable def transferClass (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (x : V) : Finset V := by
  classical
  exact univ.filter (loadLinked G T x)

lemma transfer_mem : y ∈ transferClass G T x ↔ loadLinked G T x y := by
  classical
  simp [transferClass]

lemma transfer_inside (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) (m : u ∈ T)
    (a : ¬ loadLinked G T u x) : transferClass G T x ⊆ outerPoints G T := by
  intro i hi
  by_contra e
  exact a ((load_root h t m e).trans (transfer_mem.mp hi).symm)

lemma transfer_degree (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) (m : u ∈ T)
    (a : ¬ loadLinked G T u x) (my : y ∈ transferClass G T x) :
    6 ≤ hit G (transferClass G T x) y := by
  have hy := transfer_inside h t m a my
  have s (z : V) (hz : z ∈ fringeLabels G T y) :
      ∃ w ∈ transferClass G T x ∩ G.neighborFinset y, G.Adj z w := by
    obtain ⟨f,n⟩ := mem_inter.mp hz
    have r : z ∉ outerPoints G T := fun e => disjoint_left.mp outer_disjoint e f
    have yz := (G.mem_neighborFinset _ _).mp n
    obtain ⟨w,yw,zw,_⟩ := one_parent h yz
    have l := transfer_link h yw yz zw.symm (.inr r) (.inr r)
    exact ⟨w,mem_inter.mpr ⟨transfer_mem.mpr ((transfer_mem.mp my).trans l),
      (G.mem_neighborFinset _ _).mpr yw⟩,zw⟩
  let _ : Nonempty V := ⟨x⟩
  choose! w mw zw using s
  have i : Set.InjOn w ↑(fringeLabels G T y) := by
    intro z hz v hv e
    have yw := (G.mem_neighborFinset _ _).mp (mem_inter.mp (mw z hz)).2
    exact Diagonal.unique h yw ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).2)
      (zw z hz).symm ((G.mem_neighborFinset _ _).mp (mem_inter.mp hv).2) (e.symm ▸ (zw v hv).symm)
  have c := card_le_card_of_injOn w (fun z hz => mw z hz) i
  rw [fringe_label_size h t hy] at c
  rw [hit_eq]
  exact_mod_cast c

theorem transfer_size (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) (m : u ∈ T)
    (a : ¬ loadLinked G T u x) : 36 ≤ (transferClass G T x).card := by
  let S := transferClass G T x
  have p : 0 < S.card := card_pos.mpr ⟨x,transfer_mem.mpr (loadLinked.refl x)⟩
  have q : ∑ _y ∈ S, (6 : ℤ) ≤ mass G S S := sum_le_sum (fun _ my => transfer_degree h t m a my)
  rw [sum_const,nsmul_eq_mul] at q
  have b : 12 * mass G S S ≤ 36 * (S.card : ℤ) + (S.card : ℤ)^2 :=
    outer_mass h t (transfer_inside h t m a)
  have c : (0 : ℤ) < S.card := by exact_mod_cast p
  have r : (S.card : ℤ) * 36 ≤ (S.card : ℤ) * S.card := by linarith
  exact_mod_cast le_of_mul_le_mul_left r c

theorem load_two_classes (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) (m : u ∈ T) :
    ∃ v, ∀ x, loadLinked G T u x ∨ loadLinked G T v x := by
  by_cases e : ∀ x, loadLinked G T u x
  · exact ⟨u,fun x => .inl (e x)⟩
  push Not at e
  obtain ⟨v,hv⟩ := e
  refine ⟨v,fun x => ?_⟩
  by_contra! p
  have d : Disjoint (transferClass G T v) (transferClass G T x) :=
    disjoint_left.mpr fun i hi mi => p.2 ((transfer_mem.mp hi).trans (transfer_mem.mp mi).symm)
  have c := card_le_card (union_subset (transfer_inside h t m hv) (transfer_inside h t m p.1))
  rw [card_union_of_disjoint d,outer_size h t] at c
  have r := transfer_size h t m hv
  have q := transfer_size h t m p.1
  omega

theorem outer_load_bound : OuterLoadBound := by
  intro V _ _ G _ h T t
  obtain ⟨u,mu⟩ := card_pos.mp (show T.card > 0 by rw [t.2]; norm_num)
  obtain ⟨v,e⟩ := load_two_classes h t mu
  let L := outerLoads G T
  let a := Pi.basisFun ℚ V
  let U := Submodule.span ℚ {a u}
  let W := Submodule.span ℚ {a v}
  have eq : L ⊔ U ⊔ W = ⊤ := by
    refine top_unique ?_
    rw [← a.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change a i ∈ L ⊔ U ⊔ W
    have l : L ≤ L ⊔ U ⊔ W := le_sup_left.trans le_sup_left
    rcases e i with p | p
    · have r : a u - a i ∈ L := by simp only [a,Pi.basisFun_apply]; exact p
      have q : U ≤ L ⊔ U ⊔ W := le_sup_right.trans le_sup_left
      have x : a u ∈ L ⊔ U ⊔ W := q (Submodule.subset_span (by simp))
      simpa only [sub_sub_cancel] using (L ⊔ U ⊔ W).sub_mem x (l r)
    have r : a v - a i ∈ L := by simp only [a,Pi.basisFun_apply]; exact p
    have q : W ≤ L ⊔ U ⊔ W := le_sup_right
    have x : a v ∈ L ⊔ U ⊔ W := q (Submodule.subset_span (by simp))
    simpa only [sub_sub_cancel] using (L ⊔ U ⊔ W).sub_mem x (l r)
  have f : finrank ℚ U = 1 := finrank_span_singleton (a.ne_zero u)
  have g : finrank ℚ W = 1 := finrank_span_singleton (a.ne_zero v)
  have s := Submodule.finrank_sup_add_finrank_inf_eq L U
  have b := Submodule.finrank_sup_add_finrank_inf_eq (L ⊔ U) W
  rw [eq, finrank_top,finrank_pi,h.card] at b
  change 97 ≤ finrank ℚ L
  omega

lemma triangle_edge_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (triangleEdges G) = 462 := by
  have e : LinearMap.IsProj (triangleEdges G) (trim G) := by
    exact ⟨fun X => ⟨trim_symm X,fun _ _ m => trim_off X m,fun _ _ _ => trim_triangle h X⟩,
      fun X p => trim_fixed h p.1 p.2.1 p.2.2⟩
  have b := e.trace
  rw [trim_trace h] at b
  exact_mod_cast b.symm

lemma thin_load_free (h : G.IsSRGWith 99 14 1 2) (p : B ∈ thinEdges G) :
    loads V B = 0 := by
  have q := thin_characterization h p
  rw [← thin_fixed h q, thin_loads h]

theorem outer_extension_bound : OuterExtensionBound := by
  intro V _ _ G _ h T t
  let S := thinEdges G ⊔ outerChanges G T
  have a : outerLoads G T ≤ S.map (loads V) := Submodule.map_mono le_sup_right
  have b : thinEdges G ≤ S ⊓ LinearMap.ker (loads V) := by
    exact le_inf le_sup_left fun _ m => LinearMap.mem_ker.mpr (thin_load_free h m)
  have x := Submodule.finrank_mono a
  have y := Submodule.finrank_mono b
  have k := outer_load_bound h T t
  have d := thin_rank h
  have r := restrict_rank S (loads V)
  change finrank ℚ (triangleEdges G) ≤ finrank ℚ S + 1
  rw [triangle_edge_rank h]
  omega

end Conway99.Correspondence
