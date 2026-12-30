module

public import Conway99.RationalSurfaces

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module

variable {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

def outerPoints (T : Finset V) : Finset V :=
  univ.filter fun x => x ∉ T ∧ ∀ y ∈ T, ¬ G.Adj x y

def outerFaces (T : Finset V) : Finset (Finset V) :=
  (outerPoints G T).powerset.filter fun f =>
    (f.card = 3 ∨ f.card = 4) ∧ ∀ x ∈ f, (f.filter (G.Adj x)).card = 2

def outerCycles (T : Finset V) : Submodule ℚ (↥(outerFaces G T) → ℚ) where
  carrier := {u | ∀ x y, G.Adj x y →
    ∑ f : ↥(outerFaces G T) with x ∈ f.val ∧ y ∈ f.val, u f = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v a b x y e
    simp only [Pi.add_apply, sum_add_distrib, a x y e, b x y e, add_zero]
  smul_mem' := by
    intro r u a x y e
    simp only [Pi.smul_apply, ← Finset.smul_sum, a x y e, smul_zero]

def OuterSurfaceBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T : Finset V, G.IsClique (T : Set V) → T.card = 3 →
      finrank ℚ (outerCycles G T) ≤ 100

open Rigidity Diagonal

variable {G} {T : Finset V} {x y z u v : V}

def triangleFringe (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :=
  univ.filter fun x => x ∉ T ∧ ∃ y ∈ T, G.Adj x y

lemma outer_mem : x ∈ outerPoints G T ↔ x ∉ T ∧ ∀ y ∈ T, ¬ G.Adj x y := by
  simp [outerPoints]

lemma fringe_mem : x ∈ triangleFringe G T ↔ x ∉ T ∧ ∃ y ∈ T, G.Adj x y := by
  simp [triangleFringe]

lemma outer_disjoint : Disjoint (outerPoints G T) (triangleFringe G T) := by
  refine disjoint_left.mpr fun x hx tx => ?_
  obtain ⟨_,y,hy,e⟩ := fringe_mem.mp tx
  exact (outer_mem.mp hx).2 y hy e

lemma fringe_mark (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) (x : V) :
    hit G T x = 2 * mark T x + mark (triangleFringe G T) x := by
  by_cases hx : x ∈ T
  · have e : T ∩ G.neighborFinset x = T.erase x := by
      ext y
      simp only [mem_inter, _root_.SimpleGraph.mem_neighborFinset,mem_erase]
      exact ⟨fun ⟨hy,xy⟩ => ⟨xy.ne.symm,hy⟩,fun ⟨n,hy⟩ => ⟨hy,t.1 hx hy n.symm⟩⟩
    rw [hit_eq,e,card_erase_of_mem hx,t.2]
    simp [mark,hx,fringe_mem]
  by_cases m : x ∈ triangleFringe G T
  · have p : 0 < hit G T x := hit_pos.mpr (fringe_mem.mp m).2
    have r := outsider h t hx
    simp [mark,hx,m]
    omega
  have n : ∀ y ∈ T, ¬ G.Adj x y := fun y hy e => m (fringe_mem.mpr ⟨hx,y,hy,e⟩)
  simp [mark,hx,m,hit_zero n]

lemma fringe_size (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    (triangleFringe G T).card = 36 := by
  have a := total h T
  simp_rw [fringe_mark h t] at a
  rw [sum_add_distrib, ← mul_sum, mark_sum, mark_sum, t.2] at a
  omega

lemma outer_size (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    (outerPoints G T).card = 60 := by
  have r : outerPoints G T ∪ triangleFringe G T = univ \ T := by
    ext x
    simp only [mem_union,outer_mem,fringe_mem,mem_sdiff,mem_univ,true_and]
    grind
  have c := congrArg Finset.card r
  rw [card_union_of_disjoint outer_disjoint,fringe_size h t,
    card_sdiff_of_subset (subset_univ _),card_univ,h.card,t.2] at c
  omega

lemma fringe_degree (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hx : x ∈ outerPoints G T) : hit G (triangleFringe G T) x = 6 := by
  obtain ⟨n,m⟩ := outer_mem.mp hx
  have c : ∑ y ∈ G.neighborFinset x, hit G T y = 6 := by
    change mass G (G.neighborFinset x) T = _
    rw [mass_symm]
    have q (y : V) (hy : y ∈ T) : hit G (G.neighborFinset x) y = 2 := by
      have far : y ∈ across G x :=
        mem_across.mpr ⟨fun e => n (e ▸ hy),m y hy⟩
      rw [hit_eq, ← common, two h far]
      norm_num
    rw [mass,sum_congr rfl q,sum_const,t.2]
    norm_num
  have s (y : V) (hy : y ∈ G.neighborFinset x) :
      hit G T y = if y ∈ triangleFringe G T then (1 : ℤ) else 0 := by
    have a : y ∉ T := fun e => m y e ((G.mem_neighborFinset _ _).mp hy)
    simp [fringe_mark h t, mark, a]
  rw [sum_congr rfl s, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at c
  have e : (G.neighborFinset x).filter (fun y => y ∈ triangleFringe G T) =
      triangleFringe G T ∩ G.neighborFinset x := by ext; simp [and_comm]
  rwa [hit_eq,← e]

def outerLabels (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :=
  outerPoints G T ∩ G.neighborFinset x

def fringeLabels (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :=
  triangleFringe G T ∩ G.neighborFinset x

lemma label_split (hx : x ∈ outerPoints G T) :
    outerLabels G T x ∪ fringeLabels G T x = G.neighborFinset x := by
  ext y
  simp only [outerLabels,fringeLabels,mem_union,mem_inter,_root_.SimpleGraph.mem_neighborFinset,
    outer_mem,fringe_mem]
  have e := (outer_mem.mp hx).2 y
  grind

lemma label_disjoint : Disjoint (outerLabels G T x) (fringeLabels G T x) :=
  outer_disjoint.mono inter_subset_left inter_subset_left

lemma fringe_label_size (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hx : x ∈ outerPoints G T) : (fringeLabels G T x).card = 6 := by
  have a := fringe_degree h t hx
  rw [hit_eq] at a
  exact_mod_cast a

lemma outer_label_size (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hx : x ∈ outerPoints G T) : (outerLabels G T x).card = 8 := by
  have a := congrArg Finset.card (label_split hx)
  rw [card_union_of_disjoint label_disjoint,fringe_label_size h t hx,
    SimpleGraph.card_neighborFinset_eq_degree,h.regular] at a
  omega

def cornerLabels (x : V) (f : ↥(outerFaces G T)) := f.val.filter (G.Adj x)

def cornerFaces (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :=
  univ.filter fun f : ↥(outerFaces G T) => x ∈ f.val

variable {f g : ↥(outerFaces G T)}

lemma corner_mem : f ∈ cornerFaces G T x ↔ x ∈ f.val := by simp [cornerFaces]

lemma corner_sub (f : ↥(outerFaces G T)) : f.val ⊆ outerPoints G T :=
  mem_powerset.mp (mem_filter.mp f.property).1

lemma corner_size (f : ↥(outerFaces G T)) : f.val.card = 3 ∨ f.val.card = 4 :=
  (mem_filter.mp f.property).2.1

lemma corner_pair (fx : x ∈ f.val) : (cornerLabels x f).card = 2 :=
  (mem_filter.mp f.property).2.2 x fx

lemma corner_hit (fx : x ∈ f.val) : hit G f.val x = 2 := by
  have r : f.val ∩ G.neighborFinset x = cornerLabels x f := by ext; simp [cornerLabels]
  rw [hit_eq,r,corner_pair fx]
  norm_num

lemma corner_subset (x : V) (f : ↥(outerFaces G T)) : cornerLabels x f ⊆ outerLabels G T x := by
  intro i hi
  obtain ⟨m,e⟩ := mem_filter.mp hi
  exact mem_inter.mpr ⟨corner_sub f m,(G.mem_neighborFinset _ _).mpr e⟩

lemma corner_nonedge (fx : x ∈ f.val) (fy : y ∈ f.val) (n : x ≠ y) (a : ¬ G.Adj x y) :
    f.val.card = 4 ∧ cornerLabels x f = (f.val.erase x).erase y := by
  have u : cornerLabels x f ⊆ (f.val.erase x).erase y := by
    intro w hw
    obtain ⟨fw,xw⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨fun e => a (e ▸ xw),mem_erase.mpr ⟨xw.ne.symm,fw⟩⟩
  have c := card_le_card u
  have cy : y ∈ f.val.erase x := mem_erase.mpr ⟨n.symm,fy⟩
  rw [corner_pair fx,card_erase_of_mem cy,card_erase_of_mem fx] at c
  have q := corner_size f
  refine ⟨by omega,eq_of_subset_of_card_le u ?_⟩
  rw [corner_pair fx,card_erase_of_mem cy,card_erase_of_mem fx]
  omega

lemma corner_diagonal (h : G.IsSRGWith 99 14 1 2) (fx : x ∈ f.val) (fy : y ∈ f.val)
    (n : x ≠ y) (a : ¬ G.Adj x y) : f.val = Diagonal.square G x y :=
  square_unique (mem_across.mpr ⟨n,a⟩) fx fy (corner_nonedge fx fy n a).1
    (corner_hit fx) (corner_hit fy) h

lemma corner_triangle (h : G.IsSRGWith 99 14 1 2) (fx : x ∈ f.val) (fy : y ∈ f.val)
    (fz : z ∈ f.val) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    f.val = {x,y,z} := by
  have e : ({y,z} : Finset V) = cornerLabels x f :=
    eq_of_subset_of_card_le
      (insert_subset (mem_filter.mpr ⟨fy,xy⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨fz,xz⟩)))
      (by rw [corner_pair fx]; simp [yz.ne])
  refine Subset.antisymm ?_ (insert_subset fx (insert_subset fy (singleton_subset_iff.mpr fz)))
  intro w fw
  by_contra o
  simp only [mem_insert,mem_singleton,not_or] at o
  have nw : ¬ G.Adj x w := by
    intro xw
    have m : w ∈ cornerLabels x f := mem_filter.mpr ⟨fw,xw⟩
    rw [← e] at m
    simp [o.2.1,o.2.2] at m
  have r := (corner_nonedge fw fx o.1 (fun wx => nw wx.symm)).2
  have wy : y ∈ cornerLabels w f := by rw [r]; simp [fy,xy.ne.symm, Ne.symm o.2.1]
  have wz : z ∈ cornerLabels w f := by rw [r]; simp [fz,xz.ne.symm, Ne.symm o.2.2]
  exact o.1 (Diagonal.unique h yz (mem_filter.mp wy).2.symm (mem_filter.mp wz).2.symm
    xy.symm xz.symm)

lemma outer_overlap (h : G.IsSRGWith 99 14 1 2) (f g : ↥(outerFaces G T)) (n : g ≠ f) :
    (f.val ∩ g.val).card ≤ 2 := by
  by_contra! e
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp e
  have adj {i j : V} (hi : i ∈ f.val ∩ g.val) (hj : j ∈ f.val ∩ g.val) (ij : i ≠ j) :
      G.Adj i j := by
    by_contra a
    obtain ⟨fi,gi⟩ := mem_inter.mp hi
    obtain ⟨fj,gj⟩ := mem_inter.mp hj
    exact n (Subtype.ext ((corner_diagonal h gi gj ij a).trans (corner_diagonal h fi fj ij a).symm))
  have a := adj hx hy xy
  have b := adj hx hz xz
  have c := adj hy hz yz
  obtain ⟨fx,gx⟩ := mem_inter.mp hx
  obtain ⟨fy,gy⟩ := mem_inter.mp hy
  obtain ⟨fz,gz⟩ := mem_inter.mp hz
  exact n (Subtype.ext ((corner_triangle h gx gy gz a b c).trans (corner_triangle h fx fy fz a b c).symm))

lemma corner_inj (h : G.IsSRGWith 99 14 1 2) (T : Finset V) (x : V) :
    Set.InjOn (cornerLabels (G := G) (T := T) x) ↑(cornerFaces G T x) := by
  intro f hf g hg e
  have fx := corner_mem.mp hf
  have gx := corner_mem.mp hg
  by_contra n
  have s : insert x (cornerLabels x f) ⊆ f.val ∩ g.val := by
    refine insert_subset (mem_inter.mpr ⟨fx,gx⟩) (subset_inter (filter_subset _ _) ?_)
    rw [e]
    exact filter_subset _ _
  have c := (card_le_card s).trans (outer_overlap h f g (Ne.symm n))
  rw [card_insert_of_notMem (by simp [cornerLabels]),corner_pair fx] at c
  omega

lemma outer_triangle (hx : x ∈ outerPoints G T) (hy : y ∈ outerPoints G T)
    (hz : z ∈ outerPoints G T) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    {x,y,z} ∈ outerFaces G T := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx
    (insert_subset hy (singleton_subset_iff.mpr hz))), Or.inl ?_, ?_⟩
  · simp [xy.ne, xz.ne, yz.ne]
  intro w hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;>
    simp [filter_insert,filter_singleton,xy,xz,yz,xy.symm,xz.symm,yz.symm,xy.ne,xz.ne,yz.ne]

lemma outer_square (h : G.IsSRGWith 99 14 1 2)
    (hx : x ∈ outerPoints G T) (hy : y ∈ outerPoints G T)
    (hz : z ∈ outerPoints G T) (hw : u ∈ outerPoints G T)
    (xy : G.Adj x y) (xz : G.Adj x z) (wy : G.Adj u y) (wz : G.Adj u z)
    (n : y ≠ z) (d : x ≠ u) : {x,u,y,z} ∈ outerFaces G T := by
  have xw : ¬ G.Adj x u := fun a => n (Diagonal.unique h a xy wy xz wz)
  have wx : ¬ G.Adj u x := fun a => xw a.symm
  have yz : ¬ G.Adj y z := fun a => d (Diagonal.unique h a xy.symm xz.symm wy.symm wz.symm)
  have zy : ¬ G.Adj z y := fun a => yz a.symm
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (insert_subset hw
    (insert_subset hy (singleton_subset_iff.mpr hz)))), Or.inr ?_, ?_⟩
  · simp [d,xy.ne,xz.ne,wy.ne,wz.ne,n]
  intro w m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl <;>
    simp [filter_insert,filter_singleton,xy,xz,wy,wz,xy.symm,xz.symm,wy.symm,wz.symm,xw,wx,yz,zy,d,n]

lemma other_common (h : G.IsSRGWith 99 14 1 2) (n : y ≠ z) (m : ¬ G.Adj y z) (x : V) :
    ∃ u, x ≠ u ∧ G.Adj u y ∧ G.Adj u z := by
  have e := two h (mem_across.mpr ⟨n,m⟩)
  obtain ⟨a,ha,b,hb,d⟩ := one_lt_card.mp (show 1 < (common G y z).card by omega)
  obtain ⟨ya,za⟩ := mem_common.mp ha
  obtain ⟨yb,zb⟩ := mem_common.mp hb
  by_cases k : x = a
  · exact ⟨b,k ▸ d,yb.symm,zb.symm⟩
  exact ⟨a,k,ya.symm,za.symm⟩

lemma second_unique (h : G.IsSRGWith 99 14 1 2) (n : x ≠ u)
    (xy : G.Adj x y) (uy : G.Adj u y) (xz : G.Adj x z) (uz : G.Adj u z)
    (xv : G.Adj x v) (uv : G.Adj u v) (d : z ≠ y) (r : v ≠ y) : z = v := by
  have e := two_eq h n d xz uz xy uy
  have m : v ∈ common G x u := mem_common.mpr ⟨xv,uv⟩
  rw [e,mem_insert,mem_singleton] at m
  exact (m.resolve_right r).symm

lemma outer_label_mem : y ∈ outerLabels G T x ↔ y ∈ outerPoints G T ∧ G.Adj x y := by
  simp [outerLabels]

lemma corner_covered (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hx : x ∈ outerPoints G T) (my : y ∈ outerLabels G T x) :
    ∃ f ∈ cornerFaces G T x, y ∈ cornerLabels x f := by
  by_contra! p
  obtain ⟨hy,xy⟩ := outer_label_mem.mp my
  have q (z : V) (hz : z ∈ (outerLabels G T x).erase y) :
      ∃ u ∈ fringeLabels G T y, G.Adj u z := by
    obtain ⟨n,hz⟩ := mem_erase.mp hz
    obtain ⟨oz,xz⟩ := outer_label_mem.mp hz
    have m : ¬ G.Adj y z := by
      intro yz
      let g : ↥(outerFaces G T) := ⟨_,outer_triangle hx hy oz xy xz yz⟩
      exact p g (corner_mem.mpr (by simp [g])) (mem_filter.mpr ⟨by simp [g],xy⟩)
    obtain ⟨u,d,uy,uz⟩ := other_common h n.symm m x
    have ou : u ∉ outerPoints G T := by
      intro r
      let g : ↥(outerFaces G T) := ⟨_,outer_square h hx hy oz r xy xz uy uz n.symm d⟩
      exact p g (corner_mem.mpr (by simp [g])) (mem_filter.mpr ⟨by simp [g],xy⟩)
    have a : u ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).mpr uy.symm
    rw [← label_split hy,mem_union] at a
    exact ⟨u,a.resolve_left (fun b => ou (mem_inter.mp b).1),uz⟩
  let _ : Nonempty V := ⟨x⟩
  choose! w mw aw using q
  have k : Set.InjOn w ↑((outerLabels G T x).erase y) := by
    intro z hz v hv e
    have u := mw z hz
    have d : x ≠ w z := fun a =>
      disjoint_left.mp outer_disjoint hx (a ▸ (mem_inter.mp u).1)
    exact second_unique h d xy ((G.mem_neighborFinset _ _).mp (mem_inter.mp u).2).symm
      (outer_label_mem.mp (mem_erase.mp hz).2).2 (aw z hz)
      (outer_label_mem.mp (mem_erase.mp hv).2).2 (e.symm ▸ aw v hv)
      (mem_erase.mp hz).1 (mem_erase.mp hv).1
  have r := card_le_card_of_injOn w (fun z hz => mw z hz) k
  rw [card_erase_of_mem my,outer_label_size h t hx,fringe_label_size h t hy] at r
  omega

end Conway99.Correspondence
