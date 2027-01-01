module

public import Conway99.OuterFaces
public import Conway99.OuterLinks

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Rigidity Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {x y z u v : V} {f g : ↥(outerFaces G T)}

def missingPair (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x u : V) :=
  outerLabels G T x ∩ G.neighborFinset u

def missingSites (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :=
  (triangleFringe G T \ fringeLabels G T x).filter fun u => (missingPair G T x u).card = 2

def cornerTriangles (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :=
  (cornerFaces G T x).filter fun f => f.val.card = 3

lemma missing_mem : y ∈ missingPair G T x u ↔ y ∈ outerLabels G T x ∧ G.Adj u y := by
  simp [missingPair]

lemma missing_out (mu : u ∈ missingSites G T x) : u ∉ outerPoints G T :=
  fun e => disjoint_left.mp outer_disjoint e (mem_sdiff.mp (mem_filter.mp mu).1).1

lemma missing_inj (h : G.IsSRGWith 99 14 1 2) (hx : x ∈ outerPoints G T) :
    Set.InjOn (missingPair G T x) ↑(missingSites G T x) := by
  intro u hu v hv e
  have c := (mem_filter.mp hu).2
  obtain ⟨y,my,z,mz,n⟩ := one_lt_card.mp (show 1 < (missingPair G T x u).card by omega)
  obtain ⟨a,uy⟩ := missing_mem.mp my
  obtain ⟨b,uz⟩ := missing_mem.mp mz
  have vy := (missing_mem.mp (e ▸ my : y ∈ missingPair G T x v)).2
  have vz := (missing_mem.mp (e ▸ mz : z ∈ missingPair G T x v)).2
  exact second_unique h n (outer_label_mem.mp a).2.symm (outer_label_mem.mp b).2.symm
    uy.symm uz.symm vy.symm vz.symm (fun d => missing_out hu (d ▸ hx))
      (fun d => missing_out hv (d ▸ hx))

lemma missing_excludes (h : G.IsSRGWith 99 14 1 2) (hx : x ∈ outerPoints G T)
    (mu : u ∈ missingSites G T x) (f : ↥(outerFaces G T)) :
    missingPair G T x u ≠ cornerLabels x f := by
  intro e
  have c := (mem_filter.mp mu).2
  obtain ⟨y,my,z,mz,n⟩ := one_lt_card.mp (show 1 < (missingPair G T x u).card by omega)
  have fy := (mem_filter.mp (e ▸ my : y ∈ cornerLabels x f)).1
  have fz := (mem_filter.mp (e ▸ mz : z ∈ cornerLabels x f)).1
  obtain ⟨a,uy⟩ := missing_mem.mp my
  obtain ⟨b,uz⟩ := missing_mem.mp mz
  have yz : ¬ G.Adj y z := fun yz => missing_out mu
    ((Diagonal.unique h yz uy.symm uz.symm (outer_label_mem.mp a).2.symm
      (outer_label_mem.mp b).2.symm).symm ▸ hx)
  have m : u ∈ f.val := by
    rw [corner_diagonal h fy fz n yz]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_common.mpr ⟨uy.symm,uz.symm⟩))
  exact missing_out mu (corner_sub f m)

lemma corner_packing (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) (hx : x ∈ outerPoints G T) :
    (missingSites G T x).card + (cornerFaces G T x).card ≤ 28 := by
  let M := (missingSites G T x).image (missingPair G T x)
  let A := (cornerFaces G T x).image (cornerLabels (G := G) (T := T) x)
  have d : Disjoint M A := by
    refine disjoint_left.mpr fun r hr ar => ?_
    obtain ⟨u,mu,rfl⟩ := mem_image.mp hr
    obtain ⟨f,_,e⟩ := mem_image.mp ar
    exact missing_excludes h hx mu f e.symm
  have b : M ∪ A ⊆ (outerLabels G T x).powersetCard 2 := by
    intro r hr
    rcases mem_union.mp hr with mr | ar
    · obtain ⟨u,mu,rfl⟩ := mem_image.mp mr
      exact mem_powersetCard.mpr ⟨inter_subset_left,(mem_filter.mp mu).2⟩
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ar
    exact mem_powersetCard.mpr ⟨corner_subset x f,corner_pair (corner_mem.mp hf)⟩
  have r := card_le_card b
  rw [card_union_of_disjoint d,card_powersetCard,outer_label_size h t hx] at r
  unfold M A at r
  rw [card_image_iff.mpr (missing_inj h hx),card_image_iff.mpr (corner_inj h T x)] at r
  exact r

lemma missing_mass (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hx : x ∈ outerPoints G T) :
    48 ≤ 30 + ((missingSites G T x).card : ℤ) + mass G (fringeLabels G T x) (outerLabels G T x) := by
  let L := outerLabels G T x
  let U := triangleFringe G T
  let D := fringeLabels G T x
  have du : D ⊆ U := inter_subset_left
  have c : (U \ D).card = 30 := by
    rw [card_sdiff_of_subset du,fringe_size h t,fringe_label_size h t hx]
  have r : mass G U L = 48 := by
    rw [mass_symm,mass, sum_congr rfl (fun y hy => fringe_degree h t (outer_label_mem.mp hy).1),
      sum_const,outer_label_size h t hx]
    norm_num
  have q (u : V) (hu : u ∈ U \ D) :
      hit G L u ≤ 1 + if (missingPair G T x u).card = 2 then 1 else 0 := by
    obtain ⟨mu,nu⟩ := mem_sdiff.mp hu
    have e : u ∈ across G x := mem_across.mpr
      ⟨fun a => disjoint_left.mp outer_disjoint hx (a ▸ mu),
        fun a => nu (mem_inter.mpr ⟨mu,(G.mem_neighborFinset _ _).mpr a⟩)⟩
    have s : missingPair G T x u ⊆ common G x u := inter_subset_inter inter_subset_right Subset.rfl
    have p := (card_le_card s).trans_eq (two h e)
    rw [hit_eq]
    change ((missingPair G T x u).card : ℤ) ≤ _
    split <;> omega
  have a := sum_le_sum q
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one,mul_one,c] at a
  change mass G (U \ D) L ≤ (↑(30 : ℕ) : ℤ) + (missingSites G T x).card at a
  have p : mass G (U \ D) L + mass G D L = mass G U L := sum_sdiff (f := hit G L) du
  rw [r] at p
  change (48 : ℤ) ≤ _ + mass G D L
  omega

lemma corner_three_pair (hf : f ∈ cornerTriangles G T x) (my : y ∈ cornerLabels x f) :
    ∃ z ∈ cornerLabels x f, G.Adj y z := by
  obtain ⟨m,c⟩ := mem_filter.mp hf
  have fx := corner_mem.mp m
  have fy := (mem_filter.mp my).1
  have q := corner_pair fx
  have r : 0 < ((cornerLabels x f).erase y).card := by rw [card_erase_of_mem my,q]; norm_num
  obtain ⟨z,mz⟩ := card_pos.mp r
  obtain ⟨zy,lz⟩ := mem_erase.mp mz
  refine ⟨z,lz,?_⟩
  by_contra n
  have s := (corner_nonedge fy (mem_filter.mp lz).1 zy.symm n).1
  omega

lemma corner_three_mass (h : G.IsSRGWith 99 14 1 2) (T : Finset V) (x : V) :
    2 * ((cornerTriangles G T x).card : ℤ) ≤ mass G (outerLabels G T x) (outerLabels G T x) := by
  let A := cornerTriangles G T x
  let l := cornerLabels (G := G) (T := T) x
  let L := outerLabels G T x
  have d : (↑A : Set _).PairwiseDisjoint l := by
    intro f mf g mg n
    refine disjoint_left.mpr fun y fy gy => ?_
    have fx := corner_mem.mp (mem_filter.mp mf).1
    have gx := corner_mem.mp (mem_filter.mp mg).1
    obtain ⟨z,mz,yz⟩ := corner_three_pair mf fy
    obtain ⟨w,mw,yw⟩ := corner_three_pair mg gy
    obtain ⟨hy,xy⟩ := mem_filter.mp fy
    obtain ⟨fz,xz⟩ := mem_filter.mp mz
    obtain ⟨gw,xw⟩ := mem_filter.mp mw
    have e := Diagonal.unique h xy xz yz xw yw
    subst w
    exact n (Subtype.ext ((corner_triangle h fx hy fz xy xz yz).trans
      (corner_triangle h gx (mem_filter.mp gy).1 gw xy xz yz).symm))
  have sub : A.biUnion l ⊆ L := by
    intro y my
    obtain ⟨f,_,fy⟩ := mem_biUnion.mp my
    exact corner_subset x f fy
  have r : (A.biUnion l).card = A.card * 2 := by
    have e (f : ↥(outerFaces G T)) (mf : f ∈ A) : (l f).card = 2 :=
      corner_pair (corner_mem.mp (mem_filter.mp mf).1)
    rw [card_biUnion d, sum_congr rfl e,sum_const,smul_eq_mul]
  have s : ∑ _y ∈ A.biUnion l, (1 : ℤ) ≤ ∑ y ∈ L, hit G L y := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => hit_nonneg _ _))
    intro y my
    obtain ⟨f,mf,fy⟩ := mem_biUnion.mp my
    obtain ⟨z,mz,yz⟩ := corner_three_pair mf fy
    exact Int.add_one_le_of_lt (hit_pos.mpr ⟨z,corner_subset x f mz,yz⟩)
  rw [sum_const,r,nsmul_eq_mul] at s
  change 2 * (A.card : ℤ) ≤ ∑ y ∈ L, hit G L y
  omega

theorem outer_face_counts (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hx : x ∈ outerPoints G T) :
    (cornerFaces G T x).card ≤ 16 ∧
    (cornerFaces G T x).card + 2 * (cornerTriangles G T x).card ≤ 18 := by
  have a := missing_mass h t hx
  have b := corner_packing h t hx
  have c := corner_three_mass h T x
  have l : outerLabels G T x ⊆ G.neighborFinset x := inter_subset_right
  have d : fringeLabels G T x ⊆ G.neighborFinset x := inter_subset_right
  have m := mass_le d l h
  rw [fringe_label_size h t hx] at m
  have r := Diagonal.adjacent_mass h l
  rw [← label_split hx,mass_union label_disjoint, mass_symm (outerLabels G T x) (fringeLabels G T x),
    outer_label_size h t hx] at r
  omega

def outerLinkCycles (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :=
  linkCycles (cornerFaces G T x) (cornerLabels (G := G) (T := T) x) (outerLabels G T x)

theorem outer_corner_charge (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hx : x ∈ outerPoints G T) :
    ∑ f ∈ cornerFaces G T x, cornerCharge f.val.card (faceMass (outerLinkCycles G T x) f) ≤ 5/3 := by
  have a : OuterLink (cornerFaces G T x) (cornerLabels (G := G) (T := T) x)
      (outerLabels G T x) :=
    ⟨outer_label_size h t hx, fun f _ => corner_subset x f,
      fun _ m => corner_pair (corner_mem.mp m),corner_inj h T x,fun _ m => corner_covered h t hx m⟩
  obtain ⟨q,r⟩ := outer_face_counts h t hx
  exact a.charge (fun f => f.val.card) (fun f _ => corner_size f) q r

lemma outer_slice (x : V) (w : outerCycles G T) :
    faceSlice (fun f : ↥(outerFaces G T) => f.val) x w.val ∈ outerLinkCycles G T x := by
  constructor
  · intro f m
    simp [faceSlice,← corner_mem,m]
  intro y my
  have xy := (outer_label_mem.mp my).2
  have s : ((cornerFaces G T x).filter fun f => y ∈ cornerLabels x f) =
      (univ.filter fun f : ↥(outerFaces G T) => x ∈ f.val ∧ y ∈ f.val) := by
    ext f
    simp [cornerFaces,cornerLabels,xy]
  rw [s]
  refine Eq.trans (sum_congr rfl ?_) (w.property x y xy)
  intro f mf
  exact ite_eq_left (mem_filter.mp mf).2.1

theorem outer_surface_bound : OuterSurfaceBound := by
  intro V _ _ G _ h T cl sz
  have t : G.IsNClique 3 T := ⟨cl,sz⟩
  have q := projected_face_bound (outerCycles G T) (fun f : ↥(outerFaces G T) => f.val)
    (outerLinkCycles G T) (outerPoints G T) (fun _ => 5/3) corner_sub
    (fun f => by have r := corner_size f; omega) (outer_overlap h)
    (fun x _ => outer_slice x) (fun _ hx => outer_corner_charge h t hx)
  rw [sum_const,nsmul_eq_mul,outer_size h t] at q
  exact_mod_cast (show (finrank ℚ (outerCycles G T) : ℚ) ≤ 100 by linarith)

end Conway99.Correspondence
