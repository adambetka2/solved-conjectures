module

public import Conway99.SlideRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Rigidity Diagonal CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j x y z u v : V} {S T : Finset V}

def wedgeArms (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  common G x y ∪ tips G x y

def wedgeNodes (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Finset (V × Finset V) :=
  univ.biUnion fun x => (across G x).image fun y => (x,wedgeArms G x y)

def wedgeGraph (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    _root_.SimpleGraph ↥(wedgeNodes G) where
  Adj a b := b.val.1 ∈ across G a.val.1 ∧ a.val.2 = wedgeArms G a.val.1 b.val.1 ∧
    b.val.2 = wedgeArms G b.val.1 a.val.1
  symm := ⟨fun _ _ p => ⟨reverse p.1,p.2.2,p.2.1⟩⟩
  loopless := ⟨fun _ p => (mem_across.mp p.1).1 rfl⟩

instance wedgeGraphDec (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (wedgeGraph G).Adj := fun a b => by
  change Decidable (b.val.1 ∈ across G a.val.1 ∧ a.val.2 = wedgeArms G a.val.1 b.val.1 ∧
    b.val.2 = wedgeArms G b.val.1 a.val.1)
  infer_instance

def WedgeCount : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → (wedgeNodes G).card = 2079 ∧
      (∀ a, (wedgeGraph G).degree a = 4) ∧ (wedgeGraph G).edgeFinset.card = 4158

lemma wedge_arms_card (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    (wedgeArms G x y).card = 4 := by
  rw [wedgeArms,card_union_of_disjoint (common_tips h m),two h m,tips_card h m]

lemma wedge_arms_sub (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    wedgeArms G x y ⊆ G.neighborFinset x :=
  union_subset (common_sub G x y) (tips_sub G x y)

lemma wedge_arms_closed (h : G.IsSRGWith 99 14 1 2) (e : i ∈ wedgeArms G x y)
    (a : G.Adj x j) (b : G.Adj i j) : j ∈ wedgeArms G x y := by
  rcases mem_union.mp e with m | m
  · exact mem_union_right _ (mem_tips.mpr ⟨a,i,m,b.symm⟩)
  obtain ⟨d,k,q,r⟩ := mem_tips.mp m
  rw [Diagonal.unique h d a b (mem_common.mp q).1 r]
  exact mem_union_left _ q

lemma wedge_arms_mass (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    mass G (wedgeArms G x y) (wedgeArms G x y) = 4 := by
  have a (i : V) (b : i ∈ wedgeArms G x y) : hit G (wedgeArms G x y) i = 1 := by
    have xi := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (wedge_arms_sub G x y b)
    have u := hits_matching h (wedge_arms_sub G x y) xi
    obtain ⟨j,xj,ij⟩ := Diagonal.triangle h xi
    have v := (hit_pos (G := G) (S := wedgeArms G x y)).mpr ⟨j,wedge_arms_closed h b xj ij,ij⟩
    omega
  rw [mass,sum_congr rfl a,sum_const,wedge_arms_card h m]
  norm_num

lemma wedge_arms_hit (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x)
    (n : z ∈ across G x) :
    hit G (wedgeArms G x y) z = 2 ↔ wedgeArms G x z = wedgeArms G x y := by
  let R := wedgeArms G x y
  have b : R ∩ G.neighborFinset z ⊆ common G x z :=
    inter_subset_inter (wedge_arms_sub G x y) Subset.rfl
  rw [hit_eq]
  constructor
  · intro p
    have e : R ∩ G.neighborFinset z = common G x z := by
      refine eq_of_subset_of_card_le b ?_
      unfold R
      rw [two h n]
      omega
    have u : common G x z ⊆ R := by rw [← e]; exact inter_subset_left
    refine eq_of_subset_of_card_le ?_ (by rw [wedge_arms_card h n,wedge_arms_card h m])
    refine union_subset u ?_
    intro i hi
    obtain ⟨a,j,t,s⟩ := mem_tips.mp hi
    exact wedge_arms_closed h (u t) a s.symm
  intro e
  have k : R ∩ G.neighborFinset z = common G x z := by
    refine Subset.antisymm b ?_
    intro i hi
    exact mem_inter.mpr ⟨by unfold R; rw [← e]; exact mem_union_left _ hi,
      by simpa using (mem_common.mp hi).2⟩
  change ((R ∩ G.neighborFinset z).card : ℤ) = 2
  rw [k,two h n]
  rfl

lemma wedge_four (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    ((across G x).filter (fun z => wedgeArms G x z = wedgeArms G x y)).card = 4 := by
  let R := wedgeArms G x y
  let F := (across G x).filter (fun z => wedgeArms G x z = R)
  have a (z : V) : hit G R z * hit G R z - hit G R z =
      (if x = z then 12 else 0) + if z ∈ F then 2 else 0 := by
    by_cases q : x = z
    · subst z
      have l : x ∉ F := by simp [F]
      rw [hit_all (wedge_arms_sub G x y),wedge_arms_card h m,ite_eq_right l]
      norm_num
    rw [ite_eq_right q,zero_add]
    have o := hit_nonneg (G := G) R z
    by_cases e : G.Adj x z
    · have l : z ∉ F := by simp [F,e]
      have k := hits_matching h (wedge_arms_sub G x y) e
      change hit G R z ≤ 1 at k
      rw [ite_eq_right l]
      interval_cases hit G R z <;> norm_num
    have n := mem_across.mpr ⟨q,e⟩
    have l : z ∈ F ↔ hit G R z = 2 := by
      rw [wedge_arms_hit h m n]
      simp only [F,mem_filter,n,true_and,R]
    have k : hit G R z ≤ 2 := by
      have d := card_le_card (show R ∩ G.neighborFinset z ⊆ common G x z from
        inter_subset_inter (wedge_arms_sub G x y) Subset.rfl)
      rw [hit_eq]
      rw [two h n] at d
      omega
    rw [if_congr l rfl rfl]
    interval_cases hit G R z <;> norm_num
  have b := sum_congr (s₁ := (univ : Finset V)) rfl (fun z _ => a z)
  rw [sum_sub_distrib,moment h,total h,inter_self,wedge_arms_mass h m,wedge_arms_card h m,
    sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at b
  change F.card = 4
  omega

lemma wedge_twenty_one (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ((across G x).image fun y => (x,wedgeArms G x y)).card = 21 := by
  let f (y : V) := (x,wedgeArms G x y)
  let F := (across G x).image f
  have a : Set.MapsTo f (↑(across G x)) (↑F) := fun _ m => mem_image_of_mem f m
  have b (p : V × Finset V) (m : p ∈ F) : ((across G x).filter (fun z => f z = p)).card = 4 := by
    obtain ⟨y,e,rfl⟩ := mem_image.mp m
    simpa [f] using wedge_four h e
  have c := card_eq_sum_card_fiberwise a
  rw [count_across h,sum_congr rfl b,sum_const,smul_eq_mul] at c
  change F.card = 21
  omega

lemma wedge_nodes (h : G.IsSRGWith 99 14 1 2) : (wedgeNodes G).card = 2079 := by
  unfold wedgeNodes
  rw [card_biUnion,sum_congr rfl (fun x _ => wedge_twenty_one h x),sum_const,card_univ,
    h.card,smul_eq_mul]
  · rintro x _ y _ n
    refine disjoint_left.mpr ?_
    intro p a b
    obtain ⟨u,_,rfl⟩ := mem_image.mp a
    obtain ⟨v,_,d⟩ := mem_image.mp b
    exact n (congrArg Prod.fst d.symm)

lemma wedge_mem : (x,S) ∈ wedgeNodes G ↔ ∃ y ∈ across G x, wedgeArms G x y = S := by
  simp [wedgeNodes]

def wedgeEnd (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (m : y ∈ across G x) : ↥(wedgeNodes G) :=
  ⟨(x,wedgeArms G x y),wedge_mem.mpr ⟨y,m,rfl⟩⟩

lemma wedge_edge (m : y ∈ across G x) :
    (wedgeGraph G).Adj (wedgeEnd G m) (wedgeEnd G (reverse m)) := ⟨m,rfl,rfl⟩

lemma wedge_unique_ends (a b : ↥(wedgeNodes G)) (q : (wedgeGraph G).Adj a b) :
    ∃ m : b.val.1 ∈ across G a.val.1, a = wedgeEnd G m ∧ b = wedgeEnd G (reverse m) :=
  ⟨q.1,Subtype.ext (Prod.ext rfl q.2.1),Subtype.ext (Prod.ext rfl q.2.2)⟩

lemma wedge_degree (h : G.IsSRGWith 99 14 1 2) (a : ↥(wedgeNodes G)) :
    (wedgeGraph G).degree a = 4 := by
  obtain ⟨⟨x,S⟩,s⟩ := a
  obtain ⟨y,m,rfl⟩ := wedge_mem.mp s
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree,← wedge_four h m]
  refine card_bij (fun b _ => b.val.1) ?_ ?_ ?_
  · intro b k
    have q := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k
    exact mem_filter.mpr ⟨q.1,q.2.1.symm⟩
  · intro b j c k d
    have r := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp j
    have t := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k
    refine Subtype.ext (Prod.ext d ?_)
    exact r.2.2.trans ((congrArg (fun z => wedgeArms G z x) d).trans t.2.2.symm)
  intro z k
  obtain ⟨u,v⟩ := mem_filter.mp k
  exact ⟨wedgeEnd G (reverse u),(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨u,v.symm,rfl⟩,rfl⟩

theorem wedge_graph_count : WedgeCount := by
  intro V _ _ G _ h
  refine ⟨wedge_nodes h,wedge_degree h,?_⟩
  have a := (wedgeGraph G).sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl (fun v _ => wedge_degree h v),sum_const,card_univ,Fintype.card_coe,
    wedge_nodes h,smul_eq_mul] at a
  omega

end Conway99.Correspondence
