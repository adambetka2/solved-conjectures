module

public import Conway99.OuterEnergy

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport Diagonal Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {H : Submodule ℚ (V → ℚ)} {T S E F D : Finset V} {i j : V}

lemma frame_neighbor_sum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (f : V → ℚ) :
    (∑ i ∈ D, ∑ j ∈ G.neighborFinset i, f j) =
    ∑ j, ((activeNeighbors G D j).card : ℚ) * f j := by
  have a (i) : ∑ j ∈ G.neighborFinset i, f j = ∑ j, if G.Adj i j then f j else 0 := by
    rw [← sum_filter]
    congr 1
    ext
    simp
  simp_rw [a]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have b : D.filter (fun i => G.Adj i j) = activeNeighbors G D j := by
    ext
    simp [activeNeighbors,G.adj_comm]
  rw [← sum_filter,b,sum_const,nsmul_eq_mul]

lemma frame_neighbor_cut (h : G.IsSRGWith 99 14 1 2) (D : Finset V) (f : V → ℚ) :
    (∑ i ∈ Dᶜ, ∑ j ∈ G.neighborFinset i, f j) =
    ∑ j, (14 - ((activeNeighbors G D j).card : ℚ)) * f j := by
  rw [frame_neighbor_sum]
  refine sum_congr rfl fun j _ => ?_
  have a : activeNeighbors G Dᶜ j = G.neighborFinset j \ activeNeighbors G D j := by
    ext
    simp [activeNeighbors]
    tauto
  rw [a,card_sdiff_of_subset (show activeNeighbors G D j ⊆ G.neighborFinset j from inter_subset_right),
    Nat.cast_sub (card_le_card (show activeNeighbors G D j ⊆ G.neighborFinset j from inter_subset_right)),_root_.SimpleGraph.card_neighborFinset_eq_degree,
    h.regular]
  norm_num

lemma frame_neighbor_budget (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (l : D ⊆ outerPoints G T) :
    (∑ i ∈ D, (8 - ((activeNeighbors G D i).card : ℚ))) ≤ 8*(60-(D.card : ℚ)) := by
  let f (i : V) : ℚ := if i ∈ D then 1 else 0
  have a := frame_neighbor_sum G (outerPoints G T) f
  have b (i : V) : (∑ j ∈ G.neighborFinset i, f j) = ((activeNeighbors G D i).card : ℚ) := by
    simp only [f,sum_boole,filter_mem_eq_inter,activeNeighbors,inter_comm]
  simp_rw [b] at a
  have y : (∑ j, ((activeNeighbors G (outerPoints G T) j).card : ℚ) * f j) = 8*D.card := by
    simp only [f,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [sum_congr rfl (fun i m =>
      show ((activeNeighbors G (outerPoints G T) i).card : ℚ) = 8 by
        exact_mod_cast outer_label_size h t (l m)),sum_const,nsmul_eq_mul,mul_comm]
  rw [y,← sum_sdiff l] at a
  have e := sum_le_sum (s := outerPoints G T \ D) fun i m =>
    show ((activeNeighbors G D i).card : ℚ) ≤ 8 by
      exact_mod_cast (card_le_card (show activeNeighbors G D i ⊆ outerLabels G T i from
        inter_subset_inter l (Subset.refl _))).trans (outer_label_size h t (mem_sdiff.mp m).1).le
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset l,Nat.cast_sub (card_le_card l),outer_size h t] at e
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  push_cast at e
  linarith

lemma fringe_outer_size {u : V} (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (w : u ∈ triangleFringe G T) : (outerLabels G T u).card = 10 := by
  have a := fringe_cubic h t w
  have b := fringe_mark h t u
  simp only [hit_eq,mark,ite_eq_right (fringe_mem.mp w).1,ite_eq_left w] at b
  rw [hit_eq] at a
  have f : outerLabels G T u ∪ fringeLabels G T u ∪ (T ∩ G.neighborFinset u) =
      G.neighborFinset u := by
    ext y
    simp only [outerLabels,fringeLabels,mem_union,mem_inter,outer_mem,fringe_mem]
    grind
  have g : Disjoint (outerLabels G T u ∪ fringeLabels G T u) (T ∩ G.neighborFinset u) := by
    apply disjoint_left.mpr
    intro i p q
    rcases mem_union.mp p with m|m
    · exact (outer_mem.mp (mem_inter.mp m).1).1 (mem_inter.mp q).1
    exact (fringe_mem.mp (mem_inter.mp m).1).1 (mem_inter.mp q).1
  have c := congrArg Finset.card f
  rw [card_union_of_disjoint g,card_union_of_disjoint label_disjoint,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular,fringeLabels] at c
  omega

lemma frame_neighbor_cap (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (l : D ⊆ outerPoints G T) (i : V) : (activeNeighbors G D i).card ≤ 10 := by
  have a : activeNeighbors G D i ⊆ outerLabels G T i := inter_subset_inter l (Subset.refl _)
  refine (card_le_card a).trans ?_
  by_cases b : i ∈ outerPoints G T
  · rw [outer_label_size h t b]; decide
  by_cases c : i ∈ T
  · have e : outerLabels G T i = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun j m => ?_
      obtain ⟨k,d⟩ := outer_label_mem.mp m
      exact (outer_mem.mp k).2 i c d.symm
    simp [e]
  have e : i ∈ triangleFringe G T := by
    by_contra f
    exact b (outer_mem.mpr ⟨c,fun x m d => f (fringe_mem.mpr ⟨c,x,m,d⟩)⟩)
  exact (fringe_outer_size h t e).le

lemma frame_obstruction (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (w : H ≤ eigenspaceF G) (l : activeSites H ⊆ outerPoints G T) (d : 8 ≤ finrank ℚ H)
    (bad : ∀ i ∈ activeSites H, ∃ K : Submodule ℚ (V → ℚ), K ≤ H ∧
      finrank ℚ H ≤ finrank ℚ K + 3 ∧ ∀ f ∈ K, f i = 0 ∧ ∀ j, G.Adj i j → f j = 0) : False := by
  let D := activeSites H
  let k (i : V) : ℚ := (activeNeighbors G D i).card
  have a0 (i) (mi : i ∉ D) : faceMass H i = 0 :=
    outer_frame_inactive H (fun c => mi (active_sites_mem.mpr c)) i
  have dn : (8:ℚ) ≤ finrank ℚ H := by exact_mod_cast d
  have nz : D.Nonempty := by
    by_contra e
    have z : ∑ i, faceMass H i = 0 := sum_eq_zero fun i _ => a0 i (fun m => e ⟨i,m⟩)
    rw [faceMass_sum] at z
    linarith
  have ar (i) (m : i ∈ D) :
      49/4*(faceMass H i)^2 + 161/40*faceMass H i <
      frameCost G H i - 3/5*(∑ j ∈ G.neighborFinset i, faceMass H j) + 27/100 +
        3/5*(k i*faceMass H i) + 10/9*((14-k i)*(faceMass H i)^2) + 27/800*(8-k i) := by
    obtain ⟨K,x,y,z⟩ := bad i m
    have u := frame_active_bound w m ((card_le_card
      (show activeNeighbors G D i ⊆ outerLabels G T i from inter_subset_inter l (Subset.refl _))).trans
      (outer_label_size h t (l m)).le) x y z
    dsimp only at u
    simpa only [k,D,mul_assoc] using u
  obtain ⟨i,mi⟩ := nz
  have a := sum_lt_sum (fun j m => (ar j m).le) ⟨i,mi,ar i mi⟩
  have b := sum_le_sum (s := Dᶜ) fun j m => frame_inactive_bound w (mem_compl.mp m)
    (frame_neighbor_cap h t l j)
  have c := frame_neighbor_budget h t l
  have e := frame_neighbor_sum G D (faceMass H)
  have f := frame_neighbor_cut h D (fun j => faceMass H j^2)
  have e' : (∑ j ∈ D, k j * faceMass H j) = ∑ i ∈ D, ∑ j ∈ G.neighborFinset i, faceMass H j := by
    rw [e]
    exact sum_subset (subset_univ D) (fun j _ n => by rw [a0 j n,mul_zero])
  have f' : (∑ j ∈ D, (14-k j) * (faceMass H j)^2) =
      ∑ i ∈ Dᶜ, ∑ j ∈ G.neighborFinset i, faceMass H j^2 := by
    rw [f]
    exact sum_subset (subset_univ D) (fun j _ n => by rw [a0 j n,zero_pow (by decide),mul_zero])
  have ta : (∑ i ∈ D, faceMass H i) = (finrank ℚ H : ℚ) :=
    (sum_subset (subset_univ D) (fun i _ => a0 i)).trans (faceMass_sum H)
  have qa : (∑ i ∈ D, faceMass H i ^ 2) = ∑ i, faceMass H i ^ 2 :=
    sum_subset (subset_univ D) (fun i _ n => by rw [a0 i n,zero_pow (by decide)])
  have tot := sum_add_sum_compl D (frameCost G H)
  rw [frame_total h] at tot
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at a b c
  rw [ta,qa,e',f'] at a
  unfold k D at *
  linarith only [a,b,c,tot,dn]

theorem frame_column_bound (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (w : H ≤ eigenspaceF G) (l : activeSites H ⊆ outerPoints G T)
    (R : Submodule ℚ (Matrix V V ℚ))
    (p : ∀ X ∈ R, X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ i j, G.Adj i j → X i j = 0) ∧
        ∀ j, X.col j ∈ H) :
    finrank ℚ R + (finrank ℚ H - 7) ≤ (finrank ℚ H - 2).choose 2 := by
  induction hd : finrank ℚ H using Nat.strong_induction_on generalizing H R with
  | ind d ih =>
    by_cases b : d < 8
    · have a := negative_column_bound h H w R p
      rw [hd] at a
      omega
    obtain ⟨i,m,c⟩ : ∃ i ∈ activeSites H, finrank ℚ (R.map (pairCutColumn i)) + 4 ≤ d := by
      by_contra! no
      refine frame_obstruction h t w l (by omega) ?_
      intro i m
      refine ⟨R.map (pairCutColumn i),?_,by have := no i m; omega,?_⟩
      · rintro _ ⟨X,hX,rfl⟩
        exact (p X hX).2.2.2 i
      rintro _ ⟨X,hX,rfl⟩
      exact ⟨(p X hX).2.1 i,fun j e => (p X hX).2.2.1 j i e.symm⟩
    obtain ⟨f,hf,fi⟩ := active_sites_mem.mp m
    let B := H ⊓ LinearMap.ker (LinearMap.proj i)
    have g : B < H := lt_of_le_not_ge inf_le_left (fun q => fi (q hf).2)
    have a := Submodule.finrank_lt_finrank_of_lt g
    have e : finrank ℚ B = d - 1 := by
      have u := restrict_rank H (LinearMap.proj i)
      have v := (H.map (LinearMap.proj i)).finrank_le
      rw [Module.finrank_self] at v
      change _ + finrank ℚ B = _ at u
      omega
    have lb : activeSites B ⊆ outerPoints G T := by
      intro j mj
      obtain ⟨y,q,z⟩ := active_sites_mem.mp mj
      exact l (active_sites_mem.mpr ⟨y,q.1,z⟩)
    have y := ih (d-1) (by omega) (le_trans g.le w) lb
      (R ⊓ LinearMap.ker (pairCutColumn i)) (by
        intro X z
        obtain ⟨v,u,k,q⟩ := p X z.1
        refine ⟨v,u,k,fun j => ⟨q j,?_⟩⟩
        change X i j = 0
        rw [← v.apply i j]
        exact congrFun (show pairCutColumn i X = 0 from z.2) j) e
    have r := restrict_rank R (pairCutColumn i)
    rw [show d-2 = (d-3).succ by omega,Nat.choose_succ_succ,Nat.choose_one_right]
    rw [show d-1-2 = d-3 by omega] at y
    change finrank ℚ R + (d-7) ≤ d-3 + (d-3).choose 2
    omega

theorem outer_remainder_saving (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (l : S ⊆ outerPoints G T) :
    let d := finrank ℚ (siteModes (eigenspaceF G) S)
    finrank ℚ (outerRemainder G S) + (d - 7) ≤ (d - 2).choose 2 := by
  refine frame_column_bound h t (H := siteModes (eigenspaceF G) S) (fun _ q => q.1)
    ?_ (outerRemainder G S) (fun _ q => q)
  intro j mj
  obtain ⟨f,p,z⟩ := active_sites_mem.mp mj
  exact l (by by_contra x; exact z (p.2 j x))

theorem outer_remainder_fourteen (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) : finrank ℚ (outerRemainder G (outerPoints G T \ F)) ≤ 14 := by
  have b := outer_remainder_saving h t (show outerPoints G T \ F ⊆ outerPoints G T from sdiff_subset)
  dsimp only at b
  rw [outer_samples_left h t p,show (8-2 : ℕ).choose 2 = 15 by decide] at b
  omega

theorem outer_loss_bound : OuterLossBound := by
  intro V _ _ G _ h T E F t p
  rw [outer_test_excess h t p.2.2.2.1 F]
  exact Nat.add_le_add_left ((Submodule.finrank_mono inf_le_right).trans
    (outer_remainder_fourteen h t p)) _

theorem outer_loss_limits (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) :
    289 ≤ finrank ℚ (outerTest G T E F) ∧ finrank ℚ (outerTest G T E F) ≤ 737 := by
  have a := outer_loss_bound h T E F t p
  have u := gap_ceiling h
  exact ⟨(square_lower_nine h).trans (Submodule.finrank_mono (square_le_outer G T E F)),by omega⟩

end Conway99.Correspondence
