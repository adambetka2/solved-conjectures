module

public import Conway99.PrismProfile

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Transport
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

private lemma endpoint_split {α : Type*} [Fintype α] (s : Equiv.Perm α)
    (d : ∀ a, s (s a) = a) (P : α → Prop) [DecidablePred P]
    (e : ∀ a, P (s a) ↔ P a) (f : α → ℕ) (n : ∀ a, P a → f a ≠ f (s a)) :
    (∑ a, if P a then (1 : ℚ) else 0) =
      2 * ∑ a, if P a ∧ f a < f (s a) then (1 : ℚ) else 0 := by
  let g (a : α) : ℚ := if P a ∧ f a < f (s a) then 1 else 0
  have t (a : α) : (if P a then (1 : ℚ) else 0) = g a + g (s a) := by
    simp only [g,e,d]
    by_cases p : P a
    · rcases lt_or_gt_of_ne (n a p) with l | l
      · simp [p,l,not_lt_of_ge l.le]
      · simp [p,l,not_lt_of_ge l.le]
    · simp [p]
  rw [sum_congr rfl fun a _ => t a,sum_add_distrib,Equiv.sum_comp s g,two_mul]

theorem meetings_four (h : G.IsSRGWith 99 14 1 2) :
    ∃ n : ℕ, (∑ w : Walk G, met w) = 4 * n := by
  classical
  let f := Fintype.equivFin V
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  let first (w : Walk G) : ℕ := (f w.1.1).val
  let middle (w : Walk G) : ℕ := (f w.1.2.1).val
  let P (w : Walk G) := w.meets ∧ first w < first (R w)
  have a : (∑ w : Walk G, met w) = 2 * ∑ w, if P w then (1 : ℚ) else 0 := by
    refine endpoint_split R Walk.reverse_twice Walk.meets (Walk.reverse_meets h) first ?_
    exact fun w _ e => w.2.2.2.2.2.2.ne (f.injective (Fin.ext e)).symm
  have same (w : Walk G) : P (swapEquiv h w) ↔ P w := by
    change ((swapWalk h w).meets ∧ first (swapWalk h w) < first (R (swapWalk h w))) ↔ P w
    rw [swap_meets h]
    by_cases m : w.meets
    · obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
      rw [swap_of h c]
      rfl
    · simp [P,m]
  have diff (w : Walk G) (p : P w) : middle w ≠ middle (swapEquiv h w) := by
    obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h p.1
    change middle _ ≠ middle (swapWalk h _)
    rw [swap_of h c]
    exact fun e => c.ug (f.injective (Fin.ext e))
  have b := endpoint_split (swapEquiv h) (swap_twice h) P same middle diff
  rw [a,b,sum_boole]
  refine ⟨#{w | P w ∧ middle w < middle (swapEquiv h w)},?_⟩
  ring

private lemma cube_rebase (h : G.IsSRGWith 99 14 1 2) {x b p : V} {T : Finset V}
    (n : ¬ G.Adj x b) (m : T ∈ cubeSets G x b) (pT : p ∈ T) :
    ∃ z, p ∈ Diagonal.across G z ∧ (insert b T).erase p ∈ cubeSets G z p := by
  obtain ⟨q,r,i,j,t,pq,pr,qr,ij,xp,xq,xr,ib,ip,iq,jb,jp,jr⟩ := cube_ends h n m pT
  have qb : q ≠ b := fun a => n (a ▸ xq)
  have rb : r ≠ b := fun a => n (a ▸ xr)
  have pb : p ≠ b := fun a => n (a ▸ xp)
  obtain ⟨z,zb,zq,zr⟩ := (mem_cubes.mp m).2 q (by rw [t]; simp) r (by rw [t]; simp) qr
  have zp : z ≠ p := fun a =>
    ij (Diagonal.unique h (a ▸ zb : G.Adj p b) ip.symm ib.symm jp.symm jb.symm)
  have nzp : ¬ G.Adj z p := fun a =>
    common_three h (show x ≠ z from fun e => n (e ▸ zb)) xp a xq zq xr zr pq pr qr
  have rest : (insert b T).erase p = {b,q,r} := by
    rw [t,erase_insert_of_ne pb.symm,erase_insert (by simp [pq,pr])]
  refine ⟨z,Diagonal.mem_across.mpr ⟨zp,nzp⟩,?_⟩
  rw [rest,mem_cubes]
  have edge {a : V} (ha : a ∈ ({q,r} : Finset V)) : linked G p b a := by
    rw [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨i,ip,ib,iq⟩
    · exact ⟨j,jp,jb,jr⟩
  have sub {a : V} (ha : a ∈ ({q,r} : Finset V)) : G.Adj x a := by
    rw [mem_insert,mem_singleton] at ha
    exact ha.elim (fun e => e ▸ xq) fun e => e ▸ xr
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha
    rw [mem_insert,mem_insert,mem_singleton] at ha
    rw [_root_.SimpleGraph.mem_neighborFinset]
    exact ha.elim (fun e => e ▸ zb) fun k => k.elim (fun e => e ▸ zq) fun e => e ▸ zr
  · exact card_eq_three.mpr ⟨b,q,r,qb.symm,rb.symm,qr,rfl⟩
  · intro a ha c hc ac
    rw [mem_insert] at ha hc
    rcases ha with rfl | ha
    · exact edge (hc.resolve_left ac.symm)
    rcases hc with rfl | hc
    · obtain ⟨l,lp,lb,la⟩ := edge ha
      exact ⟨l,lp,la,lb⟩
    exact ⟨x,xp,sub ha,sub hc⟩

abbrev CubeIndex (V : Type*) := Σ _ : V, Σ _ : V, Finset V

noncomputable def cubeRoots (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (univ : Finset V).sigma fun x => (Diagonal.across G x).sigma fun b => cubeSets G x b

def cubePart (w : CubeIndex V) : Finset V := insert w.2.1 w.2.2

noncomputable def cubeDual (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  ((cubeRoots G).filter fun w => cubePart w = U).image fun w => w.1

noncomputable def cubePartitions (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  ((cubeRoots G).image cubePart).image fun U => ({U, cubeDual G U} : Finset (Finset V))

noncomputable def cubeSupports (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (cubePartitions G).image fun P => P.biUnion id

private lemma root_part {x b : V} {T : Finset V} (m : (⟨x,b,T⟩ : CubeIndex V) ∈ cubeRoots G) :
    b ∈ Diagonal.across G x ∧ T ∈ cubeSets G x b ∧ b ∉ T := by
  obtain ⟨e,a⟩ := mem_sigma.mp (mem_sigma.mp m).2
  refine ⟨e,a,fun bT => (Diagonal.mem_across.mp e).2 ?_⟩
  simpa using (mem_cubes.mp a).1.1 bT

private lemma cube_part_four (h : G.IsSRGWith 99 14 1 2) {U : Finset V}
    (u : U ∈ (cubeRoots G).image cubePart) :
    #{w ∈ cubeRoots G | cubePart w = U} = 4 := by
  obtain ⟨⟨x,b,T⟩,m,rfl⟩ := mem_image.mp u
  obtain ⟨xb,a,bT⟩ := root_part m
  change #{w ∈ cubeRoots G | cubePart w = insert b T} = 4
  have size : #(insert b T) = 4 := by rw [card_insert_of_notMem bT,(mem_cubes.mp a).1.2]
  rw [← size]
  refine card_bij (fun w _ => w.2.1) ?_ ?_ ?_
  · intro w e
    rw [← (mem_filter.mp e).2]
    exact mem_insert_self _ _
  · rintro ⟨s,c,S⟩ e ⟨t,d,R⟩ f cd
    change c = d at cd
    subst d
    obtain ⟨-,es,cs⟩ := root_part (mem_filter.mp e).1
    obtain ⟨-,fr,cr⟩ := root_part (mem_filter.mp f).1
    have v : insert c S = insert c R := (mem_filter.mp e).2.trans (mem_filter.mp f).2.symm
    have eq : S = R := by rw [← erase_insert cs,v,erase_insert cr]
    subst R
    have st : s = t := by
      by_contra n
      obtain ⟨p,q,r,pq,pr,qr,i⟩ := card_eq_three.mp (mem_cubes.mp es).1.2
      have near {z : V} (zs : z ∈ S) : G.Adj s z ∧ G.Adj t z :=
        ⟨by simpa using (mem_cubes.mp es).1.1 zs,
         by simpa using (mem_cubes.mp fr).1.1 zs⟩
      obtain ⟨sp,tp⟩ := near (z := p) (by rw [i]; simp)
      obtain ⟨sq,tq⟩ := near (z := q) (by rw [i]; simp)
      obtain ⟨sr,tr⟩ := near (z := r) (by rw [i]; simp)
      exact common_three h n sp tp sq tq sr tr pq pr qr
    subst t
    rfl
  · intro p pU
    rcases mem_insert.mp pU with e | pT
    · exact ⟨⟨x,b,T⟩,mem_filter.mpr ⟨m,rfl⟩,e.symm⟩
    obtain ⟨z,zp,other⟩ := cube_rebase h (Diagonal.mem_across.mp xb).2 a pT
    refine ⟨⟨z,p,(insert b T).erase p⟩,mem_filter.mpr ⟨?_,insert_erase pU⟩,rfl⟩
    exact mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨zp,other⟩⟩

private lemma cube_mass_sides (h : G.IsSRGWith 99 14 1 2) :
    cubeMass G = 8 * (((cubeRoots G).image cubePart).card : ℚ) := by
  let U := (cubeRoots G).image cubePart
  have count : #(cubeRoots G) = #U * 4 := by
    have map : Set.MapsTo (cubePart (V := V)) (cubeRoots G) U := by
      intro w m
      exact mem_image.mpr ⟨w,m,rfl⟩
    rw [card_eq_sum_card_fiberwise map,sum_congr rfl fun _ m => cube_part_four h m,
      sum_const,smul_eq_mul]
  have d : cubeMass G = 2 * (#(cubeRoots G) : ℚ) := by
    unfold cubeMass cubeRoots
    rw [around_diagonal h (fun x b => ((cubeSets G x b).card : ℚ))]
    simp only [card_sigma,Nat.cast_sum]
  rw [d,count]
  unfold U
  push_cast
  ring

theorem cube_mass_eight (h : G.IsSRGWith 99 14 1 2) :
    ∃ n : ℕ, cubeMass G = 8 * n := ⟨_,cube_mass_sides h⟩

private lemma dual_member {U : Finset V} {x b : V} (bU : b ∈ U)
    (xb : b ∈ Diagonal.across G x) (m : U.erase b ∈ cubeSets G x b) :
    U ∈ (cubeRoots G).image cubePart ∧ x ∈ cubeDual G U := by
  have root : (⟨x,b,U.erase b⟩ : CubeIndex V) ∈ cubeRoots G :=
    mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨xb,m⟩⟩
  exact ⟨mem_image.mpr ⟨_,root,insert_erase bU⟩,
    mem_image.mpr ⟨_,mem_filter.mpr ⟨root,insert_erase bU⟩,rfl⟩⟩

private lemma dual_card_le (h : G.IsSRGWith 99 14 1 2) {U : Finset V}
    (u : U ∈ (cubeRoots G).image cubePart) : #(cubeDual G U) ≤ 4 :=
  card_image_le.trans (cube_part_four h u).le

private lemma side_roots (h : G.IsSRGWith 99 14 1 2) {U : Finset V}
    (u : U ∈ (cubeRoots G).image cubePart) :
    #U = 4 ∧ ∃ f : V → V, ∀ b ∈ U, b ∈ Diagonal.across G (f b) ∧ U.erase b ∈ cubeSets G (f b) b := by
  obtain ⟨⟨x,b,T⟩,m,rfl⟩ := mem_image.mp u
  obtain ⟨xb,a,bT⟩ := root_part m
  have e (p : V) : ∃ z, p ∈ insert b T →
      p ∈ Diagonal.across G z ∧ (insert b T).erase p ∈ cubeSets G z p := by
    by_cases c : p = b
    · subst p
      exact ⟨x,fun _ => ⟨xb,by rwa [erase_insert bT]⟩⟩
    by_cases pT : p ∈ T
    · obtain ⟨z,l⟩ := cube_rebase h (Diagonal.mem_across.mp xb).2 a pT
      exact ⟨z,fun _ => l⟩
    exact ⟨x,fun n => (pT ((mem_insert.mp n).resolve_left c)).elim⟩
  choose f ef using e
  exact ⟨by change #(insert b T) = 4; rw [card_insert_of_notMem bT,(mem_cubes.mp a).1.2],f,ef⟩

private lemma side_assignment (h : G.IsSRGWith 99 14 1 2) {U : Finset V}
    (u : U ∈ (cubeRoots G).image cubePart) :
    ∃ f : V → V, Set.InjOn f ↑U ∧ U.image f = cubeDual G U ∧
      (∀ a ∈ U, a ∈ Diagonal.across G (f a)) ∧ ∀ a ∈ U, ∀ b ∈ U, G.Adj (f a) b ↔ a ≠ b := by
  obtain ⟨c,f,e⟩ := side_roots h u
  have cross {b d : V} (bU : b ∈ U) (dU : d ∈ U) (ne : d ≠ b) : G.Adj (f b) d := by
    simpa using (mem_cubes.mp (e b bU).2).1.1 (mem_erase.mpr ⟨ne,dU⟩)
  have inj : Set.InjOn f ↑U := by
    intro b bU d dU eq
    by_contra n
    exact (Diagonal.mem_across.mp (e d dU).1).2 (eq ▸ cross bU dU (Ne.symm n))
  have side : U.image f = cubeDual G U := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨b,bU,rfl⟩ := mem_image.mp hz
      exact (dual_member bU (e b bU).1 (e b bU).2).2
    · rw [card_image_of_injOn inj,c]
      exact dual_card_le h u
  refine ⟨f,inj,side,fun a aU => (e a aU).1,fun a aU b bU => ⟨fun ab n => ?_,fun n => cross aU bU n.symm⟩⟩
  exact (Diagonal.mem_across.mp (e a aU).1).2 (n ▸ ab)

theorem cube_dual (h : G.IsSRGWith 99 14 1 2) {U : Finset V}
    (u : U ∈ (cubeRoots G).image cubePart) :
    cubeDual G U ∈ (cubeRoots G).image cubePart ∧ Disjoint U (cubeDual G U) ∧
      cubeDual G (cubeDual G U) = U := by
  have c := (side_roots h u).1
  obtain ⟨f,inj,side,nb,e⟩ := side_assignment h u
  have cross {b d : V} (bU : b ∈ U) (dU : d ∈ U) (ne : d ≠ b) : G.Adj (f b) d :=
    (e b bU d dU).mpr ne.symm
  have rev (b : V) (bU : b ∈ U) : U.image f ∈ (cubeRoots G).image cubePart ∧
      b ∈ cubeDual G (U.image f) := by
    have fb := mem_image_of_mem f bU
    refine dual_member fb (Diagonal.reverse (nb b bU)) (mem_cubes.mpr ⟨⟨?_,?_⟩,?_⟩)
    · intro z hz
      obtain ⟨n,m⟩ := mem_erase.mp hz
      obtain ⟨d,dU,rfl⟩ := mem_image.mp m
      simpa using (cross dU bU (fun eq => n (congrArg f eq.symm))).symm
    · rw [card_erase_of_mem fb,card_image_of_injOn inj,c]
    · intro v hv w hw _
      obtain ⟨-,mv⟩ := mem_erase.mp hv
      obtain ⟨-,mw⟩ := mem_erase.mp hw
      obtain ⟨d,dU,rfl⟩ := mem_image.mp mv
      obtain ⟨a,aU,rfl⟩ := mem_image.mp mw
      have small : #({b,d,a} : Finset V) ≤ 3 := by
        have r := card_insert_le d ({a} : Finset V)
        have q := card_insert_le b ({d,a} : Finset V)
        rw [card_singleton] at r
        omega
      have bad : ¬ U ⊆ ({b,d,a} : Finset V) := fun s => by
        have := card_le_card s
        omega
      obtain ⟨p,pU,np⟩ := not_subset.mp bad
      simp only [mem_insert,mem_singleton,not_or] at np
      exact ⟨p,(cross bU pU np.1).symm,(cross dU pU np.2.1).symm,(cross aU pU np.2.2).symm⟩
  obtain ⟨b,bU⟩ := card_pos.mp (show 0 < #U by omega)
  have w := (rev b bU).1
  rw [← side]
  refine ⟨w,disjoint_left.mpr ?_,(eq_of_subset_of_card_le (fun p pU => (rev p pU).2) ?_).symm⟩
  · intro p pU mp
    obtain ⟨d,dU,rfl⟩ := mem_image.mp mp
    exact (cross dU pU (Diagonal.mem_across.mp (nb d dU)).1).ne rfl
  · rw [c]
    exact dual_card_le h w

private lemma side_common (h : G.IsSRGWith 99 14 1 2) {U : Finset V}
    (u : U ∈ (cubeRoots G).image cubePart) {a b : V} (aU : a ∈ U) (bU : b ∈ U) (n : a ≠ b) :
    ¬ G.Adj a b ∧ ∃ x ∈ cubeDual G U, G.Adj x a ∧ G.Adj x b := by
  have size : #((U.erase a).erase b) = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨n.symm,bU⟩),card_erase_of_mem aU,(side_roots h u).1]
  obtain ⟨c,d,cd,r⟩ := card_eq_two.mp size
  obtain ⟨f,inj,side,-,e⟩ := side_assignment h u
  have both {p : V} (m : p ∈ ({c,d} : Finset V)) :
      p ∈ U ∧ G.Adj (f p) a ∧ G.Adj (f p) b := by
    rw [← r] at m
    obtain ⟨pb,q⟩ := mem_erase.mp m
    obtain ⟨pa,pU⟩ := mem_erase.mp q
    exact ⟨pU,(e p pU a aU).mpr pa,(e p pU b bU).mpr pb⟩
  obtain ⟨cU,ca,cb⟩ := both (p := c) (by simp)
  obtain ⟨dU,da,db⟩ := both (p := d) (by simp)
  rw [← side]
  exact ⟨fun ab => cd (inj cU dU (Diagonal.unique h ab ca.symm cb.symm da.symm db.symm)),
    f c,mem_image_of_mem f cU,ca,cb⟩

private lemma side_independent (h : G.IsSRGWith 99 14 1 2) {U : Finset V}
    (u : U ∈ (cubeRoots G).image cubePart) (a : V) (aU : a ∈ U) (b : V) (bU : b ∈ U) :
    ¬ G.Adj a b := fun ab => (side_common h u aU bU ab.ne).1 ab

theorem side_induced (h : G.IsSRGWith 99 14 1 2) {U : Finset V}
    (u : U ∈ (cubeRoots G).image cubePart) :
    #U = 4 ∧ #(cubeDual G U) = 4 ∧ Disjoint U (cubeDual G U) ∧
      (∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) ∧
      (∀ a ∈ cubeDual G U, ∀ b ∈ cubeDual G U, ¬ G.Adj a b) ∧
      ∃ f : V → V, Set.InjOn f ↑U ∧ U.image f = cubeDual G U ∧
        ∀ a ∈ U, ∀ b ∈ U, G.Adj (f a) b ↔ a ≠ b := by
  obtain ⟨v,d,-⟩ := cube_dual h u
  obtain ⟨f,i,j,-,e⟩ := side_assignment h u
  exact ⟨(side_roots h u).1,(side_roots h v).1,d,side_independent h u,
    side_independent h v,f,i,j,e⟩

private lemma side_unique (h : G.IsSRGWith 99 14 1 2) {U W : Finset V}
    (u : U ∈ (cubeRoots G).image cubePart) (w : W ∈ (cubeRoots G).image cubePart)
    (e : U ∪ cubeDual G U = W ∪ cubeDual G W) {a : V} (aU : a ∈ U) (aW : a ∈ W) : U = W := by
  refine eq_of_subset_of_card_le ?_ (by rw [(side_roots h u).1,(side_roots h w).1])
  intro b bU
  by_cases n : a = b
  · exact n ▸ aW
  obtain ⟨x,xV,xa,xb⟩ := (side_common h u aU bU n).2
  have xT : x ∈ W ∪ cubeDual G W := e ▸ mem_union_right U xV
  have bT : b ∈ W ∪ cubeDual G W := by rw [← e]; exact mem_union_left _ bU
  have xR := (mem_union.mp xT).resolve_left fun xW => side_independent h w x xW a aW xa
  exact (mem_union.mp bT).resolve_right fun bR =>
    side_independent h (cube_dual h w).1 x xR b bR xb

theorem cube_mass_partitions (h : G.IsSRGWith 99 14 1 2) :
    cubeMass G = 16 * ((cubePartitions G).card : ℚ) := by
  let S := (cubeRoots G).image cubePart
  let f (U : Finset V) : Finset (Finset V) := {U,cubeDual G U}
  have map : Set.MapsTo f S (cubePartitions G) := fun U u => mem_image.mpr ⟨U,u,rfl⟩
  have two (P : Finset (Finset V)) (p : P ∈ cubePartitions G) : #{U ∈ S | f U = P} = 2 := by
    obtain ⟨U,u,rfl⟩ := mem_image.mp p
    obtain ⟨d,l,r⟩ := cube_dual h u
    have v : U ≠ cubeDual G U := by
      intro e
      rw [← e,disjoint_self] at l
      have k := (side_roots h u).1
      rw [l] at k
      simp at k
    have flip : f (cubeDual G U) = f U := by unfold f; rw [r,pair_comm]
    have same : S.filter (fun T => f T = f U) = f U := by
      ext T
      constructor
      · intro m
        rw [← (mem_filter.mp m).2]
        exact mem_insert_self _ _
      intro m
      rcases mem_insert.mp m with rfl | m
      · exact mem_filter.mpr ⟨u,rfl⟩
      rw [mem_singleton] at m
      subst T
      exact mem_filter.mpr ⟨d,flip⟩
    change #{T ∈ S | f T = f U} = 2
    rw [same]
    exact card_pair v
  have count : #S = #(cubePartitions G) * 2 := by
    rw [card_eq_sum_card_fiberwise map,sum_congr rfl two,sum_const,smul_eq_mul]
  rw [cube_mass_sides h]
  change 8 * (#S : ℚ) = _
  rw [count]
  push_cast
  ring

theorem cube_mass_supports (h : G.IsSRGWith 99 14 1 2) :
    cubeMass G = 16 * ((cubeSupports G).card : ℚ) := by
  rw [cube_mass_partitions h,cubeSupports,card_image_of_injOn]
  intro P p Q q e
  obtain ⟨U,u,rfl⟩ := mem_image.mp p
  obtain ⟨W,w,rfl⟩ := mem_image.mp q
  simp only [biUnion_insert,singleton_biUnion,id_eq] at e
  obtain ⟨a,aU⟩ := card_pos.mp (show 0 < #U by rw [(side_roots h u).1]; norm_num)
  have m : a ∈ W ∪ cubeDual G W := by rw [← e]; exact mem_union_left _ aU
  rcases mem_union.mp m with aW | aR
  · rw [side_unique h u w e aU aW]
  · obtain ⟨r,-,l⟩ := cube_dual h w
    have t : U ∪ cubeDual G U = cubeDual G W ∪ cubeDual G (cubeDual G W) := by
      rw [l,union_comm (cubeDual G W),e]
    rw [side_unique h u r t aU aR,l,pair_comm]

theorem cube_support_iff (h : G.IsSRGWith 99 14 1 2) {S : Finset V} :
    S ∈ cubeSupports G ↔ ∃ U W : Finset V, S = U ∪ W ∧ #U = 4 ∧ #W = 4 ∧ Disjoint U W ∧
      (∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) ∧ (∀ a ∈ W, ∀ b ∈ W, ¬ G.Adj a b) ∧
      ∃ f : V → V, Set.InjOn f ↑U ∧ U.image f = W ∧
        ∀ a ∈ U, ∀ b ∈ U, G.Adj (f a) b ↔ a ≠ b := by
  constructor
  · intro s
    obtain ⟨P,p,rfl⟩ := mem_image.mp s
    obtain ⟨U,u,rfl⟩ := mem_image.mp p
    exact ⟨U,cubeDual G U,by simp only [biUnion_insert,singleton_biUnion,id_eq],side_induced h u⟩
  · rintro ⟨U,W,rfl,c,d,n,-,-,f,-,i,e⟩
    have root (a : V) (aU : a ∈ U) :
        U ∈ (cubeRoots G).image cubePart ∧ f a ∈ cubeDual G U := by
      have fa : f a ∈ W := i ▸ mem_image_of_mem f aU
      have xa : f a ≠ a := fun e => disjoint_left.mp n aU (e ▸ fa)
      have x : a ∈ Diagonal.across G (f a) :=
        Diagonal.mem_across.mpr ⟨xa,fun t => (e a aU a aU).mp t rfl⟩
      refine dual_member aU x (mem_cubes.mpr ⟨⟨?_,?_⟩,?_⟩)
      · intro b m
        obtain ⟨ba,bU⟩ := mem_erase.mp m
        simpa using (e a aU b bU).mpr ba.symm
      · rw [card_erase_of_mem aU,c]
      · intro b bm k km bk
        obtain ⟨ba,bU⟩ := mem_erase.mp bm
        obtain ⟨ka,kU⟩ := mem_erase.mp km
        have size : #(((U.erase a).erase b).erase k) = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨bk.symm,km⟩),card_erase_of_mem bm,
            card_erase_of_mem aU,c]
        obtain ⟨p,hp⟩ := card_pos.mp (show 0 < #(((U.erase a).erase b).erase k) by omega)
        obtain ⟨pk,r⟩ := mem_erase.mp hp
        obtain ⟨pb,q⟩ := mem_erase.mp r
        obtain ⟨pa,pU⟩ := mem_erase.mp q
        exact ⟨f p,(e p pU a aU).mpr pa,(e p pU b bU).mpr pb,(e p pU k kU).mpr pk⟩
    obtain ⟨a,aU⟩ := card_pos.mp (show 0 < #U by omega)
    have u := (root a aU).1
    have eq : W = cubeDual G U := by
      refine eq_of_subset_of_card_le ?_ (d ▸ dual_card_le h u)
      rw [← i]
      intro z m
      obtain ⟨b,bU,rfl⟩ := mem_image.mp m
      exact (root b bU).2
    refine mem_image.mpr ⟨{U,cubeDual G U},mem_image.mpr ⟨U,u,rfl⟩,?_⟩
    simp only [biUnion_insert,singleton_biUnion,id_eq,eq]

theorem endpoint_cubes (h : G.IsSRGWith 99 14 1 2)
    (e : Module.finrank ℚ (squareSpace G) = 716) : 2304 ≤ (cubePartitions G).card := by
  have l := (joint_endpoint h e).2.1
  rw [cube_mass_partitions h] at l
  have t : 2303 < ((cubePartitions G).card : ℚ) := by linarith
  exact_mod_cast t

theorem cube_budget_parity (h : G.IsSRGWith 99 14 1 2) :
    cubeMass G + 2 * (∑ w : Walk G, met w) + 12 * ((prismPairs G).card : ℚ) +
      4 * (((prismPairs G).card % 2 : ℕ) : ℚ) ≤ 49896 := by
  obtain ⟨n,k⟩ := cube_mass_eight h
  obtain ⟨r,c⟩ := meetings_four h
  have b := cube_budget h
  rw [k,c] at b ⊢
  have t : 8 * n + 2 * (4 * r) + 12 * (prismPairs G).card ≤ 49896 := by exact_mod_cast b
  exact_mod_cast (show 8 * n + 2 * (4 * r) + 12 * (prismPairs G).card +
    4 * ((prismPairs G).card % 2) ≤ 49896 by omega)

theorem endpoint_prisms (h : G.IsSRGWith 99 14 1 2)
    (e : Module.finrank ℚ (squareSpace G) = 716) : (Diagonal.prismPairs G).card ≤ 450 := by
  by_contra! p
  have u := (joint_endpoint h e).1
  have v : (prismPairs G).card = 451 := by omega
  have r : (Module.finrank ℚ (squareSpace G) : ℚ) = 716 := by exact_mod_cast e
  have t := weighted_ceiling h (a := 1477/10000) (b := 1293/50000) (y := 12941/500000)
    (by norm_num) (by norm_num) (by norm_num)
  have z := cube_budget_parity h
  rw [v] at z
  norm_num at z
  unfold mixedBound at t
  have w : ((prismPairs G).card : ℚ) = 451 := by exact_mod_cast v
  linarith only [t,z,w,r,met_third h,diagonal_gap_nonneg G]

theorem endpoint_exclusion (h : G.IsSRGWith 99 14 1 2)
    (p : 451 ≤ (Diagonal.prismPairs G).card) : Module.finrank ℚ (squareSpace G) ≤ 715 := by
  by_contra! b
  have t := endpoint_prisms h (le_antisymm (tip_ceiling h) b)
  omega

section Faces

variable {x u y v z t : V}

local notation "A" => G.adjMatrix ℚ

private lemma full_face_step (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v)
    (xz : G.Adj x z) (vz : G.Adj v z) (ut : G.Adj u t) (yt : G.Adj y t)
    (ntz : ¬ G.Adj t z) (a : hubCount G x z t ≠ 0) (b : hubCount G v z t ≠ 0) :
    flat (Walk.step h (Walk.of w)) = 1 ∧ ¬ (Walk.of w).meets := by
  obtain ⟨p,q,tp,tq,l⟩ := hub_some h a
  obtain ⟨k,g,tk,tg,r⟩ := hub_some h b
  obtain ⟨⟨-,_,_,_,yk,_⟩,-,-,-,-⟩ := hex_side h w.rot.rev xz vz ut yt ntz l tp tq r tk tg
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have ⟨kz,vg,kv,_,zg,gk⟩ := r
  have vt : v ≠ t := fun e => w.rot.missing h (e ▸ ut)
  have s : circuit G v y t k := ⟨vt,yk,yv.symm,yt,tk,kv⟩
  have nyk := s.rot.missing h
  have nxs : ¬ G.Adj x k := fun e => kz (Diagonal.unique h vx kv.symm e vz xz)
  constructor
  · rw [Walk.step_of h w s ut]
    obtain ⟨d,vd,kd⟩ := Diagonal.triangle h kv.symm
    obtain ⟨e,ve,ye⟩ := Diagonal.triangle h yv.symm
    have ndu : ¬ G.Adj d u := fun f => by
      have de : d = x := Coincidence.pair h w.rot f.symm vd (fun i => nyk (i ▸ kd.symm))
      exact nxs (de ▸ kd.symm)
    have neg : ¬ G.Adj e g := fun f => by
      have ek : e ≠ k := fun i => nyk (i ▸ ye)
      have ez : e = z := Coincidence.pair h r.rot.rev ve f.symm ek
      exact xy (Diagonal.unique h vz vx xz.symm yv.symm (ez ▸ ye.symm))
    have d0 := directions_walk h s
    rw [prism_walk h s uy.symm ut.symm vd kd,prism_walk h s.rev gk.symm tg ve ye] at d0
    simp only [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right ndu,ite_eq_right neg,add_zero] at d0
    exact ite_eq_left (show Diagonal.directions G v t = 0 by exact_mod_cast d0)
  · rintro ⟨t',g',k',c⟩
    change Coincidence G t' u y g' k' x v at c
    have tt : t' = t := Diagonal.unique h uy c.ru.symm c.ry.symm ut yt
    subst t'
    have kk : k' = k := Coincidence.pair h s c.vk c.rk (c.rev h).ug.symm
    subst k'
    have gg : g' = g := Diagonal.unique h tk c.rg c.gk.symm tg gk.symm
    subst g'
    exact vg (Diagonal.unique h xz vx.symm vz.symm c.xg zg)

private lemma face_step_bound (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v)
    (xz : G.Adj x z) (vz : G.Adj v z) (ut : G.Adj u t) (yt : G.Adj y t) :
    faceCount G x v z t + met (Walk.of w) + prismWalk G x u y v ≤
      2 + flat (Walk.step h (Walk.of w)) := by
  have f : met (Walk.of w) ≤ flat (Walk.step h (Walk.of w)) := by
    unfold met flat
    split
    · next a => rw [ite_eq_left (flat_step h a)]
    · split <;> norm_num
  rw [prism_walk h w ut yt xz vz]
  by_cases n : G.Adj t z
  · have a := hex_near h w.rot.rev xz vz ut yt n
    rw [show A z t = 1 by simp [n.symm]]
    linarith only [a,f]
  rw [show A z t = 0 by simp [G.adj_comm z t,n]]
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have tx : t ≠ x := fun e => w.missing h (e ▸ yt.symm)
  have tv : t ≠ v := fun e => w.rot.missing h (e ▸ ut)
  have nx : ¬ G.Adj t x := fun a => xy (Diagonal.unique h ut xu.symm a uy yt.symm)
  have nv : ¬ G.Adj t v := fun a => uv (Diagonal.unique h yt uy.symm ut.symm yv a)
  have tz : t ≠ z := fun e => nx (e ▸ xz.symm)
  obtain ⟨l,r⟩ := hex_far h vx.symm xz vz tx tv tz nx nv n
  by_cases k : 3 ≤ faceCount G x v z t
  · obtain ⟨a,b⟩ := r k
    obtain ⟨e,m⟩ := full_face_step h w xz vz ut yt n a b
    rw [e,met,ite_eq_right m]
    linarith only [l]
  · obtain ⟨m,e⟩ := hex_integer h x v z t
    rw [e] at k ⊢
    have a : ¬ 3 ≤ m := by exact_mod_cast k
    have b : (m : ℚ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
    linarith only [b,f]

theorem hex_uncovered (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j k => ∑ t, faceCount G i j k t ^ 2) ≤
      99792 - 36 * ((prismPairs G).card : ℚ) + 24 * ((Diagonal.uncovered G).card : ℚ) -
        3 * ∑ w : Walk G, met w := by
  let F (u x v y : V) := ∑ z, A z x * A z v * ∑ t, A t u * A t y * faceCount G x v z t
  have a (w : Walk G) : F w.1.2.1 w.1.1 w.1.2.2.2 w.1.2.2.1 + met w + walkPrism w ≤
      2 + flat (Walk.step h w) := by
    obtain ⟨x,u,y,v,c,rfl⟩ := walk_cases w
    obtain ⟨t,ut,yt⟩ := Diagonal.triangle h c.2.2.2.1
    obtain ⟨z,xz,vz⟩ := Diagonal.triangle h c.2.2.2.2.2.symm
    have e : F u x v y = faceCount G x v z t := hub_value h c.rot.rev xz vz ut yt (faceCount G)
    change F u x v y + _ + _ ≤ _
    rw [e]
    exact face_step_bound h c xz vz ut yt
  have b := sum_le_sum (s := univ) fun w _ => a w
  simp only [sum_add_distrib,Equiv.sum_comp (Walk.step h) flat] at b
  have c : (∑ _w : Walk G, (2 : ℚ)) = 2 * 16632 := by
    rw [← around_walks (G := G) fun _ _ _ _ => 2,← around_count h,← around_scale]
    simp
  have p : (∑ w : Walk G, walkPrism w) = 12 * ((prismPairs G).card : ℚ) :=
    (around_walks (prismWalk G)).symm.trans (prism_around h)
  have d := hub_flip (G := G) F
  rw [around_walks] at d
  rw [hex_cycle,hub_around h (faceCount G)]
  change 3 * aroundSum G F ≤ _
  linarith only [b,d,c,p,uncovered_flats h]

end Faces

theorem uncovered_ceiling (h : G.IsSRGWith 99 14 1 2) {a b y : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    (Module.finrank ℚ (squareSpace G) : ℚ) + 16 * a * b * y^2 / 3 *
      (24948 - 18 * ((prismPairs G).card : ℚ) - 24 * ((Diagonal.uncovered G).card : ℚ) +
        3 * ∑ w : Walk G, met w) ≤
      mixedBound a b y (prismPairs G).card (∑ w : Walk G, met w) (cubeMass G) (diagonalGap G) := by
  have f : 100 * 1386 ≤ triangleSum G (fun i j z =>
      mixedForm G (faceMark i j z) (faceMark i j z)) := by
    rw [← triangle_count h,← triangle_scale]
    exact triangle_mono fun i j z ij iz jz => (mul_one _).trans_le (face_self h ij iz jz).ge
  have s : 730/9 * 16632 ≤ aroundSum G (fun x u z v =>
      mixedForm G (squareMark x u z v) (squareMark x u z v)) := by
    rw [← around_count h,← around_scale]
    exact around_mono fun x u z v w => (mul_one _).trans_le (square_self h w).ge
  have t : 99 * 280 = ∑ x, mixedForm G (tipMark G x) (tipMark G x) := by
    rw [sum_congr rfl fun x _ => tip_self h x,sum_const,card_univ,h.card,nsmul_eq_mul]
    norm_num
  have faces := (face_tips h).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hex_uncovered h) (by norm_num)))
  have tips := (tip_pairs h).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (tip_total_square h) (by norm_num)))
  unfold mixedBound cubeMass
  linear_combination mixed_test h ha hb y + y / 16 * s + y * a / 3 * f + 2 * y * b * t +
    y^2 / 1024 * square_pairs h + y^2 * a / 96 * square_faces h +
    y^2 * b / 16 * square_tips_gap h + (y*a/6)^2 * face_pairs h +
    y^2 * a * b / 3 * faces + (y*b)^2 * tips

theorem upper_prisms (h : G.IsSRGWith 99 14 1 2)
    (e : 715 ≤ Module.finrank ℚ (squareSpace G)) : (Diagonal.prismPairs G).card ≤ 810 := by
  have w := uncovered_ceiling h (a := 59/400) (b := 13/600) (y := 6493/250000)
    (by norm_num) (by norm_num) (by norm_num)
  unfold mixedBound at w
  have r : 715 ≤ (Module.finrank ℚ (squareSpace G) : ℚ) := by exact_mod_cast e
  have l : 9 * ((prismPairs G).card : ℚ) + (Diagonal.uncovered G).card ≤ 7676 := by
    exact_mod_cast Diagonal.square_trade h
  have n : 0 ≤ ∑ w : Walk G, met w := sum_nonneg fun w _ => (met_range w).1
  have u : ((prismPairs G).card : ℚ) < 812 := by
    linarith only [w,r,l,n,cube_budget h,diagonal_gap_nonneg G]
  have v : (prismPairs G).card < 812 := by exact_mod_cast u
  by_contra! p
  have i : (prismPairs G).card = 811 := by omega
  have z := cube_budget_parity h
  rw [i] at z
  norm_num at z
  have j : ((prismPairs G).card : ℚ) = 811 := by exact_mod_cast i
  linarith only [w,r,l,n,z,j,diagonal_gap_nonneg G]

theorem cube_support_budget (h : G.IsSRGWith 99 14 1 2) :
    16 * ((cubeSupports G).card : ℚ) + (∑ w : Walk G, met w) +
      48 * ((Diagonal.grids G).card : ℚ) ≤ 44352 := by
  have t : 2079 + 9 * ((Diagonal.grids G).card : ℚ) ≤
      3 * ((prismPairs G).card : ℚ) + (Diagonal.uncovered G).card := by
    exact_mod_cast (Diagonal.prism_balance h).2
  rw [← cube_mass_supports h]
  linarith only [cube_budget h,(uncovered_meetings h).2,t]

theorem cube_support_bound (h : G.IsSRGWith 99 14 1 2) : (cubeSupports G).card ≤ 2772 := by
  have n : 0 ≤ ∑ w : Walk G, met w := sum_nonneg fun w _ => (met_range w).1
  have g : (0 : ℚ) ≤ (Diagonal.grids G).card := Nat.cast_nonneg _
  have t : ((cubeSupports G).card : ℚ) ≤ 2772 := by linarith only [cube_support_budget h,n,g]
  exact_mod_cast t

private lemma full_separation (h : G.IsSRGWith 99 14 1 2) (w : Walk G)
    (n : fullValue h w ≠ 0) : fullValue h (Walk.step h w) = 0 ∧
      fullValue h (Walk.step h (Walk.step h w)) = 0 := by
  obtain ⟨-,r,a,b⟩ := (full_cases h w).resolve_left n
  constructor
  · by_contra v
    obtain ⟨-,s,c,d⟩ := (full_cases h _).resolve_left v
    exact ahead_full h r a b s c d
  · by_contra v
    obtain ⟨-,-,-,d⟩ := (full_cases h _).resolve_left v
    exact skew_half h r.2 a d

private lemma full_window (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    fullValue h w + fullValue h (Walk.step h w) + fullValue h (Walk.step h (Walk.step h w)) ≤
      rungValue w + flat w := by
  have f (v : Walk G) : fullValue h v ≤ rungValue v + flat v := by
    rcases full_cases h v with o | ⟨o,r,-⟩
    · rw [o]
      exact add_nonneg (by unfold rungValue; split <;> norm_num) (by unfold flat; split <;> norm_num)
    · obtain ⟨a,b⟩ := rung_value r
      rw [o,a,b,add_zero]
  by_cases a : fullValue h w = 0
  · rw [a,zero_add,← cover_next h w]
    by_cases b : fullValue h (Walk.step h w) = 0
    · rw [b,zero_add,← cover_next h (Walk.step h w)]
      exact f _
    rw [(full_separation h _ b).1,add_zero]
    exact f _
  obtain ⟨b,c⟩ := full_separation h _ a
  rw [b,c,add_zero,add_zero]
  exact f _

theorem separated_cubes (h : G.IsSRGWith 99 14 1 2) :
    cubeMass G + 2 * doubleCount G ≤
      38808 + 8 * ((prismPairs G).card : ℚ) + ∑ w : Walk G, met w := by
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  have a := sum_le_sum (s := univ) fun w _ => full_window h w
  have b := sum_le_sum (s := univ) fun w _ => own_arrows h w
  have c : (∑ w, fullValue h (Walk.step h (Walk.step h w))) = ∑ w, fullValue h w :=
    Equiv.sum_comp ((Walk.step h).trans (Walk.step h)) (fullValue h)
  have d : (∑ w, skewValue h (Walk.reverse w)) = ∑ w, skewValue h w :=
    Equiv.sum_comp R (skewValue h)
  have n : 0 ≤ ∑ w : Walk G, doubled h w * (1 - flat w) := by
    refine sum_nonneg fun w _ => mul_nonneg ?_ ?_
    · unfold doubled; split <;> norm_num
    · unfold flat; split <;> norm_num
  simp only [sum_add_distrib] at a b
  unfold cubeMass
  linarith only [a,b,c,d,n,Equiv.sum_comp (Walk.step h) (fullValue h),rungs_total h,
    flat_total h,cubes_capped h,(capped_total h).1]

theorem cube_spacing_bound (h : G.IsSRGWith 99 14 1 2) :
    (cubeSupports G).card ≤ 2702 := by
  have n : 0 ≤ ∑ w : Walk G, met w := sum_nonneg fun w _ => (met_range w).1
  have k : ((cubeSupports G).card : ℚ) < 2703 := by
    linarith only [n,cube_budget h,separated_cubes h,double_nonneg (G := G),cube_mass_supports h]
  have l : (cubeSupports G).card < 2703 := by exact_mod_cast k
  omega

theorem endpoint_supports (h : G.IsSRGWith 99 14 1 2)
    (e : Module.finrank ℚ (squareSpace G) = 716) :
    2304 ≤ (cubeSupports G).card ∧ (cubeSupports G).card ≤ 2737 := by
  have t := weighted_ceiling h (a := 15517/100000) (b := 2367/100000) (y := 1291/50000)
    (by norm_num) (by norm_num) (by norm_num)
  unfold mixedBound at t
  have r : (Module.finrank ℚ (squareSpace G) : ℚ) = 716 := by exact_mod_cast e
  have g : (0 : ℚ) ≤ (Diagonal.grids G).card := Nat.cast_nonneg _
  have u : ((cubeSupports G).card : ℚ) < 2738 := by
    linarith only [t,r,g,cube_budget h,cube_support_budget h,cube_mass_supports h,
      diagonal_gap_nonneg G]
  have v : (cubeSupports G).card < 2738 := by exact_mod_cast u
  have q : (cubeSupports G).card = (cubePartitions G).card := by
    have a : ((cubeSupports G).card : ℚ) = (cubePartitions G).card := by
      linarith only [cube_mass_supports h,cube_mass_partitions h]
    exact_mod_cast a
  exact ⟨q.symm ▸ endpoint_cubes h e,Nat.le_of_lt_succ v⟩

theorem endpoint_spacing (h : G.IsSRGWith 99 14 1 2)
    (e : Module.finrank ℚ (squareSpace G) = 716) :
    2304 ≤ (cubeSupports G).card ∧ (cubeSupports G).card ≤ 2691 := by
  have t := weighted_ceiling h (a := 15432/100000) (b := 2388/100000) (y := 25828/1000000)
    (by norm_num) (by norm_num) (by norm_num)
  unfold mixedBound at t
  have r : (Module.finrank ℚ (squareSpace G) : ℚ) = 716 := by exact_mod_cast e
  have u : ((cubeSupports G).card : ℚ) < 2692 := by
    linarith only [t,r,cube_budget h,separated_cubes h,cube_mass_supports h,
      double_nonneg (G := G),diagonal_gap_nonneg G]
  have v : (cubeSupports G).card < 2692 := by exact_mod_cast u
  exact ⟨(endpoint_supports h e).1,Nat.le_of_lt_succ v⟩

end Conway99.Correspondence
