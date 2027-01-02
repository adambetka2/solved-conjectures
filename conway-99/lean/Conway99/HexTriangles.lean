module

public import Conway99.MixedForm

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)
open Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b c e f i j k l p q r s u v x y z : V}

local notation "A" => G.adjMatrix ℚ

lemma hub_flip (F : V → V → V → V → ℚ) :
    aroundSum G (fun x u y v => F u x v y) = aroundSum G F :=
  (around_rot fun x u y v => F x v y u).trans (around_rev F)

lemma hub_around (h : G.IsSRGWith 99 14 1 2) (F : V → V → V → V → ℚ) :
    triangleSum G (fun i j z => ∑ a, hubCount G i j a * F i j z a) =
      aroundSum G (fun b i j c => ∑ z, A z i * A z j * ∑ a, A a b * A a c * F i j z a) := by
  have t (i j : V) : (∑ z, if G.Adj i j ∧ G.Adj i z ∧ G.Adj j z then
      ∑ a, hubCount G i j a * F i j z a else 0) = ∑ b, ∑ c, if circuit G b i j c then
        ∑ z, A z i * A z j * ∑ a, A a b * A a c * F i j z a else 0 := by
    by_cases e : G.Adj i j
    · obtain ⟨z,iz,jz⟩ := Diagonal.triangle h e
      rw [triangle_edge h e iz jz fun i j z => ∑ a, hubCount G i j a * F i j z a]
      simp only [hubCount,hubPair,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      split
      · next w =>
        rw [apex_sum h e iz jz fun z => ∑ a, A a b * A a c * F i j z a]
        refine sum_congr rfl fun a _ => ?_
        rw [show A b c = 1 by simp [w.2.2.2.2.2.symm]]
        ring
      · exact sum_eq_zero fun a _ => by ring
    · rw [sum_eq_zero fun z _ => ite_eq_right fun p => e p.1]
      exact (sum_eq_zero fun b _ => sum_eq_zero fun c _ => ite_eq_right fun w => e w.2.2.2.1).symm
  unfold triangleSum aroundSum
  simp only [t]
  exact (sum_congr rfl fun i _ => sum_comm).trans sum_comm

lemma hub_value (h : G.IsSRGWith 99 14 1 2) (w : circuit G b i j c) (iz : G.Adj i z)
    (jz : G.Adj j z) (ba : G.Adj b a) (ca : G.Adj c a) (F : V → V → V → V → ℚ) :
    (∑ z, A z i * A z j * ∑ a, A a b * A a c * F i j z a) = F i j z a := by
  rw [apex_sum h w.2.2.2.1 iz jz fun z => ∑ a, A a b * A a c * F i j z a,
    apex_sum h w.2.2.2.2.2.symm ba ca]

lemma hub_total (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j _ => ∑ a, hubCount G i j a) = 16632 := by
  have t := hub_around h fun _ _ _ _ => 1
  simp only [mul_one] at t
  rw [t,← around_count h]
  refine le_antisymm (around_mono fun b i j c w => le_of_eq ?_)
    (around_mono fun b i j c w => ge_of_eq ?_)
  all_goals
    obtain ⟨z,iz,jz⟩ := Diagonal.triangle h w.2.2.2.1
    obtain ⟨a,ba,ca⟩ := Diagonal.triangle h w.2.2.2.2.2.symm
    have s := hub_value h w iz jz ba ca fun _ _ _ _ => 1
    simpa only [mul_one] using s

lemma hub_nonneg (h : G.IsSRGWith 99 14 1 2) (i j a : V) : 0 ≤ hubCount G i j a := by
  obtain ⟨n,e⟩ := hub_integer h i j a
  rw [e]
  exact Nat.cast_nonneg n

lemma hub_find (e : hubPair G i j a b = 1) :
    ∃ c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ circuit G b i j c := by
  by_contra! n
  rw [pair_zero fun c ab ac bc => n c ab ac bc] at e
  norm_num at e

lemma hub_some (h : G.IsSRGWith 99 14 1 2) (n : hubCount G i j a ≠ 0) :
    ∃ b c, G.Adj a b ∧ G.Adj a c ∧ circuit G b i j c := by
  obtain ⟨b,-,e⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨c,ab,ac,-,w⟩ := hub_find ((pair_integer h i j a b).resolve_left e)
  exact ⟨b,c,ab,ac,w⟩

lemma hub_met (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (ur : G.Adj u r)
    (yr : G.Adj y r) : hubCount G x v r - 1 ≤ met (of w) := by
  classical
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  obtain ⟨z,vz,xz⟩ := Diagonal.triangle h vx
  have rx : r ≠ x := fun e => w.missing h (e ▸ yr.symm)
  have nrx : ¬ G.Adj r x := fun e => xy (Diagonal.unique h ur xu.symm e uy yr.symm)
  have two := hub_share h vx.symm xz vz rx nrx
  have pos := hub_nonneg h x z r
  by_cases m : (of w).meets
  · rw [met,ite_eq_left m]
    linarith only [two,pos]
  · rw [met,ite_eq_right m]
    have one (b : V) : hubPair G x v r b ≤ if b = u then 1 else 0 := by
      by_cases e : b = u
      · rw [ite_eq_left e]
        rcases pair_integer h x v r b with g|g <;> rw [g]
        norm_num
      · rw [ite_eq_right e]
        rcases pair_integer h x v r b with g|g
        · exact g.le
        · obtain ⟨c,rb,rc,bc,q⟩ := hub_find g
          exact (m ⟨r,b,c,ur.symm,yr.symm,rb,rc,uy,bc,xu,q.2.2.1.symm,yv.symm,q.2.2.2.2.1,
            vx.symm,Ne.symm e⟩).elim
    have t := sum_le_sum (s := univ) fun b _ => one b
    rw [sum_ite_eq',ite_eq_left (mem_univ u)] at t
    change hubCount G x v r ≤ 1 at t
    linarith only [t]

lemma hub_square_back (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j _ => ∑ a, hubCount G i j a * (hubCount G i j a - 1)) ≤
      ∑ w : Walk G, met w := by
  rw [hub_around h fun i j _ a => hubCount G i j a - 1,← hub_flip,around_walks]
  refine sum_le_sum fun w _ => ?_
  obtain ⟨x,u,y,v,q,rfl⟩ := walk_cases w
  obtain ⟨r,ur,yr⟩ := Diagonal.triangle h q.2.2.2.1
  obtain ⟨z,vz,xz⟩ := Diagonal.triangle h q.2.2.2.2.2
  exact (hub_value h q.rot.rev xz vz ur yr fun i j _ a => hubCount G i j a - 1).le.trans
    (hub_met h q ur yr)

def hubMates (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (s : V) : Finset (V × V) :=
  univ.filter fun p => G.Adj p.1 p.2 ∧ G.Adj p.1 s ∧ G.Adj p.2 s

omit [DecidableEq V] in
lemma hub_mates_mem {o : V × V} :
    o ∈ hubMates G s ↔ G.Adj o.1 o.2 ∧ G.Adj o.1 s ∧ G.Adj o.2 s := by
  simp [hubMates]

lemma hub_mates_card (h : G.IsSRGWith 99 14 1 2) (s : V) : #(hubMates G s) = 14 := by
  rw [← h.regular s,← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun p _ => p.1) (fun p m => ?_) (fun p m q n e => ?_) fun i m => ?_
  · simpa using (hub_mates_mem.mp m).2.1.symm
  · obtain ⟨a,b,c⟩ := hub_mates_mem.mp m
    obtain ⟨a',b',c'⟩ := hub_mates_mem.mp n
    refine Prod.ext e (Diagonal.unique h b a c.symm ?_ c'.symm)
    exact e ▸ a'
  · have e : G.Adj i s := by simpa [G.adj_comm] using m
    obtain ⟨j,ij,sj⟩ := Diagonal.triangle h e
    exact ⟨(i,j),hub_mates_mem.mpr ⟨ij,e,sj.symm⟩,rfl⟩

omit [DecidableEq V] in
lemma hub_mates_sum (F : V → V → V → ℚ) :
    (∑ s, ∑ o ∈ hubMates G s, F o.1 o.2 s) = triangleSum G F := by
  simp only [hubMates,sum_filter,Fintype.sum_prod_type,triangleSum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma hub_mates_tip (s t : V) :
    tipCount G s t = (∑ o ∈ hubMates G s, hubCount G o.1 o.2 t) / 2 := by
  rw [tipCount,hubMates,sum_filter,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [adj_flip_rat s i,adj_flip_rat s j]
  rcases adj_cases (G := G) i s with ⟨a,a'⟩|⟨a,a'⟩ <;>
    rcases adj_cases (G := G) j s with ⟨b,b'⟩|⟨b,b'⟩ <;>
      rcases adj_cases (G := G) i j with ⟨c,c'⟩|⟨c,c'⟩ <;> simp [a,b,c]

lemma hub_drop (h : G.IsSRGWith 99 14 1 2) {s : V} {f : V × V → ℚ} {U : Finset (V × V)}
    (sub : U ⊆ hubMates G s) (zero : ∀ o ∈ U, f o = 0) :
    (∑ o ∈ hubMates G s, f o) ^ 2 ≤ (14 - (#U : ℚ)) * ∑ o ∈ hubMates G s, f o ^ 2 := by
  have a : (∑ o ∈ hubMates G s \ U, f o) = ∑ o ∈ hubMates G s, f o :=
    sum_subset sdiff_subset fun o m n => zero o (by
      by_contra q
      exact n (mem_sdiff.mpr ⟨m,q⟩))
  have b : (∑ o ∈ hubMates G s \ U, f o ^ 2) ≤ ∑ o ∈ hubMates G s, f o ^ 2 :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun o _ _ => sq_nonneg _
  have c : (#(hubMates G s \ U) : ℚ) = 14 - #U := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),hub_mates_card h]
    norm_num
  have t := sum_mul_sq_le_sq_mul_sq (hubMates G s \ U) (fun _ => (1 : ℚ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at t
  rw [a,c] at t
  have pos : (0 : ℚ) ≤ 14 - #U := by rw [← c]; exact Nat.cast_nonneg _
  exact t.trans (mul_le_mul_of_nonneg_left b pos)

lemma hub_spread (h : G.IsSRGWith 99 14 1 2) (s t : V) :
    (∑ o ∈ hubMates G s, hubCount G o.1 o.2 t) ^ 2 ≤
      10 * (∑ o ∈ hubMates G s, hubCount G o.1 o.2 t ^ 2) +
        2 * ∑ o ∈ hubMates G s, hubCount G o.1 o.2 t * A t s := by
  have pos : 0 ≤ ∑ o ∈ hubMates G s, hubCount G o.1 o.2 t ^ 2 := sum_nonneg fun o _ => sq_nonneg _
  by_cases e : s = t
  · subst t
    have z : (∑ o ∈ hubMates G s, hubCount G o.1 o.2 s) = 0 := sum_eq_zero fun o m => by
      obtain ⟨a,b,c⟩ := hub_mates_mem.mp m
      exact (hub_corner h b.symm c.symm a).2
    have z' : (∑ o ∈ hubMates G s, hubCount G o.1 o.2 s * A s s) = 0 := by simp
    rw [z,z']
    linarith only [pos]
  by_cases g : G.Adj s t
  · obtain ⟨d,sd,td⟩ := Diagonal.triangle h g
    have ne : ((t,d) : V × V) ≠ (d,t) := fun i => td.ne (congrArg Prod.fst i)
    have a := hub_drop h (s := s) (f := fun o => hubCount G o.1 o.2 t) (U := {(t,d),(d,t)})
      (by
        intro o m
        rw [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl
        · exact hub_mates_mem.mpr ⟨td,g.symm,sd.symm⟩
        · exact hub_mates_mem.mpr ⟨td.symm,sd.symm,g.symm⟩)
      (by
        intro o m
        rw [mem_insert,mem_singleton] at m
        have z := (hub_corner h td g.symm sd.symm).1
        rcases m with rfl|rfl
        · exact z
        · exact (hub_swap _ _ _).trans z)
    rw [card_pair ne] at a
    have b : (∑ o ∈ hubMates G s, hubCount G o.1 o.2 t ^ 2) =
        ∑ o ∈ hubMates G s, hubCount G o.1 o.2 t * A t s := by
      refine sum_congr rfl fun o m => ?_
      obtain ⟨ij,is,js⟩ := hub_mates_mem.mp m
      have q : hubCount G o.1 o.2 t = 0 ∨ hubCount G o.1 o.2 t = 1 := by
        by_cases c1 : t = o.1
        · exact Or.inl (by rw [c1]; exact (hub_corner h ij is js).1)
        by_cases c2 : G.Adj t o.1
        · exact Or.inl (hub_near h c2 _)
        have l := hub_single h is.symm js.symm ij g.symm c1 c2
        obtain ⟨n,r⟩ := hub_integer h o.1 o.2 t
        rw [r] at l ⊢
        have k : n ≤ 1 := by exact_mod_cast l
        interval_cases n <;> simp
      rw [show A t s = 1 by simp [g.symm]]
      rcases q with q|q <;> rw [q] <;> norm_num
    push_cast at a
    linarith only [a,b]
  · obtain ⟨c,d,w⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨e,g⟩)
    obtain ⟨p,cp,sp⟩ := Diagonal.triangle h w.2.2.1.symm
    obtain ⟨q,dq,sq⟩ := Diagonal.triangle h w.2.2.2.2.2
    have sc := w.2.2.1
    have ct := w.2.2.2.1
    have td := w.2.2.2.2.1
    have ds := w.2.2.2.2.2
    have cd := w.2.1
    have ncd := w.rot.missing h
    have cq : c ≠ q := fun i => ncd (i ▸ dq.symm)
    have pd : p ≠ d := fun i => ncd (i ▸ cp)
    have a := hub_drop h (s := s) (f := fun o => hubCount G o.1 o.2 t)
      (U := {(c,p),(p,c),(d,q),(q,d)})
      (by
        intro o m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl|rfl
        · exact hub_mates_mem.mpr ⟨cp,sc.symm,sp.symm⟩
        · exact hub_mates_mem.mpr ⟨cp.symm,sp.symm,sc.symm⟩
        · exact hub_mates_mem.mpr ⟨dq,ds,sq.symm⟩
        · exact hub_mates_mem.mpr ⟨dq.symm,sq.symm,ds⟩)
      (by
        intro o m
        simp only [mem_insert,mem_singleton] at m
        have z1 := hub_near h ct.symm p
        have z2 := hub_near h td q
        rcases m with rfl|rfl|rfl|rfl
        · exact z1
        · exact (hub_swap _ _ _).trans z1
        · exact z2
        · exact (hub_swap _ _ _).trans z2)
    have k : #({(c,p),(p,c),(d,q),(q,d)} : Finset (V × V)) = 4 := by
      rw [card_insert_of_notMem,card_insert_of_notMem,card_pair]
      · simp [dq.ne]
      · simp [pd,cd]
      · simp [cp.ne,cd,cq]
    have z : (∑ o ∈ hubMates G s, hubCount G o.1 o.2 t * A t s) = 0 :=
      sum_eq_zero fun o _ => by simp [G.adj_comm t s,g]
    rw [k] at a
    rw [z]
    push_cast at a
    linarith only [a]

theorem tip_total_square (h : G.IsSRGWith 99 14 1 2) : ∑ s, ∑ t, tipCount G s t ^ 2 ≤
    41580 + 5/2 * (∑ w : Walk G, met w) + 6 * ((prismPairs G).card : ℚ) := by
  have a := hub_square_back h
  have b := hub_total h
  have c := triangle_hubs h
  have e : triangleSum G (fun i j _ => ∑ t, hubCount G i j t ^ 2) =
      triangleSum G (fun i j _ => ∑ a, hubCount G i j a * (hubCount G i j a - 1)) +
        triangleSum G (fun i j _ => ∑ a, hubCount G i j a) := by
    rw [← triangle_add]
    simp only [← sum_add_distrib]
    congr 1
    funext i j z
    exact sum_congr rfl fun t _ => by ring
  have s1 : (∑ s, ∑ t, ∑ o ∈ hubMates G s, hubCount G o.1 o.2 t ^ 2) =
      triangleSum G (fun i j _ => ∑ t, hubCount G i j t ^ 2) := by
    rw [← hub_mates_sum]
    exact sum_congr rfl fun s _ => sum_comm
  have s2 : (∑ s, ∑ t, ∑ o ∈ hubMates G s, hubCount G o.1 o.2 t * A t s) =
      triangleSum G (fun i j z => ∑ a, hubCount G i j a * A a z) := by
    rw [← hub_mates_sum]
    exact sum_congr rfl fun s _ => sum_comm
  have t := sum_le_sum (s := univ) fun s _ => sum_le_sum (s := univ) fun t _ => hub_spread h s t
  simp only [sum_add_distrib,← mul_sum] at t
  rw [s1,s2,e,b,c] at t
  have r : (∑ s, ∑ t, tipCount G s t ^ 2) =
      (∑ s, ∑ t, (∑ o ∈ hubMates G s, hubCount G o.1 o.2 t) ^ 2) / 4 := by
    simp only [sum_div]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [hub_mates_tip]; ring
  rw [r]
  linarith only [a,t]

lemma hex_side (h : G.IsSRGWith 99 14 1 2) (w : circuit G b i j c) (iz : G.Adj i z)
    (jz : G.Adj j z) (ba : G.Adj b a) (ca : G.Adj c a) (n : ¬ G.Adj a z)
    (w1 : circuit G p i z q) (ap : G.Adj a p) (aq : G.Adj a q)
    (w2 : circuit G r j z s) (ar : G.Adj a r) (as : G.Adj a s) :
    (q ≠ s ∧ b ≠ p ∧ b ≠ r ∧ c ≠ p ∧ c ≠ r ∧ p ≠ r) ∧
      ¬ G.Adj b z ∧ ¬ G.Adj c z ∧ ¬ G.Adj p z ∧ ¬ G.Adj r z := by
  have ⟨bj,ic,bi,ij,jc,cb⟩ := w
  have third {t : V} (at' : G.Adj a t) (ti : G.Adj t i) (tj : G.Adj t j) : False :=
    n (Diagonal.unique h ij ti.symm tj.symm iz jz ▸ at')
  have nb : ¬ G.Adj b z := fun e => bj (Diagonal.unique h iz bi.symm e.symm ij jz.symm)
  have nc : ¬ G.Adj c z := fun e => ic (Diagonal.unique h jz ij.symm iz.symm jc e.symm)
  have pr : p ≠ r := fun e => third ap w1.2.2.1 (e ▸ w2.2.2.1)
  refine ⟨⟨fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_,pr⟩,nb,nc,w1.missing h,
    w2.missing h⟩
  · exact pr (Diagonal.unique h aq ap w1.2.2.2.2.2 ar (e ▸ w2.2.2.2.2.2))
  · have t : c = q := Diagonal.unique h ba cb.symm ca.symm (e ▸ w1.2.2.2.2.2.symm) aq
    exact nc (t ▸ w1.2.2.2.2.1.symm)
  · exact third ba.symm bi (e ▸ w2.2.2.1)
  · exact third ca.symm (e ▸ w1.2.2.1) jc.symm
  · have t : b = s := Diagonal.unique h ca cb ba.symm (e ▸ w2.2.2.2.2.2.symm) as
    exact nb (t ▸ w2.2.2.2.2.1.symm)

lemma hex_budget (h : G.IsSRGWith 99 14 1 2) (o : [a,z,q,s,b,c,p,r,i,j,e,k].Nodup)
    (aq : G.Adj a q) (as : G.Adj a s) (ab : G.Adj a b) (ac : G.Adj a c) (ap : G.Adj a p)
    (ar : G.Adj a r) (zq : G.Adj z q) (zs : G.Adj z s) (zi : G.Adj z i) (zj : G.Adj z j)
    (ze : G.Adj z e) (zk : G.Adj z k) (pq : G.Adj p q) (rs : G.Adj r s) (bc : G.Adj b c)
    (ij : G.Adj i j) (bi : G.Adj b i) (cj : G.Adj c j) (pi : G.Adj p i) (rj : G.Adj r j)
    (eb : G.Adj e b) (kc : G.Adj k c)
    (g : (G.Adj q e ∧ G.Adj s k) ∨ (G.Adj q k ∧ G.Adj s e)) : False := by
  let L : Fin 12 → V := [a,z,q,s,b,c,p,r,i,j,e,k].get
  have one : Function.Injective L := List.nodup_iff_injective_get.mp o
  let m : Fin 12 → ℚ := ![6,6,4,4,4,4,3,3,4,4,3,3]
  have t := degree_budget h one m (by intro i; fin_cases i <;> norm_num [m]) fun i => by
    fin_cases i
    · exact many_near (s := L) (i := 0) {2,3,4,5,6,7} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨aq,as,ab,ac,ap,ar⟩)
    · exact many_near (s := L) (i := 1) {2,3,8,9,10,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨zq,zs,zi,zj,ze,zk⟩)
    · rcases g with ⟨g,-⟩|⟨g,-⟩
      · exact many_near (s := L) (i := 2) {0,1,6,10} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨aq.symm,zq.symm,pq.symm,g⟩)
      · exact many_near (s := L) (i := 2) {0,1,6,11} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨aq.symm,zq.symm,pq.symm,g⟩)
    · rcases g with ⟨-,g⟩|⟨-,g⟩
      · exact many_near (s := L) (i := 3) {0,1,7,11} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨as.symm,zs.symm,rs.symm,g⟩)
      · exact many_near (s := L) (i := 3) {0,1,7,10} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨as.symm,zs.symm,rs.symm,g⟩)
    · exact many_near (s := L) (i := 4) {0,5,8,10} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ab.symm,bc,bi,eb.symm⟩)
    · exact many_near (s := L) (i := 5) {0,4,9,11} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ac.symm,bc.symm,cj,kc.symm⟩)
    · exact many_near (s := L) (i := 6) {0,2,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ap.symm,pq,pi⟩)
    · exact many_near (s := L) (i := 7) {0,3,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨ar.symm,rs,rj⟩)
    · exact many_near (s := L) (i := 8) {1,4,6,9} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨zi.symm,bi.symm,pi.symm,ij⟩)
    · exact many_near (s := L) (i := 9) {1,5,7,8} rfl (by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨zj.symm,cj.symm,rj.symm,ij.symm⟩)
    · rcases g with ⟨g,-⟩|⟨-,g⟩
      · exact many_near (s := L) (i := 10) {1,4,2} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨ze.symm,eb,g.symm⟩)
      · exact many_near (s := L) (i := 10) {1,4,3} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨ze.symm,eb,g.symm⟩)
    · rcases g with ⟨-,g⟩|⟨g,-⟩
      · exact many_near (s := L) (i := 11) {1,5,3} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨zk.symm,kc,g.symm⟩)
      · exact many_near (s := L) (i := 11) {1,5,2} rfl (by
          simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
          exact ⟨zk.symm,kc,g.symm⟩)
  norm_num [m,Fin.sum_univ_succ] at t

lemma hex_apart (h : G.IsSRGWith 99 14 1 2) (w : circuit G b i j c) (iz : G.Adj i z)
    (jz : G.Adj j z) (ba : G.Adj b a) (ca : G.Adj c a) (n : ¬ G.Adj a z)
    (w1 : circuit G p i z q) (ap : G.Adj a p) (aq : G.Adj a q)
    (w2 : circuit G r j z s) (ar : G.Adj a r) (as : G.Adj a s)
    (w3 : circuit G e b a f) (ze : G.Adj z e) (zf : G.Adj z f)
    (w4 : circuit G k c a l) (zk : G.Adj z k) (zl : G.Adj z l) : False := by
  obtain ⟨⟨qs,bp,br,cp,cr,pr⟩,nb,nc,np,nr⟩ := hex_side h w iz jz ba ca n w1 ap aq w2 ar as
  obtain ⟨⟨fl,ie,ik,je,jk,ek⟩,ni,nj,ne,nk⟩ :=
    hex_side h w.rot.rev ba ca iz jz (fun g => n g.symm) w3 ze zf w4 zk zl
  have ⟨bj,ic,bi,ij,jc,cb⟩ := w
  have pq := w1.2.2.2.2.2.symm
  have rs := w2.2.2.2.2.2.symm
  have zq := w1.2.2.2.2.1
  have zs := w2.2.2.2.2.1
  have fe := w3.2.2.2.2.2
  have lk := w4.2.2.2.2.2
  have az : a ≠ z := fun g => nb (g ▸ ba)
  have off {x y : V} (m : ¬ G.Adj x z) (g : G.Adj y z) : x ≠ y := fun i => m (i ▸ g)
  have out {x y : V} (m : ¬ G.Adj y a) (g : G.Adj a x) : x ≠ y := fun i => m (i ▸ g.symm)
  obtain ⟨x,y,o⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨az,n⟩)
  have mem {t : V} (g : G.Adj a t) (g' : G.Adj z t) : t = x ∨ t = y := by
    have m : t ∈ Diagonal.common G a z := Diagonal.mem_common.mpr ⟨g,g'⟩
    rwa [o.parents h,mem_insert,mem_singleton] at m
  have af := w3.2.2.2.2.1
  have al := w4.2.2.2.2.1
  have g : (G.Adj q e ∧ G.Adj s k) ∨ (G.Adj q k ∧ G.Adj s e) := by
    have c1 : f = q ∧ l = s ∨ f = s ∧ l = q := by
      rcases mem aq zq with g1|g1 <;> rcases mem as zs with g2|g2 <;>
        rcases mem af zf with g3|g3 <;> rcases mem al zl with g4|g4
      all_goals
        first
          | exact (qs (g1.trans g2.symm)).elim
          | exact (fl (g3.trans g4.symm)).elim
          | exact Or.inl ⟨g3.trans g1.symm,g4.trans g2.symm⟩
          | exact Or.inr ⟨g3.trans g2.symm,g4.trans g1.symm⟩
    rcases c1 with ⟨g1,g2⟩|⟨g1,g2⟩
    · exact Or.inl ⟨g1 ▸ fe,g2 ▸ lk⟩
    · exact Or.inr ⟨g2 ▸ lk,g1 ▸ fe⟩
  refine hex_budget h (a := a) (z := z) (q := q) (s := s) (b := b) (c := c) (p := p) (r := r)
    (i := i) (j := j) (e := e) (k := k) ?_ aq as ba.symm ca.symm ap ar zq zs iz.symm jz.symm
    ze zk pq rs cb.symm ij bi jc.symm w1.2.2.1 w2.2.2.1 w3.2.2.1 w4.2.2.1 g
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
    not_false_eq_true,and_true]
  exact ⟨⟨az,aq.ne,as.ne,ba.ne.symm,ca.ne.symm,ap.ne,ar.ne,off n iz,off n jz,off n ze.symm,
      off n zk.symm⟩,
    ⟨zq.ne,zs.ne,(out (fun g => n g.symm) ba.symm).symm,(out (fun g => n g.symm) ca.symm).symm,
      (out (fun g => n g.symm) ap).symm,(out (fun g => n g.symm) ar).symm,iz.ne.symm,jz.ne.symm,
      ze.ne,zk.ne⟩,
    ⟨qs,(off nb zq.symm).symm,(off nc zq.symm).symm,(off np zq.symm).symm,(off nr zq.symm).symm,
      out ni aq,out nj aq,out ne aq,out nk aq⟩,
    ⟨(off nb zs.symm).symm,(off nc zs.symm).symm,(off np zs.symm).symm,(off nr zs.symm).symm,
      out ni as,out nj as,out ne as,out nk as⟩,
    ⟨cb.ne.symm,bp,br,bi.ne,bj,off nb ze.symm,off nb zk.symm⟩,
    ⟨cp,cr,ic.symm,jc.ne.symm,off nc ze.symm,off nc zk.symm⟩,
    ⟨pr,off np iz,off np jz,off np ze.symm,off np zk.symm⟩,
    ⟨off nr iz,off nr jz,off nr ze.symm,off nr zk.symm⟩,
    ⟨ij.ne,ie,ik⟩,
    ⟨je,jk⟩,
    ek⟩

lemma hex_turn (i j z a : V) : faceCount G j z i a = faceCount G i j z a := by
  unfold faceCount
  rw [hub_swap i j a,hub_swap i z a]
  ring

lemma hex_cycle : triangleSum G (fun i j z => ∑ a, faceCount G i j z a ^ 2) =
    3 * triangleSum G (fun i j z => ∑ a, hubCount G i j a * faceCount G i j z a) := by
  let S (i j z : V) : ℚ := ∑ a, hubCount G i j a * faceCount G i j z a
  have r1 : triangleSum G (fun i j z => S j z i) = triangleSum G S := triangle_rot S
  have r2 : triangleSum G (fun i j z => S z i j) = triangleSum G (fun i j z => S j z i) :=
    triangle_rot fun i j z => S j z i
  have e : (fun i j z => ∑ a, faceCount G i j z a ^ 2) =
      fun i j z => (S i j z + S j z i) + S z i j := by
    funext i j z
    simp only [S,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [hex_turn i j z a,← hex_turn z i j a,hub_swap i z a]
    unfold faceCount
    ring
  rw [e,triangle_add (fun i j z => S i j z + S j z i) fun i j z => S z i j,
    triangle_add S fun i j z => S j z i,r2,r1]
  change _ = 3 * triangleSum G S
  ring

lemma hex_integer (h : G.IsSRGWith 99 14 1 2) (i j z a : V) :
    ∃ n : ℕ, faceCount G i j z a = n := by
  obtain ⟨p,e⟩ := hub_integer h i j a
  obtain ⟨q,f⟩ := hub_integer h i z a
  obtain ⟨r,g⟩ := hub_integer h j z a
  exact ⟨p + q + r,by rw [faceCount,e,f,g]; push_cast; ring⟩

lemma hex_near (h : G.IsSRGWith 99 14 1 2) (w : circuit G b i j c) (iz : G.Adj i z)
    (jz : G.Adj j z) (ba : G.Adj b a) (ca : G.Adj c a) (g : G.Adj a z) :
    faceCount G i j z a ≤ 1 := by
  have ai : a ≠ i := fun e => w.rot.missing h (e ▸ ca.symm)
  have nai : ¬ G.Adj a i := fun e =>
    w.2.1 (Diagonal.unique h ba w.2.2.1 e w.2.2.2.2.2.symm ca.symm)
  have p := hub_single h iz.symm jz.symm w.2.2.2.1 g ai nai
  have q := hub_near h g i
  have r := hub_near h g j
  rw [hub_swap] at q r
  rw [faceCount,q,r]
  linarith only [p]

lemma hex_far (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z)
    (ai : a ≠ i) (aj : a ≠ j) (az : a ≠ z) (ni : ¬ G.Adj a i) (nj : ¬ G.Adj a j)
    (nz : ¬ G.Adj a z) : faceCount G i j z a ≤ 3 ∧
      (3 ≤ faceCount G i j z a → hubCount G i z a ≠ 0 ∧ hubCount G j z a ≠ 0) := by
  have s1 := hub_share h ij iz jz ai ni
  have s2 := hub_share h ij.symm jz iz aj nj
  have s3 := hub_share h iz.symm jz.symm ij az nz
  rw [hub_swap] at s2
  rw [hub_swap i z a,hub_swap j z a] at s3
  unfold faceCount
  refine ⟨by linarith only [s1,s2,s3],fun t => ⟨fun e => ?_,fun e => ?_⟩⟩
  · linarith only [s2,t,e]
  · linarith only [s1,t,e]

lemma hex_pair (h : G.IsSRGWith 99 14 1 2) (w : circuit G b i j c) (iz : G.Adj i z)
    (jz : G.Adj j z) (ba : G.Adj b a) (ca : G.Adj c a) :
    faceCount G i j z a + faceCount G b c a z ≤ 5 * 1 + -3 * prismWalk G b i j c := by
  have v := w.rot.rev
  rw [prism_walk h w iz jz ba ca]
  by_cases g : G.Adj a z
  · rw [show A a z = 1 by simp [g]]
    linarith only [hex_near h w iz jz ba ca g,hex_near h v ba ca iz jz g.symm]
  rw [show A a z = 0 by simp [g]]
  have ⟨bj,ic,bi,ij,jc,cb⟩ := w
  have ai : a ≠ i := fun e => w.rot.missing h (e ▸ ca.symm)
  have aj : a ≠ j := fun e => w.missing h (e ▸ ba)
  have zb : z ≠ b := fun e => w.missing h (e ▸ jz.symm)
  have zc : z ≠ c := fun e => w.rot.missing h (e ▸ iz)
  have ni : ¬ G.Adj a i := fun e => ic (Diagonal.unique h ba bi e cb.symm ca.symm)
  have nj : ¬ G.Adj a j := fun e => bj (Diagonal.unique h ca cb ba.symm jc.symm e)
  have nb : ¬ G.Adj z b := fun e => bj (Diagonal.unique h iz bi.symm e ij jz.symm)
  have nc : ¬ G.Adj z c := fun e => ic (Diagonal.unique h jz ij.symm iz.symm jc e)
  have az : a ≠ z := fun e => nb (e ▸ ba.symm)
  obtain ⟨p,p'⟩ := hex_far h ij iz jz ai aj az ni nj g
  obtain ⟨q,q'⟩ := hex_far h cb.symm ba ca zb zc az.symm nb nc fun e => g e.symm
  obtain ⟨m,e⟩ := hex_integer h i j z a
  obtain ⟨n,f⟩ := hex_integer h b c a z
  by_contra! t
  have mn : m ≤ 3 ∧ n ≤ 3 ∧ 5 < m + n := by
    rw [e] at p
    rw [f] at q
    rw [e,f] at t
    refine ⟨by exact_mod_cast p,by exact_mod_cast q,?_⟩
    have r : (5 : ℚ) < m + n := by linarith only [t]
    exact_mod_cast r
  obtain ⟨m1,m2⟩ := p' (by rw [e]; exact_mod_cast (show 3 ≤ m by omega))
  obtain ⟨n1,n2⟩ := q' (by rw [f]; exact_mod_cast (show 3 ≤ n by omega))
  obtain ⟨_,_,k1,k2,w1⟩ := hub_some h m1
  obtain ⟨_,_,k3,k4,w2⟩ := hub_some h m2
  obtain ⟨_,_,k5,k6,w3⟩ := hub_some h n1
  obtain ⟨_,_,k7,k8,w4⟩ := hub_some h n2
  exact hex_apart h w iz jz ba ca g w1 k1 k2 w2 k3 k4 w3 k5 k6 w4 k7 k8

theorem hex_total (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j k => ∑ t, faceCount G i j k t ^ 2) ≤
      124740 - 54 * ((prismPairs G).card : ℚ) := by
  let K (b i j c : V) : ℚ := ∑ z, A z i * A z j * ∑ a, A a b * A a c * faceCount G i j z a
  have s : triangleSum G (fun i j z => ∑ a, hubCount G i j a * faceCount G i j z a) =
      aroundSum G K := hub_around h (faceCount G)
  have f : aroundSum G (fun b i j c => K i b c j) = aroundSum G K := hub_flip K
  have t : aroundSum G (fun b i j c => K b i j c + K i b c j) ≤
      aroundSum G (fun b i j c => 5 * 1 + -3 * prismWalk G b i j c) := by
    refine around_mono fun b i j c w => ?_
    obtain ⟨z,iz,jz⟩ := Diagonal.triangle h w.2.2.2.1
    obtain ⟨a,ba,ca⟩ := Diagonal.triangle h w.2.2.2.2.2.symm
    have e1 : K b i j c = faceCount G i j z a := hub_value h w iz jz ba ca (faceCount G)
    have e2 : K i b c j = faceCount G b c a z :=
      hub_value h w.rot.rev ba ca iz jz (faceCount G)
    rw [e1,e2]
    exact hex_pair h w iz jz ba ca
  rw [around_add K fun b i j c => K i b c j,f,
    around_add (fun _ _ _ _ => 5 * 1) fun b i j c => -3 * prismWalk G b i j c,
    around_scale 5 fun _ _ _ _ => 1,around_scale (-3) (prismWalk G),around_count h,
    prism_around h] at t
  rw [hex_cycle,s]
  linarith only [t]

end Conway99.Correspondence
