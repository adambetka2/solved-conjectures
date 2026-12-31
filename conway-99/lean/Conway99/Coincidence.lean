module

public import Conway99.StarCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v p q s t a b e f : V}

local notation "A" => G.adjMatrix ℚ

structure Coincidence (G : _root_.SimpleGraph V) (r u y g k x v : V) : Prop where
  ru : G.Adj r u
  ry : G.Adj r y
  rg : G.Adj r g
  rk : G.Adj r k
  uy : G.Adj u y
  gk : G.Adj g k
  xu : G.Adj x u
  xg : G.Adj x g
  vy : G.Adj v y
  vk : G.Adj v k
  xv : G.Adj x v
  ug : u ≠ g

lemma ten_sum (h : G.IsSRGWith 99 14 1 2) (s : Fin 10 → V) :
    (∑ w, ∑ i, A w (s i)) = 140 ∧
    (∑ w, (∑ i, A w (s i))^2) =
      (∑ i, ∑ j, if s i = s j then (12 : ℚ) else 0) - (∑ i, ∑ j, A (s i) (s j)) + 200 := by
  constructor
  · rw [sum_comm]
    have t (i : Fin 10) : (∑ w, A w (s i)) = 14 := by
      have a : (∑ w, A w (s i)) = ∑ w, A (s i) w := sum_congr rfl fun w _ => adj_flip_rat _ _
      rw [a]
      simp only [_root_.SimpleGraph.adjMatrix_apply,sum_boole]
      have b := h.regular (s i)
      rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree] at b
      have e : #{w | G.Adj (s i) w} = 14 := by
        rw [← b]
        congr 1
        ext w
        simp
      rw [e]
      norm_num
    simp only [t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  · have t (i j : Fin 10) : (∑ w, A w (s i) * A w (s j)) =
        (if s i = s j then 12 else 0) - A (s i) (s j) + 2 := by
      have a := congrFun (congrFun (adjMatrix_sq_rat h) (s i)) (s j)
      rw [Matrix.mul_apply] at a
      have b : (∑ w, A w (s i) * A w (s j)) = ∑ w, A (s i) w * A w (s j) :=
        sum_congr rfl fun w _ => by rw [adj_flip_rat w (s i)]
      rw [b,a]
      simp [onesMatrix,Matrix.one_apply]
    calc
      _ = ∑ w, ∑ i, ∑ j, A w (s i) * A w (s j) :=
        sum_congr rfl fun w _ => by rw [sq,sum_mul_sum]
      _ = ∑ i, ∑ j, ∑ w, A w (s i) * A w (s j) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
      _ = _ := by
        simp only
            [t,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        norm_num

theorem no_ten (h : G.IsSRGWith 99 14 1 2) {s : Fin 10 → V} (n : Function.Injective s)
    (m : ∀ i, (4 : ℚ) ≤ ∑ j, A (s i) (s j)) : False := by
  obtain ⟨a,b⟩ := ten_sum h s
  have c : (∑ i, ∑ j, if s i = s j then (12 : ℚ) else 0) = 120 := by
    simp only [n.eq_iff,sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have e : (40 : ℚ) ≤ ∑ i, ∑ j, A (s i) (s j) := by
    have t := sum_le_sum (s := univ) fun i _ => m i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    norm_num at t
    simpa using t
  let o (w : V) : ℚ := (∑ i, A w (s i))^2 - 3 * (∑ i, A w (s i)) + 2
  have p (w : V) : 0 ≤ o w := by
    have z : ∃ n : ℤ, (∑ i, A w (s i)) = n :=
      ⟨∑ i, if G.Adj w (s i) then 1 else 0,by
        push_cast; simp only [_root_.SimpleGraph.adjMatrix_apply]⟩
    obtain ⟨n,z⟩ := z
    have t : (0 : ℤ) ≤ n^2 - 3*n + 2 := by
      by_cases l : n ≤ 1
      · nlinarith only [l]
      · have l' : 2 ≤ n := by omega
        nlinarith only [l']
    change 0 ≤ _
    simp only [o,z]
    exact_mod_cast t
  have six (i : Fin 10) : 6 ≤ o (s i) := by
    change 6 ≤ (∑ j, A (s i) (s j))^2 - 3 * (∑ j, A (s i) (s j)) + 2
    nlinarith only [m i]
  have total : (∑ i, o (s i)) ≤ ∑ w, o w := by
    have t := sum_image (s := univ) (f := o) (g := s) fun i _ j _ r => n r
    rw [← t]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => p w
  have low : (60 : ℚ) ≤ ∑ i, o (s i) := by
    have t := sum_le_sum (s := univ) fun i _ => six i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    norm_num at t
    simpa using t
  have value : (∑ w, o w) = 98 - ∑ i, ∑ j, A (s i) (s j) := by
    simp only [o,sum_add_distrib,sum_sub_distrib,← mul_sum]
    rw [a,b,c]
    simp only [sum_const,card_univ,h.card,nsmul_eq_mul]
    norm_num
    ring
  linarith only [total,low,value,e]

lemma four_near {s : Fin 10 → V} {i : Fin 10} (t : Finset (Fin 10)) (c : #t = 4)
    (m : ∀ j ∈ t, G.Adj (s i) (s j)) : (4 : ℚ) ≤ ∑ j, A (s i) (s j) := by
  calc
    (4 : ℚ) = ∑ j ∈ t, 1 := by rw [sum_const,c]; norm_num
    _ = ∑ j ∈ t, A (s i) (s j) := sum_congr rfl fun j e => by simp [m j e]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => adj_nonneg_rat _ _

namespace Coincidence

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma swap (c : Coincidence G r u y g k x v) : Coincidence G r g k u y x v :=
  ⟨c.rg,c.rk,c.ru,c.ry,c.gk,c.uy,c.xg,c.xu,c.vk,c.vy,c.xv,c.ug.symm⟩

lemma ne (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) :
    u ≠ k ∧ y ≠ g ∧ y ≠ k := by
  have yk : y ≠ k := fun e => c.ug (Diagonal.unique h c.ry c.ru c.uy.symm c.rg (e ▸ c.gk.symm))
  have bad (a : y = g) (b : u = k) : False := by
    have e1 : x = r := Diagonal.unique h c.uy c.xu.symm (a ▸ c.xg.symm) c.ru.symm c.ry.symm
    have e2 : v = r := Diagonal.unique h c.uy (b ▸ c.vk.symm) c.vy.symm c.ru.symm c.ry.symm
    have t := c.xv
    rw [e1,e2] at t
    exact G.loopless.irrefl r t
  refine ⟨fun e => bad (Diagonal.unique h c.ru c.ry c.uy c.rg (e ▸ c.gk.symm)) e,
    fun e => bad e (Diagonal.unique h c.ry c.ru c.uy.symm c.rk (e ▸ c.gk)),yk⟩

lemma rev (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) :
    Coincidence G r y u k g v x :=
  ⟨c.ry,c.ru,c.rk,c.rg,c.uy.symm,c.gk.symm,c.vy,c.vk,c.xu,c.xg,c.xv.symm,(c.ne h).2.2⟩

lemma far (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) :
    ¬ G.Adj u g ∧ ¬ G.Adj u k ∧ ¬ G.Adj y g ∧ ¬ G.Adj y k := by
  obtain ⟨uk,yg,yk⟩ := c.ne h
  exact ⟨fun e => yg (Diagonal.unique h c.ru c.ry c.uy c.rg e),
    fun e => yk (Diagonal.unique h c.ru c.ry c.uy c.rk e),
    fun e => c.ug (Diagonal.unique h c.ry c.ru c.uy.symm c.rg e),
    fun e => uk (Diagonal.unique h c.ry c.ru c.uy.symm c.rk e)⟩

lemma walk (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) : circuit G x u y v :=
  ⟨fun e => (c.far h).2.2.1 (e ▸ c.xg),fun e => (c.far h).2.1 (e ▸ c.vk),
    c.xu,c.uy,c.vy.symm,c.xv.symm⟩

lemma end_apart (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) :
    x ≠ r ∧ ¬ G.Adj x r ∧ x ≠ k ∧ ¬ G.Adj x k := by
  have w := c.walk h
  have xr : x ≠ r := fun e =>
    w.2.1 (Diagonal.unique h c.ry c.ru c.uy.symm (e ▸ c.xv) c.vy.symm)
  exact ⟨xr,fun e => w.1 (Diagonal.unique h c.ru e.symm c.xu.symm c.ry c.uy),
    fun e => (c.far h).2.1 (e ▸ c.xu.symm),
    fun e => xr (Diagonal.unique h c.gk c.xg.symm e.symm c.rg.symm c.rk.symm)⟩

lemma side (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) : circuit G v y r k :=
  ⟨((c.rev h).end_apart h).1,(c.ne h).2.2,c.vy,c.ry.symm,c.rk,c.vk.symm⟩

lemma pair (h : G.IsSRGWith 99 14 1 2) (w : circuit G a e b f) (p : G.Adj a t) (q : G.Adj b t)
    (n : t ≠ e) : t = f := by
  have m : t ∈ Diagonal.common G a b := Diagonal.mem_common.mpr ⟨p,q⟩
  rw [w.parents h,mem_insert,mem_singleton] at m
  exact m.resolve_left n

lemma consecutive (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (l : Coincidence G u y r s t v k) : False := by
  have w := c.walk h
  have e : s = x := pair h w.rot l.rg l.xg l.ug.symm
  have xk := (c.end_apart h).2.2.1
  exact common_three h xk c.xv c.vk.symm c.xg c.gk.symm (e ▸ l.gk) l.vk
    (fun i => (c.far h).2.2.1 (i ▸ c.vy.symm)) (fun i => w.rot.missing h (i ▸ l.rk))
    (fun i => (c.far h).1 (i ▸ l.rk))

lemma link (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (l : Coincidence G a r u b q k p) : Coincidence G y r u v q k p := by
  have e : a = y := Diagonal.unique h c.ru l.ru.symm l.ry.symm c.ry c.uy
  rw [e] at l
  have f : b = v := pair h (c.side h).rot l.rg l.xg l.ug.symm
  rw [f] at l
  exact l

theorem chain (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (d : Coincidence G y r u v q k p) (e : Coincidence G q y v p s u a)
    (f : Coincidence G s q p a t v b) : False := by
  have w := c.walk h
  have yv := c.vy.symm
  have py : y ≠ p := e.ug
  have ax : a = x := by
    refine pair h w.rot e.xv e.vy.symm fun i => ?_
    have sv : s = v := Diagonal.unique h e.ru e.rk (i ▸ e.vk) e.ry e.uy
    exact py (Diagonal.unique h e.ry e.ru yv.symm e.rg (sv ▸ e.gk.symm))
  subst ax
  have xk := (c.end_apart h).2.2.1
  have nxk := (c.end_apart h).2.2.2
  have vg : v ≠ g := fun i => (c.far h).2.2.1 (i ▸ yv)
  have uv := w.rot.missing h
  have pv : p ≠ v := fun i => uv (i ▸ d.vy.symm)
  have kq : k ≠ q := fun i => (c.far h).2.2.2 (i ▸ d.rk)
  have pg : p ≠ g := fun i => (c.far h).1 (i ▸ d.vy.symm)
  have l1 : circuit G p q v k := ⟨pv,kq.symm,d.vk,d.gk.symm,c.vk,d.xv⟩
  have bk : b = k := by
    refine pair h l1 f.vy.symm f.xv fun i => ?_
    have tp : t = p := Diagonal.unique h f.ru f.rk (i ▸ f.vk) f.ry f.uy
    exact common_three h xk c.xv c.vk.symm c.xg c.gk.symm (tp ▸ f.gk) d.xv vg pv.symm pg.symm
  subst bk
  have l2 : circuit G a v b g := ⟨xk,vg,c.xv,c.vk,c.gk.symm,c.xg.symm⟩
  have tg : t = g := by
    refine pair h l2 f.gk f.vk fun i => ?_
    have ys : y = s := Diagonal.unique h e.ry e.ru yv.symm e.rk (i ▸ f.rk.symm)
    exact pv (Diagonal.unique h e.ru e.rg (ys ▸ e.gk.symm) e.ry e.uy)
  subst tg
  have rp : r ≠ p := (d.walk h).2.1
  have nrp := (d.walk h).rot.missing h
  have xr := (c.end_apart h).1
  have vr := ((c.rev h).end_apart h).1
  have nvr := ((c.rev h).end_apart h).2.1
  obtain ⟨uk,yg,yk⟩ := c.ne h
  obtain ⟨nug,nuk,nyg,nyk⟩ := c.far h
  have qr : r ≠ q := fun i => nvr (i ▸ d.gk)
  have sr : r ≠ s := fun i => nrp (i ▸ f.ry)
  have qu : u ≠ q := fun i => uv (i ▸ d.gk.symm)
  have su : u ≠ s := fun i => nug (i ▸ f.rk)
  have sy : y ≠ s := fun i => nyg (i ▸ f.rk)
  have gq : t ≠ q := fun i => nyg (i ▸ d.rk)
  have sk : b ≠ s := fun i => nxk (i ▸ f.rg.symm)
  have px : a ≠ p := fun i => nxk (i ▸ d.xv.symm)
  have qx : a ≠ q := fun i => w.missing h (i ▸ d.rk.symm)
  have nvg : ¬ G.Adj v t := ((c.rev h).end_apart h).2.2.2
  have sv : v ≠ s := fun i => nvg (i ▸ f.rk)
  let z : Fin 10 → V := ![r,u,y,t,b,a,v,p,q,s]
  have n : Function.Injective z := by
    intro i j m
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; revert m; change ¬ _ = _; simp only [z];
         first
          | exact c.ru.ne | exact c.ru.ne.symm | exact c.ry.ne | exact c.ry.ne.symm
          | exact c.rg.ne | exact c.rg.ne.symm | exact c.rk.ne | exact c.rk.ne.symm
          | exact c.uy.ne | exact c.uy.ne.symm | exact c.gk.ne | exact c.gk.ne.symm
          | exact c.xu.ne | exact c.xu.ne.symm | exact c.xg.ne | exact c.xg.ne.symm
          | exact c.vy.ne | exact c.vy.ne.symm | exact c.vk.ne | exact c.vk.ne.symm
          | exact c.xv.ne | exact c.xv.ne.symm | exact d.vy.ne | exact d.vy.ne.symm
          | exact d.xv.ne | exact d.xv.ne.symm | exact d.vk.ne | exact d.vk.ne.symm
          | exact d.rk.ne | exact d.rk.ne.symm | exact d.gk.ne | exact d.gk.ne.symm
          | exact e.rk.ne | exact e.rk.ne.symm | exact e.gk.ne | exact e.gk.ne.symm
          | exact f.rg.ne | exact f.rg.ne.symm | exact f.rk.ne | exact f.rk.ne.symm
          | exact xr | exact xr.symm | exact vr | exact vr.symm | exact rp | exact rp.symm
          | exact qr | exact qr.symm | exact sr | exact sr.symm | exact c.ug | exact c.ug.symm
          | exact uk | exact uk.symm | exact w.2.1 | exact w.2.1.symm | exact qu | exact qu.symm
          | exact su | exact su.symm | exact yg | exact yg.symm | exact yk | exact yk.symm
          | exact w.1 | exact w.1.symm | exact py | exact py.symm | exact sy | exact sy.symm
          | exact vg | exact vg.symm | exact pg | exact pg.symm | exact gq | exact gq.symm
          | exact xk | exact xk.symm | exact kq | exact kq.symm | exact sk | exact sk.symm
          | exact px | exact px.symm | exact qx | exact qx.symm | exact pv | exact pv.symm
          | exact sv | exact sv.symm)
  refine no_ten h n fun i => ?_
  fin_cases i
  · exact four_near {1,2,3,4} (by decide) (by simp [z,c.ru,c.ry,c.rg,c.rk])
  · exact four_near {0,2,5,7} (by decide) (by simp [z,c.ru.symm,c.uy,c.xu.symm,d.vy.symm])
  · exact four_near {0,1,6,8} (by decide) (by simp [z,c.ry.symm,c.uy.symm,c.vy.symm,d.rk])
  · exact four_near {0,4,5,9} (by decide) (by simp [z,c.rg.symm,c.gk,c.xg.symm,f.rk.symm])
  · exact four_near {0,3,6,7} (by decide) (by simp [z,c.rk.symm,c.gk.symm,c.vk.symm,d.xv])
  · exact four_near {1,3,6,9} (by decide) (by simp [z,c.xu,c.xg,c.xv,f.rg.symm])
  · exact four_near {2,4,5,8} (by decide) (by simp [z,c.vy,c.vk,c.xv.symm,d.gk])
  · exact four_near {1,4,8,9} (by decide) (by simp [z,d.vy,d.xv.symm,d.vk,e.gk])
  · exact four_near {2,6,7,9} (by decide) (by simp [z,d.rk.symm,d.gk.symm,d.vk.symm,e.rk])
  · exact four_near {3,5,7,8} (by decide) (by simp [z,f.rk,f.rg,f.ry,f.ru])

end Coincidence

end Conway99.Correspondence
