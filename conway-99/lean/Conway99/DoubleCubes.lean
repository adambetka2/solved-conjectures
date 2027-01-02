module

public import Conway99.FlatSquares

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y u v a b c d i j p q r s t z : V} {S T : Finset V}

local notation "A" => G.adjMatrix ℚ
local notation "Z" => doubleMove G
local notation "N" => _root_.SimpleGraph.neighborFinset G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma cube_closed (h : G.IsSRGWith 99 14 1 2) (n : ¬ G.Adj x b) (m : T ∈ cubeSets G x b)
    (pT : p ∈ T) (ib : G.Adj i b) (ip : G.Adj i p) (xz : G.Adj x z) (iz : G.Adj i z) : z ∈ T := by
  obtain ⟨q,r,i',j',t,pq,pr,qr,ij,xp,xq,xr,ib',ip',iq,jb,jp,jr⟩ := cube_ends h n m pT
  by_contra o
  rw [t] at o
  simp only [mem_insert,mem_singleton,not_or] at o
  obtain ⟨zp,zq,zr⟩ := o
  have xi {w : V} (g : G.Adj w b) : x ≠ w := fun e => n (e ▸ g)
  have pb : p ≠ b := fun e => n (e ▸ xp)
  have two : i = i' ∨ i = j' := by
    by_contra! k
    exact common_three h pb ip.symm ib.symm ip'.symm ib'.symm jp.symm jb.symm k.1 k.2 ij
  rcases two with e|e
  · exact common_three h (xi ib) xp ip xq (e ▸ iq) xz iz pq (Ne.symm zp) (Ne.symm zq)
  · exact common_three h (xi ib) xp ip xr (e ▸ jr) xz iz pr (Ne.symm zp) (Ne.symm zr)

lemma cube_double (h : G.IsSRGWith 99 14 1 2) (w : circuit G x c b d)
    (e : Diagonal.directions G x b = 2) : #(cubeSets G x b) ≤ 2 := by
  classical
  have n := w.missing h
  have ⟨xb,cd,xc,cb,bd,dx⟩ := w
  have xd := dx.symm
  have ncd := w.rot.missing h
  obtain ⟨c',cc',xc'⟩ := Diagonal.triangle h xc.symm
  obtain ⟨d',dd',xd'⟩ := Diagonal.triangle h dx
  obtain ⟨s,cs,bs⟩ := Diagonal.triangle h cb
  obtain ⟨t,dt,bt⟩ := Diagonal.triangle h bd.symm
  have cd' : c ≠ d' := fun e => ncd (e ▸ dd').symm
  have dc' : c' ≠ d := fun e => ncd (e ▸ cc')
  have c'd' : c' ≠ d' := fun e => cd (Diagonal.unique h xc' xc cc'.symm xd (e ▸ dd'.symm))
  have dw := directions_walk h w
  rw [e,prism_walk h w cs bs xd' dd',prism_walk h w.rev dt bt xc' cc'] at dw
  have ds : G.Adj d' s := by
    by_contra o
    have g := adj_le_one (G := G) c' t
    rw [show A d' s = 0 by simp [o]] at dw
    push_cast at dw
    linarith only [dw,g]
  have ct : G.Adj c' t := by
    by_contra o
    have g := adj_le_one (G := G) d' s
    rw [show A c' t = 0 by simp [o]] at dw
    push_cast at dw
    linarith only [dw,g]
  let F : Finset V := {c,d,c',d'}
  have F4 : #F = 4 := by
    rw [card_insert_of_notMem (by simp [cd,cc'.ne,cd']),
      card_insert_of_notMem (by simp [dc'.symm,dd'.ne]),card_insert_of_notMem (by simp [c'd']),
      card_singleton]
  have Fx : F ⊆ N x := by
    intro z m
    simp only [F,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> simpa
  have free (T : Finset V) (m : T ∈ cubeSets G x b) (z : V) (zT : z ∈ T) : z ∉ F := by
    obtain ⟨a1,a2,-⟩ := cube_free h n m zT xc cb.symm (d := c') (s := s)
    obtain ⟨b1,b2,-⟩ := cube_free h n m zT xd bd (d := d') (s := t)
    simp [F,a1,b1,a2 xc' cc',b2 xd' dd']
  let U := (cubeSets G x b).biUnion id
  have Uc : #U = 3 * #(cubeSets G x b) := by
    have t := card_biUnion (s := cubeSets G x b) (t := id) fun S m T l o => by
      rw [Function.onFun,disjoint_left]
      exact fun p pS pT => o (cube_apart h n m l pS pT)
    have e : (∑ T ∈ cubeSets G x b, #(id T)) = ∑ _T ∈ cubeSets G x b, 3 :=
      sum_congr rfl fun T m => (mem_cubes.mp m).1.2
    rw [t,e,sum_const,smul_eq_mul,mul_comm]
  have Ux : U ⊆ N x := by
    intro p pU
    obtain ⟨T,m,pT⟩ := mem_biUnion.mp pU
    exact (mem_cubes.mp m).1.1 pT
  have UF : Disjoint U F := by
    rw [disjoint_left]
    intro p pU
    obtain ⟨T,m,pT⟩ := mem_biUnion.mp pU
    exact free T m p pT
  have cap := cube_count h n Fx free
  rw [F4] at cap
  by_contra! big
  have three : #(cubeSets G x b) = 3 := by omega
  have W : #(U ∪ F) = 13 := by rw [card_union_of_disjoint UF,Uc,F4,three]
  have Nx : #(N x) = 14 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]
  have rest : #(N x \ (U ∪ F)) = 1 := by
    rw [card_sdiff_of_subset (union_subset Ux Fx),W,Nx]
  obtain ⟨z,ez⟩ := card_eq_one.mp rest
  have zm : z ∈ N x \ (U ∪ F) := by rw [ez]; simp
  obtain ⟨zx,zo⟩ := mem_sdiff.mp zm
  have xz : G.Adj x z := by simpa using zx
  rw [mem_union,not_or] at zo
  obtain ⟨zU,zF⟩ := zo
  have zf : z ≠ c ∧ z ≠ d ∧ z ≠ c' ∧ z ≠ d' := by
    simpa only [F,mem_insert,mem_singleton,not_or] using zF
  have zb : z ≠ b := fun e => n (e ▸ xz)
  have nzb : ¬ G.Adj z b := fun e => by
    have o : z ∈ Diagonal.common G x b := Diagonal.mem_common.mpr ⟨xz,e.symm⟩
    rw [w.parents h,mem_insert,mem_singleton] at o
    exact o.elim zf.1 zf.2.1
  have cz : #(Diagonal.common G z b) = 2 := by rw [Diagonal.card_common,h.of_not_adj zb nzb]
  obtain ⟨i,im⟩ := card_pos.mp (cz ▸ (by norm_num : 0 < 2))
  obtain ⟨zi,bi⟩ := Diagonal.mem_common.mp im
  have ib := bi.symm
  have xi : x ≠ i := fun e => n (e ▸ ib)
  have nxi : ¬ G.Adj x i := fun e => by
    have o : i ∈ Diagonal.common G x b := Diagonal.mem_common.mpr ⟨e,bi⟩
    rw [w.parents h,mem_insert,mem_singleton] at o
    rcases o with o|o
    · exact zf.2.2.1 (Diagonal.unique h xc xz (o ▸ zi.symm) xc' cc')
    · exact zf.2.2.2 (Diagonal.unique h xd xz (o ▸ zi.symm) xd' dd')
  have zc : z ∈ Diagonal.common G x i := Diagonal.mem_common.mpr ⟨xz,zi.symm⟩
  have ci : #((Diagonal.common G x i).erase z) = 1 := by
    rw [card_erase_of_mem zc,Diagonal.card_common,h.of_not_adj xi nxi]
  obtain ⟨z',ez'⟩ := card_eq_one.mp ci
  have zm' : z' ∈ (Diagonal.common G x i).erase z := by rw [ez']; simp
  obtain ⟨zz,zc'⟩ := mem_erase.mp zm'
  obtain ⟨xz',iz'⟩ := Diagonal.mem_common.mp zc'
  have last : z' ∈ U ∪ F := by
    by_contra o
    have k : z' ∈ N x \ (U ∪ F) := mem_sdiff.mpr ⟨by simpa using xz',o⟩
    rw [ez,mem_singleton] at k
    exact zz k
  have third {k l m : V} (xk : G.Adj x k) (ik : G.Adj i k) (xl : G.Adj x l) (il : G.Adj i l)
      (kl : k ≠ l) (zk : z ≠ k) (zl : z ≠ l) : False :=
    common_three h xi xk ik xl il xz zi.symm kl zk.symm zl.symm
  have via {k l m : V} (kb : k ≠ b) (kl : G.Adj k l) (bl : G.Adj b l) (km : G.Adj k m)
      (bm : G.Adj b m) (lm : l ≠ m) (ik : G.Adj i k) : i = l ∨ i = m := by
    by_contra! o
    exact common_three h kb ik.symm bi kl bl km bm o.1 o.2 lm
  rcases mem_union.mp last with o|o
  · obtain ⟨T,m,zT⟩ := mem_biUnion.mp o
    exact zU (mem_biUnion.mpr ⟨T,m,cube_closed h n m zT ib iz' xz zi.symm⟩)
  · simp only [F,mem_insert,mem_singleton] at o
    rcases o with rfl|rfl|rfl|rfl
    · have e : i = s := Diagonal.unique h cb iz'.symm bi cs bs
      exact third (m := x) xz' iz' xd' (e ▸ ds.symm) cd' zf.1 zf.2.2.2
    · have e : i = t := Diagonal.unique h bd.symm iz'.symm bi dt bt
      exact third (m := x) xz' iz' xc' (e ▸ ct.symm) dc'.symm zf.2.1 zf.2.2.1
    · rcases via (fun e => n (e ▸ xz')) cc'.symm cb.symm ct bt (fun e => ncd (e ▸ dt.symm)) iz'
        with e|e
      · exact nxi (e ▸ xc)
      · exact third (m := x) xz' iz' xd (e ▸ dt.symm) dc' zf.2.2.1 zf.2.1
    · rcases via (fun e => n (e ▸ xz')) dd'.symm bd ds bs (fun e => ncd (e ▸ cs)) iz' with e|e
      · exact nxi (e ▸ xd)
      · exact third (m := x) xz' iz' xc (e ▸ cs.symm) cd'.symm zf.2.2.2 zf.1

lemma cube_limit (h : G.IsSRGWith 99 14 1 2) (w : circuit G x c b d) :
    (#(cubeSets G x b) : ℚ) ≤ 2 + (Diagonal.directions G x b : ℚ) -
      2 * (if Diagonal.directions G x b = 2 then 1 else 0) + cornerWalk G x c b d := by
  have m : b ∈ Diagonal.across G x := Diagonal.mem_across.mpr ⟨w.1,w.missing h⟩
  have e := Diagonal.direction_bounds h m
  have o : Diagonal.directions G x b = 0 ∨ Diagonal.directions G x b = 1 ∨
      Diagonal.directions G x b = 2 := by omega
  have k := cube_bound h w
  have pos : 0 ≤ cornerWalk G x c b d := by
    unfold cornerWalk
    exact sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _))
      (sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _))
        (sum_nonneg fun _ _ => mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _)))
  rcases o with o|o|o
  · rw [o] at k ⊢
    norm_num at k ⊢
    linarith only [k]
  · rw [o] at k ⊢
    norm_num at k ⊢
    linarith only [k]
  · have l : (#(cubeSets G x b) : ℚ) ≤ 2 := by exact_mod_cast cube_double h w o
    rw [o]
    norm_num
    linarith only [l,pos]

theorem cube_limit_total (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (fun x u y v => ∑ a ∈ N x, cubeMark G x u y v a) ≤
      99792 + 72 * ((prismPairs G).card : ℚ) - 12 * doubleCount G +
        3 * aroundSum G (cornerWalk G) := by
  let e (x b : V) : ℚ := (Diagonal.directions G x b : ℚ)
  let t (x b : V) : ℚ := if Diagonal.directions G x b = 2 then 1 else 0
  have a := around_diagonal h fun x b => 6 * (#(cubeSets G x b) : ℚ)
  have b := around_diagonal h e
  have b' := around_diagonal h t
  have m := around_mono (G := G) (F := fun x _ b _ => 6 * (#(cubeSets G x b) : ℚ))
    (H := fun x c b d => ((12 * 1 + 6 * e x b) + -12 * t x b) + 6 * cornerWalk G x c b d)
    fun x c b d w => by
      have k := cube_limit h w
      change _ ≤ 2 + e x b - 2 * t x b + _ at k
      linarith only [k]
  rw [a,around_add,around_add,around_add,around_scale 12 fun _ _ _ _ => 1,
    around_scale 6 fun x _ b _ => e x b,around_scale (-12) fun x _ b _ => t x b,
    around_scale 6 (cornerWalk G),b,b',around_count h] at m
  have p : (∑ x, ∑ b ∈ Diagonal.across G x, (Diagonal.directions G x b : ℚ)) =
      12 * ((prismPairs G).card : ℚ) := by exact_mod_cast Diagonal.prism_count h
  change (∑ x, ∑ b ∈ Diagonal.across G x, e x b) = _ at p
  have q : (∑ x, ∑ b ∈ Diagonal.across G x, t x b) = doubleCount G := rfl
  rw [p,q] at m
  linarith only [m,cube_walks h]

theorem moment_limit (h : G.IsSRGWith 99 14 1 2) :
    tr (Z ∘ₗ Z) ≤ 228690 + 15/2 * ((prismPairs G).card : ℚ) - 3/4 * doubleCount G +
      3/16 * aroundSum G (cornerWalk G) := by
  linarith only [moment_walks h,cube_limit_total h]

end Conway99.Correspondence
