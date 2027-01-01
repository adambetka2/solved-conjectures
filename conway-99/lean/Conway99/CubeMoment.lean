module

public import Conway99.CubeTriples

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs grids)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y u v a b c d i j p q r s t : V} {S T : Finset V}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "Z" => doubleMove G
local notation "N" => _root_.SimpleGraph.neighborFinset G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def cubeAt (G : _root_.SimpleGraph V) (x u y v a : V) : Prop :=
  ∃ i j b, circuit G a i b j ∧ G.Adj i u ∧ G.Adj j v ∧ G.Adj y b ∧ i ≠ x ∧ j ≠ x ∧ a ≠ u ∧ a ≠ v ∧
    G.Adj x a

open Classical in
noncomputable def cubeMark (G : _root_.SimpleGraph V) (x u y v a : V) : ℚ :=
  if cubeAt G x u y v a then 1 else 0

lemma cubeMark_nonneg (x u y v a : V) : 0 ≤ cubeMark G x u y v a := by
  unfold cubeMark; split <;> norm_num

lemma match_cube (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (m : G.Adj x a)
    (au : a ≠ u) (av : a ≠ v) :
    (∑ b ∈ N y, squareMatches G u v a b) ≤ 2 - A u a - A v a + cubeMark G x u y v a := by
  have xu : x ∈ Diagonal.common G a u := Diagonal.mem_common.mpr ⟨m.symm,w.2.2.1.symm⟩
  have xv : x ∈ Diagonal.common G a v := Diagonal.mem_common.mpr ⟨m.symm,w.2.2.2.2.2⟩
  have size (z : V) (n : a ≠ z) (o : x ∈ Diagonal.common G a z) :
      (#((Diagonal.common G a z).erase x) : ℚ) = 1 - A z a := by
    have k : (#(Diagonal.common G a z) : ℚ) = 2 - A z a := by
      rw [Diagonal.card_common,_root_.SimpleGraph.adjMatrix_apply]
      by_cases p : G.Adj a z
      · rw [ite_eq_left p.symm,h.of_adj _ _ p]; norm_num
      rw [ite_eq_right (fun k => p k.symm),h.of_not_adj n p]; norm_num
    have e := card_erase_add_one o
    have e' : (#((Diagonal.common G a z).erase x) : ℚ) + 1 = #(Diagonal.common G a z) := by
      exact_mod_cast e
    linarith only [k,e']
  have nn (i j : V) : 0 ≤ matchEnd G a y i j := sum_nonneg fun b _ => by split <;> norm_num
  have one (z : V) (n : a ≠ z) (o : x ∈ Diagonal.common G a z) :
      #((Diagonal.common G a z).erase x) ≤ 1 := by
    have k := size z n o
    have l := adj_nonneg_rat (G := G) z a
    exact_mod_cast (show (#((Diagonal.common G a z).erase x) : ℚ) ≤ 1 by linarith only [k,l])
  have first : (∑ i ∈ (Diagonal.common G a u).erase x, matchEnd G a y i x) ≤ 1 - A u a := by
    rw [← size u au xu]
    have t := sum_le_sum (s := (Diagonal.common G a u).erase x) fun i _ => match_single h a y i x
    simpa using t
  have second : (∑ j ∈ (Diagonal.common G a v).erase x, matchEnd G a y x j) ≤ 1 - A v a := by
    rw [← size v av xv]
    have t := sum_le_sum (s := (Diagonal.common G a v).erase x) fun j _ => match_single h a y x j
    simpa using t
  have third : (∑ i ∈ (Diagonal.common G a u).erase x, ∑ j ∈ (Diagonal.common G a v).erase x,
      matchEnd G a y i j) ≤ cubeMark G x u y v a := by
    have each (i j : V) (mi : i ∈ (Diagonal.common G a u).erase x)
        (mj : j ∈ (Diagonal.common G a v).erase x) : matchEnd G a y i j ≤ cubeMark G x u y v a := by
      obtain ⟨ix,mi⟩ := mem_erase.mp mi
      obtain ⟨jx,mj⟩ := mem_erase.mp mj
      unfold cubeMark
      split
      · exact match_single h _ _ _ _
      · next n =>
        refine le_of_eq (sum_eq_zero fun b mb => ite_eq_right fun q => n ?_)
        exact ⟨i,j,b,q,(Diagonal.mem_common.mp mi).2.symm,(Diagonal.mem_common.mp mj).2.symm,
          by simpa using mb,ix,jx,au,av,m⟩
    have k1 : (#((Diagonal.common G a u).erase x) : ℚ) ≤ 1 := by exact_mod_cast one u au xu
    have k2 : (#((Diagonal.common G a v).erase x) : ℚ) ≤ 1 := by exact_mod_cast one v av xv
    have c0 := cubeMark_nonneg (G := G) x u y v a
    have row (i : V) (mi : i ∈ (Diagonal.common G a u).erase x) :
        (∑ j ∈ (Diagonal.common G a v).erase x, matchEnd G a y i j) ≤ cubeMark G x u y v a := by
      have t := sum_le_sum (s := (Diagonal.common G a v).erase x) fun j mj => each i j mi mj
      rw [sum_const,nsmul_eq_mul] at t
      exact t.trans (mul_le_of_le_one_left c0 k2)
    have t := sum_le_sum (s := (Diagonal.common G a u).erase x) row
    rw [sum_const,nsmul_eq_mul] at t
    exact t.trans (mul_le_of_le_one_left c0 k1)
  rw [match_count,← add_sum_erase _ _ xu,← add_sum_erase _ _ xv,match_same,zero_add]
  have split : (∑ i ∈ (Diagonal.common G a u).erase x, ∑ j ∈ Diagonal.common G a v,
      matchEnd G a y i j) = (∑ i ∈ (Diagonal.common G a u).erase x, matchEnd G a y i x) +
        ∑ i ∈ (Diagonal.common G a u).erase x, ∑ j ∈ (Diagonal.common G a v).erase x,
          matchEnd G a y i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (add_sum_erase _ _ xv).symm
  rw [split]
  linarith only [first,second,third]

lemma square_cubes (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    (∑ a ∈ N x, ∑ b ∈ N y, squareMatches G u v a b) ≤
      48 + ∑ a ∈ N x, cubeMark G x u y v a := by
  have t (a : V) (m : a ∈ N x) : (∑ b ∈ N y, squareMatches G u v a b) ≤
      2 - A u a - A v a + (if a = u then 11 else 0) + (if a = v then 11 else 0) +
        cubeMark G x u y v a := by
    have c0 := cubeMark_nonneg (G := G) x u y v a
    by_cases i : a = u
    · subst a
      have n : ¬ G.Adj v u := fun p => w.rot.missing h p.symm
      rw [ite_eq_left rfl,ite_eq_right w.2.1,show A u u = 0 by simp,show A v u = 0 by simp [n]]
      linarith only [match_exceptional h w,c0]
    by_cases j : a = v
    · subst a
      have z := match_exceptional h w.rev
      simp_rw [matches_rev u v] at z
      rw [ite_eq_right i,ite_eq_left rfl,show A v v = 0 by simp,
        show A u v = 0 by simp [w.rot.missing h]]
      linarith only [z,c0]
    rw [ite_eq_right i,ite_eq_right j]
    linarith only [match_cube h w (by simpa using m) i j]
  apply (sum_le_sum t).trans
  simp only [sum_add_distrib,sum_sub_distrib,common_sum h w.2.2.1,
    common_sum h w.2.2.2.2.2.symm,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,
    h.regular
        x,sum_ite_eq',_root_.SimpleGraph.mem_neighborFinset,w.2.2.1,w.2.2.2.2.2.symm,↓reduceIte]
  norm_num

lemma cube_member (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (m : cubeAt G x u y v a) :
    ∃ b, b ∈ Diagonal.across G x ∧ ({u,v,a} : Finset V) ∈ cubeSets G x b := by
  classical
  obtain ⟨i,j,b,q,iu,jv,yb,ix,jx,au,av,xa⟩ := m
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have ⟨ab,ij,ai,ib,bj,ja⟩ := q
  have nya : ¬ G.Adj y a := fun e => by
    have o : a ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨xa,e⟩
    rw [w.parents h,mem_insert,mem_singleton] at o
    exact o.elim au av
  have xb : x ≠ b := fun e =>
    au (Diagonal.unique h (e ▸ ib.symm : G.Adj x i) xa ai.symm xu iu)
  have nxb : ¬ G.Adj x b := fun e => by
    have o : b ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨e,yb⟩
    rw [w.parents h,mem_insert,mem_singleton] at o
    rcases o with o|o
    · have l : j ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨o ▸ bj,jv.symm⟩
      rw [w.rot.parents h,mem_insert,mem_singleton] at l
      exact nya ((l.resolve_right jx) ▸ ja)
    · have l : i ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨iu.symm,o ▸ ib.symm⟩
      rw [w.rot.parents h,mem_insert,mem_singleton] at l
      exact nya ((l.resolve_right ix) ▸ ai.symm)
  refine ⟨b,Diagonal.mem_across.mpr ⟨xb,nxb⟩,mem_cubes.mpr ⟨⟨?_,?_⟩,?_⟩⟩
  · intro z m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> simpa using by first | exact xu | exact vx.symm | exact xa
  · rw [card_insert_of_notMem (by simp [uv,au.symm]),card_insert_of_notMem (by simp [av.symm]),
      card_singleton]
  · have luv : linked G b u v := ⟨y,yb,uy.symm,yv⟩
    have lua : linked G b u a := ⟨i,ib,iu,ai.symm⟩
    have lva : linked G b v a := ⟨j,bj.symm,jv,ja⟩
    have flip {p q : V} (l : linked G b p q) : linked G b q p := by
      obtain ⟨i,a,b,c⟩ := l
      exact ⟨i,a,c,b⟩
    intro p mp q mq n
    simp only [mem_insert,mem_singleton] at mp mq
    rcases mp with rfl|rfl|rfl <;> rcases mq with rfl|rfl|rfl <;>
      first
        | exact (n rfl).elim
        | exact luv
        | exact lua
        | exact lva
        | exact flip luv
        | exact flip lua
        | exact flip lva

lemma cube_walks (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (fun x u y v => ∑ a ∈ N x, cubeMark G x u y v a) ≤
      ∑ x, ∑ b ∈ Diagonal.across G x, 6 * (#(cubeSets G x b) : ℚ) := by
  classical
  let R : Finset (Walk G × V) := univ.filter fun q =>
    cubeAt G q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.2
  let T : Finset (Σ _ : V, Σ _ : V, Σ _ : Finset V, V × V) :=
    (univ : Finset V).sigma fun x => (Diagonal.across G x).sigma fun b =>
      (cubeSets G x b).sigma fun S => S.offDiag
  have left : aroundSum G (fun x u y v => ∑ a ∈ N x, cubeMark G x u y v a) = #R := by
    rw [around_walks]
    have k (w : Walk G) : (∑ a ∈ N w.1.1, cubeMark G w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 a) =
        ∑ a, cubeMark G w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 a := by
      refine sum_subset (subset_univ _) fun a _ n => ?_
      unfold cubeMark
      exact ite_eq_right fun m => n (by simpa using
          m.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2)
    simp only [k]
    rw [← Fintype.sum_prod_type']
    unfold cubeMark
    rw [sum_boole]
  have right : (#T : ℚ) = ∑ x, ∑ b ∈ Diagonal.across G x, 6 * (#(cubeSets G x b) : ℚ) := by
    have six (x b : V) : (∑ S ∈ cubeSets G x b, #S.offDiag) = 6 * #(cubeSets G x b) := by
      rw [sum_congr rfl fun S m => by rw [offDiag_card,(mem_cubes.mp m).1.2],sum_const,smul_eq_mul]
      ring
    simp only [T,card_sigma,six]
    push_cast
    rfl
  have E : ∀ q : Walk G × V, ∃ b, q ∈ R → b ∈ Diagonal.across G q.1.1.1 ∧
      ({q.1.1.2.1,q.1.1.2.2.2,q.2} : Finset V) ∈ cubeSets G q.1.1.1 b := by
    intro q
    by_cases m : q ∈ R
    · obtain ⟨b,c⟩ := cube_member h q.1.2 (mem_filter.mp m).2
      exact ⟨b,fun _ => c⟩
    · exact ⟨q.2,fun n => (m n).elim⟩
  choose f e using E
  have k : #R ≤ #T := by
    refine card_le_card_of_injOn (fun q => ⟨q.1.1.1,f q,{q.1.1.2.1,q.1.1.2.2.2,q.2},
      (q.1.1.2.1,q.1.1.2.2.2)⟩) (fun q m => ?_) fun q m z n o => ?_
    · obtain ⟨a,b⟩ := e q m
      have uv := q.1.2.2.1
      simp only [T,mem_coe,mem_sigma,mem_univ,true_and,mem_offDiag]
      exact ⟨a,b,by simp,by simp,uv⟩
    · obtain ⟨⟨⟨x,u,y,v⟩,w⟩,a⟩ := q
      obtain ⟨⟨⟨x',u',y',v'⟩,w'⟩,a'⟩ := z
      simp only [Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq] at o
      obtain ⟨rfl,-,t,rfl,rfl⟩ := o
      have c := (mem_filter.mp m).2
      have c' := (mem_filter.mp n).2
      obtain ⟨_,_,_,-,-,-,-,-,-,au,av,-⟩ := c
      have am : a ∈ ({u,v,a'} : Finset V) := by rw [← t]; simp
      simp only [mem_insert,mem_singleton] at am
      have aa : a = a' := (am.resolve_left au).resolve_left av
      have yy : y = y' := by
        have o : y ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨w.2.2.2.1,w.2.2.2.2.1.symm⟩
        rw [w'.rot.parents h,mem_insert,mem_singleton] at o
        exact o.resolve_right w.1.symm
      subst aa yy
      rfl
  rw [left,← right]
  exact_mod_cast k

theorem cube_total (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (fun x u y v => ∑ a ∈ N x, cubeMark G x u y v a) ≤
      99792 + 72 * ((prismPairs G).card : ℚ) - 216 * ((grids G).card : ℚ) +
        3 * aroundSum G (cornerWalk G) := by
  let e (x b : V) : ℚ := if Diagonal.directions G x b = 0 then 0 else 1
  have a := around_diagonal h fun x b => 6 * (#(cubeSets G x b) : ℚ)
  have b := around_diagonal h e
  have m := around_mono (G := G) (F := fun x _ b _ => 6 * (#(cubeSets G x b) : ℚ))
    (H := fun x c b d => (12 * 1 + 6 * e x b) + 6 * cornerWalk G x c b d) fun x c b d w => by
      linarith only [cube_bound h w]
  rw [a,around_add,around_add,around_scale 12 fun _ _ _ _ => 1,around_scale 6 fun x _ b _ => e x b,
    around_scale 6 (cornerWalk G),b,around_count h] at m
  have d : (∑ x, ∑ b ∈ Diagonal.across G x, e x b) ≤
      12 * ((prismPairs G).card : ℚ) - 36 * ((grids G).card : ℚ) := by
    have t (x b : V) (m : b ∈ Diagonal.across G x) : e x b ≤
        ((Diagonal.directions G x b - Diagonal.coveredTriples G x b : ℤ) : ℚ) := by
      have k := Diagonal.diagonal_lower h m
      simp only [e]
      split
      · next z =>
        rw [ite_eq_left z] at k
        exact_mod_cast (show (0 : ℤ) ≤ _ by linarith only [k])
      · next z =>
        rw [ite_eq_right z] at k
        exact_mod_cast (show (1 : ℤ) ≤ _ by linarith only [k])
    have k := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := Diagonal.across G x) fun b m => t
        x b m
    refine k.trans (le_of_eq ?_)
    push_cast
    simp only [sum_sub_distrib]
    have p : (∑ x, ∑ b ∈ Diagonal.across G x, (Diagonal.directions G x b : ℚ)) =
        12 * ((prismPairs G).card : ℚ) := by exact_mod_cast Diagonal.prism_count h
    have q : (∑ x, ∑ b ∈ Diagonal.across G x, (Diagonal.coveredTriples G x b : ℚ)) =
        36 * ((grids G).card : ℚ) := by exact_mod_cast Diagonal.grid_count h
    rw [p,q]
  have k := cube_walks h
  linarith only [m,d,k]

theorem moment_walks (h : G.IsSRGWith 99 14 1 2) :
    tr (Z ∘ₗ Z) ≤ 222453 + 3 * ((prismPairs G).card : ℚ) +
      1/16 * aroundSum G (fun x u y v => ∑ a ∈ N x, cubeMark G x u y v a) := by
  let g (x y : V) : ℚ := (A * P (A * P (Matrix.single x y 1) * A) * A) x y
  have c : aroundSum G (fun x _ y _ => 8 * g x y) ≤ aroundSum G (fun x u y v =>
      218 * 1 + (∑ a ∈ N x, cubeMark G x u y v a) +
        -1 * (cornerLoss G x y + turnedLoss G x y)) := by
    refine around_mono fun x u y v w => ?_
    have e := matched_split h w
    rw [← impulse_projection h w,Matrix.mul_smul,Matrix.smul_mul,map_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] at e
    simp only [g]
    linarith only [e,square_cubes h w]
  have k := around_diagonal h fun x y => g x y
  have l := around_diagonal h fun x y => cornerLoss G x y + turnedLoss G x y
  have s : tr (Z ∘ₗ Z) = ∑ x, ∑ y ∈ Diagonal.across G x, g x y := double_square_trace h
  simp only [sum_add_distrib] at l
  rw [loss_swap] at l
  rw [around_scale 8 fun x _ y _ => g x y,k,around_add,around_add,
    around_scale 218 fun _ _ _ _ => 1,
    around_scale (-1) fun x _ y _ => cornerLoss G x y + turnedLoss G x y,l,around_count h,← s] at c
  linarith only [c,corner_sum h]

theorem moment_cubes (h : G.IsSRGWith 99 14 1 2) :
    tr (Z ∘ₗ Z) ≤ 228690 + 15/2 * ((prismPairs G).card : ℚ) - 27/2 * ((grids G).card : ℚ) +
      3/16 * aroundSum G (cornerWalk G) := by
  linarith only [moment_walks h,cube_total h]

end Conway99.Correspondence
