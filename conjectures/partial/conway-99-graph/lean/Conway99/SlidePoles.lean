module

public import Conway99.SlideWeights

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal Module Rigidity CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {i j x y z u v : V} {T : Finset V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V

variable {d : ℚ}

def PoleValue (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ)
    (T : Finset V) (d : ℚ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → slideEdge G X i j = d

def poleVector (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ)
    (T : Finset V) (d : ℚ) (i : V) : ℚ :=
  if i ∈ T then d else if i ∈ triangleFringe G T then (∑ a ∈ T, X i a) / 2 else 0

omit [Fintype V] [DecidableRel G.Adj] in
lemma pole_other (t : G.IsNClique 3 T) (hx : x ∈ T) : ∃ y ∈ T, x ≠ y := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (T.erase x).card by rw [card_erase_of_mem hx,t.2]; decide)
  exact ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1.symm⟩

lemma Slide.pole_value (p : Slide G X) (h : G.IsSRGWith 99 14 1 2)
    (t : G.IsNClique 3 T) (hx : x ∈ T) (hy : y ∈ T) (n : x ≠ y) :
    PoleValue G X T (slideEdge G X x y) := by
  have a (i j k : V) (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (ij : i ≠ j) (ik : i ≠ k) :
      slideEdge G X i j = slideEdge G X i k := by
    by_cases b : j = k
    · rw [b]
    exact p.triangle h (t.1 hi hj ij) (t.1 hi hk ik) (t.1 hj hk b)
  intro i hi j hj ij
  by_cases b : i = x
  · subst i
    exact a x j y hx hj hy ij n
  exact (a i j x hi hj hx ij b).trans
    (((slide_edge_symm G X).apply x i).trans (a x i y hx hi hy (Ne.symm b) n))

lemma pole_on (X : Matrix V V ℚ) (hx : x ∈ T) : poleVector G X T d x = d :=
  ite_eq_left hx

lemma pole_out (X : Matrix V V ℚ) (hx : x ∉ T) (u : x ∉ triangleFringe G T) :
    poleVector G X T d x = 0 := by
  simp [poleVector,hx,u]

lemma Slide.pole_near (p : Slide G X) (t : G.IsNClique 3 T) (hx : x ∈ T)
    (hy : y ∈ T) (n : x ≠ y) (hi : i ∉ T) (a : G.Adj x i) :
    poleVector G X T d i = X i y := by
  have m : i ∈ triangleFringe G T := fringe_mem.mpr ⟨hi,x,hx,a.symm⟩
  rw [poleVector,ite_eq_right hi,ite_eq_left m]
  obtain ⟨z,xz,yz,rfl⟩ := line_triple t hx hy n
  rw [sum_insert (by simp [n,xz.ne]),sum_insert (by simp [yz.ne]),sum_singleton,
    p.edge a.symm,p.slide (t.1 hx hy n) xz yz a]
  ring

lemma Slide.pole_constant (p : Slide G X) (t : G.IsNClique 3 T)
    (hi : i ∈ triangleFringe G T) (hj : j ∈ triangleFringe G T) (ij : G.Adj i j) :
    poleVector G X T d i = poleVector G X T d j := by
  obtain ⟨ni,x,hx,a⟩ := fringe_mem.mp hi
  obtain ⟨nj,y,hy,b⟩ := fringe_mem.mp hj
  by_cases e : x = y
  · subst y
    obtain ⟨z,hz,n⟩ := pole_other t hx
    rw [p.pole_near t hx hz n ni a.symm,p.pole_near t hx hz n nj b.symm,
      p.symm.apply z i,p.symm.apply z j,p.slide a.symm b.symm ij (t.1 hx hz n)]
  rw [p.pole_near t hx hy e ni a.symm,p.pole_near t hy hx (Ne.symm e) nj b.symm,
    p.symm.apply x j]
  exact p.square ⟨fun f => ni (f.symm ▸ hy),fun f => nj (f ▸ hx),a,t.1 hx hy e,b.symm,ij.symm⟩

lemma Slide.pole_sum (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (q : PoleValue G X T d) (hx : x ∈ T) :
    (A *ᵥ poleVector G X T d) x = 4 * d := by
  obtain ⟨y,hy,n⟩ := pole_other t hx
  have e := t.1 hx hy n
  have m : ∑ i ∈ G.neighborFinset x, poleVector G X T d i =
      ∑ i ∈ G.neighborFinset x, (X y i + if i ∈ T then d else 0) := by
    apply sum_congr rfl
    intro i hi
    by_cases b : i ∈ T
    · rw [pole_on _ b,ite_eq_left b]
      by_cases c : y = i
      · rw [c,p.diag,zero_add]
      rw [p.edge (t.1 hy b c),zero_add]
    rw [p.pole_near t hx hy n b (by simpa using hi),ite_eq_right b,add_zero,p.symm.apply]
  have z : ((G.neighborFinset x).filter (· ∈ T)).card = 2 := by
    have r := fringe_mark h t x
    rw [hit_eq] at r
    simp [mark,hx,fringe_mem] at r
    rw [filter_mem_eq_inter,inter_comm]
    omega
  have a := (p.edge_val h e).symm.trans (q x hx y hy n)
  rw [← p.exchange h e,_root_.SimpleGraph.mul_adjMatrix_apply] at a
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,m,sum_add_distrib,← sum_filter,
    sum_const,z,nsmul_eq_mul]
  push_cast
  linarith

lemma Slide.fringe_sum (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hi : i ∈ triangleFringe G T) :
    (A *ᵥ poleVector G X T d) i = 3 * poleVector G X T d i + d := by
  let U := triangleFringe G T
  let g := poleVector G X T d
  have n := (fringe_mem.mp hi).1
  have a : ∑ j ∈ G.neighborFinset i, g j =
      ∑ j ∈ G.neighborFinset i, ((if j ∈ U then g i else 0) + if j ∈ T then d else 0) := by
    refine sum_congr rfl fun j m => ?_
    by_cases b : j ∈ U
    · rw [ite_eq_left b,ite_eq_right (fringe_mem.mp b).1,add_zero]
      exact (p.pole_constant t hi b (by simpa using m)).symm
    rw [ite_eq_right b,zero_add]
    by_cases c : j ∈ T
    · rw [ite_eq_left c]
      exact pole_on X c
    rw [ite_eq_right c]
    exact pole_out X c b
  have b : ((G.neighborFinset i).filter (· ∈ U)).card = 3 := by
    have r := fringe_cubic h t hi
    rw [hit_eq] at r
    rw [filter_mem_eq_inter,inter_comm]
    unfold U
    omega
  have c : ((G.neighborFinset i).filter (· ∈ T)).card = 1 := by
    have r := fringe_mark h t i
    rw [hit_eq] at r
    simp [mark,n,hi] at r
    rw [filter_mem_eq_inter,inter_comm]
    omega
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,a,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,b,c]
  simp [nsmul_eq_mul,g]

lemma Slide.pole_total (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (q : PoleValue G X T d) : ∑ i, poleVector G X T d i = 9 * d := by
  let g := poleVector G X T d
  have a (i : V) : ∑ x ∈ T, A x i = ((hit G T i : ℤ) : ℚ) := by
    simp only [hit,Rigidity.edge,_root_.SimpleGraph.adjMatrix_apply]
    push_cast
    exact sum_congr rfl fun x _ => if_congr (G.adj_comm x i) rfl rfl
  have b (i : V) : ∑ x ∈ T, A x i * g i = g i + if i ∈ T then d else 0 := by
    rw [← sum_mul,a,fringe_mark h t]
    by_cases u : i ∈ T
    · simp [mark,u,g,pole_on X u,fringe_mem,two_mul]
    by_cases v : i ∈ triangleFringe G T
    · simp [mark,u,v]
    simp [mark,u,v,g,pole_out X u v]
  have r : ∑ x ∈ T, (A *ᵥ g) x = 12 * d := by
    rw [sum_congr rfl (g := fun _ => 4 * d) (fun x m => p.pole_sum h t q m),
      sum_const,t.2,nsmul_eq_mul]
    push_cast
    ring
  simp only [mulVec_apply,dotProduct,row_apply] at r
  rw [sum_comm] at r
  simp_rw [b] at r
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,t.2,nsmul_eq_mul] at r
  push_cast at r
  change ∑ i, g i = 9 * d
  linarith

lemma Slide.pole_lift (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (q : PoleValue G X T d) (i : V) :
    (A *ᵥ poleVector G X T d) i = 3 * poleVector G X T d i + d := by
  let g := poleVector G X T d
  let w := projF G *ᵥ g
  have b (x : V) : 7 * w x = 3 * g x - (A *ᵥ g) x + d := by
    have e : (J *ᵥ g) x = 9 * d := by
      simp only [mulVec_apply,dotProduct,row_apply,onesMatrix,of_apply,one_mul]
      exact p.pole_total h t q
    unfold w projF
    rw [smul_mulVec,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,
      Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,e]
    simp only [smul_eq_mul]
    ring
  have c : g ⬝ᵥ w = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases u : x ∈ T
    · have a := b x
      unfold g at a
      rw [pole_on _ u,p.pole_sum h t q u] at a
      rw [show w x = 0 by linarith,mul_zero]
    by_cases v : x ∈ triangleFringe G T
    · have a := b x
      unfold g at a
      rw [p.fringe_sum h t v] at a
      rw [show w x = 0 by linarith,mul_zero]
    exact mul_eq_zero_of_left (pole_out X u v) _
  have f : w = 0 := by
    apply eq_zero_of_dotProduct_self_eq_zero
    change w ⬝ᵥ (projF G *ᵥ g) = 0
    rw [dotProduct_mulVec,← Matrix.mulVec_transpose,projF_transpose,
      show projF G *ᵥ w = w by unfold w; rw [mulVec_mulVec,projF_mul_self h],dotProduct_comm]
    exact c
  have a := b i
  rw [f,Pi.zero_apply] at a
  change (A *ᵥ g) i = 3 * g i + d
  linarith

end Conway99.Correspondence
