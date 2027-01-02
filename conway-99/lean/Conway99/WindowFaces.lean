module

public import Conway99.WindowRank
public import Conway99.TernaryLines

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest Module Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v : V} {Y : Matrix V V ℚ}

def nearFaces (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  univ.filter (fun L : Face G => 0 < hit G L.val x)

def windowFaces (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  nearFaces G x ∪ nearFaces G y

lemma window_incidence (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    ∑ L : Face G, mark L.val x * mark L.val y =
      (if x = y then 7 else 0) + edge G x y := by
  by_cases a : x = y
  · subst y
    rw [ite_eq_left rfl,show edge G x x = 0 by simp [edge],add_zero,← Ternary.star h x]
    apply sum_congr rfl
    intro L _
    by_cases b : x ∈ L.val <;> simp [mark,b]
  rw [ite_eq_right a,zero_add,← faces_cover h]
  apply sum_congr rfl
  intro L _
  by_cases b : x ∈ L.val <;> by_cases c : y ∈ L.val <;> simp [mark,singleTriangle,a,b,c]

lemma window_indicator (h : G.IsSRGWith 99 14 1 2) (x : V) (L : Face G) :
    mark (nearFaces G x) L = (∑ i ∈ G.neighborFinset x, mark L.val i) - mark L.val x := by
  have t : ∑ i ∈ G.neighborFinset x, mark L.val i = hit G L.val x := by
    rw [Diagonal.hit_eq]
    simp only [mark,sum_boole,show ((G.neighborFinset x).filter (· ∈ L.val)) =
      L.val ∩ G.neighborFinset x by ext; simp [and_comm]]
  rw [t]
  by_cases m : x ∈ L.val
  · have a : L.val ∩ G.neighborFinset x = L.val.erase x := by
      ext i
      simp only [mem_inter,mem_erase,_root_.SimpleGraph.mem_neighborFinset]
      exact ⟨fun p => ⟨p.2.ne.symm,p.1⟩,fun p =>
        ⟨p.2,(triangle_face L).1 m p.2 p.1.symm⟩⟩
    have q : hit G L.val x = 2 := by
      rw [Diagonal.hit_eq,a,card_erase_of_mem m,(triangle_face L).card_eq]
      norm_num
    norm_num [mark,nearFaces,m,q]
  have r := Diagonal.outsider h (triangle_face L) m
  have a : 0 ≤ hit G L.val x := hit_nonneg _ _
  simp [mark,nearFaces,m]
  split <;> omega

theorem near_faces_count (h : G.IsSRGWith 99 14 1 2) (x : V) :
    (nearFaces G x).card = 91 := by
  have a := mark_sum (nearFaces G x)
  simp_rw [window_indicator h] at a
  rw [sum_sub_distrib,sum_comm] at a
  simp only [Ternary.star h,sum_const,nsmul_eq_mul,_root_.SimpleGraph.card_neighborFinset_eq_degree,
    h.regular x] at a
  omega

lemma near_faces_vertex (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    ∑ L : Face G, mark (nearFaces G x) L * mark L.val y =
      (if x = y then 5 else 0) + 5 * edge G x y + 2 := by
  simp_rw [window_indicator h x,sub_mul,sum_mul]
  rw [sum_sub_distrib,sum_comm,window_incidence h]
  simp_rw [window_incidence h]
  have t : ∑ i ∈ G.neighborFinset x, edge G i y =
      (if y = x then 12 else 0) + 2 - edge G y x := by
    simp_rw [Rigidity.symm (G := G) _ y]
    exact hit_nbr h x y
  rw [sum_add_distrib,t,Rigidity.symm y x]
  simp only [sum_ite_eq',_root_.SimpleGraph.mem_neighborFinset]
  by_cases a : x = y
  · subst y
    norm_num [edge]
  by_cases b : G.Adj x y <;> norm_num [edge,a,Ne.symm a,b]

theorem near_faces_gram (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    ∑ L : Face G, mark (nearFaces G x) L * mark (nearFaces G y) L =
      (if x = y then 55 else 0) - 5 * edge G x y + 36 := by
  simp_rw [window_indicator h y,mul_sub,mul_sum]
  rw [sum_sub_distrib,sum_comm,near_faces_vertex h]
  simp_rw [near_faces_vertex h]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,
    show ∑ i ∈ G.neighborFinset y, edge G x i = _ from hit_nbr h y x]
  simp only [sum_ite_eq,_root_.SimpleGraph.mem_neighborFinset,sum_const,nsmul_eq_mul,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular y]
  by_cases a : x = y
  · subst y
    norm_num [edge]
  by_cases b : G.Adj y x
  · norm_num [a,edge,b,b.symm]
  norm_num [a,edge,b,show ¬ G.Adj x y from fun e => b e.symm]

theorem window_faces_count (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    (windowFaces G x y).card = 151 := by
  have r : ((nearFaces G x ∩ nearFaces G y).card : ℤ) = 31 := by
    rw [← mark_sum]
    have w := near_faces_gram h x y
    norm_num [edge,e,e.ne] at w
    rw [← w]
    apply sum_congr rfl
    intro L _
    by_cases a : L ∈ nearFaces G x <;> by_cases b : L ∈ nearFaces G y <;> simp [a,b,mark]
  unfold windowFaces
  have t := card_union_add_card_inter (nearFaces G x) (nearFaces G y)
  rw [near_faces_count h,near_faces_count h] at t
  omega

theorem window_outside_count (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    (windowFaces G x y)ᶜ.card = 80 := by
  rw [card_compl,face_count h,window_faces_count h e]

end Conway99.Correspondence
