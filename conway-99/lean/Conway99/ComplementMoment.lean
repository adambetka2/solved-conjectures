module

public import Conway99.PairMoment

@[expose] public section
set_option autoImplicit false

namespace Conway99.ComplementMoment

open Finset Matrix Rigidity Transport Correspondence PairMoment

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def weight (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V × V) (Face G) ℤ :=
  Matrix.of fun p L => mark L.val p.1 * (1 - mark (nearFaces G p.2) L) +
    mark L.val p.2 * (1 - mark (nearFaces G p.1) L)

def complementGram (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (Face G) (Face G) ℚ :=
  (1/2 : ℚ) • ((weight G)ᵀ * weight G).map (Int.castRingHom ℚ)

local notation "W" => weight G
local notation "D" => (weight G)ᵀ * weight G
local notation "R" => (triangleSquare G)ᵀ * triangleSquare G

lemma complement_weight (p : V × V) (L : Face G) :
    W p L = if p.1 = p.2 ∨ G.Adj p.1 p.2 then 0 else
      mark L.val p.1 + mark L.val p.2 - triangleSquare G p L := by
  have t : W p L = mark L.val p.1 + mark L.val p.2 - surround L p.1 p.2 := by
    simp only [weight,of_apply,surround]; ring
  rw [t]
  split
  · next b => rw [near_closed L b,sub_self]
  · next b => simp [triangleSquare,surround,b]

lemma near_total (h : G.IsSRGWith 99 14 1 2) (L : Face G) :
    ∑ y, mark (nearFaces G y) L = 39 := by
  simp_rw [near_value h]
  rw [sum_sub_distrib,total h,mark_sum,(triangle_face L).card_eq]; norm_num

theorem complement_entry (h : G.IsSRGWith 99 14 1 2) (L M : Face G) :
    (D) L M = (R) L M + 86 * (L.val ∩ M.val).card + 18 - 10 * mass G L.val M.val := by
  let f (x y : V) :=
    mark L.val x * mark M.val x * (1 - mark (nearFaces G y) L - mark (nearFaces G y) M) +
    mark L.val x * mark M.val y -
    (mark L.val x * mark (nearFaces G x) M) * mark M.val y -
    mark L.val x * (mark M.val y * mark (nearFaces G y) L)
  have e (x y : V) : W (x,y) L * W (x,y) M =
      surround L x y * surround M x y + f x y + f y x := by
    simp only [weight,of_apply,surround,f]; ring
  have t : ∑ x, ∑ y, f x y = 27 * ((L.val ∩ M.val).card : ℤ) + 9 - 6 * mass G L.val M.val := by
    simp only [f,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,near_dot h,near_total h,
      mark_sum,(triangle_face L).card_eq,(triangle_face M).card_eq,sum_const,card_univ,h.card,
      nsmul_eq_mul,meet]
    rw [mass_symm (G := G) M.val L.val,inter_comm M.val L.val]
    ring
  rw [Matrix.mul_apply,Fintype.sum_prod_type,trim_dot h]
  simp only [transpose_apply,e,sum_add_distrib,t,surround_dot h]
  rw [sum_comm (f := fun x y => f y x),t]
  ring

lemma mass_total (h : G.IsSRGWith 99 14 1 2) (L : Face G) :
    ∑ M : Face G, mass G L.val M.val = 294 := by
  have t (x : V) : ∑ M : Face G, hit G M.val x = 98 := by
    simp_rw [show ∀ M : Face G, hit G M.val x = ∑ y, mark M.val y * edge G x y from fun M =>
      (marks M.val (edge G x)).symm]
    rw [sum_comm]
    simp only [← sum_mul,Ternary.star h,← mul_sum,degree h]
    norm_num
  unfold mass
  rw [sum_comm]
  simp only [t,sum_const,nsmul_eq_mul,(triangle_face L).card_eq]
  norm_num


lemma disjoint_moment (m : ℤ) (lo : 0 ≤ m) (hi : m ≤ 3) :
    2 * (2*m^2 - 2*m + 18 - 10*m)^2 + 3 * (2*m^2 - 2*m)^2 =
      648 - 520*m + 112*(2*m^2 - 2*m) := by
  have t := separated_square m lo hi
  have k : m * (m-1) * (m-2) * (m-3) = 0 := by
    by_cases e : m = 3
    · simp [e]
    rw [ite_eq_right e] at t
    apply mul_left_cancel₀ (show 4*(m+1) ≠ 0 by omega)
    linear_combination (m-3)*t
  linear_combination 20*k

lemma joint_entry (h : G.IsSRGWith 99 14 1 2) (L M : Face G) :
    2 * ((D) L M)^2 + 3 * ((R) L M)^2 =
      648 - 520 * mass G L.val M.val + 112 * (R) L M +
      13208 * (L.val ∩ M.val).card + 268128 * (if L = M then 1 else 0) := by
  rw [complement_entry h,trim_dot h]
  by_cases n : L = M
  · subst M
    have c := (triangle_face L).card_eq
    have t : mass G L.val L.val = 6 := by
      rw [mass,sum_congr rfl fun _ m => PrismRank.inside L m,sum_const,c]; norm_num
    norm_num [c,t]
  rw [ite_eq_right n]
  by_cases d : Disjoint L.val M.val
  · have t := disjoint_moment _ (mass_nonneg (G := G) L.val M.val) (PrismRank.mass_bound h d)
    simpa [disjoint_iff_inter_eq_empty.mp d] using t
  obtain ⟨s,t⟩ := joining h n d
  norm_num [s,t]

lemma joint_row (h : G.IsSRGWith 99 14 1 2) (L : Face G) :
    2 * ∑ M, ((D) L M)^2 + 3 * ∑ M, ((R) L M)^2 = 606816 := by
  have s : ∑ M : Face G, ((L.val ∩ M.val).card : ℤ) = 21 := by
    simp_rw [← meet]
    rw [sum_comm]
    simp only [← mul_sum,Ternary.star h,← sum_mul,mark_sum,(triangle_face L).card_eq]
    norm_num
  rw [mul_sum,mul_sum,← sum_add_distrib]
  simp only [joint_entry h,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,
    ↓reduceIte,mass_total h,gram_sum h,s,sum_const,card_univ,face_count h,nsmul_eq_mul]
  norm_num

lemma joint_square (h : G.IsSRGWith 99 14 1 2) :
    2 * (∑ L, ∑ M, ((D) L M)^2) + 3 * (∑ L, ∑ M, ((R) L M)^2) = 140174496 := by
  rw [mul_sum,mul_sum,← sum_add_distrib,sum_congr rfl fun L _ => joint_row h L,
    sum_const,card_univ,face_count h]
  norm_num

theorem joint_moment (h : G.IsSRGWith 99 14 1 2) :
    ((complementGram G)^2).trace + 6 * (((incidence G)ᵀ * incidence G)^2).trace = 17521812 := by
  rw [incidence_gram h]
  have s (L M : Face G) : (D) M L = (D) L M := by
    simp only [Matrix.mul_apply,transpose_apply,mul_comm]
  have r (L M : Face G) : (R) M L = (R) L M := by
    simp only [Matrix.mul_apply,transpose_apply,mul_comm]
  have t (L M : Face G) : complementGram G L M * complementGram G M L =
      ((D) L M ^ 2 : ℤ) / (4:ℚ) := by
    simp only [complementGram,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
      Int.coe_castRingHom,s L M,Int.cast_pow]
    ring
  have a (L M : Face G) : gram G L M * gram G M L = ((R) L M ^ 2 : ℤ) / (16:ℚ) := by
    simp only [gram,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Int.coe_castRingHom,r L M,
      Int.cast_pow]
    ring
  have k := congrArg (Int.castRingHom ℚ) (joint_square h)
  simp only [map_add,map_mul,map_ofNat,Int.coe_castRingHom] at k
  simp only [sq (complementGram G),sq (gram G),Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply (M := complementGram G),Matrix.mul_apply (M := gram G),t,a,
    ← sum_div,← Int.cast_sum]
  linarith only [k]

theorem complement_moment (h : G.IsSRGWith 99 14 1 2) :
    ((complementGram G)^2).trace = 15276492 - 72 * ((Diagonal.prismPairs G).card : ℚ) := by
  linarith only [joint_moment h,incidence_moment h]

def unorderedWeight (L : Face G) : Sym2 V → ℚ :=
  Sym2.lift ⟨fun x y => (W (x,y) L : ℚ), fun x y => by simp [weight,add_comm]⟩

def nonedgeMatrix (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix ↥(Gᶜ.edgeFinset) (Face G) ℚ :=
  Matrix.of fun e L => unorderedWeight L e.val

theorem nonedge_gram (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (nonedgeMatrix G)ᵀ * nonedgeMatrix G = complementGram G := by
  ext L M
  let f (p : V × V) := s(p.1,p.2)
  let F (e : Sym2 V) := unorderedWeight L e * unorderedWeight M e
  have t : ∀ p ∈ Correspondence.separated G, f p ∈ Gᶜ.edgeFinset := by
    rintro ⟨x,y⟩ p
    rw [_root_.SimpleGraph.mem_edgeFinset,_root_.SimpleGraph.mem_edgeSet,
      _root_.SimpleGraph.compl_adj]
    exact Diagonal.mem_across.mp (mem_filter.mp p).2
  have a : (((weight G)ᵀ * weight G) L M : ℚ) = ∑ p ∈ Correspondence.separated G, F (f p) := by
    rw [Matrix.mul_apply,Int.cast_sum,Correspondence.separated,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    rw [transpose_apply]
    by_cases b : p.2 ∈ Diagonal.across G p.1
    · rw [ite_eq_left b,Int.cast_mul]; rfl
    have d : p.1 = p.2 ∨ G.Adj p.1 p.2 := by rw [Diagonal.mem_across] at b; tauto
    rw [ite_eq_right b,complement_weight,ite_eq_left d,zero_mul,Int.cast_zero]
  have k (e : Sym2 V) (b : e ∈ Gᶜ.edgeFinset) :
      ∑ p ∈ Correspondence.separated G with f p = e, F (f p) = 2 * F e := by
    induction e using Sym2.inductionOn with
    | mk x y =>
      rw [_root_.SimpleGraph.mem_edgeFinset,_root_.SimpleGraph.mem_edgeSet,
        _root_.SimpleGraph.compl_adj] at b
      have m := Diagonal.mem_across.mpr b
      have n : (x,y) ≠ (y,x) := fun h => b.1 (congrArg Prod.fst h)
      have j : ((Correspondence.separated G).filter fun p => f p = s(x,y)) = {(x,y),(y,x)} := by
        ext ⟨u,v⟩
        simp only [mem_filter,Correspondence.separated,mem_univ,true_and,f,Sym2.eq_iff,
          mem_insert,mem_singleton,Prod.mk.injEq]
        refine ⟨And.right,fun a => ⟨?_,a⟩⟩
        rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact m
        · exact Diagonal.reverse m
      rw [sum_congr rfl fun _ q => congrArg F (mem_filter.mp q).2,sum_const,j,card_pair n]
      norm_num
  rw [← sum_fiberwise_of_maps_to t,sum_congr rfl k,← mul_sum,
    ← sum_coe_sort Gᶜ.edgeFinset] at a
  simp only [complementGram,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
    Int.coe_castRingHom,a]
  rw [Matrix.mul_apply]
  change (∑ e : ↥(Gᶜ.edgeFinset), F e.val) = _
  ring

theorem nonedge_moment (h : G.IsSRGWith 99 14 1 2) :
    (((nonedgeMatrix G)ᵀ * nonedgeMatrix G)^2).trace =
      15276492 - 72 * ((Diagonal.prismPairs G).card : ℚ) := by
  rw [nonedge_gram,complement_moment h]

theorem nonedge_values (h : G.IsSRGWith 99 14 1 2) (L M : Face G) :
    ((nonedgeMatrix G)ᵀ * nonedgeMatrix G) L M =
    if L = M then 180 else
    if Disjoint L.val M.val then (3 - (mass G L.val M.val : ℚ))^2 else 40 := by
  rw [nonedge_gram]
  simp only [complementGram,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
    Int.coe_castRingHom,complement_entry h,trim_dot h]
  by_cases n : L = M
  · subst M
    have c := (triangle_face L).card_eq
    have t : mass G L.val L.val = 6 := by
      rw [mass,sum_congr rfl fun _ m => PrismRank.inside L m,sum_const,c]; norm_num
    norm_num [c,t]
  rw [ite_eq_right n]
  by_cases d : Disjoint L.val M.val
  · rw [ite_eq_left d,disjoint_iff_inter_eq_empty.mp d,card_empty]
    push_cast
    ring
  obtain ⟨s,t⟩ := joining h n d
  norm_num [d,s,t]

theorem nonedge_joint (h : G.IsSRGWith 99 14 1 2) :
    (((nonedgeMatrix G)ᵀ * nonedgeMatrix G)^2).trace +
      6 * (((incidence G)ᵀ * incidence G)^2).trace = 17521812 := by
  rw [nonedge_gram,joint_moment h]

end Conway99.ComplementMoment
