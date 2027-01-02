module

public import Conway99.WindowFaces
public import Conway99.PrismRank
public import Conway99.PairInteraction
public import Conway99.DiagonalLiftSpace

@[expose] public section
set_option autoImplicit false

namespace Conway99.PairMoment

open Finset Matrix Rigidity Transport Correspondence

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def triangleSquare (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V × V) (Face G) ℤ :=
  Matrix.of fun p L => if p.1 = p.2 ∨ G.Adj p.1 p.2 then 0 else
    mark L.val p.1 * mark (nearFaces G p.2) L + mark L.val p.2 * mark (nearFaces G p.1) L

def gram (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix (Face G) (Face G) ℚ :=
  (1/4 : ℚ) • ((triangleSquare G)ᵀ * triangleSquare G).map (Int.castRingHom ℚ)

local notation "C" => triangleSquare G
local notation "R" => (triangleSquare G)ᵀ * triangleSquare G

def surround (L : Face G) (x y : V) : ℤ :=
  mark L.val x * mark (nearFaces G y) L + mark L.val y * mark (nearFaces G x) L

lemma near_value (h : G.IsSRGWith 99 14 1 2) (L : Face G) (x : V) :
    mark (nearFaces G x) L = hit G L.val x - mark L.val x := by
  rw [window_indicator h,Diagonal.hit_eq]
  simp only [mark,sum_boole,show ((G.neighborFinset x).filter (· ∈ L.val)) =
    L.val ∩ G.neighborFinset x by ext; simp [and_comm]]

lemma near_closed (L : Face G) {x y : V}
    (a : x = y ∨ G.Adj x y) :
    surround L x y = mark L.val x + mark L.val y := by
  have t {u v : V} (b : u = v ∨ G.Adj u v) :
      mark L.val u * mark (nearFaces G v) L = mark L.val u := by
    by_cases m : u ∈ L.val
    · have r : 0 < hit G L.val v := by
        rcases b with rfl|b
        · rw [PrismRank.inside L m]; norm_num
        exact Diagonal.hit_pos.mpr ⟨u,m,b.symm⟩
      simp [mark,nearFaces,r]
    simp [mark,m]
  exact congrArg₂ (· + ·) (t a) (t (a.imp Eq.symm _root_.SimpleGraph.Adj.symm))

lemma marks (S : Finset V) (f : V → ℤ) :
    ∑ x, mark S x * f x = ∑ x ∈ S, f x := by
  simp only [mark,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

lemma meet (S T : Finset V) :
    ∑ x, mark S x * mark T x = ((S ∩ T).card : ℤ) := by
  rw [marks]
  simp only [mark,sum_boole,filter_mem_eq_inter]

lemma near_dot (h : G.IsSRGWith 99 14 1 2) (L M : Face G) :
    ∑ x, mark L.val x * mark (nearFaces G x) M =
      mass G L.val M.val - ((L.val ∩ M.val).card : ℤ) := by
  simp_rw [near_value h,mul_sub]
  rw [sum_sub_distrib,meet,marks]
  rfl

lemma near_square (h : G.IsSRGWith 99 14 1 2) (L M : Face G) :
    ∑ x, mark (nearFaces G x) L * mark (nearFaces G x) M =
      13 * ((L.val ∩ M.val).card : ℤ) + 18 - 3 * mass G L.val M.val := by
  have a : ∑ x, hit G L.val x * mark M.val x = mass G L.val M.val := by
    rw [mass_symm]
    simp_rw [mul_comm (hit G L.val _)]
    rw [marks]; rfl
  simp_rw [near_value h,sub_mul,mul_sub]
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,moment h,a,meet,marks,
    (triangle_face L).card_eq,(triangle_face M).card_eq]
  unfold mass
  ring

lemma surround_dot (h : G.IsSRGWith 99 14 1 2) (L M : Face G) :
    ∑ x, ∑ y, surround L x y * surround M x y =
      2 * (((L.val ∩ M.val).card : ℤ) *
        (13 * ((L.val ∩ M.val).card : ℤ) + 18 - 3 * mass G L.val M.val) +
          (mass G L.val M.val - ((L.val ∩ M.val).card : ℤ))^2) := by
  let f (x y : V) := mark L.val x * mark (nearFaces G y) L * surround M x y
  have e (x y : V) : surround L x y * surround M x y = f x y + f y x := by
    simp only [f,surround]; ring
  have a (x y : V) : f x y =
      mark L.val x * mark M.val x * (mark (nearFaces G y) L * mark (nearFaces G y) M) +
      (mark M.val y * mark (nearFaces G y) L) * (mark L.val x * mark (nearFaces G x) M) := by
    simp only [f,surround]; ring
  simp_rw [e,sum_add_distrib]
  rw [sum_comm (f := fun x y => f y x),← two_mul]
  simp only [a,sum_add_distrib,← mul_sum,← sum_mul,near_square h,near_dot h,meet]
  rw [mass_symm (G := G) M.val L.val,inter_comm M.val L.val]
  ring


lemma trim_dot (h : G.IsSRGWith 99 14 1 2) (L M : Face G) :
    (R) L M =
      28 * ((L.val ∩ M.val).card : ℤ)^2 + 4 * (L.val ∩ M.val).card -
      10 * (L.val ∩ M.val).card * mass G L.val M.val +
      2 * mass G L.val M.val ^ 2 - 2 * mass G L.val M.val := by
  let f (x y : V) := mark L.val x * mark M.val x * edge G x y +
    mark L.val x * (mark M.val y * edge G x y)
  have e (x y : V) : C (x,y) L * C (x,y) M =
      surround L x y * surround M x y - (f x y + f y x) -
        (if x = y then 4 * (mark L.val x * mark M.val x) else 0) := by
    change (if x = y ∨ G.Adj x y then 0 else surround L x y) *
      (if x = y ∨ G.Adj x y then 0 else surround M x y) = _
    by_cases n : x = y
    · subst y
      simp only [true_or,↓reduceIte,
        near_closed L (Or.inl rfl),near_closed M (Or.inl rfl),f,edge,
        ite_eq_right (G.loopless.irrefl x)]
      ring
    rw [ite_eq_right n]
    by_cases b : G.Adj x y
    · simp only [ite_eq_left (Or.inr b),near_closed L (Or.inr b),near_closed M (Or.inr b),
        f,edge,ite_eq_left b,ite_eq_left b.symm]
      ring
    simp [f,edge,n,b,show ¬ G.Adj y x from fun a => b a.symm]
  have k (x : V) : ∑ y, mark M.val y * edge G x y = hit G M.val x := marks _ _
  have t : ∑ x, ∑ y, f x y = 14 * ((L.val ∩ M.val).card : ℤ) + mass G L.val M.val := by
    simp only [f,sum_add_distrib,← mul_sum,k,degree h,← sum_mul,meet]
    rw [marks]; unfold mass; ring
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [transpose_apply,e,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,
    ↓reduceIte,← mul_sum,t,surround_dot h]
  rw [sum_comm (f := fun x y => f y x),t,meet]
  ring

lemma square_column (h : G.IsSRGWith 99 14 1 2) (L : Face G) :
    ∑ p, C p L = 144 := by
  have t : ∑ x, mark (nearFaces G x) L = 39 := by
    simp_rw [near_value h]
    rw [sum_sub_distrib,total h,mark_sum,(triangle_face L).card_eq]; norm_num
  have k (x : V) : ∑ y, mark L.val x * edge G x y = mark L.val x * 14 := by
    rw [← mul_sum,degree h]
  have e (x y : V) : C (x,y) L =
      surround L x y - (mark L.val x * edge G x y + mark L.val y * edge G y x) -
        (if x = y then 2 * mark L.val x else 0) := by
    change (if x = y ∨ G.Adj x y then 0 else surround L x y) = _
    by_cases n : x = y
    · subst y
      simp only [true_or,↓reduceIte,near_closed L (Or.inl rfl),edge,
        ite_eq_right (G.loopless.irrefl x)]
      ring
    by_cases b : G.Adj x y
    · simp [n,b,b.symm,near_closed L (Or.inr b),edge]
    simp [edge,n,b,show ¬ G.Adj y x from fun a => b a.symm]
  rw [Fintype.sum_prod_type]
  simp only [e,surround,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,k]
  rw [sum_comm (f := fun x y => mark L.val y * edge G y x)]
  simp only [k,← mul_sum,← sum_mul,t,mark_sum,(triangle_face L).card_eq]
  norm_num

lemma gram_sum (h : G.IsSRGWith 99 14 1 2) (L : Face G) :
    ∑ M, (R) L M = 576 := by
  simp only [Matrix.mul_apply,transpose_apply]
  rw [sum_comm]
  have e (p : V × V) : ∑ M, C p L * C p M = C p L * 4 := by
    rw [← mul_sum]
    obtain ⟨x,y⟩ := p
    by_cases a : x = y ∨ G.Adj x y
    · simp [triangleSquare,a]
    have n := not_or.mp a
    have q : ∑ M, C (x,y) M = 4 := by
      simp only [triangleSquare,of_apply,ite_eq_right a,sum_add_distrib]
      simp_rw [mul_comm (mark _ _) (mark (nearFaces G _) _)]
      rw [near_faces_vertex h,near_faces_vertex h]
      simp [edge,n.1,Ne.symm n.1,n.2,show ¬ G.Adj y x from fun b => n.2 b.symm]
    rw [q]
  simp_rw [e,← sum_mul,square_column h]
  norm_num


lemma joining (h : G.IsSRGWith 99 14 1 2) {L M : Face G} (n : L ≠ M)
    (d : ¬ Disjoint L.val M.val) :
    (L.val ∩ M.val).card = 1 ∧ mass G L.val M.val = 4 := by
  refine ⟨(inter_or_disjoint_of_ne h n).resolve_right d,?_⟩
  obtain ⟨x,p,q⟩ := not_disjoint_iff.mp d
  have t : ∑ y ∈ L.val.erase x, hit G M.val y = ∑ _y ∈ L.val.erase x, (1:ℤ) := by
    refine sum_congr rfl fun y m => ?_
    obtain ⟨a,b⟩ := mem_erase.mp m
    have r : y ∉ M.val := fun c => n (same_face h b p c q a)
    have k := Diagonal.outsider h (triangle_face M) r
    have j : 0 < hit G M.val y := Diagonal.hit_pos.mpr ⟨x,q,(triangle_face L).isClique b p a⟩
    omega
  rw [mass,← add_sum_erase _ _ p,PrismRank.inside M q,t,sum_const,
    card_erase_of_mem p,(triangle_face L).card_eq]
  norm_num

lemma separated_square (m : ℤ) (lo : 0 ≤ m) (hi : m ≤ 3) :
    (2*m^2 - 2*m)^2 = 4*(2*m^2 - 2*m) + 96 * (if m = 3 then 1 else 0) := by
  by_cases e : m = 3
  · norm_num [e]
  rw [ite_eq_right e]
  have z : m * (m-1) * (m-2) = 0 := by
    by_cases f : m = 2
    · rw [f]; norm_num
    have a : m ≤ 1 := by omega
    have b : m * (m-1) = 0 := by
      apply le_antisymm (mul_nonpos_of_nonneg_of_nonpos lo (by omega))
      by_cases c : m = 0
      · simp [c]
      exact mul_nonneg lo (by omega)
    rw [b,zero_mul]
  linear_combination 4*(m+1)*z

lemma entry_square (h : G.IsSRGWith 99 14 1 2) (L M : Face G) :
    (R) L M ^ 2 = 4 * (R) L M + 19584 * (if L = M then 1 else 0) +
      192 * (L.val ∩ M.val).card +
      96 * (if (L.val,M.val) ∈ Diagonal.bases G then 1 else 0) := by
  simp only [trim_dot h,Diagonal.mem_bases,and_iff_right (triangle_face L),
    and_iff_right (triangle_face M)]
  by_cases n : L = M
  · subst M
    have c := (triangle_face L).card_eq
    have t : mass G L.val L.val = 6 := by
      rw [mass,sum_congr rfl fun _ m => PrismRank.inside L m,sum_const,c]; norm_num
    have d : ¬ Disjoint L.val L.val := by simp [← card_eq_zero,c]
    norm_num [t,c,d]
  rw [ite_eq_right n]
  by_cases d : Disjoint L.val M.val
  · have t := separated_square _ (mass_nonneg (G := G) L.val M.val) (PrismRank.mass_bound h d)
    simpa [d,disjoint_iff_inter_eq_empty.mp d] using t
  obtain ⟨s,t⟩ := joining h n d
  norm_num [d,s,t]

lemma total_prism (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ∑ L : Face G, ∑ M : Face G, (if (L.val,M.val) ∈ Diagonal.bases G then (1:ℤ) else 0) =
      2 * ((Diagonal.prismPairs G).card : ℤ) := by
  have e : (∑ L : Face G, ∑ M : Face G,
      (if (L.val,M.val) ∈ Diagonal.bases G then (1:ℤ) else 0)) = (Diagonal.bases G).card := by
    have a : ∀ L M : Face G, (L.val,M.val) ∈ Diagonal.bases G ↔
        Disjoint L.val M.val ∧ mass G L.val M.val = 3 := fun L M => by
      rw [Diagonal.mem_bases,and_iff_right (triangle_face L),and_iff_right (triangle_face M)]
    simp_rw [a]
    unfold Diagonal.bases
    rw [← sum_boole,sum_product,← sum_coe_sort (G.cliqueFinset 3)]
    refine sum_congr rfl fun L _ => ?_
    rw [← sum_coe_sort (G.cliqueFinset 3)]
  rw [e,Diagonal.bases_count]
  norm_num

lemma complete_square (h : G.IsSRGWith 99 14 1 2) :
    ∑ L, ∑ M, (R) L M ^ 2 =
      5987520 + 192 * ((Diagonal.prismPairs G).card : ℤ) := by
  have t (L : Face G) : ∑ M : Face G, ((L.val ∩ M.val).card : ℤ) = 21 := by
    simp_rw [← meet]
    rw [sum_comm]
    simp only [← mul_sum,Ternary.star h,← sum_mul,mark_sum,(triangle_face L).card_eq]
    norm_num
  simp only [entry_square h,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,↓reduceIte,
    gram_sum h,t,total_prism,sum_const,card_univ,face_count h,nsmul_eq_mul]
  ring

theorem pair_moment (h : G.IsSRGWith 99 14 1 2) :
    ((gram G)^2).trace = 374220 + 12 * ((Diagonal.prismPairs G).card : ℚ) := by
  have s (L M : Face G) : (R) M L = (R) L M := by
    simp only [Matrix.mul_apply,transpose_apply,mul_comm]
  have t (L M : Face G) : gram G L M * gram G M L = ((R) L M ^ 2 : ℤ) / (16:ℚ) := by
    simp only [gram,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Int.coe_castRingHom,s L M,
      Int.cast_pow]
    ring
  rw [sq,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply (M := gram G),t,← sum_div,← Int.cast_sum,
    complete_square h]
  push_cast
  ring

def incidence (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix ↥(diagonalLiftFaces G) (Face G) ℚ :=
  Matrix.of fun S L => if (S.val ∩ L.val).card = 2 then 1 else 0

lemma diagonal_incidence (h : G.IsSRGWith 99 14 1 2) (L : Face G) {x y : V}
    (m : y ∈ Diagonal.across G x) :
    C (x,y) L = if (corners G (x,y) ∩ L.val).card = 2 then 1 else 0 := by
  have t {u v : V} (a : v ∈ Diagonal.across G u) (b : u ∈ L.val) :
      C (u,v) L = if (corners G (u,v) ∩ L.val).card = 2 then 1 else 0 := by
    obtain ⟨n,d⟩ := Diagonal.mem_across.mp a
    have e : v ∉ L.val := fun c => d ((triangle_face L).isClique b c n)
    have k : corners G (u,v) ∩ L.val = insert u (L.val ∩ G.neighborFinset v) := by
      ext z
      simp only [corners,mem_inter,mem_union,mem_insert,mem_singleton,Diagonal.mem_common,
        _root_.SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨(rfl|rfl)|p,q⟩
        · exact .inl rfl
        · exact (e q).elim
        · exact .inr ⟨q,p.2⟩
      · rintro (rfl|⟨q,r⟩)
        · exact ⟨.inl (.inl rfl),b⟩
        by_cases f : z = u
        · exact ⟨.inl (.inl f),q⟩
        exact ⟨.inr ⟨(triangle_face L).isClique b q (Ne.symm f),r⟩,q⟩
    have r : u ∉ L.val ∩ G.neighborFinset v :=
      fun q => d (show G.Adj v u from by simpa using (mem_inter.mp q).2).symm
    have p := Diagonal.outsider h (triangle_face L) e
    rw [Diagonal.hit_eq] at p
    have i : mark L.val u = 1 := ite_eq_left b
    simp only [triangleSquare,of_apply,ite_eq_right (not_or.mpr ⟨n,d⟩),near_value h,
      i,mark_zero _ e,Diagonal.hit_eq,k,card_insert_of_notMem r,zero_mul,add_zero,one_mul,
      sub_zero]
    split <;> omega
  by_cases a : x ∈ L.val
  · exact t m a
  by_cases b : y ∈ L.val
  · have c := t (Diagonal.reverse m) b
    have k : corners G (y,x) = corners G (x,y) := by
      simp only [corners,pair_comm y x,Diagonal.common_symm G y x]
    have p := Diagonal.mem_across.mp m
    have q := Diagonal.mem_across.mp (Diagonal.reverse m)
    rw [k] at c
    simpa [triangleSquare,p.1,p.2,q.1,q.2,add_comm] using c
  have k : (corners G (x,y) ∩ L.val).card ≤ 1 := by
    have c {z : V} (r : z ∈ corners G (x,y) ∩ L.val) : z ∈ Diagonal.common G x y := by
      obtain ⟨p,q⟩ := mem_inter.mp r
      exact (mem_union.mp p).resolve_left (by
        simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl) <;> contradiction)
    refine card_le_one.mpr fun z p w q => ?_
    by_contra n
    exact Diagonal.independent h m (c p) (c q)
      ((triangle_face L).isClique (mem_inter.mp p).2 (mem_inter.mp q).2 n)
  simp [triangleSquare,mark_zero _ a,mark_zero _ b,show (corners G (x,y) ∩ L.val).card ≠ 2 by
    omega]

theorem incidence_gram (h : G.IsSRGWith 99 14 1 2) :
    (incidence G)ᵀ * incidence G = gram G := by
  ext L M
  let f (S : Finset V) (T : Face G) : ℚ := if (S ∩ T.val).card = 2 then 1 else 0
  have e : ((R) L M : ℚ) = ∑ p ∈ separated G, f (corners G p) L * f (corners G p) M := by
    rw [Matrix.mul_apply,Int.cast_sum,Correspondence.separated,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨x,y⟩ := p
    rw [transpose_apply]
    by_cases m : y ∈ Diagonal.across G x
    · rw [ite_eq_left m,diagonal_incidence h L m,diagonal_incidence h M m]
      simp [f]
    rw [ite_eq_right m]
    have b : x = y ∨ G.Adj x y := by
      rw [Diagonal.mem_across] at m
      tauto
    simp [triangleSquare,b]
  have u : Set.MapsTo (corners G) (Correspondence.separated G : Set (V × V))
      (diagonalLiftFaces G : Set (Finset V)) := fun _ m => mem_image_of_mem _ m
  have k (s : Finset V) (m : s ∈ diagonalLiftFaces G) :
      ∑ p ∈ Correspondence.separated G with corners G p = s, f (corners G p) L * f (corners G p) M =
        4 * (f s L * f s M) := by
    rw [sum_congr rfl fun p q => by rw [(mem_filter.mp q).2],sum_const,diagonalLift_faces_four h m]
    norm_num
  rw [← sum_fiberwise_of_maps_to u,sum_congr rfl k,← mul_sum,
    ← sum_coe_sort (diagonalLiftFaces G)] at e
  simp only [gram,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Int.coe_castRingHom,e]
  rw [Matrix.mul_apply]
  simp only [transpose_apply]
  change (∑ S : ↥(diagonalLiftFaces G), f S.val L * f S.val M) = _
  ring

theorem incidence_moment (h : G.IsSRGWith 99 14 1 2) :
    (((incidence G)ᵀ * incidence G)^2).trace = 374220 + 12 * ((Diagonal.prismPairs G).card : ℚ) := by
  rw [incidence_gram h,pair_moment h]

end Conway99.PairMoment
