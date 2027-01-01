module

public import Conway99.ProductGrids

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f : V → ℚ} {x y : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V

lemma idempotent_trace (R : Matrix V V ℚ) (e : R * R = R) : ∃ n : ℕ, R.trace = n := by
  have p : LinearMap.IsProj (LinearMap.range R.mulVecLin) R.mulVecLin := by
    refine ⟨fun x => ⟨x,rfl⟩,?_⟩
    rintro _ ⟨y,rfl⟩
    simp only [mulVecLin_apply,mulVec_mulVec,e]
  refine ⟨Module.finrank ℚ (LinearMap.range R.mulVecLin),?_⟩
  rw [← p.trace,← toLin'_apply',trace_toLin'_eq]

theorem sign_split_false (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G 3 1 f)
    (t : ∀ x, f x = 1 ∨ f x = -1) : False := by
  let D : Matrix V V ℚ := diagonal fun x => (1 - f x) / 2
  let F : Matrix V V ℚ := diagonal fun x => (1 + f x) / 2
  have dd : D * D = D := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext x
    rcases t x with e|e <;> rw [e] <;> norm_num
  have fd : F * D = 0 := by
    rw [diagonal_mul_diagonal,← diagonal_zero]
    congr 1
    funext x
    rcases t x with e|e <;> rw [e] <;> norm_num
  have s : F = 1 - D := by
    ext x y
    by_cases e : x = y
    · subst e
      simp only [F,D,diagonal_apply_eq,Matrix.sub_apply,Matrix.one_apply_eq]
      ring
    simp only [F,D,diagonal_apply_ne _ e,Matrix.sub_apply,Matrix.one_apply_ne e,sub_zero]
  have middle : F * A * D * A * D = F * J * D - F * A * D := by
    ext x y
    have l (M : Matrix V V ℚ) : (F * M * D) x y = (1 + f x)/2 * M x y * ((1 - f y)/2) := by
      rw [mul_diagonal,diagonal_mul]
    have g : F * A * D * A * D = F * (A * D * A) * D := by simp only [Matrix.mul_assoc]
    rw [g,Matrix.sub_apply,l,l,l]
    have m : (A * D * A) x y = ∑ z ∈ Diagonal.common G x y, (1 - f z)/2 := by
      rw [Matrix.mul_apply]
      simp only [D,mul_diagonal]
      symm
      refine Eq.trans ?_ (sum_subset (subset_univ (Diagonal.common G x y)) fun z _ n => ?_)
      · refine sum_congr rfl fun z n => ?_
        obtain ⟨a,b⟩ := Diagonal.mem_common.mp n
        simp [_root_.SimpleGraph.adjMatrix_apply,a,b.symm]
      by_cases a : G.Adj x z
      · have b : ¬G.Adj z y := fun b => n (Diagonal.mem_common.mpr ⟨a,b.symm⟩)
        simp [_root_.SimpleGraph.adjMatrix_apply,b]
      simp [_root_.SimpleGraph.adjMatrix_apply,a]
    rcases t x with i|i
    swap
    · rw [i]; ring
    rcases t y with j|j
    · rw [j]; ring
    have n : x ≠ y := by
      rintro rfl
      rw [i] at j
      norm_num at j
    rw [m,i,j]
    by_cases a : G.Adj x y
    · obtain ⟨z,b,d⟩ := Diagonal.triangle h a
      rw [triangle_common h a b d,sum_singleton]
      rcases product_triangle h p a b d with q|q
      · rw [i,j] at q; norm_num at q
      rw [i,j] at q
      have k : f z = 1 := by linarith
      simp [_root_.SimpleGraph.adjMatrix_apply,a,k,onesMatrix]
    obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,a⟩)
    have k := p.square q
    rw [q.parents h,sum_pair q.2.1]
    rw [i,j] at k
    simp only [_root_.SimpleGraph.adjMatrix_apply,a,ite_false,onesMatrix,Matrix.of_apply]
    rcases t u with e|e <;> rcases t v with g|g <;> rw [e,g] at k ⊢ <;> norm_num at k <;> norm_num
  let Q := D * A * D
  let U := D * J * D
  have total : ∑ x, (1 - f x)/2 = 45 := by
    rw [← sum_div,sum_sub_distrib,positive_total h p,sum_const,card_univ,h.card]
    norm_num
  have uu : U * U = (45 : ℚ) • U := by
    have k : J * D * J = (45 : ℚ) • J := by
      ext x y
      rw [Matrix.mul_apply]
      simp only [D,mul_diagonal,onesMatrix,Matrix.of_apply,Matrix.smul_apply,one_mul,mul_one,
        smul_eq_mul]
      exact total
    calc
      _ = D * (J * (D * D) * J) * D := by simp only [U,Matrix.mul_assoc]
      _ = _ := by rw [dd,k,Matrix.mul_smul,Matrix.smul_mul]
  have load (x : V) : ∑ z, A x z * ((1 - f z)/2) = (13 - 3 * f x)/2 := by
    have q := p.load x
    have a : ∑ z, A x z * ((1 - f z)/2) = ∑ z ∈ G.neighborFinset x, (1 - f z)/2 := by
      simp only [_root_.SimpleGraph.adjMatrix_apply,ite_mul,one_mul,zero_mul]
      rw [← sum_filter,_root_.SimpleGraph.neighborFinset_eq_filter]
    rw [a,← sum_div,sum_sub_distrib,q,sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x]
    norm_num
    ring
  have adj : A * D * J = (13/2 : ℚ) • J - (3/2 : ℚ) • (diagonal f * J) := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [D,mul_diagonal,diagonal_mul,onesMatrix,Matrix.of_apply,Matrix.sub_apply,
      Matrix.smul_apply,mul_one,smul_eq_mul]
    rw [load x]
    ring
  have df : D * diagonal f = -D := by
    rw [diagonal_mul_diagonal]
    ext x y
    by_cases i : x = y
    · subst i
      simp only [D,diagonal_apply_eq,Matrix.neg_apply]
      rcases t x with e|e <;> rw [e] <;> norm_num
    simp only [D,diagonal_apply_ne _ i,Matrix.neg_apply,neg_zero]
  have qu : Q * U = (8 : ℚ) • U := by
    calc
      _ = D * (A * (D * D) * J) * D := by simp only [Q,U,Matrix.mul_assoc]
      _ = _ := by
        rw [dd,adj,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc D,df,
          Matrix.neg_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.neg_mul]
        change _ • U - _ • -U = _
        module
  have qt : Qᵀ = Q := by
    simp only [Q,D,transpose_mul,diagonal_transpose,TriangleForest.adjMatrix_transpose,
      Matrix.mul_assoc]
  have ut : Uᵀ = U := by
    simp only [U,D,transpose_mul,diagonal_transpose,onesMatrix_transpose,Matrix.mul_assoc]
  have uq : U * Q = (8 : ℚ) • U := by
    have k := congrArg transpose qu
    rwa [transpose_mul,transpose_smul,qt,ut] at k
  have dq : D * Q = Q := by simp only [Q,← Matrix.mul_assoc,dd]
  have qd : Q * D = Q := by simp only [Q,Matrix.mul_assoc,dd]
  have du : D * U = U := by simp only [U,← Matrix.mul_assoc,dd]
  have ud : U * D = U := by simp only [U,Matrix.mul_assoc,dd]
  let H := D * A * F * A * D
  have hq : H * Q + H = (6 : ℚ) • U := by
    have k : H * Q + H = D * A * (F * A * D * A * D + F * A * D) := by
      have ff : F * F = F := by
        rw [s]
        have e : (1 - D) * (1 - D) = 1 - D - D + D * D := by noncomm_ring
        rw [e,dd,sub_add_cancel]
      have n : H * Q = D * A * F * A * (D * D) * A * D := by simp only [H,Q,Matrix.mul_assoc]
      rw [n,dd,Matrix.mul_add]
      simp only [H,Matrix.mul_assoc]
    rw [k,middle,sub_add_cancel,s,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub]
    have a : D * A * (J * D) = (14 : ℚ) • U := by
      rw [← Matrix.mul_assoc,Matrix.mul_assoc D A J,adjMatrix_mul_ones h,Matrix.mul_smul,
        Matrix.smul_mul]
    have b : D * A * (D * J * D) = Q * U := by
      simp only [Q,U,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D D (J * D),dd]
    rw [a,b,qu]
    module
  have q2 : Q * Q + H = (12 : ℚ) • D - Q + (2 : ℚ) • U := by
    have k : Q * Q + H = D * (A * A) * D := by
      have a : Q * Q = D * A * (D * D) * A * D := by simp only [Q,Matrix.mul_assoc]
      have b : H = D * A * (1 - D) * A * D := by rw [← s]
      rw [a,dd,b]
      noncomm_ring
    rw [k,adjMatrix_sq_rat h]
    simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,dd]
    rfl
  have he : H = (12 : ℚ) • D - Q + (2 : ℚ) • U - Q * Q := eq_sub_of_add_eq' q2
  have q3 : Q * Q * Q = (12 : ℚ) • D + (11 : ℚ) • Q - (2 : ℚ) • (Q * Q) + (12 : ℚ) • U := by
    rw [he] at hq
    simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,dq,uq] at hq
    rw [← sub_eq_zero] at hq ⊢
    rw [← neg_eq_zero,← hq]
    module
  let R := Q * Q - (2 : ℚ) • Q - (3 : ℚ) • D - U
  have q4 : Q * Q * (Q * Q) = (12 : ℚ) • Q + (11 : ℚ) • (Q * Q) - (2 : ℚ) • (Q * Q * Q) +
      (96 : ℚ) • U := by
    rw [← Matrix.mul_assoc,q3]
    simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,dq,uq,q3]
    module
  have rr : R * R = (21 : ℚ) • R := by
    have a1 : Q * Q * U = (64 : ℚ) • U := by
      rw [Matrix.mul_assoc,qu,Matrix.mul_smul,qu]; module
    have a2 : U * (Q * Q) = (64 : ℚ) • U := by
      rw [← Matrix.mul_assoc,uq,Matrix.smul_mul,uq]; module
    have a3 : D * (Q * Q) = Q * Q := by rw [← Matrix.mul_assoc,dq]
    have a4 : Q * Q * D = Q * Q := by rw [Matrix.mul_assoc,qd]
    have a5 : Q * (Q * Q) = Q * Q * Q := (Matrix.mul_assoc _ _ _).symm
    simp only [R,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,a1,a2,a3,a4,a5,q4,
      q3,dd,dq,qd,du,ud,qu,uq,uu]
    module
  have td : D.trace = 45 := by rw [trace_diagonal]; exact total
  have tq : Q.trace = 0 := by
    simp only [Matrix.trace,diag_apply,Q,D,mul_diagonal,diagonal_mul]
    exact sum_eq_zero fun x _ => by simp
  have tu : U.trace = 45 := by
    rw [← td]
    simp only [Matrix.trace,diag_apply,U,D,mul_diagonal,diagonal_mul,diagonal_apply_eq,onesMatrix,
      Matrix.of_apply,mul_one]
    refine sum_congr rfl fun x _ => ?_
    rcases t x with e|e <;> rw [e] <;> norm_num
  have tqq : (Q * Q).trace = 360 := by
    have a : (Q * Q).trace = ∑ x, (1 - f x)/2 * ∑ z, A x z * ((1 - f z)/2) := by
      have q (x z : V) : Q x z = (1 - f x)/2 * A x z * ((1 - f z)/2) := by
        simp only [Q,D,mul_diagonal,diagonal_mul]
      rw [Matrix.trace]
      refine sum_congr rfl fun x _ => ?_
      rw [diag_apply,Matrix.mul_apply,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [q,q,(G.isSymm_adjMatrix (α := ℚ)).apply x z]
      have k : A x z * A x z = A x z := by
        rw [_root_.SimpleGraph.adjMatrix_apply]; split <;> norm_num
      rcases t x with e|e <;> rcases t z with g|g <;> rw [e,g] <;> norm_num <;>
        linarith only [k]
    rw [a]
    simp only [load]
    have b (x : V) : (1 - f x)/2 * ((13 - 3 * f x)/2) = 8 * ((1 - f x)/2) := by
      rcases t x with e|e <;> rw [e] <;> norm_num
    simp only [b,← mul_sum,total]
    norm_num
  obtain ⟨n,e⟩ := idempotent_trace ((1/21 : ℚ) • R) (by
    rw [Matrix.smul_mul,Matrix.mul_smul,rr]; module)
  have k : R.trace = 180 := by
    simp only [R,trace_sub,trace_smul,tqq,tq,td,tu,smul_eq_mul]
    norm_num
  rw [trace_smul,k,smul_eq_mul] at e
  have o : (60 : ℚ) = 7 * n := by linarith
  have o' : 60 = 7 * n := by exact_mod_cast o
  omega

theorem product_positive (h : G.IsSRGWith 99 14 1 2) {c : ℚ} (p : ProductForm G 3 c f) :
    (∃ a, ∀ x, f x = a) ∨ ∃ S ∈ Diagonal.grids G, ∃ a, ∀ x, f x = a * marker S x := by
  by_cases z : c = 0
  · refine .inl ⟨0,fun x => ?_⟩
    obtain ⟨n,l,_,q⟩ := level_count h p x
    rw [z,mul_zero,mul_eq_zero] at q
    refine q.resolve_left fun e => ?_
    have k : (3 * n : ℚ) = 10 := by linarith
    have m : 3 * n = 10 := by exact_mod_cast k
    omega
  have q := p.scale c⁻¹
  rw [inv_mul_cancel₀ z] at q
  have e (x : V) : f x = c * (c⁻¹ * f x) := by rw [← mul_assoc,mul_inv_cancel₀ z,one_mul]
  rcases positive_cases h q with t|t|t
  · exact .inl ⟨c * (1/11),fun x => by rw [e,t]⟩
  · obtain ⟨S,gs,g⟩ := product_grid h q t
    exact .inr ⟨S,gs,c,fun x => by rw [e]; exact congrArg (c * ·) (congrFun g x)⟩
  exact (sign_split_false h q t).elim

end Conway99.Correspondence
