module

public import Conway99.EdgeKernel
public import Conway99.DiagonalSigns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X : Matrix V V ℚ} {x y z u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V

def squared (X : Matrix V V ℚ) : Matrix V V ℚ := Matrix.of fun i j => X i j ^ 2

def load (X : Matrix V V ℚ) (x : V) : ℚ := ∑ y, X x y ^ 2

omit [Fintype V] [DecidableEq V] in
lemma squared_symm (s : X.IsSymm) : (squared X).IsSymm := by
  ext i j
  change X j i ^ 2 = X i j ^ 2
  rw [s.apply i j]

omit [DecidableEq V] in
lemma ones_row (M : Matrix V V ℚ) (x : V) : (M * J) x x = ∑ y, M x y := by
  simp [Matrix.mul_apply,onesMatrix]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma squared_close (p : X ∈ closeSpace G) : squared X ∈ closeSpace G :=
  ⟨squared_symm p.1,fun i j n e => by
    change X i j ^ 2 = 0
    rw [p.2 n e,zero_pow two_ne_zero]⟩

def loadSlack (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ) (x y : V) : ℚ :=
  (squared X * G.adjMatrix ℚ) x y + (G.adjMatrix ℚ * squared X) x y -
    2 * (X * G.adjMatrix ℚ) x y ^ 2 - 2 * (X * X) x y - 2 * ((X * G.adjMatrix ℚ) x y * X y x)

lemma slack_point (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (x y : V) :
    (squared X * A) x y * A y x ≤ loadSlack G X x y := by
  have c : squared X ∈ closeSpace G := squared_close p.1
  have s : X.IsSymm := p.1.1
  have d (i : V) : X i i = 0 := (edge_diagonal h p i).1
  have dd (i : V) : squared X i i = 0 := by
    change X i i ^ 2 = 0
    rw [d,zero_pow two_ne_zero]
  have r (M : Matrix V V ℚ) (m : M ∈ closeSpace G) (k : ∀ i, M i i = 0) (i j : V) :
      (M * A) i j = ∑ w ∈ Diagonal.common G i j, M i w := close_common m fun _ => k i
  have l (M : Matrix V V ℚ) (m : M ∈ closeSpace G) (k : ∀ i, M i i = 0) (i j : V) :
      (A * M) i j = ∑ w ∈ Diagonal.common G i j, M j w := by
    rw [symm_adj (G := G) m.1,r M m k,Diagonal.common_symm]
  have q (i j : V) (n : i ≠ j) : (X * X) i j = ∑ w ∈ Diagonal.common G i j, X i w * X w j := by
    rw [Matrix.mul_apply]
    symm
    refine sum_subset (subset_univ _) fun w _ m => ?_
    by_contra t
    have a : X i w ≠ 0 := left_ne_zero_of_mul t
    have b : X w j ≠ 0 := right_ne_zero_of_mul t
    have iw : i ≠ w := fun e => a (e ▸ d i)
    have wj : w ≠ j := fun e => b (e ▸ d w)
    exact m (Diagonal.mem_common.mpr ⟨by_contra fun e => a (p.1.2 iw e),
      by_contra fun e => b (p.1.2 wj fun k => e k.symm)⟩)
  by_cases e : x = y
  · subst e
    have z : (X * A) x x = 0 := by
      rw [_root_.SimpleGraph.mul_adjMatrix_apply]
      exact (edge_diagonal h p x).2
    have a : (squared X * A) x x = (X * X) x x := by
      rw [_root_.SimpleGraph.mul_adjMatrix_apply,Matrix.mul_apply]
      refine sum_subset (subset_univ _) (fun w _ m => ?_) |>.trans
        (sum_congr rfl fun w _ => ?_)
      · by_cases k : x = w
        · exact k ▸ dd x
        exact c.2 k fun t => m (by simpa using t)
      · rw [s.apply x w]
        exact sq (X x w)
    rw [loadSlack,z,symm_adj (G := G) c.1,a]
    simp only [_root_.SimpleGraph.adjMatrix_apply,_root_.SimpleGraph.irrefl,ite_false,mul_zero]
    linarith
  by_cases a : G.Adj x y
  · obtain ⟨z,xz,yz⟩ := Diagonal.triangle h a
    have t := edge_triangle h p a xz yz
    have k := triangle_common h a xz yz
    rw [loadSlack,r _ c dd,l _ c dd,r _ p.1 d,q x y e,k]
    simp only [sum_singleton,_root_.SimpleGraph.adjMatrix_apply,a.symm,ite_true,mul_one]
    change X x z ^ 2 ≤ X x z ^ 2 + X y z ^ 2 - _ - _ - _
    rw [s.apply x y,s.apply y z]
    rw [s.apply x z] at t
    have o : X x y = -X y z - X x z := by linarith
    rw [o]
    nlinarith [sq_nonneg (X y z)]
  obtain ⟨u,v,w⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨e,a⟩)
  have t := shift_square h p.1 w
  rw [show shift G X = 0 from p.2,Matrix.zero_apply] at t
  have n : ¬G.Adj y x := fun k => a k.symm
  rw [loadSlack,r _ c dd,l _ c dd,r _ p.1 d,q x y e,w.parents h,p.1.2 (Ne.symm e) n]
  simp only [sum_pair w.2.1,_root_.SimpleGraph.adjMatrix_apply,n,ite_false,mul_zero,sub_zero]
  change 0 ≤ X x u ^ 2 + X x v ^ 2 + (X y u ^ 2 + X y v ^ 2) - 2 * (X x u + X x v) ^ 2 -
    2 * (X x u * X u y + X x v * X v y)
  rw [s.apply y u,s.apply y v]
  rw [s.apply y u,s.apply x v] at t
  have o : X y v = -(X x u + X y u + X x v) := by linarith
  rw [o]
  nlinarith [sq_nonneg (X x v + X y u)]

theorem kernel_load (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (x : V) :
    11 * load X x ≤ ∑ y ∈ G.neighborFinset x, load X y := by
  have s : X.IsSymm := p.1.1
  have e : shift G X = 0 := p.2
  have c : X * J = 0 := shift_centered h e
  have o (M : Matrix V V ℚ) : ∑ y, (M * A) x y = 14 * ∑ y, M x y := by
    rw [← ones_row,Matrix.mul_assoc,adjMatrix_mul_ones h,Matrix.mul_smul,Matrix.smul_apply,
      ones_row,smul_eq_mul]
  have a : ∑ y, (squared X * A) x y = 14 * load X x := o _
  have b : ∑ y, (A * squared X) x y = ∑ y ∈ G.neighborFinset x, load X y := by
    simp only [_root_.SimpleGraph.adjMatrix_mul_apply]
    rw [sum_comm]
    rfl
  have t : ∑ y, (X * X) x y = 0 := by
    rw [← ones_row,Matrix.mul_assoc,c,Matrix.mul_zero,Matrix.zero_apply]
  have k : (X * X) x x = load X x := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun y _ => by rw [s.apply x y,sq]
  have q : ∑ y, (X * A) x y ^ 2 = 12 * load X x - ∑ y, (X * A) x y * X y x := by
    have r : (X * A * (X * A)ᵀ) x x = 12 * (X * X) x x - (X * A * X) x x := by
      rw [transpose_mul,TriangleForest.adjMatrix_transpose,s.eq,Matrix.mul_assoc X A,
        ← Matrix.mul_assoc A A,adjMatrix_sq_rat h,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,
        Matrix.smul_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
        Matrix.mul_smul,← Matrix.mul_assoc X J,c,Matrix.zero_mul,smul_zero,add_zero,
        Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc]
    rw [k,Matrix.mul_apply,Matrix.mul_apply] at r
    rw [← r]
    exact sum_congr rfl fun y _ => by rw [transpose_apply,sq]
  have d : ∑ y, (squared X * A) x y * A y x = load X x := by
    have n : squared X x x = 0 := by
      change X x x ^ 2 = 0
      rw [(edge_diagonal h p x).1,zero_pow two_ne_zero]
    have m : (squared X * A) x x = load X x := by
      rw [_root_.SimpleGraph.mul_adjMatrix_apply]
      refine sum_subset (subset_univ _) fun y _ w => ?_
      by_cases f : x = y
      · exact f ▸ n
      exact (squared_close p.1).2 f fun g => w (by simpa using g)
    rw [← Matrix.mul_apply,Matrix.mul_assoc,adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.smul_apply,n,m,ones_row]
    change (12 : ℚ) • (0 : ℚ) - load X x + (2 : ℚ) • load X x = load X x
    simp only [smul_eq_mul]
    ring
  have f := sum_le_sum fun y (_ : y ∈ univ) => slack_point h p x y
  simp only [loadSlack,sum_sub_distrib,sum_add_distrib,← mul_sum] at f
  rw [d,a,b,q,t] at f
  linarith

theorem kernel_spread (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (x : V) :
    60 * load X x ≤ ∑ y, load X y := by
  let d := load X
  have g (y : V) : 0 ≤ (A *ᵥ d) y - 11 * d y := by
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
    exact sub_nonneg.mpr (kernel_load h p y)
  have r : (A *ᵥ (A *ᵥ d)) x + (A *ᵥ d) x = 12 * d x + 2 * ∑ y, d y := by
    have t := congrArg (fun M : Matrix V V ℚ => (M *ᵥ d) x) (adjMatrix_sq_rat h)
    simp only [← mulVec_mulVec,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at t
    have j : (J *ᵥ d) x = ∑ y, d y := by simp [mulVec,dotProduct,onesMatrix]
    rw [j] at t
    linarith
  have s : 0 ≤ ∑ y ∈ G.neighborFinset x, ((A *ᵥ d) y - 11 * d y) := sum_nonneg fun y _ => g y
  rw [sum_sub_distrib,← mul_sum,← _root_.SimpleGraph.adjMatrix_mulVec_apply,
    ← _root_.SimpleGraph.adjMatrix_mulVec_apply] at s
  have t := g x
  change 60 * d x ≤ ∑ y, d y
  linarith

theorem kernel_support (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (n : X ≠ 0) :
    60 ≤ {x | ∃ y, X x y ≠ 0}.ncard := by
  classical
  let S := univ.filter fun x => ∃ y, X x y ≠ 0
  have w : {x | ∃ y, X x y ≠ 0} = (S : Set V) := by ext x; simp [S]
  rw [w,Set.ncard_coe_finset]
  obtain ⟨a,b,ab⟩ : ∃ a b, X a b ≠ 0 := by
    by_contra! t
    exact n (Matrix.ext t)
  have f : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,b,ab⟩⟩
  obtain ⟨x,xs,m⟩ := S.exists_max_image (load X) f
  have e : ∑ y, load X y = ∑ y ∈ S, load X y := by
    symm
    refine sum_subset (subset_univ _) fun y _ t => sum_eq_zero fun z _ => ?_
    have o : X y z = 0 := by_contra fun q => t (mem_filter.mpr ⟨mem_univ _,z,q⟩)
    rw [o,zero_pow two_ne_zero]
  have u := kernel_spread h p x
  rw [e] at u
  have v := sum_le_card_nsmul S (load X) (load X x) m
  rw [nsmul_eq_mul] at v
  have q : 0 < load X x := by
    obtain ⟨_,y,w⟩ := mem_filter.mp xs
    exact (sq_pos_of_ne_zero w).trans_le
      (single_le_sum (f := fun y => X x y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ y))
  have c : (60 : ℚ) ≤ S.card := le_of_mul_le_mul_right (u.trans v) q
  exact_mod_cast c

end Conway99.Correspondence
