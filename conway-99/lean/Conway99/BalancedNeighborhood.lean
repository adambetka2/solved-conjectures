module

public import Conway99.BalancedObservation

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "L" => shift G
local notation "P" => signProjection G
local notation "K" => commutator G

local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G

variable {i j l : V} {M : Matrix V V ℚ}

def FieldWindow : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∃ x : V, Module.finrank ℚ (blankFields G x) ≤ 33

def BalancedWindow : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → Module.finrank ℚ (balancedSpace G) ≤ 299

theorem observation_window.{w} : FieldWindow.{w} → BalancedWindow.{w} := by
  intro f V _ _ G _ h
  obtain ⟨x,b⟩ := f h
  have a := observation_bound h x
  omega

lemma field_symm (p : M ∈ squareFields G) : M.IsSymm := by
  obtain ⟨X,a,Y,b,_,rfl⟩ := field_iff.mp p
  exact (far_mode_iff.mp a).1.sub (negative_iff_block.mp b).1

lemma field_commute (p : M ∈ squareFields G) : A * M = M * A := by
  obtain ⟨X,a,Y,b,_,rfl⟩ := field_iff.mp p
  have e : A * X = X * A := sub_eq_zero.mp (far_mode_shift a).2
  obtain ⟨s,t⟩ := negative_iff_block.mp b
  have f := congrArg transpose t
  rw [transpose_mul,TriangleForest.adjMatrix_transpose,s.eq,transpose_smul,s.eq] at f
  rw [Matrix.mul_sub,Matrix.sub_mul,e,f,t]

lemma field_center (h : G.IsSRGWith 99 14 1 2) (p : M ∈ squareFields G) :
    M * J = 0 := by
  obtain ⟨X,a,Y,b,_,rfl⟩ := field_iff.mp p
  rw [Matrix.sub_mul,eigen_center h (far_mode_iff.mp a).2.2.2 (by norm_num),
    eigen_center h (negative_iff_block.mp b).2 (by norm_num),sub_zero]

lemma field_close (p : M ∈ squareFields G) (f : x = y ∨ G.Adj x y) :
    (M * A) x y = -4 * M x y := by
  obtain ⟨X,a,Y,b,_,rfl⟩ := field_iff.mp p
  obtain ⟨_,d,e,t⟩ := far_mode_iff.mp a
  have v : X x y = 0 := by rcases f with rfl|u; exact d _; exact e u
  rw [Matrix.sub_mul,t,(negative_iff_block.mp b).2,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.smul_apply,smul_eq_mul,smul_eq_mul,Matrix.sub_apply,v]
  ring

lemma blank_far (p : M ∈ blankFields G x) (t : y ∈ Diagonal.across G x) :
    M x y = 0 := congrFun (LinearMap.mem_ker.mp p.2) ⟨y,t⟩

lemma blank_diag (h : G.IsSRGWith 99 14 1 2) (p : M ∈ blankFields G x) :
    M x x = 0 := by
  have a : M x x + (M * A) x x = (M * J) x x := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply,loads_ones,loads_apply,
      ← sum_insert (by simp : x ∉ G.neighborFinset x)]
    refine sum_subset (subset_univ _) ?_
    intro u _ n
    simp only [mem_insert,_root_.SimpleGraph.mem_neighborFinset,not_or] at n
    exact blank_far p (Diagonal.mem_across.mpr ⟨Ne.symm n.1,n.2⟩)
  rw [field_close p.1 (.inl rfl),field_center h p.1,Matrix.zero_apply] at a
  linarith

lemma blank_turn (h : G.IsSRGWith 99 14 1 2) (p : M ∈ blankFields G x)
    (e : G.Adj x i) (f : G.Adj x j) (g : G.Adj i j) :
    M x j = -4 * M x i := by
  rw [← field_close p.1 (.inr e),_root_.SimpleGraph.mul_adjMatrix_apply]
  symm
  refine sum_eq_single_of_mem j (by simpa using g) ?_
  intro u m n
  by_cases a : u = x
  · subst u; exact blank_diag h p
  have b : G.Adj i u := by simpa using m
  exact blank_far p (Diagonal.mem_across.mpr ⟨Ne.symm a,fun c => n (Diagonal.unique h e c b f g)⟩)

theorem blank_column (h : G.IsSRGWith 99 14 1 2) (p : M ∈ blankFields G x)
    (y : V) : M x y = 0 := by
  by_cases e : G.Adj x y
  · obtain ⟨z,f,g⟩ := Diagonal.triangle h e
    linarith [blank_turn h p e f g,blank_turn h p f e g.symm]
  by_cases n : x = y
  · subst y; exact blank_diag h p
  exact blank_far p (Diagonal.mem_across.mpr ⟨n,e⟩)

theorem blank_neighbor_sum (h : G.IsSRGWith 99 14 1 2) (p : M ∈ blankFields G x)
    (y : V) : ∑ i ∈ G.neighborFinset x, M y i = 0 := by
  rw [← _root_.SimpleGraph.mul_adjMatrix_apply,← field_commute p.1,symm_adj (field_symm p.1),
    _root_.SimpleGraph.mul_adjMatrix_apply]
  exact sum_eq_zero fun _ _ => blank_column h p _

theorem blank_corner (h : G.IsSRGWith 99 14 1 2) (p : M ∈ blankFields G x)
    (e : G.Adj x i) (f : G.Adj x j) (a : i ≠ j) (b : ¬G.Adj i j) :
    M i j = 0 := by
  obtain ⟨y,c⟩ := star_square h e f a b
  rw [← zero_projection_equal h (field_symm p.1) p.1.2 c,blank_column h p]

lemma blank_triangle (h : G.IsSRGWith 99 14 1 2) (p : M ∈ blankFields G x)
    (e : G.Adj x i) (f : G.Adj x j) (g : G.Adj i j) :
    M i i + M i j = 0 := by
  rw [← sum_pair g.ne (f := M i),← blank_neighbor_sum h p i]
  refine sum_subset ?_ ?_
  · simpa only [insert_subset_iff,singleton_subset_iff,_root_.SimpleGraph.mem_neighborFinset]
      using And.intro e f
  intro u m n
  have b : G.Adj x u := by simpa using m
  simp only [mem_insert,mem_singleton,not_or] at n
  exact blank_corner h p e b (Ne.symm n.1) fun c => n.2 (Diagonal.unique h e b c f g)

theorem blank_pair (h : G.IsSRGWith 99 14 1 2) (p : M ∈ blankFields G x)
    (e : G.Adj x i) (f : G.Adj x j) (g : G.Adj i j) :
    M i i = -M i j ∧ M i i = M j j := by
  have a := blank_triangle h p e f g
  have b := blank_triangle h p f e g.symm
  rw [(field_symm p.1).apply i j] at b
  constructor <;> linarith

end Conway99.Correspondence
