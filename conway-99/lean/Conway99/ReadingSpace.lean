module

public import Conway99.BalancedRadical
public import Conway99.ThinProjection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Matrix V V ℚ} {x y z u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G

def readingSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  signs G ⊓ LinearMap.ker (loads V)

def reading (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  edgeHalf G ∘ₗ shift G ∘ₗ shift G

def readingForce (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  signProjection G ∘ₗ shift G ∘ₗ shift G

def readingSilent (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | Opposed G X ∧ ∀ ⦃i j⦄, G.Adj i j → (X * G.adjMatrix ℚ) i j = 0}
  add_mem' := by
    rintro X Y ⟨x,a⟩ ⟨y,b⟩
    exact ⟨(signs G).add_mem x y, fun i j e => by
      rw [Matrix.add_mul,Matrix.add_apply,a e,b e,add_zero]⟩
  zero_mem' := ⟨(signs G).zero_mem, fun i j _ => by rw [Matrix.zero_mul,Matrix.zero_apply]⟩
  smul_mem' := by
    rintro c X ⟨x,a⟩
    exact ⟨(signs G).smul_mem _ x, fun i j e => by
      rw [Matrix.smul_mul,Matrix.smul_apply,a e,smul_zero]⟩

local notation "K" => readingForce G
local notation "O" => reading G

omit [DecidableEq V] in
lemma reading_center (p : X ∈ readingSpace G) : X * J = 0 := by
  ext i j
  rw [loads_ones, show loads V X = 0 from p.2, Pi.zero_apply, Matrix.zero_apply]

lemma reading_square (h : G.IsSRGWith 99 14 1 2) : squareSpace G ≤ readingSpace G := by
  intro X p
  refine ⟨p.1, LinearMap.mem_ker.mpr ?_⟩
  ext i
  rw [← loads_ones X i i, shift_centered h p.2.2, Matrix.zero_apply, Pi.zero_apply]

lemma reading_silent (h : G.IsSRGWith 99 14 1 2) : readingSilent G ≤ readingSpace G := by
  rintro X ⟨(p : Opposed G X),e⟩
  refine ⟨p, LinearMap.mem_ker.mpr ?_⟩
  ext i
  rw [← loads_ones X i i, p.balanced h e, Matrix.zero_apply, Pi.zero_apply]

lemma reading_commute (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) (c : X * J = 0) :
    commutator G (L X) = 0 := by
  have t := congrArg transpose c
  rw [transpose_mul,onesMatrix_transpose,s.eq,transpose_zero] at t
  rw [shift_commutator,commutator_difference h,c,t,sub_zero,smul_zero]

lemma reading_shift_center (h : G.IsSRGWith 99 14 1 2) (c : X * J = 0) : L X * J = 0 := by
  rw [shift_apply,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,c,
    adjMatrix_mul_ones h,Matrix.mul_smul,c]
  simp

lemma reading_project (h : G.IsSRGWith 99 14 1 2) (d : ∀ i, X i i = 0)
    (e : ∀ ⦃i j⦄, G.Adj i j → X i j = 0) (t : commutator G X = 0) :
    P X ∈ readingSilent G := by
  have p := (sign_proj h).map_mem X
  refine ⟨p, fun i j a => ?_⟩
  have u := vanishing_pair d e (boundary_close h (dart_mem a))
  rw [Matrix.mul_sub,trace_sub,bracket_pair,t,Matrix.zero_mul,trace_zero,neg_zero] at u
  have b := opposed_edge_test h p a
  rw [sign_test h (boundary_signs h _)] at b
  linarith

lemma reading_contact (h : G.IsSRGWith 99 14 1 2) (p : X ∈ readingSpace G) :
    T X ∈ readingSilent G := by
  have s : Opposed G X := p.1
  rw [contact_apply, (sign_proj h).map_id _ s]
  exact reading_project h s.shift_diag (fun _ _ => s.shift_edge h)
    (reading_commute h s.symm (reading_center p))

lemma reading_diag (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) (x : V) :
    L (L X) x x = 0 := by
  rw [shift_apply G (L X), Matrix.add_apply, Matrix.add_apply, symm_adj (shift_symm p.symm),
    _root_.SimpleGraph.mul_adjMatrix_apply, p.shift_diag,
    sum_eq_zero (fun y m => p.shift_edge h ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))]
  simp

omit [DecidableEq V] in
lemma reading_entry (s : X.IsSymm) (e : G.Adj x y) : O X x y = L (L X) x y := by
  rw [reading, LinearMap.comp_apply, LinearMap.comp_apply, half_edge _ e,
    (shift_symm (G := G) (shift_symm s)).apply x y]
  ring

lemma reading_force_silent (h : G.IsSRGWith 99 14 1 2) (p : X ∈ readingSpace G)
    (m : O X = 0) : K X ∈ readingSilent G := by
  have s : Opposed G X := p.1
  have e (i j : V) (a : G.Adj i j) : L (L X) i j = 0 := by
    rw [← reading_entry s.symm a,m,Matrix.zero_apply]
  exact reading_project h (reading_diag h s)
    (fun _ _ => e _ _) (reading_commute h (shift_symm s.symm)
      (reading_shift_center h (reading_center p)))

lemma reading_force_pair (h : G.IsSRGWith 99 14 1 2) (p : Opposed G Y) :
    (K X * Y).trace = (L X * L Y).trace := by
  rw [readingForce,LinearMap.comp_apply,LinearMap.comp_apply,sign_test h p,shift_pairing]

theorem reading_force_zero (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    K X = 0 ↔ X ∈ squareSpace G := by
  constructor
  · intro a
    have t := reading_force_pair (X := X) h p
    rw [a,Matrix.zero_mul,trace_zero] at t
    refine ⟨p,p.symm,LinearMap.mem_ker.mpr ?_⟩
    apply eq_zero_of_trace_squares
    rw [(shift_symm (G := G) p.symm).eq]
    exact t.symm
  intro a
  rw [readingForce,LinearMap.comp_apply,LinearMap.comp_apply,
    show L X = 0 from a.2.2,map_zero,map_zero]

end Conway99.Correspondence
