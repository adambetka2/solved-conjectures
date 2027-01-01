module

public import Conway99.BalancedInterval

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

def tracelessNegative (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  negativeBlock G ⊓ LinearMap.ker (traceLinearMap V ℚ ℚ)

def matchForms (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (farMode G 3 ⊔ tracelessNegative G) ⊓ LinearMap.ker (signProjection G)

def firstPart (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (1/14 : ℚ) • (shift G + (7 : ℚ) • LinearMap.id)

def liftedForms (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  matchForms G ⊓ extendedTests G

def liftedMatches (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (liftedForms G).map (firstPart G)

def ExchangeBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 →
      tests G ⊔ matchForms G = squareTests G ∧ tests G ⊓ matchForms G = ⊥ ∧
        Module.finrank ℚ (liftedMatches G) = Module.finrank ℚ (periodRadical G) ∧
        ∀ X ∈ liftedMatches G, 0 ≤ (X * exchangeDiagonals G X).trace ∧
          ((X * exchangeDiagonals G X).trace = 0 ↔ X ∈ pairedModes G)

lemma negative_block_shift (p : X ∈ negativeBlock G) : L X = (-7 : ℚ) • X := by
  obtain ⟨s,t⟩ := negative_iff_block.mp p
  have a := congrArg transpose t
  rw [transpose_mul,TriangleForest.adjMatrix_transpose,s.eq,transpose_smul,s.eq] at a
  rw [shift_apply,t,a]
  module

lemma positive_far_shift (p : X ∈ farMode G 3) : L X = (7 : ℚ) • X := by
  rw [(far_mode_shift p).1]
  norm_num

lemma match_form_iff : W ∈ matchForms G ↔
    ∃ X ∈ farMode G 3, ∃ Y ∈ tracelessNegative G, P X = P Y ∧ X - Y = W := by
  constructor
  · rintro ⟨m,z⟩
    obtain ⟨X,p,Y,q,rfl⟩ := Submodule.mem_sup.mp m
    refine ⟨X,p,-Y,(tracelessNegative G).neg_mem q,?_,by rw [sub_neg_eq_add]⟩
    have d := LinearMap.mem_ker.mp z
    rw [map_add] at d
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left d
  rintro ⟨X,p,Y,q,t,rfl⟩
  refine ⟨Submodule.sub_mem _ (Submodule.mem_sup_left p)
    (Submodule.mem_sup_right q),LinearMap.mem_ker.mpr ?_⟩
  rw [map_sub,t,sub_self]

lemma first_part_apply (p : X ∈ farMode G 3) (q : Y ∈ negativeBlock G) :
    firstPart G (X - Y) = X := by
  change (1/14 : ℚ) • (L (X - Y) + (7 : ℚ) • (X - Y)) = X
  rw [map_sub,positive_far_shift p,negative_block_shift q]
  module

lemma block_orthogonal (p : X ∈ farMode G 3) (q : Y ∈ negativeBlock G) :
    (X * Y).trace = 0 := by
  have d := shift_pairing (G := G) X Y
  rw [positive_far_shift p,negative_block_shift q,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
    trace_smul,smul_eq_mul,smul_eq_mul] at d
  linarith

lemma traceless_witness (h : G.IsSRGWith 99 14 1 2) (p : X ∈ matchingSpace G) :
    ∃ Y ∈ tracelessNegative G, P X = P Y := by
  obtain ⟨Y,y,e⟩ := Submodule.mem_comap.mp p.2
  have a : F ∈ negativeBlock G := negative_iff_block.mpr ⟨projF_transpose,projF_mul_adjMatrix h⟩
  have b : P F = 0 := by
    ext i j
    by_cases m : j ∈ Diagonal.across G i
    · obtain ⟨u,v,c⟩ := circuit_of_across h m
      rw [sign_circuit h _ c]
      simp [projF,c.1,c.1.symm,c.2.1,c.2.1.symm,c.missing h,c.rot.missing h,
        c.rot.rot.missing h,c.rot.rot.rot.missing h,onesMatrix]
    rw [sign_apply,ite_eq_right m,Matrix.zero_apply]
  refine ⟨Y - (Y.trace/44) • F,⟨Submodule.sub_mem _ y (Submodule.smul_mem _ _ a),?_⟩,?_⟩
  · change (Y - (Y.trace/44) • F).trace = 0
    rw [trace_sub,trace_smul,trace_projF h,smul_eq_mul]
    ring
  rw [map_sub,map_smul,b,smul_zero,sub_zero,e]

theorem match_form_image (h : G.IsSRGWith 99 14 1 2) :
    (matchForms G).map (firstPart G) = matchingSpace G := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨W,w,rfl⟩
    obtain ⟨X,p,Y,q,d,rfl⟩ := match_form_iff.mp w
    rw [first_part_apply p q.1]
    exact ⟨p,Submodule.mem_comap.mpr ⟨_,q.1,d.symm⟩⟩
  intro X p
  obtain ⟨Y,q,d⟩ := traceless_witness h p
  exact ⟨X-Y,match_form_iff.mpr ⟨_,p.1,_,q,d,rfl⟩, first_part_apply p.1 q.1⟩

theorem match_form_kernel :
    matchForms G ⊓ LinearMap.ker (firstPart G) = negativeTests G := by
  refine le_antisymm ?_ ?_
  · rintro W ⟨w,z⟩
    obtain ⟨X,p,Y,q,d,rfl⟩ := match_form_iff.mp w
    have e := LinearMap.mem_ker.mp z
    rw [first_part_apply p q.1] at e
    rw [e,zero_sub]
    rw [e,map_zero] at d
    exact (negativeTests G).neg_mem ⟨⟨q.1,LinearMap.mem_ker.mpr d.symm⟩,q.2⟩
  intro W q
  refine ⟨⟨Submodule.mem_sup_right ⟨q.1.1,q.2⟩,q.1.2⟩,LinearMap.mem_ker.mpr ?_⟩
  change (1/14 : ℚ) • (L W + (7 : ℚ) • W) = 0
  rw [negative_shift q.1,neg_smul,neg_add_cancel,smul_zero]

theorem match_form_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (matchForms G) = Module.finrank ℚ (periodSpace G) := by
  have a := restrict_rank (matchForms G) (firstPart G)
  rw [match_form_image h,match_form_kernel] at a
  rw [matching_periods h]
  omega

end Conway99.Correspondence
