module

public import Conway99.ReadingSteps
public import Conway99.QuietPeriods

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

local notation "K" => readingForce G
local notation "O" => reading G
local notation "D" => readingSpace G
local notation "M" => squareSpace G
local notation "H" => readingSilent G

local notation "R" => readingLayer G
local notation "Hn" => hiddenLayer G

lemma reading_potentials (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.ker ((loads V).comp (potential G)) ≤ Submodule.span ℚ {onesVec V} := by
  intro f p
  have t : loads V (potential G f) = 0 := p
  have a := potential_signs h f
  have c := potential_pair h a f
  rw [t,dotProduct_zero,mul_zero] at c
  have e : potential G f = 0 := by
    apply eq_zero_of_trace_squares
    rw [a.symm.eq]
    exact c
  apply contact_potential_kernel h
  rw [LinearMap.mem_ker,LinearMap.comp_apply,e,map_zero]

theorem reading_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ D = 1981 := by
  let v : (V → ℚ) →ₗ[ℚ] ℚ := ∑ i, LinearMap.proj i
  have a : (signs G).map (loads V) ≤ LinearMap.ker v := by
    rintro _ ⟨X,(p : Opposed G X),rfl⟩
    rw [LinearMap.mem_ker]
    have w := p.total h
    simpa only [v,LinearMap.sum_apply,LinearMap.proj_apply,trace,diag_apply,loads_ones] using w
  have b : v ≠ 0 := by
    intro e
    have t := LinearMap.congr_fun e (onesVec V)
    simp [v,LinearMap.sum_apply,onesVec,h.card] at t
  have c := v.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,h.card] at c
  have d := Submodule.finrank_lt_finrank_of_lt
    (bot_lt_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp b))
  rw [finrank_bot] at d
  have f := Submodule.finrank_mono (reading_potentials h)
  rw [finrank_span_singleton (unit_direction h)] at f
  have r := ((loads V).comp (potential G)).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,h.card] at r
  have y : LinearMap.range ((loads V).comp (potential G)) ≤ (signs G).map (loads V) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨_,potential_signs h u,rfl⟩
  have q := Submodule.finrank_mono y
  have p := Submodule.finrank_mono a
  have k := restrict_rank (signs G) (loads V)
  rw [signs_dimension h] at k
  unfold readingSpace
  omega

lemma reading_third (h : G.IsSRGWith 99 14 1 2) (p : X ∈ D) :
    L (L (L X)) = (49 : ℚ) • L X := by
  have s : Opposed G X := p.1
  rw [shift_square_center h (shift_symm s.symm) (reading_shift_center h (reading_center p)),
    reading_commute h s.symm (reading_center p),map_zero,sub_zero]

lemma reading_load (h : G.IsSRGWith 99 14 1 2) (p : X ∈ D) (i : V) :
    loads V (O X) i = 0 := by
  have s : Opposed G X := p.1
  have a : loads V (O X) i = (L (L X) * A) i i := by
    rw [loads_apply,_root_.SimpleGraph.mul_adjMatrix_apply]
    symm
    refine Eq.trans ?_ (sum_subset (subset_univ (G.neighborFinset i)) ?_)
    · refine sum_congr rfl fun j m => ?_
      exact (reading_entry s.symm (by simpa using m)).symm
    intro j _ n
    exact half_off _ (show ¬ G.Adj i j by simpa using n)
  have t := congrArg (fun W => W i i) (reading_third h p)
  rw [shift_apply G (L (L X)),Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,
    s.shift_diag,smul_zero,reading_diag h s,symm_adj (shift_symm (shift_symm s.symm))] at t
  linarith

theorem reading_range (h : G.IsSRGWith 99 14 1 2) :
    (readingSpace G).map O ≤ balancedEdges G := by
  rintro _ ⟨X,p,rfl⟩
  refine ⟨⟨half_close _,LinearMap.mem_ker.mpr (funext (reading_load h p))⟩,
    LinearMap.mem_ker.mpr ?_⟩
  ext i
  exact half_diag _ i

theorem reading_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ((readingSpace G).map O) ≤ 594 := by
  simpa only [balanced_edges_rank h] using Submodule.finrank_mono (reading_range h)

theorem reading_first (h : G.IsSRGWith 99 14 1 2) :
    R 1 = D ⊓ LinearMap.ker O := by
  ext X
  rw [reading_step]
  exact ⟨fun p => p.1,fun p => ⟨p,reading_silent h (reading_contact h p.1),
    reading_silent h (reading_force_silent h p.1 p.2)⟩⟩

theorem reading_first_rank (h : G.IsSRGWith 99 14 1 2) :
    1387 ≤ finrank ℚ (R 1) := by
  have t := restrict_rank D O
  rw [← reading_first h,reading_dimension h] at t
  have v := reading_rank h
  omega

end Conway99.Correspondence
