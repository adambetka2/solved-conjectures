module

public import Conway99.ResidueRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "E₇" => residuePlus G
local notation "F₇" => residueMinus G
local notation "P₇" => residueForms (residuePlus G) (residueMinus G)
local notation "T₇" => residueKernel G

variable {X : Matrix V V 𝔽} {x y u v : V}

open CornerForms

structure ResidueLaw (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (X : Matrix V V 𝔽) : Prop where
  symm : X.IsSymm
  opposed : ∀ ⦃x u y v⦄, circuit G x u y v → X x y + X u v = 0
  identity : ∀ i j, (∑ k ∈ G.neighborFinset i, X j k) +
    (∑ k ∈ G.neighborFinset j, X i k) + X i j = 0

omit [DecidableEq V] in
lemma residue_column (p : X ∈ P₇) (j : V) :
    G.adjMatrix 𝔽 *ᵥ (fun i => X i j) = (3 : 𝔽) • (fun i => X i j) := by
  obtain ⟨Y,a,rfl⟩ := p
  obtain ⟨b,c⟩ := residue_columns a j
  change G.adjMatrix 𝔽 *ᵥ ((fun i => Y i j) + fun i => Y j i) =
    (3 : 𝔽) • ((fun i => Y i j) + fun i => Y j i)
  rw [Matrix.mulVec_add,residue_plus_three b,residue_minus_three c,smul_add]

omit [DecidableEq V] in
lemma residue_row (p : X ∈ P₇) (i j : V) :
    (∑ k ∈ G.neighborFinset i, X j k) = 3 * X i j := by
  have t := congrFun (residue_column p j) i
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at t
  rw [← t]
  exact sum_congr rfl fun k _ => (residue_is_symm p).apply k j

lemma residue_law (h : G.IsSRGWith 99 14 1 2) (p : X ∈ T₇) : ResidueLaw G X := by
  have s := residue_is_symm p.1
  refine ⟨s,fun {_ _ _ _} q => residue_opposed h p q,?_⟩
  intro i j
  rw [residue_row p.1 i j,residue_row p.1 j i,s.apply i j]
  have z : (7 : 𝔽) = 0 := by decide
  linear_combination X i j * z

variable {z : V}

lemma residue_exterior (X : Matrix V V 𝔽) (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (∑ i ∈ exterior G x y z, X y i) + X y z + X y y =
      ∑ i ∈ G.neighborFinset x, X y i := by
  have m : y ∈ G.neighborFinset x := by simpa using e
  have n : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm, by simpa using a⟩
  rw [exterior,sum_erase_add _ (X y) n,sum_erase_add _ (X y) m]

lemma ResidueLaw.edge (p : ResidueLaw G X) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    X x x + X y y + (X x y + X y z + X z x) = 0 := by
  let d : G.Dart := ⟨(x,y),e⟩
  have m : (∑ w ∈ (parallel G).neighborFinset d, X y w.fst) +
      (∑ w ∈ (parallel G).neighborFinset d, X x w.snd) = 0 := by
    rw [← sum_add_distrib]
    refine sum_eq_zero fun w k => ?_
    have q : circuit G x y w.snd w.fst :=
      square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k)
    rw [add_comm]
    exact p.opposed q
  rw [parallel_sum (a := d) h a b,parallel_sum_snd (a := d) h a b] at m
  have l := p.identity x y
  rw [← residue_exterior X e a b,← residue_exterior X e.symm b a,p.symm.apply z x] at l
  change (∑ i ∈ exterior G x y z, X y i) + (∑ i ∈ exterior G y x z, X x i) = 0 at m
  linear_combination l - m

lemma ResidueLaw.adjacent (p : ResidueLaw G X) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) : X x x = X y y := by
  obtain ⟨z,a,b⟩ := Diagonal.triangle h e
  linear_combination p.edge h a.symm b.symm e - p.edge h b e.symm a.symm

lemma ResidueLaw.constant (p : ResidueLaw G X) (h : G.IsSRGWith 99 14 1 2)
    (x y : V) : X x x = X y y := by
  by_cases d : x = y
  · rw [d]
  by_cases e : G.Adj x y
  · exact p.adjacent h e
  obtain ⟨a,b,c⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨d,e⟩)
  exact (p.adjacent h c.2.2.1).trans (p.adjacent h c.2.2.2.1)

omit [DecidableEq V] in
lemma residue_dart_sum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V 𝔽) :
    (∑ b : G.Dart, X b.fst b.snd) = ∑ x, ∑ y ∈ G.neighborFinset x, X x y := by
  let e : (Σ i, G.neighborSet i) ≃ G.Dart :=
    { toFun := fun s => ⟨(s.fst,s.snd),s.snd.property⟩
      invFun := fun t => ⟨t.fst,t.snd,t.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e (fun b => X b.fst b.snd),Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  exact (Finset.sum_subtype (p := fun j => j ∈ G.neighborSet i)
    (G.neighborFinset i) (fun j => by simp) (X i)).symm

lemma ResidueLaw.diagonal (p : ResidueLaw G X) (h : G.IsSRGWith 99 14 1 2)
    (x : V) : X x x = 0 := by
  let w : G.Dart → 𝔽 := fun a => X a.fst a.snd
  have c (a : G.Dart) : X x x + X x x + (w a + w (turn h a) + w (turn h (turn h a))) = 0 := by
    have d := mate_adj h a.adj
    have t := p.edge h a.adj d.1 d.2
    rw [p.constant h a.fst x,p.constant h a.snd x] at t
    have s : w (turn h (turn h a)) = X (mate h a.fst a.snd) a.fst :=
      congrArg (fun r : V × V => X r.1 r.2) (turn_twice h a)
    rw [s]
    exact t
  have t : ∑ a, w (turn h a) = ∑ a, w a := Equiv.sum_comp (rotation h) w
  have u : ∑ a, w (turn h (turn h a)) = ∑ a, w a :=
    (Equiv.sum_comp (rotation h) (fun b => w (turn h b))).trans t
  have q := sum_eq_zero (s := univ) (fun a _ => c a)
  rw [sum_add_distrib,sum_const,card_univ,dart_count h,sum_add_distrib,sum_add_distrib,t,u,
    nsmul_eq_mul] at q
  have r : 2 * (∑ a, w a) + 99 * X x x = 0 := by
    dsimp [w]
    rw [residue_dart_sum,← show (Fintype.card V : 𝔽) = 99 by rw [h.card]; norm_num,
      ← nsmul_eq_mul,← card_univ,← sum_const, mul_sum,← sum_add_distrib]
    exact sum_eq_zero fun y _ => by
      rw [two_mul,← p.constant h y x]
      exact p.identity y y
  have s : ((1386 : ℕ) : 𝔽) = 0 := by decide
  have j : (99 : 𝔽) = 1 := by decide
  rw [s,zero_mul,zero_add] at q
  rw [j,one_mul] at r
  have m : (3 : 𝔽) * (∑ a, w a) = 0 := by linear_combination q
  rw [(mul_eq_zero.mp m).resolve_left (by decide),mul_zero,zero_add] at r
  exact r

theorem ResidueLaw.thin (p : ResidueLaw G X) (h : G.IsSRGWith 99 14 1 2) :
    (∀ i, X i i = 0) ∧ (∀ i, (∑ j ∈ G.neighborFinset i, X i j) = 0) ∧
    ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → G.Adj j k → X i j + X j k + X k i = 0 := by
  refine ⟨p.diagonal h,?_,?_⟩
  · intro i
    have b := p.identity i i
    rw [p.diagonal h,add_zero,← two_mul] at b
    exact (mul_eq_zero.mp b).resolve_left (by decide)
  intro i j k e a b
  simpa only [p.diagonal h,zero_add] using p.edge h e a b

end Conway99.Correspondence
