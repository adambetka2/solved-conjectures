module

public import Conway99.ResidueCommutator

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

local notation "S₇" => PrismRank.seidel G
local notation "A₇" => G.adjMatrix 𝔽
local notation "H₇" => residueMerged G
local notation "U₇" => residueOverlap G

variable {w : ↥(residueSites G) → 𝔽}

local notation "Y₇" => residueMatrix G w
local notation "C₇" => residueCompatible G
local notation "B₇" => residueObstruction G

structure ResidueEqual (G : _root_.SimpleGraph V) (X : Matrix V V 𝔽) : Prop where
  symm : X.IsSymm
  diag : ∀ i, X i i = 0
  edge : ∀ ⦃i j⦄, G.Adj i j → X i j = 0
  square : ∀ ⦃i a j b⦄, circuit G i a j b → X i j = X a b

lemma residue_equal (h : G.IsSRGWith 99 14 1 2) (w : ↥(residueSites G) → 𝔽) :
    ResidueEqual G (residueMatrix G w) := by
  have eq {p : V × V} (m : p ∈ separated G) :
      residueMatrix G w p.1 p.2 = w ⟨corners G p,mem_image_of_mem _ m⟩ := dite_eq_left m
  have zero {p : V × V} (m : p ∉ separated G) : residueMatrix G w p.1 p.2 = 0 := dite_eq_right m
  have same {p r : V × V} (m : p ∈ separated G) (n : r ∈ separated G)
      (e : corners G p = corners G r) : residueMatrix G w p.1 p.2 = residueMatrix G w r.1 r.2 := by
    rw [eq m,eq n]
    exact congrArg w (Subtype.ext e)
  have mem {x u y v : V} (q : circuit G x u y v) : (x,y) ∈ separated G :=
    mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr ⟨q.1,q.missing h⟩⟩
  refine ⟨?_,fun i => ?_,fun {i j} e => ?_,fun {i a j b} q => ?_⟩
  · ext y x
    by_cases m : (x,y) ∈ separated G
    · obtain ⟨u,v,q⟩ := corner_circuit h m
      refine same m (mem q.rot.rot) ?_
      rw [corners_circuit h q,corners_circuit h q.rot.rot]
      ext i
      simp only [mem_insert,mem_singleton]
      tauto
    have n : (y,x) ∉ separated G := fun n => m (by
      obtain ⟨u,v,q⟩ := corner_circuit h n
      exact mem q.rot.rot)
    exact (zero m).trans (zero n).symm
  · exact zero (p := (i,i)) fun m => (Diagonal.mem_across.mp (mem_filter.mp m).2).1 rfl
  · exact zero (p := (i,j)) fun m => (Diagonal.mem_across.mp (mem_filter.mp m).2).2 e
  · refine same (mem q) (mem q.rot) ?_
    rw [corners_circuit h q,corners_circuit h q.rot]
    ext k
    simp only [mem_insert,mem_singleton]
    tauto

omit [Fintype V] [DecidableEq V] in
lemma residue_adj_transpose (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix 𝔽)ᵀ = G.adjMatrix 𝔽 := by
  ext i j
  simp [_root_.SimpleGraph.adjMatrix_apply,G.adj_comm]

lemma ResidueEqual.adjacent (p : ResidueEqual G X) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) : (A₇ * X) x y = (X * A₇) x y := by
  obtain ⟨z,a,b⟩ := Diagonal.triangle h e
  let d : G.Dart := ⟨(x,y),e⟩
  have m : (∑ u ∈ (parallel G).neighborFinset d, X y u.fst) =
      ∑ u ∈ (parallel G).neighborFinset d, X x u.snd := by
    refine sum_congr rfl fun u k => ?_
    have q : circuit G x y u.snd u.fst :=
      square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k)
    exact (p.square q).symm
  rw [parallel_sum (a := d) h a b,parallel_sum_snd (a := d) h a b] at m
  rw [_root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply]
  have s : ∑ i ∈ G.neighborFinset x, X i y = ∑ i ∈ G.neighborFinset x, X y i :=
    sum_congr rfl fun i _ => p.symm.apply y i
  rw [s,← residue_exterior X e a b,← residue_exterior X e.symm b a,p.edge b,p.edge a,p.diag,p.diag]
  exact congrArg (fun z => z + 0 + 0) m

omit [DecidableEq V] in
lemma ResidueEqual.first_zero (p : ResidueEqual G X) (i : V) :
    (X * A₇) i i = 0 := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply]
  exact sum_eq_zero fun j m => p.edge ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)

lemma ResidueEqual.neighbor_pair (p : ResidueEqual G X) (h : G.IsSRGWith 99 14 1 2)
    (i : V) : (A₇ * X * A₇) i i = 2 * ∑ j, X i j := by
  have e : (A₇ * X * A₇) i i = (X * A₇ * A₇) i i := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply,_root_.SimpleGraph.mul_adjMatrix_apply]
    exact sum_congr rfl fun j m => p.adjacent h ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
  rw [e,Matrix.mul_assoc,residue_adj_square h,Matrix.mul_sub,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_apply,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply,p.diag,p.first_zero]
  simp [Matrix.mul_apply]

theorem residue_obstruction_support (h : G.IsSRGWith 99 14 1 2) (p : X ∈ B₇) :
    Xᵀ = -X ∧ (∀ i, X i i = 0) ∧ ∀ ⦃i j⦄, G.Adj i j → X i j = 0 := by
  obtain ⟨z,_,rfl⟩ := p
  have a := residue_equal h z
  change (A₇ * (residueMatrix G z) - (residueMatrix G z) * A₇)ᵀ = -(A₇ * (residueMatrix G z) - (residueMatrix G z) * A₇) ∧ _
  have s : (A₇ * (residueMatrix G z) - (residueMatrix G z) * A₇)ᵀ = -(A₇ * (residueMatrix G z) - (residueMatrix G z) * A₇) := by
    rw [transpose_sub,transpose_mul,transpose_mul,a.symm.eq,residue_adj_transpose,neg_sub]
  refine ⟨s,fun i => ?_,fun {i j} e => sub_eq_zero.mpr (a.adjacent h e)⟩
  have d := congrArg (fun M => M i i) s
  change residueCommutator G z i i = -residueCommutator G z i i at d
  exact (mul_eq_zero.mp (show (2 : 𝔽) * residueCommutator G z i i = 0 by
    rw [two_mul,← sub_neg_eq_add,← d,sub_self])).resolve_left (by decide)

end Conway99.Correspondence
