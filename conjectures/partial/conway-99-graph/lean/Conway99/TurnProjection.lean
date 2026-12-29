module

public import Conway99.RankEnergy

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

def margin (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) := commutator G - boundary G

def turns (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  skewEdges G ⊓ LinearMap.ker (margin G)

lemma margin_apply (W : Matrix V V ℚ) :
    margin G W = commutator G W - boundary G W := rfl

lemma margin_edge (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    margin G W x y = W z y - W x z := by
  rw [margin_apply, Matrix.sub_apply, (boundary_signs h W).edge e, sub_zero, commutator_apply,
    Matrix.sub_apply, skew_adj p, skew_triangle h p e.symm b a, skew_triangle h p e a b,
    skew_apply p y z]

lemma margin_rows (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G)
    (z : ∀ i, ∑ j ∈ G.neighborFinset i, margin G W i j = 0) : W * onesMatrix V = 0 := by
  ext i j
  have t := commutator_adj_diag h p i
  have u : (commutator G W * G.adjMatrix ℚ) i i = 0 := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply, ← z i]
    exact sum_congr rfl fun a r => by
      rw [margin_apply, Matrix.sub_apply, (boundary_signs h W).edge (by simpa using r : G.Adj i a),
        sub_zero]
  change (W * onesMatrix V) i i = 0
  linarith

lemma turns_mem (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G)
    (t : ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → G.Adj j k → W i j = W j k) : W ∈ turns G := by
  have f (i j : V) (e : G.Adj i j) : margin G W i j = 0 := by
    obtain ⟨k,a,b⟩ := Diagonal.triangle h e
    rw [margin_edge h p e a b, t a e b.symm, sub_self]
  have z := margin_rows h p (fun i => sum_eq_zero fun j r => f i j (by simpa using r))
  refine ⟨p, LinearMap.mem_ker.mpr ?_⟩
  ext i j
  by_cases e : G.Adj i j
  · exact f i j e
  by_cases d : i = j
  · subst j
    rw [margin_apply, Matrix.sub_apply, (boundary_signs h W).diag, commutator_diag p, z]
    simp
  exact (boundary_close h p).2 d e

def turnProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (1/3 : ℚ) • ((2 : ℚ) • skewProjection G -
    (skewProjection G).comp ((shift G).comp (skewProjection G)))

omit [DecidableEq V] in
lemma turn_skew (X : Matrix V V ℚ) : turnProjection G X ∈ skewEdges G :=
  (skewEdges G).smul_mem _ ((skewEdges G).sub_mem ((skewEdges G).smul_mem _ (skew_proj.map_mem X))
    (skew_proj.map_mem _))

lemma turn_apply (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    turnProjection G X x y =
      (skewProjection G X x y + skewProjection G X y z + skewProjection G X z x) / 3 := by
  have p := (skew_proj (G := G)).map_mem X
  have f (M : Matrix V V ℚ) : skewProjection G M x y = (M x y - M y x) / 2 := ite_eq_left e
  rw [turnProjection, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    f (shift G _), shift_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply, skew_adj p, skew_adj p, skew_triangle h p e.symm b a, skew_triangle h p e a b,
    skew_apply p x y, skew_apply p x z, smul_eq_mul, smul_eq_mul]
  ring

lemma turn_proj (h : G.IsSRGWith 99 14 1 2) : LinearMap.IsProj (turns G) (turnProjection G) := by
  constructor
  · intro X
    apply turns_mem h (turn_skew X)
    intro i j k e a b
    rw [turn_apply h X e a b, turn_apply h X b e.symm a.symm]
    ring
  intro W q
  have p : W ∈ skewEdges G := q.1
  have s : Opposed G (commutator G W) := by
    rw [show commutator G W = boundary G W from sub_eq_zero.mp q.2]
    exact boundary_signs h W
  ext i j
  by_cases e : G.Adj i j
  · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
    rw [turn_apply h W e a b, skew_proj.map_id _ p, ← same_turn h p s b e.symm a.symm,
      ← same_turn h p s e a b]
    ring
  rw [(turn_skew W).2 e,p.2 e]

theorem turns_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (turns G) = 231 := by
  apply rank_projector (turn_proj h)
  have f (i j : V) : turnProjection G (Matrix.single i j 1) i j =
      (if G.Adj i j then 1 else 0) / 6 := by
    by_cases e : G.Adj i j
    · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
      rw [turn_apply h _ e a b]
      simp [skewProjection, Matrix.single_apply,e,b,a.symm,e.ne,a.ne,b.ne]
      norm_num
    rw [(turn_skew _).2 e, ite_eq_right e, zero_div]
  have s (i : V) : (∑ j, turnProjection G (Matrix.single i j 1) i j) = 14/6 := by
    simp only [f, ← sum_div, sum_boole, ← _root_.SimpleGraph.neighborFinset_eq_filter,
      _root_.SimpleGraph.card_neighborFinset_eq_degree]
    rw [h.regular]
    norm_num
  rw [sum_congr rfl fun x _ => s x, sum_const, card_univ, h.card, nsmul_eq_mul]
  norm_num

end Conway99.Correspondence
