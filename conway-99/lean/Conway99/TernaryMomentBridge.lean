module

public import Conway99.TernarySquares
public import Conway99.ComplementMoment

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "A" => G.adjMatrix (ZMod 3)
local notation "H" => Ternary.incidence G
local notation "J" => Matrix.of (fun _ _ : V => (1 : ZMod 3))

def ternaryDiagonal (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ZMod 3) :
    Matrix V V (ZMod 3) :=
  Matrix.of fun i j => if i = j ∨ G.Adj i j then 0 else ternarySquare G f i j

theorem ternary_diagonal_value (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3)
    {i j u v : V} (q : circuit G i u j v) :
    ternaryDiagonal G f i j = f i + f j - (f u + f v) ∧
    ternaryDiagonal G f i j = -ternaryDiagonal G f u v := by
  simpa only [ternaryDiagonal, of_apply, ite_eq_right (not_or.mpr ⟨q.1,q.missing h⟩),
    ite_eq_right (not_or.mpr ⟨q.rot.1,q.rot.missing h⟩)] using ternary_square_value h f q

theorem ternary_point_load (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3) :
    Hᵀ *ᵥ H *ᵥ f = f + A *ᵥ f := by
  rw [mulVec_mulVec, Ternary.point_gram h, add_mulVec, one_mulVec]

private lemma face_value (L : Face G) (f : V → ZMod 3) :
    (H *ᵥ f) L = ∑ i ∈ L.val, f i := by
  simp only [Matrix.mulVec, dotProduct, Ternary.incidence, of_apply, ite_mul, one_mul, zero_mul,
    ← sum_filter, filter_mem_eq_inter, univ_inter]

private lemma diagonal_face (b : Face G → ZMod 3) (i : V) :
    (Hᵀ * diagonal b * H) i i = (Hᵀ *ᵥ b) i := by
  rw [Matrix.mul_apply, Matrix.mulVec_apply, dotProduct]
  refine sum_congr rfl fun L _ => ?_
  by_cases a : i ∈ L.val <;>
    simp only [Matrix.mul_diagonal, transpose_apply, Ternary.incidence, of_apply, row_apply, a,
      ↓reduceIte, mul_one, zero_mul, mul_zero]

private lemma edge_face (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3) {i j u : V}
    (a : G.Adj i j) (b : G.Adj i u) (c : G.Adj j u) :
    (Hᵀ * diagonal (H *ᵥ f) * H) i j = f i + f j + f u := by
  let L : Face G := ⟨{i,j,u},_root_.SimpleGraph.mem_cliqueFinset_iff.mpr
    (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨a,b,c⟩)⟩
  rw [Matrix.mul_apply, sum_eq_single_of_mem L (mem_univ _) ?_]
  · rw [Matrix.mul_diagonal, transpose_apply, face_value]
    simp [Ternary.incidence,L,a.ne,b.ne,c.ne,add_assoc]
  intro T _ e
  rw [Matrix.mul_diagonal, transpose_apply]
  by_cases s : i ∈ T.val
  · have t : j ∉ T.val := by
      intro t
      obtain ⟨z,r,v,k⟩ := Diagonal.line_triple (triangle_face T) s t a.ne
      exact e (Subtype.ext (by rw [k,Diagonal.unique h a r v b c]))
    simp [Ternary.incidence,t]
  simp [Ternary.incidence,s]

theorem ternary_diagonal_decomposition (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3) :
    ternaryDiagonal G f = ternarySquare G f + Hᵀ * diagonal (H *ᵥ f) * H := by
  ext i j
  rw [ternaryDiagonal, of_apply, Matrix.add_apply]
  by_cases a : i = j
  · subst j
    rw [ite_eq_left (.inl rfl), diagonal_face, ternary_point_load h, ternary_square_at,
      ite_eq_right (G.loopless.irrefl _), Diagonal.common, inter_self, Pi.add_apply,
      _root_.SimpleGraph.adjMatrix_mulVec_apply]
    have t : (3 : ZMod 3) = 0 := by decide
    linear_combination -(f i) * t
  by_cases b : G.Adj i j
  · obtain ⟨u,c,d⟩ := Diagonal.triangle h b
    rw [ite_eq_left (.inr b), edge_face h f b c d, ternary_square_edge h f b c d, neg_add_cancel]
  rw [ite_eq_right (not_or.mpr ⟨a,b⟩), Matrix.mul_apply]
  symm
  apply add_eq_left.mpr
  refine sum_eq_zero fun L _ => ?_
  rw [Matrix.mul_diagonal, transpose_apply]
  by_cases s : i ∈ L.val
  · have t : j ∉ L.val := fun t => b ((triangle_face L).isClique s t a)
    simp [Ternary.incidence,t]
  simp [Ternary.incidence,s]

theorem ternary_square_defect (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3) :
    let l := Hᵀ *ᵥ H *ᵥ f
    A * ternarySquare G f + ternarySquare G f * A + ternarySquare G f =
      -Matrix.of (fun i j => l i + l j) := by
  let N := Matrix.of fun i j => f i + f j
  let C := J * diagonal f * A + A * (diagonal f * J)
  have sq : A * A = (2 : ZMod 3) • J - A := by
    rw [face_adj_square h, show ((14 : ℕ) : ZMod 3) = 2 by decide, sub_self, zero_smul, zero_add]
  have node : A * N + N * A + N = C + (3 : ZMod 3) • N := by
    ext x y
    simp only [N, C, Matrix.add_apply, _root_.SimpleGraph.adjMatrix_mul_apply,
      _root_.SimpleGraph.mul_adjMatrix_apply, Matrix.of_apply, sum_add_distrib, sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree, h.regular x, h.regular y, nsmul_eq_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, one_mul, mul_one,
      show ((14 : ℕ) : ZMod 3) = 2 by decide]
    ring
  have diag : J * diagonal f + diagonal f * J = N := by
    ext x y
    simp [N,add_comm]
  have sandwich : A * (A * diagonal f * A) + A * diagonal f * A * A + A * diagonal f * A =
      (2 : ZMod 3) • C - A * diagonal f * A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (A * diagonal f) A A, sq]
    simp only [C, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    module
  have shift : A * faceShift G f + faceShift G f * A + faceShift G f =
      (2 : ZMod 3) • N + (2 : ZMod 3) • (A * diagonal f * A) := by
    rw [faceShift, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc A A, Matrix.mul_assoc _ A A,
      sq, ← diag]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    module
  have mark : Matrix.of (fun i j => (Hᵀ *ᵥ H *ᵥ f) i + (Hᵀ *ᵥ H *ᵥ f) j) = C + N := by
    ext x y
    simp [C,N,ternary_point_load h,_root_.SimpleGraph.adjMatrix_mulVec_apply,
      _root_.SimpleGraph.mul_adjMatrix_apply,_root_.SimpleGraph.adjMatrix_mul_apply]
    abel
  dsimp only
  rw [mark]
  calc
    _ = -(C + N) + (3 : ZMod 3) • ((2 : ZMod 3) • N + A * diagonal f * A) := by
      change A * (N - A * diagonal f * A + faceShift G f) +
        (N - A * diagonal f * A + faceShift G f) * A + (N - A * diagonal f * A + faceShift G f) = _
      rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]
      linear_combination (norm := module) node - sandwich + shift
    _ = _ := by rw [show (3 : ZMod 3) = 0 by decide, zero_smul, add_zero]

local notation "W" => Matrix.map (ComplementMoment.weight G) (Int.castRingHom (ZMod 3))
local notation "C" => Matrix.map (PairMoment.triangleSquare G) (Int.castRingHom (ZMod 3))

private lemma incidence_mark (L : Face G) (x : V) :
    (mark L.val x : ZMod 3) = H L x := by
  simp [mark,Ternary.incidence]

private lemma weight_shift (h : G.IsSRGWith 99 14 1 2) (L : Face G) (i j : V) :
    W (i,j) L = H L i + H L j -
      ((A * Hᵀ) i L * H L j + H L i * (H * A) L j + H L i * H L j) := by
  simp only [ComplementMoment.weight, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom,
    window_indicator h, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_sum, Int.cast_one,
    incidence_mark, _root_.SimpleGraph.adjMatrix_mul_apply, _root_.SimpleGraph.mul_adjMatrix_apply,
    transpose_apply]
  have z : (3 : ZMod 3) = 0 := by decide
  linear_combination (H L i * H L j) * z

theorem ternary_face_defect (h : G.IsSRGWith 99 14 1 2) (b : Face G → ZMod 3) (i j : V) :
    let Z := Hᵀ * diagonal b * H
    (A * Z + Z * A + Z) i j = (Hᵀ *ᵥ b) i + (Hᵀ *ᵥ b) j - (W *ᵥ b) (i,j) := by
  dsimp only
  rw [Matrix.add_apply, Matrix.add_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc (Hᵀ * diagonal b) H A, Matrix.mul_apply, Matrix.mul_apply (M := Hᵀ * diagonal b),
    Matrix.mul_apply (M := Hᵀ * diagonal b)]
  simp only [Matrix.mulVec_apply, dotProduct, row_apply, Matrix.mul_diagonal, transpose_apply,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun L _ => ?_
  rw [weight_shift h]
  ring

theorem ternary_complement_bridge (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3) (i j : V) :
    let X := ternaryDiagonal G f
    (A * X + X * A + X) i j = -(W *ᵥ H *ᵥ f) (i,j) := by
  dsimp only
  rw [ternary_diagonal_decomposition h, Matrix.mul_add, Matrix.add_mul, add_add_add_comm (A * ternarySquare G f),
    add_add_add_comm, ternary_square_defect h, Matrix.add_apply, ternary_face_defect h,
    Matrix.neg_apply, of_apply]
  abel

theorem ternary_moment_bridge (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3) (i j : V) :
    let b := H *ᵥ f
    let l := Hᵀ *ᵥ b
    let X := ternaryDiagonal G f
    (A * X + X * A + X) i j =
      if i = j ∨ G.Adj i j then 0 else (C *ᵥ b) (i,j) - (l i + l j) := by
  dsimp only
  rw [ternary_complement_bridge h]
  split
  · next e =>
    have t (L : Face G) : W (i,j) L = 0 := by
      simp only [Matrix.map_apply, ComplementMoment.complement_weight, ite_eq_left e, map_zero]
    rw [Matrix.mulVec_apply, dotProduct]
    simp only [Matrix.row_apply, t, zero_mul, sum_const_zero, neg_zero]
  · next e =>
    have t (L : Face G) : W (i,j) L = H L i + H L j - C (i,j) L := by
      simp only [Matrix.map_apply, ComplementMoment.complement_weight, ite_eq_right e,
        Int.coe_castRingHom, Int.cast_sub, Int.cast_add, incidence_mark]
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, transpose_apply, t,
      sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, neg_sub]

theorem ternary_diagonal_rows (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3) :
    ternaryDiagonal G f *ᵥ (1 : V → ZMod 3) = Ternary.plane G *ᵥ f - f := by
  have a : A *ᵥ (1 : V → ZMod 3) = (2 : ZMod 3) • (1 : V → ZMod 3) := by
    funext x
    simp [_root_.SimpleGraph.adjMatrix_mulVec_apply, h.regular x]
    decide
  have z : H *ᵥ (1 : V → ZMod 3) = 0 := LinearMap.mem_ker.mp (Ternary.one_label G)
  have n : (Matrix.of fun i j => f i + f j) *ᵥ (1 : V → ZMod 3) = J *ᵥ f := by
    funext x
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one, one_mul,
      sum_add_distrib, sum_const, card_univ, h.card, nsmul_eq_mul,
      show ((99 : ℕ) : ZMod 3) = 0 by decide, zero_mul, zero_add]
  have d : diagonal f *ᵥ (1 : V → ZMod 3) = f := by
    ext x
    simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]
  rw [ternary_diagonal_decomposition h, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, z,
    Matrix.mulVec_zero, add_zero]
  simp only [ternarySquare, faceShift, Ternary.plane, Matrix.add_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, a, n, Matrix.mulVec_smul, d]
  apply sub_eq_zero.mp
  calc
    _ = (3 : ZMod 3) • f := by module
    _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide,zero_smul]

private lemma mixed_ones (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V (ZMod 3))
    (k : A * X + X * A + X = 0) : X * J = 0 := by
  have l : A * J = (2 : ZMod 3) • J := by
    ext x y
    simp [_root_.SimpleGraph.adjMatrix_mul_apply, h.regular x]
    decide
  have j := face_sum_law h X
  rw [k, Matrix.mul_zero, Matrix.zero_mul, sub_zero, eq_comm] at j
  have c := sub_eq_zero.mp ((smul_eq_zero.mp j).resolve_left (by decide))
  have b := congrArg (fun M => M * J) k
  change (A * X + X * A + X) * J = 0 * J at b
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc X A J,
    l, Matrix.mul_smul, ← c, ← Matrix.mul_assoc A J, l, Matrix.smul_mul, Matrix.zero_mul, c] at b
  have t : (5 : ZMod 3) • (X * J) = 0 := by
    linear_combination (norm := module) b
  exact (smul_eq_zero.mp t).resolve_left (by decide)

theorem ternary_mixed_plane (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3)
    (k : A * ternaryDiagonal G f + ternaryDiagonal G f * A + ternaryDiagonal G f = 0) :
    Ternary.plane G *ᵥ f = f := by
  apply sub_eq_zero.mp
  rw [← ternary_diagonal_rows h]
  funext x
  have t := congrArg (fun M : Matrix V V (ZMod 3) => M x x) (mixed_ones h _ k)
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply,
    Pi.zero_apply, Matrix.zero_apply] using t

theorem ternary_complement_iff (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3) :
    (W * H) *ᵥ f = 0 ↔
      A * ternaryDiagonal G f + ternaryDiagonal G f * A + ternaryDiagonal G f = 0 := by
  rw [← Matrix.mulVec_mulVec]
  constructor
  · intro t
    ext x y
    rw [ternary_complement_bridge h, t, Pi.zero_apply, neg_zero, Matrix.zero_apply]
  intro t
  funext p
  obtain ⟨i,j⟩ := p
  have z := ternary_complement_bridge h f i j
  dsimp only at z
  rw [t, Matrix.zero_apply] at z
  exact neg_eq_zero.mp z.symm

theorem ternary_complement_rank (h : G.IsSRGWith 99 14 1 2) : 54 ≤ (W * H).rank := by
  have b : LinearMap.ker (W * H).mulVecLin ≤ LinearMap.range (Ternary.plane G).mulVecLin := by
    intro f m
    exact ⟨f, ternary_mixed_plane h f ((ternary_complement_iff h f).mp (LinearMap.mem_ker.mp m))⟩
  have a := Submodule.finrank_mono b
  rw [finrank_range_mulVecLin, Ternary.plane_rank h] at a
  have k := (W * H).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, h.card, finrank_range_mulVecLin] at k
  omega

theorem ternary_mixed_inverse (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V (ZMod 3))
    (k : A * X + X * A + X = 0) : A * (A * X - X * A) - (A * X - X * A) * A = X := by
  have sq : A * A = (2 : ZMod 3) • J - A := by
    rw [face_adj_square h, show ((14 : ℕ) : ZMod 3) = 2 by decide, sub_self, zero_smul, zero_add]
  have r := mixed_ones h X k
  have j := face_sum_law h X
  rw [k, Matrix.mul_zero, Matrix.zero_mul, sub_zero, r, sub_zero, eq_comm] at j
  have l := (smul_eq_zero.mp j).resolve_left (by decide)
  have a : A * X * A = 0 := by
    have b := congrArg (fun M => A * M) k
    rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc A X A, sq,
      Matrix.sub_mul, Matrix.smul_mul, l, smul_zero, Matrix.mul_zero] at b
    linear_combination (norm := module) b
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc A X A,
    Matrix.mul_assoc X A A, a, sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, l, r, smul_zero]
  linear_combination (norm := module) -k

private lemma far_sum (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3)
    (X : Matrix V V (ZMod 3)) (k : A * X + X * A + X = 0) (e : A * X - X * A = faceFar G f)
    (i : V) : f i + (A *ᵥ f) i = ∑ x, f x := by
  have r := mixed_ones h X k
  have l : A * J = (2 : ZMod 3) • J := by
    ext x y
    simp [_root_.SimpleGraph.adjMatrix_mul_apply, h.regular x]
    decide
  have t : faceFar G f * J = 0 := by
    rw [← e, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc X A J, l, Matrix.mul_smul,
      r, Matrix.mul_zero, smul_zero, sub_zero]
  have m := congrArg (fun M : Matrix V V (ZMod 3) => M i i) t
  rw [Matrix.mul_apply,Matrix.zero_apply] at m
  simp only [of_apply, mul_one, faceFar, faceDiff, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, sum_sub_distrib, sum_const, card_univ, h.card, nsmul_eq_mul,
    show ((99 : ℕ) : ZMod 3) = 0 by decide, zero_mul, sub_zero, ← mul_sum] at m
  have s : ∑ j, A i j = 2 := by
    simp [_root_.SimpleGraph.adjMatrix_apply, ← _root_.SimpleGraph.mem_neighborFinset, h.regular i]
    decide
  rw [s] at m
  rw [Matrix.mulVec_apply, dotProduct]
  simp only [Matrix.row_apply]
  have z : (3 : ZMod 3) = 0 := by decide
  linear_combination -m + f i * z

theorem ternary_far_difference (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3) :
    let l := f + A *ᵥ f
    A * faceFar G f - faceFar G f * A =
      ternarySquare G f - Matrix.of (fun i j => l i + l j) := by
  let N := Matrix.of fun i j => f i + f j
  let B := J * diagonal f * A + A * (diagonal f * J)
  have sq : A * A = (2 : ZMod 3) • J - A := by
    rw [face_adj_square h, show ((14 : ℕ) : ZMod 3) = 2 by decide, sub_self, zero_smul, zero_add]
  have z : J * diagonal f + diagonal f * J = N := by
    ext x y
    simp [N,add_comm]
  have d : A * faceDiff f - faceDiff f * A = (2 : ZMod 3) • N - B := by
    ext i j
    simp only [N, B, faceDiff, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      _root_.SimpleGraph.adjMatrix_mul_apply, _root_.SimpleGraph.mul_adjMatrix_apply, of_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, one_mul, mul_one, sum_sub_distrib, sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree, h.regular i, h.regular j, nsmul_eq_mul,
      show ((14 : ℕ) : ZMod 3) = 2 by decide]
    ring
  have m : Matrix.of (fun i j => (f + A *ᵥ f) i + (f + A *ᵥ f) j) = B + N := by
    ext i j
    simp [B,N,_root_.SimpleGraph.adjMatrix_mulVec_apply,_root_.SimpleGraph.mul_adjMatrix_apply,
      _root_.SimpleGraph.adjMatrix_mul_apply]
    abel
  dsimp only
  rw [m,faceFar, Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_comm,d,Matrix.mul_sub,Matrix.sub_mul,
    ← Matrix.mul_assoc A A, ← Matrix.mul_assoc A (diagonal f) A, Matrix.mul_assoc (diagonal f) A A,
    sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, ternarySquare, faceShift]
  change _ = N - _ + _ - _
  rw [← z]
  apply sub_eq_zero.mp
  calc
    _ = (3 : ZMod 3) • (A * diagonal f * A) := by module
    _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_smul]

theorem ternary_recovery (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3)
    (X : Matrix V V (ZMod 3)) :
    ((∀ ⦃i j⦄, G.Adj i j → X i j = 0) ∧ A * X + X * A + X = 0 ∧
      A * X - X * A = faceFar G f) ↔
    f ∈ Ternary.labels G ∧ X = ternarySquare G f := by
  constructor
  · rintro ⟨a,k,e⟩
    have d := ternary_mixed_inverse h X k
    rw [e, ternary_far_difference h] at d
    have s := far_sum h f X k e
    have t (i j : V) : X i j = ternarySquare G f i j - ((∑ x, f x) + (∑ x, f x)) := by
      have m := congrArg (fun M : Matrix V V (ZMod 3) => M i j) d.symm
      simpa only [Matrix.sub_apply, of_apply, Pi.add_apply, s] using m
    have b (L : Face G) : (H *ᵥ f) L = ∑ x, f x := by
      obtain ⟨i,j,u,ij,iu,ju,r⟩ := card_eq_three.mp (triangle_face L).card_eq
      obtain ⟨v,w,z⟩ := _root_.SimpleGraph.is3Clique_triple_iff.mp
        (show G.IsNClique 3 {i,j,u} by rw [← r]; exact triangle_face L)
      have q := t i j
      rw [a v, ternary_square_edge h f v w z] at q
      rw [face_value, r]
      simp only [sum_insert (show i ∉ ({j,u} : Finset V) by simp [ij,iu]), sum_pair ju]
      have r : (3 : ZMod 3) = 0 := by decide
      linear_combination q - (∑ x, f x) * r
    have u : ∑ L : Face G, (H *ᵥ f) L = ∑ x, f x := by
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_comm]
      simp only [← sum_mul, Ternary.column_total h, one_mul]
    simp only [b, sum_const, card_univ, face_count h, nsmul_eq_mul,
      show ((231 : ℕ) : ZMod 3) = 0 by decide, zero_mul] at u
    refine ⟨LinearMap.mem_ker.mpr (funext fun L => (b L).trans u.symm),?_⟩
    ext i j
    rw [t,← u, zero_add, sub_zero]
  rintro ⟨r,rfl⟩
  have p : ∀ ⦃i j u⦄, G.Adj i j → G.Adj i u → G.Adj j u → f i + f j + f u = 0 :=
    fun _ _ _ a b c => Ternary.line_sum ⟨f,r⟩ a b c
  exact ⟨(ternary_square_entries p h).2.2,ternary_square_equation p h,
    (ternary_square_gradient p h).1⟩

end Conway99.Correspondence
