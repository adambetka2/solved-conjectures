module

public import Conway99.GridIncidence
public import Conway99.SquareImpulse
public import Conway99.ShiftTrace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {S : Finset V} {x y u v i j t : V}

def marker (S : Finset V) (i : V) : ℚ := if i ∈ S then 1 else 0

def gridMatrix (S : Finset V) : Matrix V V ℚ := Matrix.of fun i j => marker S i * marker S j

def sideMatrix (S : Finset V) : Matrix V V ℚ := Matrix.of fun i j => marker S i + marker S j

def gridSpan (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (Matrix V V ℚ) :=
  Submodule.span ℚ (gridMatrix '' (Diagonal.grids G : Set (Finset V)))

def gridTests (G : _root_.SimpleGraph V) [DecidableRel G.Adj] := tests G ⊔ gridSpan G

omit [Fintype V] in
lemma marker_cases (S : Finset V) (i : V) : marker S i = 0 ∨ marker S i = 1 := by
  unfold marker
  split <;> simp

omit [Fintype V] in
lemma marker_sq (S : Finset V) (i : V) : marker S i * marker S i = marker S i := by
  rcases marker_cases S i with e | e <;> rw [e] <;> norm_num

omit [Fintype V] in
lemma marker_cast (S : Finset V) (i : V) : marker S i = ((Rigidity.mark S i : ℤ) : ℚ) := by
  unfold marker Rigidity.mark
  split <;> simp

lemma marker_sum (gs : S ∈ Diagonal.grids G) : ∑ i, marker S i = 9 := by
  unfold marker
  rw [sum_boole, filter_mem_eq_inter, univ_inter, (Diagonal.mem_grids.mp gs).1]
  norm_num

lemma grid_load (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) (i : V) :
    ∑ j ∈ G.neighborFinset i, marker S j = 3 * marker S i + 1 := by
  have e := Diagonal.nine_regular h (Diagonal.mem_grids.mp gs).1 (Diagonal.grid_mass gs) i
  rw [Diagonal.hit_eq] at e
  have c : ∑ j ∈ G.neighborFinset i, marker S j = ((S ∩ G.neighborFinset i).card : ℚ) := by
    unfold marker
    rw [sum_boole, filter_mem_eq_inter, inter_comm]
  rw [c, marker_cast]
  exact_mod_cast e

lemma grid_square (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G)
    (q : circuit G x u y v) : marker S x * marker S y = marker S u * marker S v := by
  by_cases a : x ∈ S ∧ y ∈ S
  · have c := Diagonal.grid_closure h gs a.1 a.2 q.1
    rw [q.parents h] at c
    have mu : u ∈ S := c (by simp)
    have mv : v ∈ S := c (by simp)
    simp [marker, a.1, a.2, mu, mv]
  · have b : ¬ (u ∈ S ∧ v ∈ S) := by
      rintro ⟨mu, mv⟩
      have c := Diagonal.grid_closure h gs mu mv q.2.1
      rw [q.rot.parents h] at c
      exact a ⟨c (by simp), c (by simp)⟩
    unfold marker
    rcases not_and_or.mp a with a | a <;> rcases not_and_or.mp b with b | b <;> simp [a, b]

lemma grid_signs (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) :
    signProjection G (gridMatrix S) = 0 := by
  ext i j
  by_cases m : j ∈ Diagonal.across G i
  · obtain ⟨u, v, q⟩ := circuit_of_across h m
    rw [sign_circuit h _ q]
    simp only [gridMatrix, Matrix.of_apply, Matrix.zero_apply]
    have e := grid_square h gs q
    rw [mul_comm (marker S j), mul_comm (marker S v), e]
    ring
  · rw [sign_apply, ite_eq_right m]
    rfl

lemma grid_opposed (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) (p : Opposed G Y) :
    (gridMatrix S * Y).trace = 0 := by
  rw [← sign_test h p, grid_signs h gs, Matrix.zero_mul, trace_zero]

lemma grid_shift (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) :
    shift G (gridMatrix S) = (7 : ℚ) • gridMatrix S + sideMatrix S := by
  ext i j
  rw [shift_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    _root_.SimpleGraph.adjMatrix_mul_apply, _root_.SimpleGraph.mul_adjMatrix_apply,
    gridMatrix, sideMatrix, Matrix.of_apply]
  rw [← sum_mul, ← mul_sum, grid_load h gs i, grid_load h gs j]
  ring

lemma side_trace (s : Y.IsSymm) (z : Y * onesMatrix V = 0) : (sideMatrix S * Y).trace = 0 := by
  have r (i : V) : ∑ j, Y i j = 0 := by
    have t := congrFun (congrFun z i) i
    simpa [Matrix.mul_apply, onesMatrix] using t
  have c (i : V) : ∑ j, Y j i = 0 := by
    rw [← r i]
    exact sum_congr rfl fun j _ => s.apply i j
  have e : (sideMatrix S * Y).trace =
      ∑ i, marker S i * ∑ j, Y j i + ∑ j, marker S j * ∑ i, Y j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sideMatrix, Matrix.of_apply,
      add_mul, sum_add_distrib, mul_sum]
    congr 1
    exact sum_comm
  rw [e]
  simp [r, c]

lemma grid_mixed (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) (p : Y ∈ mixed G) :
    (gridMatrix S * Y).trace = 0 := by
  have e : shift G Y = 0 := p.2
  have t := shift_pairing (G := G) (gridMatrix S) Y
  rw [e, Matrix.mul_zero, trace_zero, grid_shift h gs, Matrix.add_mul, Matrix.smul_mul,
    trace_add, trace_smul, side_trace p.1 (shift_centered h e), add_zero, smul_eq_mul] at t
  linarith

lemma grid_perpendicular (h : G.IsSRGWith 99 14 1 2) (p : X ∈ signs G ⊔ mixed G)
    (q : Y ∈ gridSpan G) : (X * Y).trace = 0 := by
  obtain ⟨D, s, R, r, rfl⟩ := Submodule.mem_sup.mp p
  induction q using Submodule.span_induction with
  | mem Z m =>
    obtain ⟨S, gs, rfl⟩ := m
    rw [trace_mul_comm, Matrix.mul_add, trace_add, grid_opposed h gs s, grid_mixed h gs r,
      add_zero]
  | zero => rw [Matrix.mul_zero, trace_zero]
  | add A B _ _ a b => rw [Matrix.mul_add, trace_add, a, b, add_zero]
  | smul c A _ a => rw [Matrix.mul_smul, trace_smul, a, smul_zero]

omit [Fintype V] in
lemma grid_symm (S : Finset V) : (gridMatrix S).IsSymm := by
  ext i j
  simp only [gridMatrix, transpose_apply, Matrix.of_apply]
  ring

lemma grid_tests_symm : gridTests G ≤ symSpace V := by
  refine sup_le tests_symm (Submodule.span_le.mpr ?_)
  rintro _ ⟨S, _, rfl⟩
  exact grid_symm S

lemma grid_tests_perpendicular (h : G.IsSRGWith 99 14 1 2) (p : X ∈ signs G ⊔ mixed G)
    (q : Y ∈ gridTests G) : (X * Y).trace = 0 := by
  obtain ⟨A, a, B, b, rfl⟩ := Submodule.mem_sup.mp q
  rw [Matrix.mul_add, trace_add, perpendicular h p a, grid_perpendicular h p b, add_zero]

lemma grid_tests_inf (h : G.IsSRGWith 99 14 1 2) :
    (signs G ⊔ mixed G) ⊓ gridTests G = ⊥ := by
  apply eq_bot_iff.mpr
  intro X p
  have s : X.IsSymm := grid_tests_symm p.2
  exact eq_zero_of_trace_squares (by rw [s.eq]; exact grid_tests_perpendicular h p.1 p.2)

theorem grid_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (gridTests G) ≤ Module.finrank ℚ (squareSpace G) + 495 := by
  have s : (signs G ⊔ mixed G) ⊔ gridTests G ≤ symSpace V :=
    sup_le square_symm grid_tests_symm
  have a := Submodule.finrank_mono s
  have b := Submodule.finrank_sup_add_finrank_inf_eq (signs G ⊔ mixed G) (gridTests G)
  have c := Submodule.finrank_sup_add_finrank_inf_eq (signs G) (mixed G)
  rw [sym_dimension h] at a
  rw [grid_tests_inf h, finrank_bot] at b
  rw [signs_dimension h, mixed_dimension h] at c
  unfold squareSpace
  omega

theorem grid_excess (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (gridTests G) + 298 ≤
      Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (edgeKernel G) +
        Module.finrank ℚ (tests G) := by
  have a := grid_dimension h
  have b := tests_dimension h
  omega

def witness (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Matrix V V ℚ :=
  Matrix.of fun i j =>
    2079 * (marker S i * marker S j) + 1232 * (marker S i + marker S j) - 233 +
      (if i = j then 2025 - 24255 * marker S i else 0) +
      (if G.Adj i j then 81 - 4851 * (marker S i * marker S j) else 0)

omit [Fintype V] in
lemma witness_symm (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (witness G S).IsSymm := by
  ext i j
  simp only [witness, transpose_apply, Matrix.of_apply, G.adj_comm j i]
  by_cases e : i = j
  · subst j
    rfl
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
    split_ifs <;> ring

lemma grid_third (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G)
    (e : G.Adj i j) (a : G.Adj i t) (b : G.Adj j t) :
    marker S i * marker S t = marker S i * marker S j := by
  by_cases mi : i ∈ S
  · have k : t ∈ S ↔ j ∈ S :=
      ⟨fun mt => Diagonal.grid_closure h gs mi mt a.ne (Diagonal.mem_common.mpr ⟨e, b.symm⟩),
        fun mj => Diagonal.grid_closure h gs mi mj e.ne (Diagonal.mem_common.mpr ⟨a, b⟩)⟩
    simp [marker, k]
  · simp [marker, mi]

lemma witness_row (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) (i j : V) :
    ∑ u ∈ G.neighborFinset j, witness G S i u =
      2079 * (marker S i * (3 * marker S j + 1)) +
        1232 * (14 * marker S i + (3 * marker S j + 1)) - 3262 +
        (if G.Adj i j then 2025 - 24255 * marker S i else 0) +
        ∑ u ∈ Diagonal.common G i j, (81 - 4851 * (marker S i * marker S u)) := by
  have c : (G.neighborFinset j).card = 14 := by
    rw [G.card_neighborFinset_eq_degree, h.regular.degree_eq]
  have a : ∑ u ∈ G.neighborFinset j, (if i = u then 2025 - 24255 * marker S i else 0) =
      if G.Adj i j then 2025 - 24255 * marker S i else 0 := by
    rw [sum_ite_eq]
    simp only [_root_.SimpleGraph.mem_neighborFinset, G.adj_comm j i]
  have b : ∑ u ∈ G.neighborFinset j,
      (if G.Adj i u then 81 - 4851 * (marker S i * marker S u) else 0) =
      ∑ u ∈ Diagonal.common G i j, (81 - 4851 * (marker S i * marker S u)) := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext u
    simp [Diagonal.mem_common, and_comm]
  have d : ∑ u ∈ G.neighborFinset j,
      (2079 * (marker S i * marker S u) + 1232 * (marker S i + marker S u) - 233) =
      (2079 * marker S i + 1232) * ∑ u ∈ G.neighborFinset j, marker S u +
        ((G.neighborFinset j).card : ℚ) * (1232 * marker S i - 233) := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  simp only [witness, Matrix.of_apply, sum_add_distrib]
  rw [a, b, d, grid_load h gs j, c]
  push_cast
  ring

lemma witness_diag (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) (i : V) :
    shift G (witness G S) i i = 0 := by
  have c : (G.neighborFinset i).card = 14 := by
    rw [G.card_neighborFinset_eq_degree, h.regular.degree_eq]
  have n : Diagonal.common G i i = G.neighborFinset i := inter_self _
  have r := witness_row h gs i i
  rw [ite_eq_right G.irrefl, n, sum_sub_distrib, sum_const, ← mul_sum, ← mul_sum,
    grid_load h gs i, c] at r
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply, symm_adj (G := G) (witness_symm G S) i i,
    _root_.SimpleGraph.mul_adjMatrix_apply, r]
  simp only [witness, Matrix.of_apply, ite_eq_right G.irrefl]
  rcases marker_cases S i with e | e <;> rw [e] <;> norm_num

lemma witness_edge (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) (e : G.Adj i j) :
    shift G (witness G S) i j = 0 := by
  obtain ⟨t, a, b⟩ := Diagonal.triangle h e
  have p := witness_row h gs i j
  have q := witness_row h gs j i
  rw [ite_eq_left e, triangle_common h e a b, sum_singleton, grid_third h gs e a b] at p
  rw [ite_eq_left e.symm, triangle_common h e.symm b a, sum_singleton,
    grid_third h gs e.symm b a] at q
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply, symm_adj (G := G) (witness_symm G S) j i,
    _root_.SimpleGraph.mul_adjMatrix_apply, _root_.SimpleGraph.mul_adjMatrix_apply, p, q]
  simp only [witness, Matrix.of_apply, ite_eq_right e.ne, ite_eq_left e]
  ring

lemma witness_sum (f : V → ℚ) (i : V) :
    ∑ j, witness G S i j * f j =
      (2079 * marker S i + 1232) * ∑ j, marker S j * f j +
        (1232 * marker S i - 233) * ∑ j, f j + (2025 - 24255 * marker S i) * f i +
        ∑ j ∈ G.neighborFinset i, (81 - 4851 * (marker S i * marker S j)) * f j := by
  have p (j : V) : witness G S i j * f j =
      (2079 * marker S i + 1232) * (marker S j * f j) + (1232 * marker S i - 233) * f j +
        (if i = j then (2025 - 24255 * marker S i) * f j else 0) +
        (if G.Adj i j then (81 - 4851 * (marker S i * marker S j)) * f j else 0) := by
    simp only [witness, Matrix.of_apply]
    split_ifs <;> ring
  simp only [p, sum_add_distrib, ← mul_sum]
  rw [sum_ite_eq, ite_eq_left (mem_univ i), ← sum_filter]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp

lemma witness_total (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) :
    (witness G S * onesMatrix V).trace = 0 := by
  have c (i : V) : (G.neighborFinset i).card = 14 := by
    rw [G.card_neighborFinset_eq_degree, h.regular.degree_eq]
  have r (i : V) : ∑ j, witness G S i j = 97020 * marker S i - 8820 := by
    have t := witness_sum (G := G) (S := S) (fun _ => 1) i
    simp only [mul_one, marker_sum gs, sum_const, card_univ, h.card, sum_sub_distrib, ← mul_sum,
      grid_load h gs i, c i, nsmul_eq_mul] at t
    rw [t]
    rcases marker_cases S i with e | e <;> rw [e] <;> norm_num
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, onesMatrix, Matrix.of_apply,
    mul_one, r, sum_sub_distrib, ← mul_sum, marker_sum gs, sum_const, card_univ, h.card]
  norm_num

lemma witness_grid (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) :
    (witness G S * gridMatrix S).trace = -22680 := by
  have r (i : V) : ∑ j, witness G S i j * marker S j = 9072 - 11592 * marker S i := by
    have t := witness_sum (G := G) (S := S) (marker S) i
    have n : ∑ j ∈ G.neighborFinset i, (81 - 4851 * (marker S i * marker S j)) * marker S j =
        (81 - 4851 * marker S i) * ∑ j ∈ G.neighborFinset i, marker S j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      linear_combination (-4851 * marker S i) * marker_sq S j
    simp only [marker_sq, marker_sum gs, n, grid_load h gs i] at t
    rw [t]
    rcases marker_cases S i with e | e <;> rw [e] <;> norm_num
  have w : (witness G S * gridMatrix S).trace = ∑ i, marker S i * ∑ j, witness G S i j * marker S j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gridMatrix, Matrix.of_apply,
      mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have z (i : V) : marker S i * (9072 - 11592 * marker S i) = -2520 * marker S i := by
    linear_combination (-11592 : ℚ) * marker_sq S i
  rw [w]
  simp only [r, z, ← mul_sum, marker_sum gs]
  norm_num

theorem grid_outside (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) :
    gridMatrix S ∉ tests G := by
  intro m
  obtain ⟨_, ⟨B, k, rfl⟩, _, w, e⟩ := Submodule.mem_sup.mp m
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp w
  have a : (witness G S * shift G B).trace = 0 := by
    rw [← shift_pairing]
    exact vanishing_pair (witness_diag h gs) (fun _ _ e => witness_edge h gs e) k
  have t := congrArg (fun M => (witness G S * M).trace) e
  simp only [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, a, witness_total h gs,
    witness_grid h gs] at t
  norm_num at t

theorem grid_strict (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) :
    Module.finrank ℚ (tests G) < Module.finrank ℚ (gridTests G) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne le_sup_left fun e => grid_outside h gs ?_
  rw [e]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨S, gs, rfl⟩)

theorem grid_square_sum (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) :
    299 ≤ Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (edgeKernel G) := by
  have a := grid_excess h
  have b := grid_strict h gs
  omega

lemma witness_tests (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) (m : X ∈ tests G) :
    (witness G S * X).trace = 0 := by
  obtain ⟨_, ⟨B, k, rfl⟩, _, w, rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp w
  have a : (witness G S * shift G B).trace = 0 := by
    rw [← shift_pairing]
    exact vanishing_pair (witness_diag h gs) (fun _ _ e => witness_edge h gs e) k
  rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, a, witness_total h gs, smul_zero,
    add_zero]

lemma grid_unique (h : G.IsSRGWith 99 14 1 2) {T : Finset V} (gs : S ∈ Diagonal.grids G)
    (gt : T ∈ Diagonal.grids G) (xs : x ∈ S) (ys : y ∈ S) (xt : x ∈ T) (yt : y ∈ T)
    (xy : y ∈ Diagonal.across G x) : S = T := by
  obtain ⟨z, xz, q⟩ := Diagonal.other_corner h xy
  rw [← (Diagonal.grid_corner h gs xs ys xy xz q).2.1,
    (Diagonal.grid_corner h gt xt yt xy xz q).2.1]

lemma overlap_card (S T : Finset V) :
    ∑ i, marker S i * marker T i = ((S ∩ T).card : ℚ) := by
  have e (i : V) : marker S i * marker T i = if i ∈ S ∩ T then 1 else 0 := by
    unfold marker
    by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp [a, b]
  simp only [e]
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

lemma overlap_load (h : G.IsSRGWith 99 14 1 2) {T : Finset V} (gs : S ∈ Diagonal.grids G)
    (gt : T ∈ Diagonal.grids G) (n : S ≠ T) (ms : i ∈ S) (mt : i ∈ T) :
    ∑ j ∈ G.neighborFinset i, marker S j * marker T j =
      ∑ j, marker S j * marker T j - 1 := by
  have e : ∑ j ∈ G.neighborFinset i, marker S j * marker T j =
      ∑ j ∈ univ.erase i, marker S j * marker T j := by
    refine sum_subset (fun j m => mem_erase.mpr
      ⟨(G.ne_of_adj ((G.mem_neighborFinset i j).mp m)).symm, mem_univ _⟩) ?_
    intro j m k
    by_contra z
    have js : j ∈ S := by
      by_contra a
      exact z (by simp [marker, a])
    have jt : j ∈ T := by
      by_contra a
      exact z (by simp [marker, a])
    have a : j ∈ Diagonal.across G i := Diagonal.mem_across.mpr
      ⟨(mem_erase.mp m).1.symm, fun a => k ((G.mem_neighborFinset i j).mpr a)⟩
    exact n (grid_unique h gs gt ms js mt jt a)
  rw [e, sum_erase_eq_sub (mem_univ i)]
  simp [marker, ms, mt]

omit [DecidableRel G.Adj] in
lemma grid_trace (W : Matrix V V ℚ) (S : Finset V) :
    (W * gridMatrix S).trace = ∑ i, marker S i * ∑ j, W i j * marker S j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gridMatrix, Matrix.of_apply,
    mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma witness_pair (h : G.IsSRGWith 99 14 1 2) {T : Finset V} (gs : S ∈ Diagonal.grids G)
    (gt : T ∈ Diagonal.grids G) (n : S ≠ T) :
    (witness G T * gridMatrix S).trace =
      2268 - 2772 * (((S ∩ T).card : ℚ) * (((S ∩ T).card : ℚ) - 1)) := by
  rw [← overlap_card S T]
  set N := ∑ i, marker S i * marker T i with d
  have r (i : V) : marker S i * ∑ j, witness G T i j * marker S j =
      (-2772 * N - 8316) * (marker S i * marker T i) + (1232 * N + 252) * marker S i := by
    have t := witness_sum (G := G) (S := T) (marker S) i
    have c : ∑ j, marker T j * marker S j = N := sum_congr rfl fun _ _ => mul_comm _ _
    have l : ∑ j ∈ G.neighborFinset i, (81 - 4851 * (marker T i * marker T j)) * marker S j =
        81 * (3 * marker S i + 1) -
          4851 * marker T i * ∑ j ∈ G.neighborFinset i, marker S j * marker T j := by
      rw [← grid_load h gs i, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    have o : marker S i * marker T i * ∑ j ∈ G.neighborFinset i, marker S j * marker T j =
        marker S i * marker T i * (N - 1) := by
      by_cases a : i ∈ S ∧ i ∈ T
      · rw [overlap_load h gs gt n a.1 a.2]
      · rcases not_and_or.mp a with a | a <;> simp [marker, a]
    rw [t, c, marker_sum gs, l]
    linear_combination (2268 - 24255 * marker T i) * marker_sq S i + (-4851 : ℚ) * o
  rw [grid_trace]
  simp only [r, sum_add_distrib, ← mul_sum, marker_sum gs]
  ring

def overlaps (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (Diagonal.grids G) (Diagonal.grids G) ℤ :=
  Matrix.of fun T S => if S = T then 9 else 2 * (((S.val ∩ T.val).card.choose 2 : ℕ) : ℤ)

lemma overlaps_det (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : (overlaps G).det ≠ 0 := by
  intro z
  have e : (Int.castRingHom (ZMod 2)).mapMatrix (overlaps G) = 1 := by
    ext T S
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, overlaps, Matrix.of_apply,
      Matrix.one_apply]
    by_cases k : S = T
    · rw [ite_eq_left k, ite_eq_left k.symm]
      decide
    · rw [ite_eq_right k, ite_eq_right (Ne.symm k), map_mul]
      have t : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
      rw [t, zero_mul]
  have t := congrArg (Int.castRingHom (ZMod 2)) z
  rw [RingHom.map_det, e, Matrix.det_one, map_zero] at t
  exact one_ne_zero t

lemma witness_overlap (h : G.IsSRGWith 99 14 1 2) (T S : Diagonal.grids G) :
    (witness G T.val * gridMatrix S.val).trace = 2268 - 2772 * ((overlaps G T S : ℤ) : ℚ) := by
  by_cases k : S = T
  · subst k
    rw [witness_grid h S.property]
    simp [overlaps]
    norm_num
  · have n : S.val ≠ T.val := fun e => k (Subtype.ext e)
    rw [witness_pair h S.property T.property n]
    simp only [overlaps, Matrix.of_apply, ite_eq_right k]
    push_cast
    rw [Nat.cast_choose_two]
    ring

def gridCombination (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (Diagonal.grids G → ℚ) →ₗ[ℚ] Matrix V V ℚ :=
  Fintype.linearCombination ℚ fun S : Diagonal.grids G => gridMatrix S.val

lemma grid_relation (h : G.IsSRGWith 99 14 1 2) (c : Diagonal.grids G → ℚ) (z : ∑ S, c S = 0)
    (m : gridCombination G c ∈ tests G) : c = 0 := by
  have d : ((Int.castRingHom ℚ).mapMatrix (overlaps G)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr (overlaps_det G)
  apply Matrix.eq_zero_of_mulVec_eq_zero d
  funext T
  have t := witness_tests h T.property m
  simp only [gridCombination, Fintype.linearCombination_apply, Matrix.mul_sum, Matrix.mul_smul,
    trace_sum, trace_smul, witness_overlap h T, smul_eq_mul] at t
  have s : ∑ S, c S * (2268 - 2772 * ((overlaps G T S : ℤ) : ℚ)) =
      2268 * ∑ S, c S - 2772 * ∑ S, ((overlaps G T S : ℤ) : ℚ) * c S := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun S _ => by ring
  rw [s, z, mul_zero, zero_sub] at t
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom, Pi.zero_apply]
  linarith

theorem grid_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (tests G) + (Diagonal.grids G).card ≤
      Module.finrank ℚ (gridTests G) + 1 := by
  let σ : (Diagonal.grids G → ℚ) →ₗ[ℚ] ℚ := ∑ S, LinearMap.proj S
  let H := LinearMap.ker σ
  let K := H.map (gridCombination G)
  have v (c : Diagonal.grids G → ℚ) (a : c ∈ H) : ∑ S, c S = 0 := by
    have b : σ c = 0 := a
    simpa [σ] using b
  have i : H ⊓ LinearMap.ker (gridCombination G) = ⊥ := by
    refine eq_bot_iff.mpr fun c p => (Submodule.mem_bot ℚ).mpr ?_
    apply grid_relation h c (v c p.1)
    rw [show gridCombination G c = 0 from p.2]
    exact Submodule.zero_mem _
  have j : tests G ⊓ K = ⊥ := by
    refine eq_bot_iff.mpr fun X p => (Submodule.mem_bot ℚ).mpr ?_
    obtain ⟨c, a, rfl⟩ := p.2
    rw [grid_relation h c (v c a) p.1, map_zero]
  have l : tests G ⊔ K ≤ gridTests G := by
    refine sup_le_sup_left ?_ _
    rintro _ ⟨c, _, rfl⟩
    rw [gridCombination, Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨S.val, S.property, rfl⟩)
  have a := Submodule.finrank_mono l
  have b := Submodule.finrank_sup_add_finrank_inf_eq (tests G) K
  have r := restrict_rank H (gridCombination G)
  have k := σ.finrank_range_add_finrank_ker
  have e := (LinearMap.range σ).finrank_le
  rw [j, finrank_bot] at b
  rw [i, finrank_bot] at r
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at k
  rw [Module.finrank_self] at e
  change Module.finrank ℚ (LinearMap.range σ) + Module.finrank ℚ H = _ at k
  change Module.finrank ℚ K + 0 = Module.finrank ℚ H at r
  omega

theorem grid_count_bound (h : G.IsSRGWith 99 14 1 2) :
    297 + (Diagonal.grids G).card ≤
      Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (edgeKernel G) := by
  have a := grid_excess h
  have b := grid_rank h
  omega

end Conway99.Correspondence
