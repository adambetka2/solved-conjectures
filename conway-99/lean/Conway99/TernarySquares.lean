module

public import Conway99.FaceComplex
public import Conway99.DartSquares
public import Conway99.ColorPacking
public import Conway99.LineRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport Diagonal CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f : V → ZMod 3} {i j u v : V}

local notation "A" => G.adjMatrix (ZMod 3)
local notation "J" => Matrix.of (fun _ _ : V => (1 : ZMod 3))
local notation "N" => Matrix.of (fun i j => f i + f j)

def ternarySquare (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ZMod 3) :
    Matrix V V (ZMod 3) :=
  Matrix.of (fun i j => f i + f j) - G.adjMatrix (ZMod 3) * diagonal f * G.adjMatrix (ZMod 3) +
    faceShift G f

theorem ternary_square_at (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ZMod 3)
    (i j : V) :
    ternarySquare G f i j = f i + f j - (∑ w ∈ common G i j, f w) +
      (if G.Adj i j then f i + f j else 0) := by
  simp only [ternarySquare, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, face_lift_value,
    faceShift, Matrix.mul_diagonal, Matrix.diagonal_mul, _root_.SimpleGraph.adjMatrix_apply]
  split <;> simp [add_comm (f j)]

theorem ternary_square_edge (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3)
    (a : G.Adj i j) (b : G.Adj i u) (c : G.Adj j u) :
    ternarySquare G f i j = -(f i + f j + f u) := by
  rw [ternary_square_at, face_triangle_set h a c b.symm, sum_singleton, ite_eq_left a]
  have t : (3 : ZMod 3) = 0 := by decide
  linear_combination (f i + f j) * t

private lemma ternary_square_off (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3)
    (q : circuit G i u j v) : ternarySquare G f i j = f i + f j - (f u + f v) := by
  rw [ternary_square_at, (face_square_set h q).2, sum_pair q.2.1, ite_eq_right (face_square_set h q).1,
    add_zero]

theorem ternary_square_value (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3) (q : circuit G i u j v) :
    ternarySquare G f i j = f i + f j - (f u + f v) ∧
    ternarySquare G f i j = -ternarySquare G f u v := by
  rw [ternary_square_off h f q, ternary_square_off h f q.rot]
  exact ⟨rfl, by abel⟩

variable (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → f x + f y + f z = 0)
include p

theorem ternary_square_neighbor (h : G.IsSRGWith 99 14 1 2) (x : V) :
    (∑ y ∈ G.neighborFinset x, f y) = 2 * f x := by
  have t : ∑ y ∈ G.neighborFinset x, f (mate h x y) = ∑ y ∈ G.neighborFinset x, f y := by
    refine sum_nbij' (mate h x) (mate h x) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun y a => by simpa using (mate_adj h (by simpa using a)).1
    · exact fun y a => by simpa using (mate_adj h (by simpa using a)).1
    all_goals exact fun y a => mate_mate h (by simpa using a)
  have z : ∑ y ∈ G.neighborFinset x, (f x + f y + f (mate h x y)) = 0 := by
    refine sum_eq_zero fun y a => ?_
    have e : G.Adj x y := by simpa using a
    exact p e (mate_adj h e).1 (mate_adj h e).2
  rw [sum_add_distrib, sum_add_distrib, sum_const, _root_.SimpleGraph.card_neighborFinset_eq_degree,
    h.regular, nsmul_eq_mul, t, show ((14 : ℕ) : ZMod 3) = 2 by decide] at z
  have r : (3 : ZMod 3) = 0 := by decide
  linear_combination -z + (∑ y ∈ G.neighborFinset x, f y) * r

theorem ternary_square_entries (h : G.IsSRGWith 99 14 1 2) :
    (ternarySquare G f).IsSymm ∧ (∀ i, ternarySquare G f i i = 0) ∧
    (∀ ⦃i j⦄, G.Adj i j → ternarySquare G f i j = 0) := by
  refine ⟨?_,fun i => ?_,fun i j a => ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, ternary_square_at, common_symm G j i, G.adj_comm j i,
      add_comm (f j)]
  · simp [ternary_square_at, common, ternary_square_neighbor p h, two_mul]
  · obtain ⟨u,b,c⟩ := triangle h a
    rw [ternary_square_edge h f a b c, p a b c, neg_zero]

private lemma ternary_square_pair (h : G.IsSRGWith 99 14 1 2) :
    A * ternarySquare G f + ternarySquare G f * A + ternarySquare G f = 0 ∧
    ternarySquare G f = faceShift G f + (A * (N + faceShift G f) +
      (N + faceShift G f) * A + (N + faceShift G f)) := by
  have sq : A * A = (2 : ZMod 3) • J - A := by
    rw [face_adj_square h, show ((14 : ℕ) : ZMod 3) = 2 by decide, sub_self, zero_smul, zero_add]
  have node : A * N + N * A + N = (5 : ZMod 3) • N := by
    ext x y
    simp only [Matrix.add_apply, _root_.SimpleGraph.adjMatrix_mul_apply,
      _root_.SimpleGraph.mul_adjMatrix_apply, Matrix.of_apply, sum_add_distrib, sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree, h.regular x, h.regular y, nsmul_eq_mul,
      Matrix.smul_apply, smul_eq_mul, ternary_square_neighbor p h,
      show ((14 : ℕ) : ZMod 3) = 2 by decide]
    ring
  have cross : J * diagonal f * A + A * (diagonal f * J) = (2 : ZMod 3) • N := by
    ext x y
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, _root_.SimpleGraph.mul_adjMatrix_apply,
      _root_.SimpleGraph.adjMatrix_mul_apply, ternary_square_neighbor p h]
    ring
  have diag : J * diagonal f + diagonal f * J = N := by
    ext x y
    simp [add_comm]
  have sandwich : A * (A * diagonal f * A) + A * diagonal f * A * A + A * diagonal f * A =
      (4 : ZMod 3) • N - A * diagonal f * A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (A * diagonal f) A A, sq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      at cross ⊢
    linear_combination (norm := module) (2 : ZMod 3) • cross
  have shift : A * faceShift G f + faceShift G f * A + faceShift G f =
      (2 : ZMod 3) • N + (2 : ZMod 3) • (A * diagonal f * A) := by
    rw [faceShift, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc A A, Matrix.mul_assoc _ A A,
      sq, ← diag]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    module
  constructor
  · calc
      _ = (3 : ZMod 3) • (N + A * diagonal f * A) := by
        rw [ternarySquare, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]
        linear_combination (norm := module) node - sandwich + shift
      _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_smul]
  · symm
    calc
      _ = ternarySquare G f + (3 : ZMod 3) • ((2 : ZMod 3) • N + A * diagonal f * A) := by
        rw [ternarySquare, Matrix.mul_add, Matrix.add_mul]
        linear_combination (norm := module) node + shift
      _ = _ := by rw [show (3 : ZMod 3) = 0 by decide, zero_smul, add_zero]

theorem ternary_square_equation (h : G.IsSRGWith 99 14 1 2) :
    A * ternarySquare G f + ternarySquare G f * A + ternarySquare G f = 0 :=
  (ternary_square_pair p h).1

theorem ternary_square_lift (h : G.IsSRGWith 99 14 1 2) :
    ternarySquare G f = faceShift G f + (A * (N + faceShift G f) +
      (N + faceShift G f) * A + (N + faceShift G f)) :=
  (ternary_square_pair p h).2

theorem ternary_square_radical (h : G.IsSRGWith 99 14 1 2) (Y : Matrix V V (ZMod 3))
    (e : ∀ ⦃i j⦄, G.Adj i j → Y i j = 0) (k : A * Y + Y * A + Y = 0) :
    (ternarySquare G f * Y).trace = 0 := by
  have t : (faceShift G f * Y).trace = 0 := by
    apply sum_eq_zero
    intro i _
    change (faceShift G f * Y) i i = 0
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun j _ => ?_
    by_cases a : G.Adj i j
    · rw [e a.symm, mul_zero]
    simp only [faceShift, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      _root_.SimpleGraph.adjMatrix_apply, ite_eq_right a, zero_mul, mul_zero, zero_add]
  have z (U : Matrix V V (ZMod 3)) : ((A * U + U * A + U) * Y).trace = 0 := by
    calc
      _ = (U * (A * Y + Y * A + Y)).trace := by
        simp only [Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_assoc]
        rw [trace_mul_comm A, Matrix.mul_assoc, add_comm _ (trace (U * (A * Y)))]
      _ = 0 := by rw [k, Matrix.mul_zero, trace_zero]
  rw [ternary_square_lift p h, Matrix.add_mul, trace_add, t, z, zero_add]

variable (q : ∀ ⦃x u y v⦄, circuit G x u y v → f x + f y = f u + f v)
include q

theorem ternary_edge_transport (h : G.IsSRGWith 99 14 1 2) (a : G.Adj i j)
    (g : ZMod 3 → ℤ) :
    ∑ y ∈ G.neighborFinset i, g (f y - f i) = ∑ y ∈ G.neighborFinset j, g (f y - f j) := by
  obtain ⟨z,b,c⟩ := triangle h a
  let d : G.Dart := ⟨(i,j),a⟩
  have t : ∑ y ∈ exterior G i j z, g (f y - f i) = ∑ y ∈ exterior G j i z, g (f y - f j) := by
    refine (parallel_sum (a := d) h b c (fun y => g (f y - f i))).symm.trans ?_
    refine Eq.trans ?_ (parallel_sum_snd (a := d) h b c (fun y => g (f y - f j)))
    refine sum_congr rfl fun e m => congrArg g ?_
    have s : f i + f e.snd = f j + f e.fst :=
      q (square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))
    linear_combination -s
  have r := p a b c
  have ch : (3 : ZMod 3) = 0 := by decide
  have w : f j - f i = f z - f j := by linear_combination f j * ch - r
  have u : f z - f i = f i - f j := by linear_combination r - f i * ch
  have m : j ∈ G.neighborFinset i := by simpa
  have n : i ∈ G.neighborFinset j := by simpa using a.symm
  have s : z ∈ (G.neighborFinset i).erase j := mem_erase.mpr ⟨c.ne.symm, by simpa⟩
  have v : z ∈ (G.neighborFinset j).erase i := mem_erase.mpr ⟨b.ne.symm, by simpa⟩
  rw [← sum_erase_add _ _ m, ← sum_erase_add _ _ n, ← sum_erase_add _ _ s, ← sum_erase_add _ _ v,
    w, u, ← exterior, ← exterior, t]
  abel

private lemma ternary_shift_adj (h : G.IsSRGWith 99 14 1 2) (a : G.Adj i j) :
    Ternary.shift G f (f i) i = Ternary.shift G f (f j) j := by
  have t (r : ZMod 3) :
      (G.adjMatrix ℤ *ᵥ Ternary.color f (f i + r)) i =
      (G.adjMatrix ℤ *ᵥ Ternary.color f (f j + r)) j := by
    simpa only [_root_.SimpleGraph.adjMatrix_mulVec_apply, Ternary.color, sub_eq_iff_eq_add',
      add_comm r] using ternary_edge_transport p q h a (fun x => if x = r then 1 else 0)
  have z := t 0
  simp only [add_zero] at z
  have s (x : V) :
      (G.adjMatrix ℤ *ᵥ Ternary.color f (f x)) x -
        (G.adjMatrix ℤ *ᵥ Ternary.color f (f x + 1)) x = 3 * Ternary.shift G f (f x) x - 4 := by
    have e : f x ≠ f x + 1 := by simp
    rw [Ternary.neighbor_difference p h, Ternary.shift_else e]
    simp [Ternary.color, e]
  have b := s i
  rw [z, t 1, s j] at b
  omega

theorem ternary_shift_constant (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    Ternary.shift G f (f x) x = Ternary.shift G f (f y) y := by
  by_cases e : x = y
  · rw [e]
  by_cases a : G.Adj x y
  · exact ternary_shift_adj p q h a
  obtain ⟨z,m⟩ := card_pos.mp (show 0 < (common G x y).card from
    (two h (mem_across.mpr ⟨e,a⟩)).symm ▸ (by decide : 0 < 2))
  exact (ternary_shift_adj p q h (mem_common.mp m).1).trans
    (ternary_shift_adj p q h (mem_common.mp m).2).symm

theorem ternary_label_constant (h : G.IsSRGWith 99 14 1 2) (x y : V) : f x = f y := by
  by_contra n
  let d := Ternary.shift G f (f x) x
  have shift (i : ZMod 3) : Ternary.shift G f i = d • Ternary.color f i := by
    funext w
    by_cases e : f w = i
    · subst i
      simpa [Ternary.color] using ternary_shift_constant p q h w x
    simp [Ternary.shift_else e, Ternary.color, e]
  have r (i j : ZMod 3) (w : V) :
      3 * d * (3 * d - 7) * (Ternary.color f i w - Ternary.color f j w) =
        2 * (Ternary.size f i - Ternary.size f j) := by
    have a := Ternary.residual_difference p h i j w
    have b := Ternary.neighbor_difference p h i j w
    simp only [Ternary.residual, shift, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at a b
    linear_combination a - 3 * d * b
  have a := r (f x) (f y) x
  have b := r (f x) (f y) y
  simp [Ternary.color, n, Ne.symm n] at a b
  have z : d = 0 := by
    have t : d * (3 * d - 7) = 0 := by linarith only [a,b]
    rcases mul_eq_zero.mp t with t|t
    · exact t
    omega
  have eq (i j : ZMod 3) : Ternary.size f i = Ternary.size f j := by
    have v := r i j x
    rw [z,mul_zero,zero_mul,zero_mul] at v
    omega
  apply Ternary.no_flat p h
  · intro i
    have k := Ternary.size_total h f
    rw [sum_congr rfl fun j _ => eq j i, sum_const, card_univ, ZMod.card] at k
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at k
    omega
  exact fun i w => by rw [shift, z, zero_smul]; rfl

omit p q

theorem ternary_square_kernel (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 3) :
    ternarySquare G f = 0 ↔ ∀ x y, f x = f y := by
  constructor
  · intro r
    apply ternary_label_constant _ _ h
    · intro x y z a b c
      have t := ternary_square_edge h f a b c
      rw [r, Matrix.zero_apply] at t
      exact neg_eq_zero.mp t.symm
    · intro x u y v e
      have t := ternary_square_off h f e
      rw [r, Matrix.zero_apply] at t
      exact sub_eq_zero.mp t.symm
  intro r
  have e : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → f x + f y + f z = 0 := by
    intro x y z _ _ _
    have t : (3 : ZMod 3) = 0 := by decide
    rw [r y x, r z x]
    linear_combination f x * t
  ext i j
  rw [Matrix.zero_apply]
  by_cases a : i = j
  · rw [a]
    exact (ternary_square_entries e h).2.1 _
  by_cases b : G.Adj i j
  · exact (ternary_square_entries e h).2.2 b
  obtain ⟨u,v,k,m⟩ := card_eq_two.mp (two h (mem_across.mpr ⟨a,b⟩))
  rw [ternary_square_at, m, sum_pair k, ite_eq_right b, r i u, r j v, sub_self, zero_add]

theorem ternary_square_injective (h : G.IsSRGWith 99 14 1 2) (f g : V → ZMod 3) :
    ternarySquare G f = ternarySquare G g ↔ ∃ c : ZMod 3, ∀ x, f x = g x + c := by
  have d : ternarySquare G f - ternarySquare G g = ternarySquare G (f - g) := by
    ext x y
    simp only [Matrix.sub_apply, ternary_square_at, Pi.sub_apply, sum_sub_distrib]
    split <;> abel
  rw [← sub_eq_zero, d, ternary_square_kernel h]
  constructor
  · intro e
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by rw [h.card]; decide : 0 < Fintype.card V)
    exact ⟨(f - g) x, fun y => sub_eq_iff_eq_add'.mp (e y x)⟩
  rintro ⟨c,t⟩ x y
  simp [t]

noncomputable def ternarySquareMap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Ternary.labels G →ₗ[ZMod 3] Matrix V V (ZMod 3) where
  toFun c := ternarySquare G c.val
  map_add' c d := by
    ext i j
    simp only [Matrix.add_apply, ternary_square_at, Submodule.coe_add, Pi.add_apply, sum_add_distrib]
    split <;> abel
  map_smul' r c := by
    ext i j
    simp only [RingHom.id_apply, Matrix.smul_apply, ternary_square_at, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul, ← mul_sum]
    split <;> ring

theorem ternary_square_image (h : G.IsSRGWith 99 14 1 2) {X : Matrix V V (ZMod 3)}
    (r : X ∈ LinearMap.range (ternarySquareMap G)) :
    X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ ⦃i j⦄, G.Adj i j → X i j = 0) ∧
    (∀ ⦃i u j v⦄, circuit G i u j v → X i j = -X u v) ∧ A * X + X * A + X = 0 ∧
    ∀ Y : Matrix V V (ZMod 3), (∀ ⦃i j⦄, G.Adj i j → Y i j = 0) →
      A * Y + Y * A + Y = 0 → (X * Y).trace = 0 := by
  obtain ⟨c,rfl⟩ := r
  have t : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c.val x + c.val y + c.val z = 0 :=
    fun _ _ _ a b d => Ternary.line_sum c a b d
  obtain ⟨s,a,b⟩ := ternary_square_entries t h
  exact ⟨s,a,b,fun _ _ _ _ e => (ternary_square_value h c.val e).2,
    ternary_square_equation t h,ternary_square_radical t h⟩

theorem ternary_square_rank (h : G.IsSRGWith 99 14 1 2) :
    let r := Module.finrank (ZMod 3) (LinearMap.range (ternarySquareMap G))
    r + 1 = Module.finrank (ZMod 3) (Ternary.labels G) ∧
    r + (Ternary.incidence G).rank = 98 ∧
    2 * r + (Ternary.lineGram G).rank = 44 := by
  let o : Ternary.labels G := ⟨1,Ternary.one_label G⟩
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by rw [h.card]; decide : 0 < Fintype.card V)
  have n : o ≠ 0 := fun e => one_ne_zero (congrFun (congrArg Subtype.val e) x : (1 : ZMod 3) = 0)
  have k : LinearMap.ker (ternarySquareMap G) = Submodule.span (ZMod 3) {o} := by
    ext c
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change ternarySquare G c.val = 0 ↔ _
    rw [ternary_square_kernel h]
    constructor
    · intro t
      refine ⟨c.val x, Subtype.ext (funext fun y => ?_)⟩
      change c.val x * 1 = c.val y
      rw [mul_one, t]
    rintro ⟨r,rfl⟩ i j
    rfl
  have t := (ternarySquareMap G).finrank_range_add_finrank_ker
  rw [k, finrank_span_singleton n] at t
  have s := (Ternary.incidence G).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, h.card, finrank_range_mulVecLin] at s
  change (Ternary.incidence G).rank + Module.finrank (ZMod 3) (Ternary.labels G) = 99 at s
  have r := Ternary.rank_identity h
  exact ⟨t, by omega, by omega⟩

include p

private lemma ternary_adj (h : G.IsSRGWith 99 14 1 2) : A *ᵥ f = (2 : ZMod 3) • f := by
  funext x
  rw [G.adjMatrix_mulVec_apply, ternary_square_neighbor p h]
  rfl

private lemma ternary_cross (h : G.IsSRGWith 99 14 1 2) :
    J * diagonal f * A = (2 : ZMod 3) • (J * diagonal f) ∧
      A * diagonal f * J = (2 : ZMod 3) • (diagonal f * J) := by
  constructor
  · ext i j
    simp [Matrix.mul_diagonal, _root_.SimpleGraph.mul_adjMatrix_apply, ternary_square_neighbor p h]
  · rw [Matrix.mul_assoc]
    ext i j
    simp [Matrix.diagonal_mul, _root_.SimpleGraph.adjMatrix_mul_apply, ternary_square_neighbor p h]

theorem ternary_square_split (h : G.IsSRGWith 99 14 1 2) :
    let B := (A + 1) * diagonal f * (A + 1)
    ternarySquare G f = faceLift G f + B ∧ A * B = 0 ∧ B * A = 0 := by
  have sq : A * A = (2 : ZMod 3) • J - A := by
    rw [face_adj_square h, show ((14 : ℕ) : ZMod 3) = 2 by decide, sub_self, zero_smul, zero_add]
  have l : A * (A + 1) = (2 : ZMod 3) • J := by
    rw [Matrix.mul_add, sq, Matrix.mul_one, sub_add_cancel]
  have r : (A + 1) * A = (2 : ZMod 3) • J := by
    rw [Matrix.add_mul, sq, Matrix.one_mul, sub_add_cancel]
  have z (M : Matrix V V (ZMod 3)) : (2 : ZMod 3) • M + M = 0 := by
    calc
      _ = (3 : ZMod 3) • M := by module
      _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_smul]
  have t : (2 : ZMod 3) • f + A *ᵥ f = f := by
    rw [ternary_adj p h, ← add_smul, show (2 + 2 : ZMod 3) = 1 by decide, one_smul]
  obtain ⟨c,d⟩ := ternary_cross p h
  refine ⟨?_,?_,?_⟩
  · simp only [ternarySquare, faceLift, faceShift, t, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul]
    linear_combination (norm := module) -z (A * diagonal f * A)
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_add, c, Matrix.mul_one, z, smul_zero]
  · rw [Matrix.mul_assoc, r, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, Matrix.add_mul, d, z,
      smul_zero]

theorem ternary_square_gradient (h : G.IsSRGWith 99 14 1 2) :
    A * ternarySquare G f - ternarySquare G f * A = faceFar G f ∧
    ternarySquare G f = -(A * faceLift G f + faceLift G f * A) := by
  have t : faceOperator G 14 f = f := by
    rw [faceOperator, ternary_adj p h, show ((14 : ℕ) : ZMod 3) = 2 by decide, ← add_smul,
      show (2 + 2 : ZMod 3) = 1 by decide, one_smul]
  obtain ⟨s,a,b⟩ := ternary_square_split p h
  constructor
  · rw [s, Matrix.mul_add, a, Matrix.add_mul (faceLift G f), b, add_zero, add_zero,
      face_lift_commute h, t]
  · have u := ternary_square_equation p h
    rw [s, Matrix.mul_add, a, Matrix.add_mul (faceLift G f), b, add_zero, add_zero] at u
    rw [s]
    exact eq_neg_of_add_eq_zero_right u

theorem ternary_square_recovery (h : G.IsSRGWith 99 14 1 2) (e : ¬ G.Adj i j) :
    (A * ternarySquare G f - ternarySquare G f * A) i j = f j - f i := by
  rw [(ternary_square_gradient p h).1]
  simp only [faceFar, faceDiff, Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, _root_.SimpleGraph.adjMatrix_apply, ite_eq_right e, zero_mul,
    mul_zero, sub_zero]

theorem ternary_square_projector (h : G.IsSRGWith 99 14 1 2) :
    let P := Ternary.plane G
    ternarySquare G f = (2 : ZMod 3) • (P * diagonal f * P) - (P * diagonal f + diagonal f * P) ∧
    P * ternarySquare G f - ternarySquare G f * P = diagonal f * P - P * diagonal f := by
  have sq : A * A = (2 : ZMod 3) • J - A := by
    rw [face_adj_square h, show ((14 : ℕ) : ZMod 3) = 2 by decide, sub_self, zero_smul, zero_add]
  have t : J *ᵥ f = 0 := by
    have a := congrArg (fun M => M *ᵥ f) sq
    simp only [← mulVec_mulVec, ternary_adj p h, Matrix.mulVec_smul, Matrix.sub_mulVec,
      Matrix.smul_mulVec] at a
    rw [smul_smul, show (2 * 2 : ZMod 3) = 1 by decide, one_smul,
      eq_sub_iff_add_eq] at a
    have b : (2 : ZMod 3) • (J *ᵥ f) = 0 := by
      rw [← a, add_comm]
      calc
        _ = (3 : ZMod 3) • f := by module
        _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_smul]
    exact (smul_eq_zero.mp b).resolve_left (by decide)
  have o : J * diagonal f * J = 0 := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, mulVec, dotProduct] using congrFun t i
  have z : J * diagonal f + diagonal f * J = N := by
    ext i j
    simp [add_comm]
  obtain ⟨a,b⟩ := ternary_cross p h
  let P := Ternary.plane G
  have u : ternarySquare G f = (2 : ZMod 3) • (P * diagonal f * P) -
      (P * diagonal f + diagonal f * P) := by
    apply sub_eq_zero.mp
    calc
      _ = (3 : ZMod 3) • ((2 : ZMod 3) • N - A * diagonal f * A) := by
        simp only [P, Ternary.plane, Matrix.sub_mul, Matrix.mul_sub, a,b,o, ternarySquare,
          faceShift, ← z]
        module
      _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_smul]
  refine ⟨u,?_⟩
  have i : P * P = P := Ternary.plane_square h
  rw [u]
  change P * _ - _ * P = diagonal f * P - P * diagonal f
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc, i]
  rw [← Matrix.mul_assoc P P, i, ← Matrix.mul_assoc P P, i]
  module

end Conway99.Correspondence
