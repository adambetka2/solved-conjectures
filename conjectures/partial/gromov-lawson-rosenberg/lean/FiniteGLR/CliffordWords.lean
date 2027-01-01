module

public import FiniteGLR.Statement
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Invariants

@[expose] public section

set_option autoImplicit false
noncomputable section

open Module

namespace FiniteGLR

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def BiInvariant (s : Multiset (End ℝ V)) (a : End ℝ V) : Prop :=
  s.map (a * ·) = s ∧ s.map (· * a) = s

def SquareTrace (s : Multiset (End ℝ V)) : ℝ :=
  (s.map (fun x => LinearMap.trace ℝ V (x * x))).sum

structure Words (V : Type) [AddCommGroup V] [Module ℝ V] where
  even : Multiset (End ℝ V)
  odd : Multiset (End ℝ V)
  even_neg : even.map Neg.neg = even
  odd_neg : odd.map Neg.neg = odd
  unit : 1 ∈ even

namespace Words

variable (s : Words V) (a b : End ℝ V)

def all := s.even + s.odd

theorem mem_one : 1 ∈ s.all :=
  Multiset.mem_add.mpr (.inl s.unit)

theorem neg_all : s.all.map Neg.neg = s.all := by
  rw [all, Multiset.map_add, s.even_neg, s.odd_neg]

theorem neg_map (t : Multiset (End ℝ V)) (ht : t.map Neg.neg = t) :
    (t.map (a * ·)).map Neg.neg = t.map (a * ·) := by
  calc
    _ = (t.map Neg.neg).map (a * ·) := by simp [Multiset.map_map]
    _ = _ := by rw [ht]

def adjoin : Words V where
  even := s.even + s.odd.map (a * ·)
  odd := s.odd + s.even.map (a * ·)
  even_neg := by rw [Multiset.map_add, s.even_neg, neg_map a _ s.odd_neg]
  odd_neg := by rw [Multiset.map_add, s.odd_neg, neg_map a _ s.even_neg]
  unit := Multiset.mem_add.mpr (.inl s.unit)

theorem all_adjoin : (s.adjoin a).all = s.all + s.all.map (a * ·) := by
  simp only [all, adjoin, Multiset.map_add]
  ac_rfl

def Compatible : Prop :=
  (∀ x ∈ s.even, x * a = a * x) ∧ (∀ x ∈ s.odd, x * a = -(a * x))

theorem compatible_adjoin (hb : s.Compatible b) (h : a * b = -(b * a)) :
    (s.adjoin a).Compatible b := by
  constructor
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact hb.1 x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    rw [mul_assoc, hb.2 y hy, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact hb.2 x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    rw [mul_assoc, hb.1 y hy, ← mul_assoc, h, neg_mul, mul_assoc]

theorem adjoin_invariant (ha : s.Compatible a) (hs : a * a = 1 ∨ a * a = -1) :
    BiInvariant (s.adjoin a).all a := by
  have swap : s.all.map (· * a) = s.all.map (a * ·) := by
    have e : s.even.map (· * a) = s.even.map (a * ·) :=
      Multiset.map_congr rfl ha.1
    have o : s.odd.map (· * a) = (s.odd.map (a * ·)).map Neg.neg := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl ha.2
    rw [all, Multiset.map_add, Multiset.map_add, e, o, neg_map a _ s.odd_neg]
  have aa : (s.all.map (a * ·)).map (a * ·) = s.all := by
    rcases hs with hs | hs
    · simp [Multiset.map_map, ← mul_assoc, hs]
    · simpa [Multiset.map_map, ← mul_assoc, hs] using s.neg_all
  rw [all_adjoin]
  constructor
  · rw [Multiset.map_add, aa, add_comm]
  · have eq : (s.all.map (a * ·)).map (· * a) = (s.all.map (· * a)).map (a * ·) := by
      simp [Multiset.map_map, mul_assoc]
    rw [Multiset.map_add, eq, swap, aa, add_comm]

theorem keep_invariant (hb : BiInvariant s.all b)
    (h : b * a = a * b ∨ b * a = -(a * b)) :
    BiInvariant (s.adjoin a).all b := by
  rw [all_adjoin]
  constructor
  · rw [Multiset.map_add, hb.1]
    congr 1
    rcases h with h | h
    · calc
        _ = (s.all.map (b * ·)).map (a * ·) := by
          simp [Multiset.map_map, ← mul_assoc, h]
        _ = _ := by rw [hb.1]
    · calc
        _ = ((s.all.map (b * ·)).map (a * ·)).map Neg.neg := by
          simp [Multiset.map_map, ← mul_assoc, h]
        _ = _ := by rw [hb.1, neg_map a _ s.neg_all]
  · have eq : (s.all.map (a * ·)).map (· * b) = (s.all.map (· * b)).map (a * ·) := by
      simp [Multiset.map_map, mul_assoc]
    rw [Multiset.map_add, hb.2, eq, hb.2]

theorem square_add (t u : Multiset (End ℝ V)) :
    SquareTrace (t + u) = SquareTrace t + SquareTrace u := by
  rw [SquareTrace, Multiset.map_add, Multiset.sum_add]
  rfl

theorem square_adjoin (ha : s.Compatible a) {z : ℝ} (hz : a * a = z • (1 : End ℝ V)) :
    SquareTrace (s.adjoin a).even = SquareTrace s.even - z * SquareTrace s.odd ∧
    SquareTrace (s.adjoin a).odd = SquareTrace s.odd + z * SquareTrace s.even := by
  have e : SquareTrace (s.even.map (a * ·)) = z * SquareTrace s.even := by
    unfold SquareTrace
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
    apply congrArg Multiset.sum
    refine Multiset.map_congr rfl fun x hx => ?_
    dsimp only [Function.comp_apply]
    rw [mul_assoc, ← mul_assoc x, ha.1 x hx, ← mul_assoc, ← mul_assoc, hz,
      smul_mul_assoc, one_mul, smul_mul_assoc, map_smul, smul_eq_mul]
  have o : SquareTrace (s.odd.map (a * ·)) = -(z * SquareTrace s.odd) := by
    unfold SquareTrace
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_neg]
    apply congrArg Multiset.sum
    refine Multiset.map_congr rfl fun x hx => ?_
    dsimp only [Function.comp_apply]
    rw [mul_assoc, ← mul_assoc x, ha.2 x hx, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, hz,
      smul_mul_assoc, one_mul, smul_mul_assoc, map_neg, map_smul, smul_eq_mul]
  simp only [adjoin, square_add, e, o, sub_eq_add_neg, and_self]

def generate (s : Words V) : List (End ℝ V) → Words V
  | [] => s
  | x :: xs => generate (s.adjoin x) xs

def rotate : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, x, y => (x,y)
  | n+1, x, y => rotate n (x+y) (y-x)

theorem generate_trace (l : List (End ℝ V))
    (hs : ∀ x ∈ l, x * x = -1)
    (hc : ∀ x ∈ l, s.Compatible x)
    (hp : l.Pairwise (fun x y => x * y = -(y * x))) :
    (SquareTrace (s.generate l).even, SquareTrace (s.generate l).odd) =
      rotate l.length (SquareTrace s.even) (SquareTrace s.odd) := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hp⟩ := List.pairwise_cons.mp hp
    have hz : x * x = (-1 : ℝ) • (1 : End ℝ V) := by
      simpa only [neg_one_smul] using hs x List.mem_cons_self
    obtain ⟨he,ho⟩ := s.square_adjoin x (hc x List.mem_cons_self) hz
    rw [generate, ih _ (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      (fun y hy => s.compatible_adjoin x y (hc y (List.mem_cons_of_mem _ hy)) (hx y hy)) hp,
      he, ho, List.length_cons, rotate]
    simp [sub_eq_add_neg]

theorem generate_compatible (l : List (End ℝ V))
    (hb : s.Compatible b) (h : ∀ x ∈ l, x * b = -(b * x)) :
    (s.generate l).Compatible b := by
  induction l generalizing s with
  | nil => exact hb
  | cons x xs ih =>
    exact ih _ (s.compatible_adjoin x b hb (h x List.mem_cons_self))
      (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem generate_keep (l : List (End ℝ V))
    (hb : BiInvariant s.all b) (h : ∀ x ∈ l, b * x = x * b ∨ b * x = -(x * b)) :
    BiInvariant (s.generate l).all b := by
  induction l generalizing s with
  | nil => exact hb
  | cons x xs ih =>
    exact ih _ (s.keep_invariant x b hb (h x List.mem_cons_self))
      (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem generate_invariant (l : List (End ℝ V))
    (hs : ∀ x ∈ l, x * x = -1)
    (hc : ∀ x ∈ l, s.Compatible x)
    (hp : l.Pairwise (fun x y => x * y = -(y * x))) (hb : b ∈ l) :
    BiInvariant (s.generate l).all b := by
  induction l generalizing s with
  | nil => simp at hb
  | cons x xs ih =>
    obtain ⟨hx,hp⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (s.adjoin b).generate_keep b xs
        (s.adjoin_invariant b (hc b List.mem_cons_self) (.inr (hs b List.mem_cons_self)))
        (fun y hy => .inr (hx y hy))
    · exact ih _ (fun y hy => hs y (List.mem_cons_of_mem _ hy))
        (fun y hy => s.compatible_adjoin x y (hc y (List.mem_cons_of_mem _ hy)) (hx y hy)) hp hb

variable {G : Type} [Group G] [Fintype G] (ρ : Representation ℝ G V)

def matrices := (Finset.univ : Finset G).val.map ρ

def start : Words V where
  even := matrices ρ + (matrices ρ).map Neg.neg
  odd := 0
  even_neg := by simp [Multiset.map_add, Multiset.map_map, add_comm]
  odd_neg := by simp
  unit := Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨1, Finset.mem_univ _, map_one ρ⟩))

theorem start_compatible (ha : ∀ g, ρ g * a = a * ρ g) : (start ρ).Compatible a := by
  constructor
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact ha i
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hy
      rw [neg_mul, mul_neg, ha]
  · simp [start]

theorem start_invariant (g : G) : BiInvariant (start ρ).all (ρ g) := by
  have eq (e : Equiv.Perm G) :
      (Finset.univ : Finset G).val.map (fun x => ρ (e x)) = matrices ρ := by
    change Multiset.map (ρ ∘ (⇑e.toEmbedding)) _ = _
    rw [← Multiset.map_map, ← Finset.map_val, Finset.map_univ_equiv]
    rfl
  have left : (matrices ρ).map (ρ g * ·) = matrices ρ := by
    simpa [matrices, Multiset.map_map, map_mul] using eq (Equiv.mulLeft g)
  have right : (matrices ρ).map (· * ρ g) = matrices ρ := by
    simpa [matrices, Multiset.map_map, map_mul] using eq (Equiv.mulRight g)
  have ln : ((matrices ρ).map Neg.neg).map (ρ g * ·) =
      ((matrices ρ).map (ρ g * ·)).map Neg.neg := by simp [Multiset.map_map]
  have rn : ((matrices ρ).map Neg.neg).map (· * ρ g) =
      ((matrices ρ).map (· * ρ g)).map Neg.neg := by simp [Multiset.map_map]
  simp only [BiInvariant, all, start, add_zero, Multiset.map_add, ln, rn, left, right, and_self]

theorem odd_square_trace [FiniteDimensional ℝ V] (hg : Odd (Nat.card G)) :
    SquareTrace (start ρ).even =
      2 * Fintype.card G * (finrank ℝ ρ.invariants : ℝ) := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
  let _ : Invertible (Fintype.card G : ℝ) := invertibleOfNonzero hcard
  have ht := ρ.isProj_averageMap.trace
  have proj : ρ.averageMap = (Fintype.card G : ℝ)⁻¹ • ∑ g, ρ g := by
    simp [Representation.averageMap, GroupAlgebra.average, invOf_eq_inv, map_sum]
  rw [proj, map_smul, map_sum, smul_eq_mul, inv_mul_eq_div, div_eq_iff hcard] at ht
  have hsum : SquareTrace (matrices ρ) = ∑ g, LinearMap.trace ℝ V (ρ g) := by
    unfold SquareTrace matrices
    rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    change (∑ g, LinearMap.trace ℝ V (ρ g * ρ g)) = _
    simp_rw [← map_mul, ← pow_two]
    exact Equiv.sum_comp (powCoprime (Nat.coprime_two_right.mpr hg))
      (fun g => LinearMap.trace ℝ V (ρ g))
  have neg : SquareTrace ((matrices ρ).map Neg.neg) = SquareTrace (matrices ρ) := by
    simp [SquareTrace, Multiset.map_map]
  change SquareTrace (matrices ρ + (matrices ρ).map Neg.neg) = _
  rw [square_add, neg, hsum, ht]
  ring

end Words

namespace SpinModule

variable {n : ℕ} {G : Type} [Group G] (A : SpinModule G n V)

theorem c_square (i : Fin n) : A.c i * A.c i = -1 :=
  LinearMap.ext (A.neg_sq i)

theorem grading_square : A.grading * A.grading = 1 :=
  LinearMap.ext A.grade_sq

theorem cliff_skew (i j : Fin n) (h : i ≠ j) : A.c i * A.c j = -(A.c j * A.c i) :=
  LinearMap.ext (A.skew i j h)

theorem grading_skew (i : Fin n) : A.c i * A.grading = -(A.grading * A.c i) := by
  rw [show A.grading * A.c i = -(A.c i * A.grading) from LinearMap.ext (A.odd i), neg_neg]

theorem act_commute (a : G) (i : Fin n) : A.act a * A.c i = A.c i * A.act a :=
  LinearMap.ext (A.act_cliff a i)

theorem act_commute_grade (a : G) : A.act a * A.grading = A.grading * A.act a :=
  LinearMap.ext (A.act_grade a)

variable [Fintype G]

def orbit : Multiset (End ℝ V) :=
  (((Words.start A.act).generate (List.ofFn A.c)).adjoin A.grading).all

theorem orbit_one : 1 ∈ A.orbit := Words.mem_one _

private theorem to_grading :
    ((Words.start A.act).generate (List.ofFn A.c)).Compatible A.grading := by
  apply Words.generate_compatible _ _ _ (Words.start_compatible _ _ A.act_commute_grade)
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact A.grading_skew i

omit [Fintype G] in
private theorem list_square : ∀ x ∈ List.ofFn A.c, x * x = -1 := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact A.c_square i

private theorem list_compatible : ∀ x ∈ List.ofFn A.c, (Words.start A.act).Compatible x := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact Words.start_compatible _ _ (fun g => A.act_commute g i)

omit [Fintype G] in
private theorem list_pairwise :
    (List.ofFn A.c).Pairwise (fun x y => x * y = -(y * x)) :=
  List.pairwise_ofFn.mpr fun i j hij => A.cliff_skew i j hij.ne

theorem orbit_act (g : G) : BiInvariant A.orbit (A.act g) := by
  apply Words.keep_invariant _ _ _ _ (.inl (A.act_commute_grade g))
  apply Words.generate_keep _ _ _ (Words.start_invariant _ g)
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact .inl (A.act_commute g i)

theorem orbit_grade : BiInvariant A.orbit A.grading :=
  Words.adjoin_invariant _ _ A.to_grading (.inl A.grading_square)

theorem orbit_cliff (i : Fin n) : BiInvariant A.orbit (A.c i) := by
  apply Words.keep_invariant _ _ _ _ (.inr (A.grading_skew i))
  exact Words.generate_invariant _ _ _ A.list_square A.list_compatible A.list_pairwise
    (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem orbit_square_trace [FiniteDimensional ℝ V] (hg : Odd (Nat.card G)) :
    SquareTrace A.orbit =
      2 * (Words.rotate n (2 * Fintype.card G * (finrank ℝ A.act.invariants : ℝ)) 0).1 := by
  let s := (Words.start A.act).generate (List.ofFn A.c)
  have he := (Words.start A.act).generate_trace (List.ofFn A.c) A.list_square
    A.list_compatible A.list_pairwise
  have zero : SquareTrace (Words.start A.act).odd = 0 := by simp [Words.start,SquareTrace]
  rw [List.length_ofFn, Words.odd_square_trace A.act hg, zero] at he
  have hs : A.grading * A.grading = (1 : ℝ) • (1 : End ℝ V) := by
    rw [one_smul, A.grading_square]
  obtain ⟨h₁,h₂⟩ := s.square_adjoin A.grading A.to_grading hs
  change SquareTrace ((s.adjoin A.grading).even + (s.adjoin A.grading).odd) = _
  rw [Words.square_add, h₁, h₂, ← he]
  change _ = 2 * SquareTrace s.even
  ring

theorem five_square_trace [FiniteDimensional ℝ V] (A : SpinModule G 5 V)
    (hg : Odd (Nat.card G)) :
    SquareTrace A.orbit = -16 * Fintype.card G * (finrank ℝ A.act.invariants : ℝ) := by
  rw [A.orbit_square_trace hg]
  simp only [Words.rotate]
  ring

end SpinModule

end FiniteGLR
end
