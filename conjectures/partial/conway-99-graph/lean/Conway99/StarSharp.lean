module

public import Conway99.StarDefect

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y u v i j k c : V}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "ℓ" => loads V
local notation "d" => impulse x y u v

noncomputable def sideMeets (w : circuit G x u y v) : ℚ :=
  met (Walk.of w.rev) + met (Walk.of w) + met (Walk.of w.rot.rot) + met (Walk.of w.rot.rot.rev)

lemma sides_total (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    (∑ i, ∑ k, if ¬ cornerSide x y u v i ∧ ¬ cornerSide x y u v k then
      A i k * ((A i x + A i y) * (A k u + A k v)) * (tripleWalk G u v i * tripleWalk G x y k)
        else 0) ≤ sideMeets w := by
  have t (i : V) (c : ¬ cornerSide x y u v i) : i ≠ x ∧ i ≠ y ∧ i ≠ u ∧ i ≠ v := by
    simpa only [cornerSide,not_or] using c
  have a := side_pairs h w (fun i => ¬ cornerSide x y u v i) t
  have b := side_pairs h w.rev (fun i => ¬ cornerSide x y u v i) fun i c =>
    ⟨(t i c).1,(t i c).2.1,(t i c).2.2.2,(t i c).2.2.1⟩
  have e := side_pairs h w.rot.rot.rev (fun i => ¬ cornerSide x y u v i) fun i c =>
    ⟨(t i c).2.1,(t i c).1,(t i c).2.2.1,(t i c).2.2.2⟩
  have f := side_pairs h w.rot.rot (fun i => ¬ cornerSide x y u v i) fun i c =>
    ⟨(t i c).2.1,(t i c).1,(t i c).2.2.2,(t i c).2.2.1⟩
  have s : (∑ i, ∑ k, if ¬ cornerSide x y u v i ∧ ¬ cornerSide x y u v k then
      A i k * ((A i x + A i y) * (A k u + A k v)) * (tripleWalk G u v i * tripleWalk G x y k)
        else 0) =
      (∑ i, ∑ k, if ¬ cornerSide x y u v i ∧ ¬ cornerSide x y u v k then A i k * (A i x * A k u) *
        (tripleWalk G u v i * tripleWalk G x y k) else 0) +
      (∑ i, ∑ k, if ¬ cornerSide x y u v i ∧ ¬ cornerSide x y u v k then A i k * (A i x * A k v) *
        (tripleWalk G v u i * tripleWalk G x y k) else 0) +
      (∑ i, ∑ k, if ¬ cornerSide x y u v i ∧ ¬ cornerSide x y u v k then A i k * (A i y * A k u) *
        (tripleWalk G u v i * tripleWalk G y x k) else 0) +
      (∑ i, ∑ k, if ¬ cornerSide x y u v i ∧ ¬ cornerSide x y u v k then A i k * (A i y * A k v) *
        (tripleWalk G v u i * tripleWalk G y x k) else 0) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [triple_swap u v i,triple_swap x y k]
    split <;> ring
  rw [s,sideMeets]
  exact (add_le_add (add_le_add (add_le_add a b) e) f).trans (le_of_eq (by
    change met (Walk.of w.rev) + met (Walk.of w) + met (Walk.of w.rot.rot) +
      met (Walk.of w.rot.rot.rev) = _
    rfl))

theorem mark_form (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    0 ≤ 15 * (markDefect G x u y v ⬝ᵥ markDefect G x u y v +
      (A *ᵥ ℓ d) ⬝ᵥ markDefect G x u y v) +
        (A *ᵥ markDefect G x u y v) ⬝ᵥ markDefect G x u y v + 2 * sideMeets w := by
  let m := markDefect G x u y v
  let s (i : V) : ℚ := A i x + A i y
  let r (i : V) : ℚ := A i u + A i v
  let C (i k : V) : ℚ := if s i = 0 ∧ r i = 0 then m i ^ 2 + m i * |m i| * (s k - r k) else 0
  let g (i k : V) : ℚ := if ¬ cornerSide x y u v i ∧ ¬ cornerSide x y u v k then
    A i k * (s i * r k) * (tripleWalk G u v i * tripleWalk G x y k) else 0
  have tw (a b i : V) : 0 ≤ tripleWalk G a b i := sum_nonneg fun j _ => sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _))
      (adj_nonneg_rat _ _)) (mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _))
  have mz {i : V} (c : cornerSide x y u v i) : m i = 0 := corner_zero h w c
  have near {i k : V} (c : cornerSide x y u v i) (e : G.Adj k i) : ¬ (s k = 0 ∧ r k = 0) := by
    rintro ⟨p,q⟩
    have o : A k i = 1 := by simp [e]
    have a1 := adj_nonneg_rat (G := G) k x
    have a2 := adj_nonneg_rat (G := G) k y
    have a3 := adj_nonneg_rat (G := G) k u
    have a4 := adj_nonneg_rat (G := G) k v
    change A k x + A k y = 0 at p
    change A k u + A k v = 0 at q
    rcases c with rfl|rfl|rfl|rfl <;> linarith only [o,p,q,a1,a2,a3,a4]
  have pair (i k : V) : 0 ≤ 2 * (A i k * m k * m i) + A i k * C i k + A k i * C k i +
      2 * g i k + 2 * g k i := by
    rcases adj_cases (G := G) i k with ⟨n,z⟩|⟨e,z⟩
    · have z' : A k i = 0 := by rw [adj_flip_rat]; exact z
      have g1 : g i k = 0 := by
        change (if _ then _ else _) = _
        rw [z]; split <;> ring
      have g2 : g k i = 0 := by
        change (if _ then _ else _) = _
        rw [z']; split <;> ring
      rw [z,z',g1,g2]; norm_num
    · have z' : A k i = 1 := by rw [adj_flip_rat]; exact z
      by_cases ci : cornerSide x y u v i
      · have g1 : g i k = 0 := ite_eq_right fun t => t.1 ci
        have g2 : g k i = 0 := ite_eq_right fun t => t.2 ci
        have c1 : C i k = 0 := by
          change (if _ then _ else _) = _
          rw [mz ci]; simp
        have c2 : C k i = 0 := ite_eq_right (near ci e.symm)
        rw [g1,g2,c1,c2,mz ci]; norm_num
      by_cases ck : cornerSide x y u v k
      · have g1 : g i k = 0 := ite_eq_right fun t => t.2 ck
        have g2 : g k i = 0 := ite_eq_right fun t => t.1 ck
        have c1 : C k i = 0 := by
          change (if _ then _ else _) = _
          rw [mz ck]; simp
        have c2 : C i k = 0 := ite_eq_right (near ck e)
        rw [g1,g2,c1,c2,mz ck]; norm_num
      have t := pair_cost (mark_kind h w ci) (mark_kind h w ck) (tw _ _ _) (tw _ _ _) (tw _ _ _)
        (tw _ _ _)
      have g1 : g i k = s i * r k * (tripleWalk G u v i * tripleWalk G x y k) := by
        change (if _ then _ else _) = _
        rw [ite_eq_left ⟨ci,ck⟩,z]; ring
      have g2 : g k i = s k * r i * (tripleWalk G u v k * tripleWalk G x y i) := by
        change (if _ then _ else _) = _
        rw [ite_eq_left ⟨ck,ci⟩,z']; ring
      rw [z,z',g1,g2]
      change 0 ≤ 2 * (m i * m k) + C i k + C k i +
        2 * (s i * r k * (tripleWalk G u v i * tripleWalk G x y k)) +
          2 * (s k * r i * (tripleWalk G u v k * tripleWalk G x y i)) at t
      linarith only [t]
  have total := sum_nonneg fun i (_ : i ∈ univ) => sum_nonneg fun k (_ : k ∈ univ) => pair i k
  have flip (F : V → V → ℚ) : (∑ i, ∑ k, F k i) = ∑ i, ∑ k, F i k := sum_comm
  have f1 := flip fun i k => A i k * C i k
  have f2 := flip g
  simp only [sum_add_distrib,← mul_sum] at total
  rw [f1,f2] at total
  have mm : (A *ᵥ m) ⬝ᵥ m = ∑ i, ∑ k, A i k * m k * m i := by
    simp only [dotProduct,mulVec,sum_mul]
  have sides : (∑ i, ∑ k, g i k) ≤ sideMeets w := sides_total h w
  have cost (i : V) : (∑ k, A i k * C i k) ≤ 15 * (m i * m i + (A *ᵥ ℓ d) i * m i) := by
    by_cases ci : cornerSide x y u v i
    · have z (k : V) : C i k = 0 := by
        change (if _ then _ else _) = _
        rw [mz ci]; simp
      simp only [z,mz ci]
      norm_num
    have im : (A *ᵥ ℓ d) i = s i - r i := by
      rw [impulse_near]
      change _ = (A i x + A i y) - (A i u + A i v)
      ring
    rw [im]
    have q := mark_kind h w ci
    change MarkKind (s i) (r i) (m i) (tripleWalk G x y i) (tripleWalk G u v i) at q
    by_cases f : s i = 0 ∧ r i = 0
    · have z (k : V) : A i k * C i k = m i ^ 2 * A i k + m i * |m i| *
          ((A i k * A k x + A i k * A k y) - (A i k * A k u + A i k * A k v)) := by
        change A i k * (if _ then _ else _) = _
        rw [ite_eq_left f]
        change A i k * (m i ^ 2 + m i * |m i| * ((A k x + A k y) - (A k u + A k v))) = _
        ring
      have c := ci
      simp only [cornerSide,not_or] at c
      have n {a b : V} (e : A i a + A i b = 0) : ¬ G.Adj i a ∧ ¬ G.Adj i b := by
        have a1 := adj_nonneg_rat (G := G) i a
        have a2 := adj_nonneg_rat (G := G) i b
        constructor <;> intro l
        · have o : A i a = 1 := by simp [l]
          linarith only [o,e,a1,a2]
        · have o : A i b = 1 := by simp [l]
          linarith only [o,e,a1,a2]
      simp only [z,sum_add_distrib,sum_sub_distrib,← mul_sum]
      rw [degree_sum h,near_count h c.1 (n f.1).1,near_count h c.2.1 (n f.1).2,
        near_count h c.2.2.1 (n f.2).1,near_count h c.2.2.2 (n f.2).2,f.1,f.2]
      nlinarith only [sq_nonneg (m i)]
    · have z (k : V) : C i k = 0 := ite_eq_right f
      simp only [z,mul_zero,sum_const_zero]
      rcases q with ⟨a,b,_⟩|⟨a,b,e,n⟩|⟨a,b,e,n⟩|⟨a,b,e⟩
      · exact (f ⟨a,b⟩).elim
      · rw [a,b,e]; rcases n with n|n <;> rw [n] <;> norm_num
      · rw [a,b,e]; rcases n with n|n <;> rw [n] <;> norm_num
      · rw [e]; norm_num
  have all := sum_le_sum (s := univ) fun i _ => cost i
  rw [← mul_sum,sum_add_distrib] at all
  change 0 ≤ 15 * (m ⬝ᵥ m + (A *ᵥ ℓ d) ⬝ᵥ m) + (A *ᵥ m) ⬝ᵥ m + 2 * sideMeets w
  rw [mm]
  simp only [dotProduct]
  linarith only [total,all,sides]

theorem star_square_sharp (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    82/99 * ((A *ᵥ ℓ d) ⬝ᵥ ℓ (Q (A * d * A))) - 7024/297 - 8/297 * sideMeets w ≤
      entryPair (starPart G (A * d * A)) (starPart G (A * d * A)) := by
  let t := ℓ d
  let a := A *ᵥ t
  let m := markDefect G x u y v
  let q := ℓ (Q (A * d * A))
  obtain ⟨tt,at',tz,aa⟩ := mark_values h w
  have e : q = (2/3 : ℚ) • (a - t - m) := funext fun i => trim_marks h w i
  have qz : (∑ i, q i) = 0 := trim_total h _
  have mt : m ⬝ᵥ t = 0 := sum_eq_zero fun i _ => (defect_bound h w i).1
  have sym (f k : V → ℚ) : (A *ᵥ f) ⬝ᵥ k = f ⬝ᵥ (A *ᵥ k) := by
    rw [dotProduct_mulVec,← mulVec_transpose,adjMatrix_transpose]
  have o : onesMatrix V *ᵥ t = 0 := by
    funext i
    rw [mulVec,dotProduct]
    simpa [onesMatrix] using tz
  have s : A *ᵥ a = (12 : ℚ) • t - a := by
    change A *ᵥ (A *ᵥ t) = _
    rw [mulVec_mulVec,adjMatrix_sq_rat h,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,o]
    module
  have at2 : a ⬝ᵥ t = -8 := at'
  have tt2 : t ⬝ᵥ t = 4 := tt
  have aa2 : a ⬝ᵥ a = 56 := aa
  have aq : a ⬝ᵥ q = 2/3 * (64 - a ⬝ᵥ m) := by
    rw [e]
    simp only [dotProduct_smul,dotProduct_sub,smul_eq_mul]
    linear_combination 2/3 * aa2 - 2/3 * at2
  have qq : q ⬝ᵥ q = 4/9 * (76 + m ⬝ᵥ m - 2 * (a ⬝ᵥ m)) := by
    rw [e]
    simp only [smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,smul_eq_mul]
    rw [dotProduct_comm t a,dotProduct_comm m a,dotProduct_comm t m,mt]
    linear_combination 4/9 * aa2 - 8/9 * at2 + 4/9 * tt2
  have ma : (A *ᵥ m) ⬝ᵥ a = -(a ⬝ᵥ m) := by
    rw [sym,s,dotProduct_sub,dotProduct_smul,mt,dotProduct_comm m a,smul_zero,zero_sub]
  have mt' : (A *ᵥ m) ⬝ᵥ t = a ⬝ᵥ m := by rw [sym,dotProduct_comm]
  have eq : (A *ᵥ q) ⬝ᵥ q = 4/9 * (-272 + 4 * (a ⬝ᵥ m) + (A *ᵥ m) ⬝ᵥ m) := by
    rw [e]
    simp only [mulVec_smul,mulVec_sub]
    rw [s]
    simp only [smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,smul_eq_mul]
    change 2/3 * (2/3 * (12 * (t ⬝ᵥ a) - a ⬝ᵥ a - a ⬝ᵥ a - (A *ᵥ m) ⬝ᵥ a) -
      2/3 * (12 * (t ⬝ᵥ t) - a ⬝ᵥ t - a ⬝ᵥ t - (A *ᵥ m) ⬝ᵥ t) -
        2/3 * (12 * (t ⬝ᵥ m) - a ⬝ᵥ m - a ⬝ᵥ m - (A *ᵥ m) ⬝ᵥ m)) = _
    rw [ma,mt',dotProduct_comm t a,dotProduct_comm t m,mt,at2,tt2,aa2]
    ring
  have f := mark_form h w
  change 0 ≤ 15 * (m ⬝ᵥ m + a ⬝ᵥ m) + (A *ᵥ m) ⬝ᵥ m + 2 * sideMeets w at f
  rw [star_value h]
  change 82/99 * (a ⬝ᵥ q) - 7024/297 - _ ≤ 2 * ((starInverse G *ᵥ q) ⬝ᵥ q)
  rw [inverse_value qz]
  linarith only [qq,aq,eq,f]

end Conway99.Correspondence
