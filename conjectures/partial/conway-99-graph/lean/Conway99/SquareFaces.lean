module

public import Conway99.FaceTips

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y u v i j k a b c : V}

local notation "A" => G.adjMatrix ℚ
local notation "ℓ" => loads V

def sideSpot (i j k a : V) : ℚ :=
  (if a = i then 1 else 0) + (if a = j then 1 else 0) + if a = k then 1 else 0

def sideNear (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j k a : V) : ℚ :=
  G.adjMatrix ℚ a i + G.adjMatrix ℚ a j + G.adjMatrix ℚ a k

def sideWeight (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j k a : V) : ℚ :=
  sideNear G i j k a + sideSpot i j k a / 2

def sideLoad (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j k a : V) : ℚ :=
  3/2 * sideNear G i j k a + 2 * sideSpot i j k a - 1/3

def sideRim (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j k a : V) : ℚ :=
  sideNear G i j k a - 2 * sideSpot i j k a

def sideMatch (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j k a b c : V) : ℚ :=
  (if circuit G a i j b then 1 else 0) * G.adjMatrix ℚ c k

def sideShare (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u y v i j k : V) : ℚ :=
  G.adjMatrix ℚ u i * G.adjMatrix ℚ y i * (G.adjMatrix ℚ x j * G.adjMatrix ℚ v j / 2 +
    if u = j then 0 else G.adjMatrix ℚ x j * G.adjMatrix ℚ v k)

def sideShares (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j k x u y v : V) : ℚ :=
  sideShare G x u y v i j k + sideShare G x u y v j k i + sideShare G x u y v k i j +
    (sideShare G x u y v i k j + sideShare G x u y v k j i + sideShare G x u y v j i k)

local notation "τ" => sideSpot i j k
local notation "ν" => sideNear G i j k
local notation "φ" => sideWeight G i j k
local notation "ψ" => sideLoad G i j k
local notation "ω" => sideRim G i j k

omit [DecidableEq V] in
lemma side_row (h : G.IsSRGWith 99 14 1 2) (a : V) : (∑ b, A a b) = 14 := by
  have t := congrFun (congrFun (TriangleForest.adjMatrix_mul_ones h) a) a
  rw [Matrix.mul_apply] at t
  simpa [TriangleForest.onesMatrix] using t

lemma side_far (h : G.IsSRGWith 99 14 1 2) (F H : V → ℚ) :
    aroundSum G (fun x _ y _ => F x * H y) =
      2 * ((∑ a, F a) * (∑ a, H a) - (∑ a, F a * H a) - ∑ a, F a * ∑ b, A a b * H b) := by
  rw [around_diagonal h fun x y => F x * H y]
  have e (x : V) : (∑ y ∈ Diagonal.across G x, F x * H y) =
      F x * (∑ a, H a) - F x * H x - F x * ∑ b, A x b * H b := by
    have t (y : V) : (if y ∈ Diagonal.across G x then F x * H y else 0) =
        F x * H y - (if y = x then F x * H y else 0) - F x * (A x y * H y) := by
      by_cases a : y = x
      · subst y; simp
      · by_cases b : G.Adj x y
        · simp [a,b]
        · simp [a,b,Ne.symm a]
    have s := sum_ite_mem univ (Diagonal.across G x) fun y => F x * H y
    rw [univ_inter] at s
    rw [← s]
    simp only [t,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,mul_sum]
  simp only [e,sum_sub_distrib,← sum_mul]

lemma side_near (h : G.IsSRGWith 99 14 1 2) (F H : V → ℚ) :
    aroundSum G (fun x u _ _ => F x * H u) = 12 * ∑ a, F a * ∑ b, A a b * H b := by
  have e (x u : V) : (∑ y, ∑ v, if circuit G x u y v then F x * H u else 0) =
      12 * (F x * (A x u * H u)) := by
    rcases adj_cases (G := G) x u with ⟨n,s⟩|⟨n,s⟩
    · rw [s,sum_eq_zero fun y _ => sum_eq_zero fun v _ => ite_eq_right fun w => n w.2.2.1]
      ring
    · have q := congrArg (F x * H u * ·) (circuit_total h n.symm)
      simp only [mul_sum,mul_ite,mul_one,mul_zero] at q
      rw [s]
      refine Eq.trans (sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_) (q.trans (by ring))
      exact if_congr ⟨fun w => w.rot,fun w => w.rot.rot.rot⟩ rfl rfl
  simp only [aroundSum,e,mul_sum]

lemma side_corner (h : G.IsSRGWith 99 14 1 2) (F : V → ℚ) :
    aroundSum G (fun x _ _ _ => F x) = 168 * ∑ a, F a := by
  have t := side_far h F fun _ => 1
  simp only [mul_one,side_row h] at t
  rw [t,← sum_mul]
  simp only [sum_const,card_univ,h.card,nsmul_eq_mul]
  push_cast
  ring

lemma side_close (h : G.IsSRGWith 99 14 1 2) (x u y : V) (c : ℚ) :
    (∑ v, if circuit G x u y v then c else 0) =
      A x u * A u y * (1 - (if x = y then 1 else 0) - A x y) * c := by
  by_cases o : x ≠ y ∧ ¬ G.Adj x y ∧ G.Adj x u ∧ G.Adj u y
  · obtain ⟨n,m,p,q⟩ := o
    obtain ⟨v,w⟩ := fourth h n m p q
    rw [sum_eq_single v,ite_eq_left w]
    · simp [n,m,p,q]
    · exact fun b _ d => ite_eq_right fun l => d (fourth_unique h w l)
    · simp
  · rw [sum_eq_zero fun v _ => ite_eq_right fun w => o ⟨w.1,w.missing h,w.2.2.1,w.2.2.2.1⟩]
    by_cases p : G.Adj x u
    · by_cases q : G.Adj u y
      · by_cases n : x = y
        · subst y; simp
        · by_cases m : G.Adj x y
          · simp [n,m]
          · exact (o ⟨n,m,p,q⟩).elim
      · simp [q]
    · simp [p]

lemma side_path (h : G.IsSRGWith 99 14 1 2) (F H : V → ℚ) :
    aroundSum G (fun x u y _ => F x * F y * H u) =
      (∑ a, H a * ((∑ b, A a b * F b) ^ 2 - ∑ b, A a b * F b ^ 2)) -
        triangleSum G (fun a b c => H a * (F b * F c)) := by
  have s : triangleSum G (fun a b c => H a * (F b * F c)) =
      ∑ a, ∑ b, ∑ c, A a b * A a c * A b c * (H a * (F b * F c)) := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    by_cases p : G.Adj a b <;> by_cases q : G.Adj a c <;> by_cases r : G.Adj b c <;>
      simp [p,q,r]
  have e (u : V) : (∑ x, ∑ y, ∑ v, if circuit G x u y v then F x * F y * H u else 0) =
      H u * ((∑ b, A u b * F b) ^ 2 - ∑ b, A u b * F b ^ 2) -
        ∑ b, ∑ c, A u b * A u c * A b c * (H u * (F b * F c)) := by
    simp only [side_close h]
    have d (x y : V) : A x u * A u y * (1 - (if x = y then 1 else 0) - A x y) * (F x * F y * H u) =
        H u * (A u x * F x * (A u y * F y)) -
          (if x = y then H u * (A u x * F x * (A u y * F y)) else 0) -
            A u x * A u y * A x y * (H u * (F x * F y)) := by
      rw [adj_flip_rat x u]
      split <;> ring
    simp only [d,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte]
    rw [sq,sum_mul_sum,mul_sub]
    simp only [mul_sum]
    congr 2
    refine sum_congr rfl fun x _ => ?_
    have z := adj_square_rat (G := G) u x
    linear_combination H u * F x ^ 2 * z
  rw [s,aroundSum,sum_comm]
  simp only [e,sum_sub_distrib]

lemma side_turns (F : V → V → V → V → ℚ) :
    aroundSum G (fun x u y v => F x u y v + F u y v x + F y v x u + F v x u y) =
      4 * aroundSum G F := by
  have r1 := around_rot (G := G) F
  have r2 := around_rot (G := G) fun x u y v => F u y v x
  have r3 := around_rot (G := G) fun x u y v => F y v x u
  rw [around_add,around_add,around_add]
  linarith only [r1,r2,r3]

lemma side_swap (F : V → V → V → V → V → V → V → ℚ) :
    aroundSum G (fun x u y v => triangleSum G (fun i j k => F x u y v i j k)) =
      triangleSum G (fun i j k => aroundSum G (fun x u y v => F x u y v i j k)) := by
  simp only [around_walks]
  unfold triangleSum
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  split
  · rfl
  · exact sum_const_zero

omit [DecidableEq V] in
lemma side_flip (F : V → V → V → ℚ) :
    triangleSum G (fun i j k => F i k j) = triangleSum G F := by
  unfold triangleSum
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  exact if_congr ⟨fun p => ⟨p.2.1,p.1,p.2.2.symm⟩,fun p => ⟨p.2.1,p.1,p.2.2.symm⟩⟩ rfl rfl

lemma side_six (F₁ F₂ F₃ F₄ F₅ F₆ : V → V → V → ℚ) :
    triangleSum G (fun a b c => F₁ a b c + F₂ a b c + F₃ a b c +
      (F₄ a b c + F₅ a b c + F₆ a b c)) = triangleSum G F₁ + triangleSum G F₂ + triangleSum G F₃ +
        (triangleSum G F₄ + triangleSum G F₅ + triangleSum G F₆) := by
  rw [triangle_add,triangle_add,triangle_add,triangle_add,triangle_add]

lemma side_orders (F : V → V → V → ℚ) :
    triangleSum G (fun i j k => F i j k + F j k i + F k i j + (F i k j + F k j i + F j i k)) =
      6 * triangleSum G F := by
  have r1 := triangle_rot (G := G) F
  have r2 := triangle_rot (G := G) fun i j k => F j k i
  have s1 := side_flip (G := G) F
  have s2 := side_flip (G := G) fun i j k => F j k i
  have s3 := side_flip (G := G) fun i j k => F k i j
  rw [side_six F]
  linarith only [r1,r2,s1,s2,s3]

lemma side_kinds (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (a : V) : ((a = i ∨ a = j ∨ a = k) ∧ τ a = 1 ∧ ν a = 2) ∨
      ((a ≠ i ∧ a ≠ j ∧ a ≠ k) ∧ τ a = 0 ∧ (ν a = 0 ∨ ν a = 1)) := by
  by_cases o : a = i ∨ a = j ∨ a = k
  · refine Or.inl ⟨o,?_⟩
    rcases o with rfl|rfl|rfl
    · simp [sideSpot,sideNear,ij,ik,ij.ne,ik.ne]
      norm_num
    · simp [sideSpot,sideNear,ij.symm,jk,ij.ne.symm,jk.ne]
      norm_num
    · simp [sideSpot,sideNear,ik.symm,jk.symm,ik.ne.symm,jk.ne.symm]
      norm_num
  · simp only [not_or] at o
    refine Or.inr ⟨o,by simp [sideSpot,o.1,o.2.1,o.2.2],?_⟩
    have p1 : ¬ (G.Adj a i ∧ G.Adj a j) := fun q =>
      o.2.2 (Diagonal.unique h ij q.1.symm q.2.symm ik jk)
    have p2 : ¬ (G.Adj a i ∧ G.Adj a k) := fun q =>
      o.2.1 (Diagonal.unique h ik q.1.symm q.2.symm ij jk.symm)
    have p3 : ¬ (G.Adj a j ∧ G.Adj a k) := fun q =>
      o.1 (Diagonal.unique h jk q.1.symm q.2.symm ij.symm ik.symm)
    unfold sideNear
    rcases adj_cases (G := G) a i with ⟨_,s1⟩|⟨q1,s1⟩ <;>
      rcases adj_cases (G := G) a j with ⟨_,s2⟩|⟨q2,s2⟩ <;>
      rcases adj_cases (G := G) a k with ⟨_,s3⟩|⟨q3,s3⟩ <;> rw [s1,s2,s3] <;>
      first
        | exact (p1 ⟨q1,q2⟩).elim
        | exact (p2 ⟨q1,q3⟩).elim
        | exact (p3 ⟨q2,q3⟩).elim
        | norm_num

lemma side_algebra (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (a : V) : τ a * τ a = τ a ∧ ν a * τ a = 2 * τ a ∧ ν a * ν a = ν a + 2 * τ a := by
  rcases side_kinds h ij ik jk a with ⟨_,p,q⟩|⟨_,p,q|q⟩ <;> rw [p,q] <;> norm_num

lemma side_spot_sum (F : V → ℚ) : (∑ a, F a * τ a) = F i + F j + F k := by
  simp only [sideSpot,mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    ↓reduceIte]

lemma side_sums (h : G.IsSRGWith 99 14 1 2) : (∑ a, τ a) = 3 ∧ (∑ a, ν a) = 42 := by
  constructor
  · have s := side_spot_sum (i := i) (j := j) (k := k) fun _ => (1 : ℚ)
    simp only [one_mul] at s
    rw [s]; norm_num
  · simp only [sideNear,sum_add_distrib]
    have s (b : V) : (∑ a, A a b) = 14 := by
      rw [← side_row h b]
      exact sum_congr rfl fun a _ => adj_flip_rat a b
    rw [s,s,s]; norm_num

lemma side_steps (h : G.IsSRGWith 99 14 1 2) (a : V) :
    (∑ b, A a b * τ b) = ν a ∧ (∑ b, A a b * ν b) = 12 * τ a - ν a + 6 := by
  constructor
  · rw [side_spot_sum]; rfl
  · simp only [sideNear,mul_add,sum_add_distrib,face_tip_square h]
    unfold sideSpot
    ring

lemma side_product (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (l m n l' m' n' : ℚ) :
    (∑ a, (l + m * ν a + n * τ a) * (l' + m' * ν a + n' * τ a)) =
      99 * (l * l') + 42 * (l * m' + m * l') + 3 * (l * n' + n * l') + 48 * (m * m') +
        6 * (m * n' + n * m') + 3 * (n * n') := by
  have e (a : V) : (l + m * ν a + n * τ a) * (l' + m' * ν a + n' * τ a) =
      l * l' * 1 + (l * m' + m * l' + m * m') * ν a +
        (l * n' + n * l' + 2 * (m * m') + 2 * (m * n' + n * m') + n * n') * τ a := by
    obtain ⟨p,q,r⟩ := side_algebra h ij ik jk a
    linear_combination (n * n') * p + (m * n' + n * m') * q + (m * m') * r
  simp only [e,sum_add_distrib,← mul_sum]
  rw [(side_sums h).1,(side_sums h).2]
  simp only [sum_const,card_univ,h.card,nsmul_eq_mul]
  push_cast
  ring

lemma side_shift (h : G.IsSRGWith 99 14 1 2) (l m n : ℚ) (a : V) :
    (∑ b, A a b * (l + m * ν b + n * τ b)) =
      (14 * l + 6 * m) + (n - m) * ν a + (12 * m) * τ a := by
  have e (b : V) : A a b * (l + m * ν b + n * τ b) =
      l * A a b + m * (A a b * ν b) + n * (A a b * τ b) := by ring
  simp only [e,sum_add_distrib,← mul_sum]
  rw [(side_steps h a).1,(side_steps h a).2,side_row h]
  ring

lemma side_combo (h : G.IsSRGWith 99 14 1 2) (l m n : ℚ) :
    (∑ a, (l + m * ν a + n * τ a)) = 99 * l + 42 * m + 3 * n := by
  simp only [sum_add_distrib,← mul_sum]
  rw [(side_sums h).1,(side_sums h).2]
  simp only [sum_const,card_univ,h.card,nsmul_eq_mul]
  push_cast
  ring

lemma side_forms (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (a : V) : φ a ^ 2 = 0 + 1 * ν a + 17/4 * τ a ∧ φ a * ψ a = 0 + 7/6 * ν a + 28/3 * τ a ∧
      ψ a ^ 2 = 1/9 + 5/4 * ν a + 115/6 * τ a := by
  obtain ⟨p,q,r⟩ := side_algebra h ij ik jk a
  unfold sideWeight sideLoad
  refine ⟨?_,?_,?_⟩
  · linear_combination 1/4 * p + q + r
  · linear_combination p + 11/4 * q + 3/2 * r
  · linear_combination 4 * p + 6 * q + 9/4 * r

lemma side_reach (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (ab : G.Adj a b) (p : τ a = 1) (q : τ b = 0) : ν b = 1 := by
  rcases side_kinds h ij ik jk b with ⟨_,m,_⟩|⟨_,_,n⟩
  · rw [m] at q; norm_num at q
  refine n.resolve_left fun e => ?_
  have o1 := adj_nonneg_rat (G := G) b i
  have o2 := adj_nonneg_rat (G := G) b j
  have o3 := adj_nonneg_rat (G := G) b k
  have s : A b a = 1 := by simp [ab.symm]
  unfold sideNear at e
  rcases side_kinds h ij ik jk a with ⟨g|g|g,_⟩|⟨_,m,_⟩
  · rw [g] at s; linarith only [o1,o2,o3,e,s]
  · rw [g] at s; linarith only [o1,o2,o3,e,s]
  · rw [g] at s; linarith only [o1,o2,o3,e,s]
  · rw [m] at p; norm_num at p

lemma side_inside (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) (p : τ a = 1) (q : τ b = 1) :
    τ c = 1 := by
  have z {d : V} (e : τ d = 1) : d = i ∨ d = j ∨ d = k := by
    rcases side_kinds h ij ik jk d with ⟨g,_⟩|⟨_,m,_⟩
    · exact g
    · rw [m] at e; norm_num at e
  have w (g : c = i ∨ c = j ∨ c = k) : τ c = 1 := by
    rcases side_kinds h ij ik jk c with ⟨_,m,_⟩|⟨m,_⟩
    · exact m
    · exact (g.elim m.1 fun g => g.elim m.2.1 m.2.2).elim
  apply w
  rcases z p with rfl|rfl|rfl <;> rcases z q with rfl|rfl|rfl
  · exact (ab.ne rfl).elim
  · exact .inr (.inr (Diagonal.unique h ab ac bc ik jk))
  · exact .inr (.inl (Diagonal.unique h ab ac bc ij jk.symm))
  · exact .inr (.inr (Diagonal.unique h ab ac bc jk ik))
  · exact (ab.ne rfl).elim
  · exact .inl (Diagonal.unique h ab ac bc ij.symm ik.symm)
  · exact .inr (.inl (Diagonal.unique h ab ac bc jk.symm ij))
  · exact .inl (Diagonal.unique h ab ac bc ik.symm ij.symm)
  · exact (ab.ne rfl).elim

lemma side_foot (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (a : V) : ω a = 0 ∨ (a ≠ i ∧ a ≠ j ∧ a ≠ k) ∧ ω a = 1 ∧
      (G.Adj a i ∨ G.Adj a j ∨ G.Adj a k) := by
  unfold sideRim
  rcases side_kinds h ij ik jk a with ⟨_,p,q⟩|⟨o,p,q⟩
  · left; rw [p,q]; norm_num
  rcases q with q|q
  · left; rw [p,q]; norm_num
  right
  refine ⟨o,by rw [p,q]; norm_num,?_⟩
  by_contra n
  simp only [not_or] at n
  unfold sideNear at q
  simp [n.1,n.2.1,n.2.2] at q

omit [Fintype V] [DecidableRel G.Adj] in
lemma side_exclusive (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k) (n : x ≠ y)
    (m : ¬ G.Adj x y) : τ x * τ y = 0 := by
  have z (a b : V) (e : a = b ∨ G.Adj a b) :
      (if x = a then (1 : ℚ) else 0) * (if y = b then 1 else 0) = 0 := by
    by_cases p : x = a
    · by_cases q : y = b
      · subst p q
        exact (e.elim n m).elim
      · simp [q]
    · simp [p]
  unfold sideSpot
  linear_combination z i i (.inl rfl) + z i j (.inr ij) + z i k (.inr ik) + z j i (.inr ij.symm) +
    z j j (.inl rfl) + z j k (.inr jk) + z k i (.inr ik.symm) + z k j (.inr jk.symm) +
      z k k (.inl rfl)

lemma side_left (a b x y : V) :
    (A * Matrix.single a b (1 : ℚ)) x y = if y = b then A x a else 0 := by
  by_cases e : y = b
  · subst y; rw [ite_eq_left rfl,mul_single_apply_same,mul_one]
  · rw [ite_eq_right e,mul_single_apply_of_ne _ _ _ _ _ e]

lemma side_right (a b x y : V) :
    (Matrix.single a b (1 : ℚ) * A) x y = if x = a then A b y else 0 := by
  by_cases e : x = a
  · subst x; rw [ite_eq_left rfl,single_mul_apply_same,one_mul]
  · rw [ite_eq_right e,single_mul_apply_of_ne _ _ _ _ _ e]

omit [Fintype V] in
lemma side_single (a b x y : V) :
    Matrix.single a b (1 : ℚ) x y = if x = a then if y = b then 1 else 0 else 0 := by
  rw [Matrix.single_apply,← ite_and]
  exact if_congr ⟨fun p => ⟨p.1.symm,p.2.symm⟩,fun p => ⟨p.1.symm,p.2.symm⟩⟩ rfl rfl

lemma side_loads (a : V) : ℓ (faceMark i j k) a = 2 * τ a := by
  rw [loads_apply]
  simp only [faceMark,Matrix.add_apply,side_single,sum_add_distrib,← ite_sum_zero,sum_ite_eq',
    mem_univ,↓reduceIte]
  unfold sideSpot
  ring

lemma side_pair (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (a : V) :
    A x a * A a y = (if a = u then 1 else 0) + if a = v then 1 else 0 := by
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  by_cases o : G.Adj x a ∧ G.Adj a y
  · have c : a ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨o.1,o.2.symm⟩
    rw [w.parents h,mem_insert,mem_singleton] at c
    rcases c with rfl|rfl
    · simp [o.1,o.2,uv]
    · simp [o.1,o.2,uv.symm]
  · have p : a ≠ u := fun g => o ⟨g ▸ xu,g ▸ uy⟩
    have q : a ≠ v := fun g => o ⟨g ▸ vx.symm,g ▸ yv.symm⟩
    rcases not_and_or.mp o with g|g <;> simp [g,p,q]

omit [Fintype V] in
lemma side_cross (n : ¬ G.Adj x y) (a : V) :
    A x a * (if y = a then 1 else 0) = 0 ∧ (if x = a then 1 else 0) * A a y = 0 := by
  constructor
  · by_cases e : y = a
    · subst a; simp [n]
    · simp [e]
  · by_cases e : x = a
    · subst a; simp [n]
    · simp [e]

lemma side_image (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (w : circuit G x u y v) : mixedImage G (faceMark i j k) x y =
      -(ν x * τ y + τ x * ν y) - 2 * (ν x * ν y - τ u - τ v) +
        (3/4 * ν x - τ x + 3/4 * ν y - τ y - 1/3) := by
  have n := w.missing h
  have o : faceMark i j k x y = 0 := by
    simp only [faceMark,Matrix.add_apply,side_single]
    have z {a b : V} (e : G.Adj a b) : (if x = a then if y = b then (1 : ℚ) else 0 else 0) = 0 := by
      split
      · next p =>
        split
        · next q => exact (n (p ▸ q ▸ e)).elim
        · rfl
      · rfl
    rw [z ij,z ij.symm,z ik,z ik.symm,z jk,z jk.symm]
    norm_num
  have m (a : V) : (loadForm G *ᵥ ℓ (faceMark i j k)) a = 3/4 * ν a - τ a - 1/6 := by
    have q : (A *ᵥ ℓ (faceMark i j k)) a = 2 * ν a := by
      rw [mulVec,dotProduct,← (side_steps h a).1,mul_sum]
      exact sum_congr rfl fun b _ => by rw [side_loads]; ring
    rw [mixed_load_apply,q]
    simp only [side_loads,← mul_sum,(side_sums h).1]
    ring
  have e : endpoints V (loadForm G *ᵥ ℓ (faceMark i j k)) x y =
      (loadForm G *ᵥ ℓ (faceMark i j k)) x + (loadForm G *ᵥ ℓ (faceMark i j k)) y := rfl
  rw [mixed_image_apply]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,e,m,o]
  have p := side_pair h w
  have c := side_cross (G := G) n
  simp only [faceMark,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,side_left,side_right,
    sandwich_entry]
  have pi := p i
  have pj := p j
  have pk := p k
  have ci := c i
  have cj := c j
  have ck := c k
  have s (a b : V) (l : ℚ) : (if a = b then l else 0) = l * if a = b then 1 else 0 := by simp
  simp only [s _ _ (A _ _)]
  unfold sideNear sideSpot
  rw [adj_flip_rat y i,adj_flip_rat y j,adj_flip_rat y k]
  simp only [eq_comm (a := u),eq_comm (a := v)]
  linear_combination 2 * pi + 2 * pj + 2 * pk + ci.1 + cj.1 + ck.1 + ci.2 + cj.2 + ck.2

lemma side_value (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (w : circuit G x u y v) : mixedForm G (squareMark x u y v) (faceMark i j k) =
      -4 * (φ x * φ y + φ u * φ v) + (ψ x + ψ u + ψ y + ψ v) := by
  rw [square_mark_form,side_image h ij ik jk w,side_image h ij ik jk w.rot.rot,
    side_image h ij ik jk w.rot,side_image h ij ik jk w.rot.rot.rot]
  have p := side_exclusive ij ik jk w.1 (w.missing h)
  have q := side_exclusive ij ik jk w.2.1 (w.rot.missing h)
  unfold sideWeight sideLoad
  linear_combination p + q

lemma side_triangle (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k)
    (jk : G.Adj j k) :
    aroundSum G (fun x u y v => mixedForm G (squareMark x u y v) (faceMark i j k) ^ 2) =
      -19712 + 32 * aroundSum G (fun x u y v => φ x * φ u * φ y * φ v) +
        32 * triangleSum G (fun a b c => ψ a * (φ b * φ c)) := by
  let K (x u y v : V) : ℚ := 8 * (φ x ^ 2 * φ y ^ 2) + (-8) * (φ x * ψ x * φ y) + ψ x ^ 2 +
    ψ x * ψ y + 2 * (ψ x * ψ u) + 8 * (φ x * φ u * φ y * φ v) + (-8) * (φ x * φ y * ψ u)
  have e : aroundSum G (fun x u y v => mixedForm G (squareMark x u y v) (faceMark i j k) ^ 2) =
      aroundSum G (fun x u y v => K x u y v + K u y v x + K y v x u + K v x u y) := by
    unfold aroundSum
    refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun v _ => ?_
    split
    · next w =>
      simp only [side_value h ij ik jk w,K]
      ring
    · rfl
  have f := side_forms h ij ik jk
  have p (a : V) : φ a = 0 + 1 * ν a + 1/2 * τ a := by unfold sideWeight; ring
  have q (a : V) : ψ a = -1/3 + 3/2 * ν a + 2 * τ a := by unfold sideLoad; ring
  have s1 : aroundSum G (fun x _ y _ => φ x ^ 2 * φ y ^ 2) = 4104 := by
    rw [side_far h (fun a => φ a ^ 2) fun a => φ a ^ 2]
    simp only [(f _).1,side_shift h,side_combo h,side_product h ij ik jk]
    norm_num
  have s2 : aroundSum G (fun x _ y _ => φ x * ψ x * φ y) = 4788 := by
    rw [side_far h (fun a => φ a * ψ a) φ]
    simp only [(f _).2.1]
    simp only [p,side_shift h,side_combo h,side_product h ij ik jk]
    norm_num
  have s3 : aroundSum G (fun x _ _ _ => ψ x ^ 2) = 20328 := by
    rw [side_corner h fun a => ψ a ^ 2]
    simp only [(f _).2.2,side_combo h]
    norm_num
  have s4 : aroundSum G (fun x _ y _ => ψ x * ψ y) = 1464 := by
    rw [side_far h ψ ψ]
    simp only [q,side_shift h,side_combo h,side_product h ij ik jk]
    norm_num
  have s5 : aroundSum G (fun x u _ _ => ψ x * ψ u) = 5316 := by
    rw [side_near h ψ ψ]
    simp only [q,side_shift h,side_product h ij ik jk]
    norm_num
  have s6 : aroundSum G (fun x u y _ => φ x * φ y * ψ u) =
      3985 - triangleSum G (fun a b c => ψ a * (φ b * φ c)) := by
    rw [side_path h φ ψ]
    congr 1
    have o (a : V) : (∑ b, A a b * φ b) ^ 2 - (∑ b, A a b * φ b ^ 2) =
        30 + (-9) * ν a + 505/2 * τ a := by
      simp only [(f _).1]
      simp only [p,side_shift h]
      obtain ⟨p',q',r'⟩ := side_algebra h ij ik jk a
      linear_combination 144 * p' - 12 * q' + 1/4 * r'
    simp only [o]
    simp only [q,side_product h ij ik jk]
    norm_num
  rw [e,side_turns K]
  simp only [K]
  rw [around_add,around_add,around_add,around_add,around_add,around_add,
    around_scale 8 fun x _ y _ => φ x ^ 2 * φ y ^ 2,
    around_scale (-8) fun x _ y _ => φ x * ψ x * φ y,
    around_scale 2 fun x u _ _ => ψ x * ψ u,
    around_scale 8 fun x u y v => φ x * φ u * φ y * φ v,
    around_scale (-8) fun x u y _ => φ x * φ y * ψ u,s1,s2,s3,s4,s5,s6]
  ring

lemma side_split (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : ψ a * (φ b * φ c) =
      3/2 * (ω a * ω b * ω c) + 15/4 * (τ b * ω a) + 15/4 * (τ c * ω a) + 5 * (τ a * φ b ^ 2) +
        (-1/3) * (φ b * φ c) := by
  have ka := side_kinds h ij ik jk a
  have kb := side_kinds h ij ik jk b
  have kc := side_kinds h ij ik jk c
  unfold sideLoad sideWeight sideRim
  rcases ka with ⟨_,p,p'⟩|⟨_,p,p'⟩ <;> rcases kb with ⟨_,q,q'⟩|⟨_,q,q'⟩ <;>
    rcases kc with ⟨_,s,s'⟩|⟨_,s,s'⟩
  · rw [p,p',q,q',s,s']; norm_num
  · rw [side_inside h ij ik jk ab ac bc p q] at s; norm_num at s
  · rw [side_inside h ij ik jk ac ab bc.symm p s] at q; norm_num at q
  · rw [p,p',q,s,side_reach h ij ik jk ab p q,side_reach h ij ik jk ac p s]; norm_num
  · rw [side_inside h ij ik jk bc ab.symm ac.symm q s] at p; norm_num at p
  · rw [p,q,q',s,side_reach h ij ik jk ab.symm q p,side_reach h ij ik jk bc q s]; norm_num
  · rw [p,q,s,s',side_reach h ij ik jk ac.symm s p,side_reach h ij ik jk bc.symm s q]; norm_num
  · rw [p,q,s]; ring

lemma side_cubic (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k)
    (jk : G.Adj j k) : triangleSum G (fun a b c => ψ a * (φ b * φ c)) =
      529 + 3/2 * triangleSum G (fun a b c => ω a * ω b * ω c) := by
  have e : triangleSum G (fun a b c => ψ a * (φ b * φ c)) =
      triangleSum G (fun a b c => 3/2 * (ω a * ω b * ω c) + 15/4 * (τ b * ω a) +
        15/4 * (τ c * ω a) + 5 * (τ a * φ b ^ 2) + (-1/3) * (φ b * φ c)) := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    split
    · next p => exact side_split h ij ik jk p.1 p.2.1 p.2.2
    · rfl
  have f := side_forms h ij ik jk
  have p (a : V) : φ a = 0 + 1 * ν a + 1/2 * τ a := by unfold sideWeight; ring
  have o (a : V) : ω a = 0 + 1 * ν a + (-2) * τ a := by unfold sideRim; ring
  have q (a : V) : τ a = 0 + 0 * ν a + 1 * τ a := by ring
  have two (F H : V → ℚ) : triangleSum G (fun a b _ => F a * H b) =
      ∑ a, F a * ∑ b, A a b * H b := by
    rw [face_tip_pair h fun a b => F a * H b]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  have s1 : triangleSum G (fun a b _ => ω a * τ b) = 36 := by
    rw [two]
    have t (a : V) : (∑ b, A a b * τ b) = 0 + 1 * ν a + 0 * τ a := by
      have l := side_shift (i := i) (j := j) (k := k) h 0 0 1 a
      have m : (∑ b, A a b * (0 + 0 * ν b + 1 * τ b)) = ∑ b, A a b * τ b :=
        sum_congr rfl fun b _ => by ring
      rw [← m,l]; ring
    simp only [t,o,side_product h ij ik jk]
    norm_num
  have s2 : triangleSum G (fun a b _ => τ b * ω a) = 36 := by
    rw [← s1]
    exact congrArg _ (funext fun a => funext fun b => funext fun _ => mul_comm _ _)
  have s3 : triangleSum G (fun a _ c => τ c * ω a) = 36 := by
    rw [← s2]
    exact side_flip fun a b _ => τ b * ω a
  have s4 : triangleSum G (fun a b _ => τ a * φ b ^ 2) = 147/2 := by
    rw [two τ fun b => φ b ^ 2]
    simp only [(f _).1,side_shift h]
    have t (a : V) (l m n : ℚ) : τ a * (l + m * ν a + n * τ a) =
        (0 + 0 * ν a + 1 * τ a) * (l + m * ν a + n * τ a) := by ring
    simp only [t,side_product h ij ik jk]
    norm_num
  have s5 : triangleSum G (fun _ b c => φ b * φ c) = 651/2 := by
    rw [triangle_rot fun a b _ => φ a * φ b,two φ φ]
    simp only [p,side_shift h,side_product h ij ik jk]
    norm_num
  rw [e,triangle_add,triangle_add,triangle_add,triangle_add,
    triangle_scale (3/2) fun a b c => ω a * ω b * ω c,
    triangle_scale (15/4) fun a b _ => τ b * ω a,triangle_scale (15/4) fun a _ c => τ c * ω a,
    triangle_scale 5 fun a b _ => τ a * φ b ^ 2,triangle_scale (-1/3) fun _ b c => φ b * φ c,
    s2,s3,s4,s5]
  ring

omit [Fintype V] in
lemma side_match_nonneg (i j k a b c : V) : 0 ≤ sideMatch G i j k a b c := by
  unfold sideMatch
  refine mul_nonneg ?_ (adj_nonneg_rat _ _)
  split <;> norm_num

lemma side_rim_bound (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k)
    (jk : G.Adj j k) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) :
    ω a * ω b * ω c ≤ sideMatch G i j k a b c + sideMatch G j k i a b c + sideMatch G k i j a b c +
      (sideMatch G i k j a b c + sideMatch G k j i a b c + sideMatch G j i k a b c) := by
  let M (i j k : V) : ℚ := sideMatch G i j k a b c
  have n (i j k : V) : 0 ≤ M i j k := side_match_nonneg i j k a b c
  have n1 := n i j k
  have n2 := n j k i
  have n3 := n k i j
  have n4 := n i k j
  have n5 := n k j i
  have n6 := n j i k
  change _ ≤ M i j k + M j k i + M k i j + (M i k j + M k j i + M j i k)
  have zero (z : ω a * ω b * ω c = 0) :
      ω a * ω b * ω c ≤ M i j k + M j k i + M k i j + (M i k j + M k j i + M j i k) := by
    rw [z]; positivity
  rcases side_foot h ij ik jk a with p|⟨oa,p,fa⟩
  · exact zero (by rw [p]; ring)
  rcases side_foot h ij ik jk b with q|⟨ob,q,fb⟩
  · exact zero (by rw [q]; ring)
  rcases side_foot h ij ik jk c with s|⟨oc,s,fc⟩
  · exact zero (by rw [s]; ring)
  rw [p,q,s]
  have full {l m n : V} (lm : G.Adj l m) (al : G.Adj a l) (bm : G.Adj b m) (cn : G.Adj c n)
      (am : a ≠ m) (bl : b ≠ l) : M l m n = 1 := by
    have w : circuit G a l m b := ⟨am,bl.symm,al,lm,bm.symm,ab.symm⟩
    simp only [M,sideMatch]
    rw [ite_eq_left w]
    simp [cn]
  have o1 {l : V} (al : G.Adj a l) (bl : G.Adj b l) : c = l := Diagonal.unique h ab ac bc al bl
  have o2 {l : V} (al : G.Adj a l) (cl : G.Adj c l) : b = l :=
    Diagonal.unique h ac ab bc.symm al cl
  have o3 {l : V} (bl : G.Adj b l) (cl : G.Adj c l) : a = l :=
    Diagonal.unique h bc ab.symm ac.symm bl cl
  rcases fa with fa|fa|fa <;> rcases fb with fb|fb|fb
  · exact (oc.1 (o1 fa fb)).elim
  · rcases fc with fc|fc|fc
    · exact (ob.1 (o2 fa fc)).elim
    · exact (oa.2.1 (o3 fb fc)).elim
    · linarith only [full ij fa fb fc oa.2.1 ob.1,n1,n2,n3,n4,n5,n6]
  · rcases fc with fc|fc|fc
    · exact (ob.1 (o2 fa fc)).elim
    · linarith only [full ik fa fb fc oa.2.2 ob.1,n1,n2,n3,n4,n5,n6]
    · exact (oa.2.2 (o3 fb fc)).elim
  · rcases fc with fc|fc|fc
    · exact (oa.1 (o3 fb fc)).elim
    · exact (ob.2.1 (o2 fa fc)).elim
    · linarith only [full ij.symm fa fb fc oa.1 ob.2.1,n1,n2,n3,n4,n5,n6]
  · exact (oc.2.1 (o1 fa fb)).elim
  · rcases fc with fc|fc|fc
    · linarith only [full jk fa fb fc oa.2.2 ob.2.1,n1,n2,n3,n4,n5,n6]
    · exact (ob.2.1 (o2 fa fc)).elim
    · exact (oa.2.2 (o3 fb fc)).elim
  · rcases fc with fc|fc|fc
    · exact (oa.1 (o3 fb fc)).elim
    · linarith only [full ik.symm fa fb fc oa.1 ob.2.2,n1,n2,n3,n4,n5,n6]
    · exact (ob.2.2 (o2 fa fc)).elim
  · rcases fc with fc|fc|fc
    · linarith only [full jk.symm fa fb fc oa.2.1 ob.2.2,n1,n2,n3,n4,n5,n6]
    · exact (oa.2.1 (o3 fb fc)).elim
    · exact (ob.2.2 (o2 fa fc)).elim
  · exact (oc.2.2 (o1 fa fb)).elim

lemma side_matches (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j k => triangleSum G (sideMatch G i j k)) =
      12 * ((prismPairs G).card : ℚ) := by
  rw [← triangle_hubs h]
  congr 1
  funext i j k
  simp only [hubCount,hubPair,sum_mul]
  unfold triangleSum
  have e : (∑ c, ∑ a, ∑ b, A c a * A c b * A a b * (if circuit G a i j b then 1 else 0) * A c k) =
      ∑ a, ∑ b, ∑ c, A c a * A c b * A a b * (if circuit G a i j b then 1 else 0) * A c k := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  rw [e]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  unfold sideMatch
  rw [adj_flip_rat c a,adj_flip_rat c b]
  by_cases p : G.Adj a b <;> by_cases q : G.Adj a c <;> by_cases s : G.Adj b c <;> simp [p,q,s]

lemma side_rim_face (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k)
    (jk : G.Adj j k) : triangleSum G (fun a b c => ω a * ω b * ω c) ≤
      triangleSum G (sideMatch G i j k) + triangleSum G (sideMatch G j k i) +
        triangleSum G (sideMatch G k i j) + (triangleSum G (sideMatch G i k j) +
          triangleSum G (sideMatch G k j i) + triangleSum G (sideMatch G j i k)) := by
  have t := triangle_mono (G := G) (F := fun a b c => ω a * ω b * ω c)
    (H := fun a b c => sideMatch G i j k a b c + sideMatch G j k i a b c +
      sideMatch G k i j a b c + (sideMatch G i k j a b c + sideMatch G k j i a b c +
        sideMatch G j i k a b c)) fun a b c ab ac bc => side_rim_bound h ij ik jk ab ac bc
  rw [side_six (sideMatch G i j k)] at t
  exact t

lemma side_rims (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j k => triangleSum G (fun a b c =>
      sideRim G i j k a * sideRim G i j k b * sideRim G i j k c)) ≤
        72 * ((prismPairs G).card : ℚ) := by
  have o := side_orders (G := G) fun i j k => triangleSum G (sideMatch G i j k)
  have m := side_matches h
  have t := triangle_mono (G := G) fun i j k ij ik jk => side_rim_face h ij ik jk
  linarith only [t,o,m]

omit [Fintype V] in
lemma side_share_nonneg (x u y v i j k : V) : 0 ≤ sideShare G x u y v i j k := by
  have p (a b : V) : 0 ≤ A a b := adj_nonneg_rat a b
  unfold sideShare
  refine mul_nonneg (mul_nonneg (p _ _) (p _ _))
    (add_nonneg (div_nonneg (mul_nonneg (p _ _) (p _ _)) (by norm_num)) ?_)
  split
  · exact le_rfl
  · exact mul_nonneg (p _ _) (p _ _)

omit [Fintype V] in
lemma side_shares_nonneg (i j k x u y v : V) : 0 ≤ sideShares G i j k x u y v := by
  have p := side_share_nonneg (G := G) x u y v
  unfold sideShares
  linarith only [p i j k,p j k i,p k i j,p i k j,p k j i,p j i k]

lemma side_touch (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (w : circuit G x u y v) (p : τ x = 1) : φ x * φ u * φ y * φ v ≤
      25/4 * (τ x * τ u + τ u * τ y + τ y * τ v + τ v * τ x) := by
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have s (a : V) : 0 ≤ τ a := by
    rcases side_kinds h ij ik jk a with ⟨_,g,_⟩|⟨_,g,_⟩
    · rw [g]; norm_num
    · exact g.ge
  have q : τ y = 0 := by
    have e := side_exclusive ij ik jk xy (w.missing h)
    rwa [p,one_mul] at e
  have d := side_exclusive ij ik jk uv (w.rot.missing h)
  have su := s u
  have sv := s v
  have fx : φ x = 5/2 := by
    rcases side_kinds h ij ik jk x with ⟨_,_,g⟩|⟨_,g,_⟩
    · unfold sideWeight; rw [p,g]; norm_num
    · rw [p] at g; norm_num at g
  rcases side_kinds h ij ik jk y with ⟨_,g,_⟩|⟨_,_,g⟩
  · rw [g] at q; norm_num at q
  have fy : φ y = ν y := by unfold sideWeight; rw [q]; ring
  rcases g with g|g
  · rw [fy,g,p,q]
    linarith only [su,sv]
  have r : τ u = 1 ∨ τ v = 1 := by
    have t {a : V} (o : a = i ∨ a = j ∨ a = k) (ya : G.Adj y a) : τ u = 1 ∨ τ v = 1 := by
      have ta : τ a = 1 := by
        rcases side_kinds h ij ik jk a with ⟨_,g,_⟩|⟨g,_⟩
        · exact g
        · exact (o.elim g.1 fun o => o.elim g.2.1 g.2.2).elim
      have ne : x ≠ a := fun e => w.missing h (e ▸ ya.symm)
      have xa : G.Adj x a := by
        by_contra e
        have f := side_exclusive ij ik jk ne e
        rw [p,ta] at f; norm_num at f
      have c : a ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨xa,ya⟩
      rw [w.parents h,mem_insert,mem_singleton] at c
      rcases c with rfl|rfl
      · exact .inl ta
      · exact .inr ta
    rcases adj_cases (G := G) y i with ⟨_,e1⟩|⟨e,_⟩
    · rcases adj_cases (G := G) y j with ⟨_,e2⟩|⟨e,_⟩
      · rcases adj_cases (G := G) y k with ⟨_,e3⟩|⟨e,_⟩
        · unfold sideNear at g
          rw [e1,e2,e3] at g; norm_num at g
        · exact t (.inr (.inr rfl)) e
      · exact t (.inr (.inl rfl)) e
    · exact t (.inl rfl) e
  have full {a : V} (e : τ a = 1) : φ a = 5/2 := by
    rcases side_kinds h ij ik jk a with ⟨_,_,g⟩|⟨_,g,_⟩
    · unfold sideWeight; rw [e,g]; norm_num
    · rw [e] at g; norm_num at g
  have rim {a : V} (xa : G.Adj x a) (e : τ a = 0) : φ a = 1 := by
    unfold sideWeight; rw [e,side_reach h ij ik jk xa p e]; norm_num
  rcases r with e|e
  · have e' : τ v = 0 := by rwa [e,one_mul] at d
    rw [fx,full e,fy,g,rim vx.symm e',p,e,q,e']
    norm_num
  · have e' : τ u = 0 := by rwa [e,mul_one] at d
    rw [fx,rim xu e',fy,g,full e,p,e,q,e']
    norm_num

lemma side_feet (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (w : circuit G x u y v) (ox : x ≠ i ∧ x ≠ j ∧ x ≠ k) (ou : u ≠ i ∧ u ≠ j ∧ u ≠ k)
    (oy : y ≠ i ∧ y ≠ j ∧ y ≠ k) (ov : v ≠ i ∧ v ≠ j ∧ v ≠ k) (xi : G.Adj x i) (yj : G.Adj y j)
    (fu : G.Adj u i ∨ G.Adj u j ∨ G.Adj u k) (fv : G.Adj v i ∨ G.Adj v j ∨ G.Adj v k) :
    1 ≤ sideShares G i j k x u y v + sideShares G i j k u y v x + sideShares G i j k y v x u +
      sideShares G i j k v x u y := by
  have one {a b : V} (e : G.Adj a b) : A a b = 1 := by simp [e]
  have foot {a l m n : V} (lm : G.Adj l m) (ln : G.Adj l n) (mn : G.Adj m n) (an : a ≠ n)
      (al : G.Adj a l) : A a m = 0 := by
    have e : ¬ G.Adj a m := fun am => an (Diagonal.unique h lm al.symm am.symm ln mn)
    simp [e]
  have apart {a : V} (ua : G.Adj u a) (va : G.Adj v a) (xa : x ≠ a) (ya : y ≠ a) : False := by
    have c : a ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨ua,va⟩
    rw [w.rot.parents h,mem_insert,mem_singleton] at c
    exact c.elim (fun e => ya e.symm) fun e => xa e.symm
  have x1 := one xi
  have x2 := foot ij ik jk ox.2.2 xi
  have x3 := foot ik ij jk.symm ox.2.1 xi
  have y2 := one yj
  have y1 := foot ij.symm jk ik oy.2.2 yj
  have y3 := foot jk ij.symm ik.symm oy.1 yj
  have tests {a : V} (o : a ≠ i ∧ a ≠ j ∧ a ≠ k) (f : G.Adj a i ∨ G.Adj a j ∨ G.Adj a k) :
      (G.Adj a i ∧ A a i = 1 ∧ A a j = 0 ∧ A a k = 0) ∨
        (G.Adj a j ∧ A a i = 0 ∧ A a j = 1 ∧ A a k = 0) ∨
          (G.Adj a k ∧ A a i = 0 ∧ A a j = 0 ∧ A a k = 1) := by
    rcases f with f|f|f
    · exact .inl ⟨f,one f,foot ij ik jk o.2.2 f,foot ik ij jk.symm o.2.1 f⟩
    · exact .inr (.inl ⟨f,foot ij.symm jk ik o.2.2 f,one f,foot jk ij.symm ik.symm o.1 f⟩)
    · exact .inr (.inr ⟨f,foot ik.symm jk.symm ij o.2.1 f,foot jk.symm ik.symm ij.symm o.1 f,one f⟩)
  simp only [sideShares,sideShare,ite_eq_right ox.1,ite_eq_right ox.2.1,ite_eq_right ox.2.2,
    ite_eq_right ou.1,ite_eq_right ou.2.1,ite_eq_right ou.2.2,ite_eq_right oy.1,
    ite_eq_right oy.2.1,ite_eq_right oy.2.2,ite_eq_right ov.1,ite_eq_right ov.2.1,
    ite_eq_right ov.2.2,x1,x2,x3,y1,y2,y3]
  rcases tests ou fu with ⟨p,p1,p2,p3⟩|⟨p,p1,p2,p3⟩|⟨p,p1,p2,p3⟩ <;>
    rcases tests ov fv with ⟨q,q1,q2,q3⟩|⟨q,q1,q2,q3⟩|⟨q,q1,q2,q3⟩ <;>
    first
      | exact (apart p q ox.1 oy.1).elim
      | exact (apart p q ox.2.1 oy.2.1).elim
      | exact (apart p q ox.2.2 oy.2.2).elim
      | (rw [p1,p2,p3,q1,q2,q3]; norm_num)

lemma side_outer (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (w : circuit G x u y v) (ox : τ x = 0) (ou : τ u = 0) (oy : τ y = 0) (ov : τ v = 0) :
    φ x * φ u * φ y * φ v ≤ sideShares G i j k x u y v + sideShares G i j k u y v x +
      sideShares G i j k y v x u + sideShares G i j k v x u y := by
  have e {a : V} (o : τ a = 0) : φ a = ω a := by unfold sideWeight sideRim; rw [o]; ring
  rw [e ox,e ou,e oy,e ov]
  have n := side_shares_nonneg (G := G) i j k
  have n1 := n x u y v
  have n2 := n u y v x
  have n3 := n y v x u
  have n4 := n v x u y
  have zero (z : ω x * ω u * ω y * ω v = 0) : ω x * ω u * ω y * ω v ≤
      sideShares G i j k x u y v + sideShares G i j k u y v x + sideShares G i j k y v x u +
        sideShares G i j k v x u y := by
    rw [z]; positivity
  rcases side_foot h ij ik jk x with s|⟨px,s1,fx⟩
  · exact zero (by rw [s]; ring)
  rcases side_foot h ij ik jk u with s|⟨pu,s2,fu⟩
  · exact zero (by rw [s]; ring)
  rcases side_foot h ij ik jk y with s|⟨py,s3,fy⟩
  · exact zero (by rw [s]; ring)
  rcases side_foot h ij ik jk v with s|⟨pv,s4,fv⟩
  · exact zero (by rw [s]; ring)
  rw [s1,s2,s3,s4]
  have apart {a : V} (xa : G.Adj x a) (ya : G.Adj y a) (ua : u ≠ a) (va : v ≠ a) : False := by
    have c : a ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨xa,ya⟩
    rw [w.parents h,mem_insert,mem_singleton] at c
    exact c.elim (fun e => ua e.symm) fun e => va e.symm
  have key {l m n : V} (lm : G.Adj l m) (ln : G.Adj l n) (mn : G.Adj m n)
      (o : ∀ a, (a ≠ i ∧ a ≠ j ∧ a ≠ k) → a ≠ l ∧ a ≠ m ∧ a ≠ n)
      (t : ∀ a, (G.Adj a i ∨ G.Adj a j ∨ G.Adj a k) → G.Adj a l ∨ G.Adj a m ∨ G.Adj a n)
      (xl : G.Adj x l) (ym : G.Adj y m) :=
    side_feet h lm ln mn w (o x px) (o u pu) (o y py) (o v pv) xl ym (t u fu) (t v fv)
  rcases fx with fx|fx|fx <;> rcases fy with fy|fy|fy
  · exact (apart fx fy pu.1 pv.1).elim
  · linarith only [key ij ik jk (fun _ p => p) (fun _ p => p) fx fy]
  · have t := key ik ij jk.symm (fun _ p => ⟨p.1,p.2.2,p.2.1⟩) (fun _ p => p.imp_right Or.symm)
      fx fy
    unfold sideShares at t ⊢
    linarith only [t]
  · have t := key ij.symm jk ik (fun _ p => ⟨p.2.1,p.1,p.2.2⟩) (fun _ p => or_left_comm.mp p)
      fx fy
    unfold sideShares at t ⊢
    linarith only [t]
  · exact (apart fx fy pu.2.1 pv.2.1).elim
  · have t := key jk ij.symm ik.symm (fun _ p => ⟨p.2.1,p.2.2,p.1⟩) (fun _ p => or_rotate.mp p)
      fx fy
    unfold sideShares at t ⊢
    linarith only [t]
  · have t := key ik.symm jk.symm ij (fun _ p => ⟨p.2.2,p.1,p.2.1⟩) (fun _ p => or_rotate.mpr p)
      fx fy
    unfold sideShares at t ⊢
    linarith only [t]
  · have t := key jk.symm ik.symm ij.symm (fun _ p => ⟨p.2.2,p.2.1,p.1⟩)
      (fun _ p => (or_rotate.mpr p).imp_right Or.symm) fx fy
    unfold sideShares at t ⊢
    linarith only [t]
  · exact (apart fx fy pu.2.2 pv.2.2).elim

lemma side_quad (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (w : circuit G x u y v) : φ x * φ u * φ y * φ v ≤
      25/4 * (τ x * τ u + τ u * τ y + τ y * τ v + τ v * τ x) +
        (sideShares G i j k x u y v + sideShares G i j k u y v x + sideShares G i j k y v x u +
          sideShares G i j k v x u y) := by
  have n := side_shares_nonneg (G := G) i j k
  have n1 := n x u y v
  have n2 := n u y v x
  have n3 := n y v x u
  have n4 := n v x u y
  have o (a : V) : τ a = 1 ∨ τ a = 0 := by
    rcases side_kinds h ij ik jk a with ⟨_,g,_⟩|⟨_,g,_⟩
    · exact .inl g
    · exact .inr g
  rcases o x with p|p
  · linarith only [side_touch h ij ik jk w p,n1,n2,n3,n4]
  rcases o u with q|q
  · linarith only [side_touch h ij ik jk w.rot q,n1,n2,n3,n4]
  rcases o y with s|s
  · linarith only [side_touch h ij ik jk w.rot.rot s,n1,n2,n3,n4]
  rcases o v with t|t
  · linarith only [side_touch h ij ik jk w.rot.rot.rot t,n1,n2,n3,n4]
  rw [p,q,s,t]
  linarith only [side_outer h ij ik jk w p q s t]

lemma side_face (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k) :
    aroundSum G (fun x u y v => φ x * φ u * φ y * φ v) ≤
      1800 + 4 * aroundSum G (sideShares G i j k) := by
  have t := around_mono (G := G) (F := fun x u y v => φ x * φ u * φ y * φ v)
    (H := fun x u y v => 25/4 * (τ x * τ u + τ u * τ y + τ y * τ v + τ v * τ x) +
        (sideShares G i j k x u y v + sideShares G i j k u y v x + sideShares G i j k y v x u +
          sideShares G i j k v x u y)) fun x u y v w => side_quad h ij ik jk w
  have e : aroundSum G (fun x u _ _ => τ x * τ u) = 72 := by
    rw [side_near h τ τ]
    have s (a : V) : τ a * (∑ b, A a b * τ b) =
        (0 + 0 * ν a + 1 * τ a) * (0 + 1 * ν a + 0 * τ a) := by
      rw [(side_steps h a).1]; ring
    simp only [s,side_product h ij ik jk]
    norm_num
  rw [around_add (fun x u y v => 25/4 * (τ x * τ u + τ u * τ y + τ y * τ v + τ v * τ x)),
    around_scale (25/4) fun x u y v => τ x * τ u + τ u * τ y + τ y * τ v + τ v * τ x,
    side_turns fun x u _ _ => τ x * τ u,side_turns (sideShares G i j k),e] at t
  linarith only [t]

lemma side_share_prism (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    triangleSum G (fun i j _ => A u i * A y i * (A x j * A v j)) = prismWalk G x u y v := by
  obtain ⟨r,ur,yr⟩ := Diagonal.triangle h w.2.2.2.1
  obtain ⟨q,vq,xq⟩ := Diagonal.triangle h w.2.2.2.2.2
  rw [face_tip_pair h fun i j => A u i * A y i * (A x j * A v j),prism_walk h w ur yr xq vq]
  have e (i : V) : (∑ j, A i j * (A u i * A y i * (A x j * A v j))) =
      A i u * A i y * A q i := by
    have t := apex_sum h w.2.2.2.2.2.symm xq vq fun j => A i j
    rw [adj_flip_rat q i,← t,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [adj_flip_rat u i,adj_flip_rat y i,adj_flip_rat x j,adj_flip_rat v j]
    ring
  simp only [e]
  exact apex_sum h w.2.2.2.1 ur yr fun i => A q i

lemma side_share_met (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    triangleSum G (fun i j k => A u i * A y i * if u = j then 0 else A x j * A v k) ≤
      met (Walk.of w) := by
  classical
  have term {i j k : V} (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
      (n : A u i * A y i * (if u = j then 0 else A x j * A v k) ≠ 0) :
      Coincidence G i u y j k x v ∧
        A u i * A y i * (if u = j then 0 else A x j * A v k) = 1 := by
    by_cases uj : u = j
    · rw [ite_eq_left uj,mul_zero] at n; exact (n rfl).elim
    rw [ite_eq_right uj] at n ⊢
    rcases adj_cases (G := G) u i with ⟨_,e⟩|⟨a,e⟩
    · rw [e] at n; exact (n (by ring)).elim
    rcases adj_cases (G := G) y i with ⟨_,f⟩|⟨b,f⟩
    · rw [f] at n; exact (n (by ring)).elim
    rcases adj_cases (G := G) x j with ⟨_,g⟩|⟨c,g⟩
    · rw [g] at n; exact (n (by ring)).elim
    rcases adj_cases (G := G) v k with ⟨_,l⟩|⟨d,l⟩
    · rw [l] at n; exact (n (by ring)).elim
    exact ⟨⟨a.symm,b.symm,ij,ik,w.2.2.2.1,jk,w.2.2.1,c,w.2.2.2.2.1.symm,d,w.2.2.2.2.2.symm,uj⟩,
      by rw [e,f,g,l]; norm_num⟩
  by_cases s : (Walk.of w).meets
  · obtain ⟨r,g,k',q⟩ := s
    change Coincidence G r u y g k' x v at q
    have one : met (Walk.of w) = 1 := ite_eq_left ⟨r,g,k',q⟩
    have t := triangle_mono (G := G)
      (F := fun i j k => A u i * A y i * if u = j then 0 else A x j * A v k)
      (H := fun i j k => if i = r then if j = g then if k = k' then 1 else 0 else 0 else 0)
      fun i j k ij ik jk => by
        by_cases n : A u i * A y i * (if u = j then 0 else A x j * A v k) = 0
        · rw [n]
          split
          · split
            · split <;> norm_num
            · exact le_rfl
          · exact le_rfl
        · obtain ⟨p,e⟩ := term ij ik jk n
          obtain ⟨rfl,rfl,rfl⟩ := same_walk h q p
          rw [e]
          simp
    refine t.trans ?_
    rw [one]
    have d : triangleSum G (fun i j k => if i = r then if j = g then if k = k' then (1 : ℚ)
        else 0 else 0 else 0) ≤ ∑ i, ∑ j, ∑ k, if i = r then if j = g then if k = k' then (1 : ℚ)
          else 0 else 0 else 0 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      split
      · exact le_rfl
      · split
        · split
          · split <;> norm_num
          · exact le_rfl
        · exact le_rfl
    refine d.trans (le_of_eq ?_)
    simp
  · have zero : met (Walk.of w) = 0 := ite_eq_right s
    rw [zero]
    refine sum_nonpos fun i _ => sum_nonpos fun j _ => sum_nonpos fun k _ => ?_
    split
    · next p =>
      by_contra n
      exact s ⟨i,j,k,(term p.1 p.2.1 p.2.2 (ne_of_gt (not_le.mp n))).1⟩
    · exact le_rfl

lemma side_share_total (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    triangleSum G (sideShare G x u y v) ≤ 1/2 * prismWalk G x u y v + met (Walk.of w) := by
  have e : triangleSum G (sideShare G x u y v) =
      triangleSum G (fun i j k => 1/2 * (A u i * A y i * (A x j * A v j)) +
        A u i * A y i * if u = j then 0 else A x j * A v k) := by
    congr 1
    funext i j k
    unfold sideShare
    ring
  rw [e,triangle_add,triangle_scale (1/2) fun i j _ => A u i * A y i * (A x j * A v j),
    side_share_prism h w]
  linarith only [side_share_met h w]

lemma side_quartic (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j k => aroundSum G (fun x u y v => sideWeight G i j k x *
      sideWeight G i j k u * sideWeight G i j k y * sideWeight G i j k v)) ≤
        2494800 + 144 * ((prismPairs G).card : ℚ) + 24 * ∑ w : Walk G, met w := by
  have t := triangle_mono (G := G) fun i j k ij ik jk => side_face h ij ik jk
  have a : triangleSum G (fun i j k => 1800 + 4 * aroundSum G (sideShares G i j k)) =
      1800 * triangleSum G (fun _ _ _ => 1) +
        4 * triangleSum G (fun i j k => aroundSum G (sideShares G i j k)) := by
    rw [← triangle_scale,← triangle_scale,← triangle_add]
    simp only [mul_one]
  have b : triangleSum G (fun i j k => aroundSum G (sideShares G i j k)) =
      aroundSum G (fun x u y v => 6 * triangleSum G (sideShare G x u y v)) := by
    rw [← side_swap fun x u y v i j k => sideShares G i j k x u y v]
    congr 1
    funext x u y v
    exact side_orders (sideShare G x u y v)
  have c : aroundSum G (fun x u y v => triangleSum G (sideShare G x u y v)) ≤
      1/2 * aroundSum G (prismWalk G) + ∑ w : Walk G, met w := by
    rw [around_walks,around_walks,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun w _ => side_share_total h w.2
  rw [a,b,around_scale 6 fun x u y v => triangleSum G (sideShare G x u y v),triangle_count h] at t
  rw [prism_around h] at c
  linarith only [t,c]

theorem square_faces (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (fun x u y v => triangleSum G (fun i j k =>
      mixedForm G (squareMark x u y v) (faceMark i j k) ^ 2)) ≤
        75974976 + 8064 * ((prismPairs G).card : ℚ) + 768 * ∑ w : Walk G, met w := by
  let Q (i j k : V) : ℚ := aroundSum G (fun x u y v => sideWeight G i j k x *
    sideWeight G i j k u * sideWeight G i j k y * sideWeight G i j k v)
  let R (i j k : V) : ℚ := triangleSum G (fun a b c =>
    sideRim G i j k a * sideRim G i j k b * sideRim G i j k c)
  have t := triangle_mono (G := G)
    (F := fun i j k => aroundSum G (fun x u y v =>
      mixedForm G (squareMark x u y v) (faceMark i j k) ^ 2))
    (H := fun i j k => (-2784) * 1 + 32 * Q i j k + 48 * R i j k) fun i j k ij ik jk => by
      rw [side_triangle h ij ik jk,side_cubic h ij ik jk]
      exact le_of_eq (by ring)
  have q : triangleSum G Q ≤ _ := side_quartic h
  have r : triangleSum G R ≤ _ := side_rims h
  rw [triangle_add,triangle_add,triangle_scale (-2784) fun _ _ _ => 1,triangle_scale 32 Q,
    triangle_scale 48 R,triangle_count h] at t
  rw [side_swap fun x u y v i j k => mixedForm G (squareMark x u y v) (faceMark i j k) ^ 2]
  linarith only [t,q,r]

end Conway99.Correspondence
