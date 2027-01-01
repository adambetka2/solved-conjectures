module

public import Conway99.MixedTest

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j z r s t : V}

local notation "A" => G.adjMatrix ℚ
local notation "ℓ" => loads V

def faceTipLoad (i j z x : V) : ℚ :=
  (if i = x then 1 else 0) + (if j = x then 1 else 0) + if z = x then 1 else 0

def faceTipNear (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j z x : V) : ℚ :=
  G.adjMatrix ℚ x i + G.adjMatrix ℚ x j + G.adjMatrix ℚ x z

lemma face_tip_square (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    (∑ k, A x k * A k y) = 12 * (if x = y then 1 else 0) - A x y + 2 := by
  have t := congrFun (congrFun (adjMatrix_sq_rat h) x) y
  rw [Matrix.mul_apply] at t
  rw [t]
  simp [TriangleForest.onesMatrix,Matrix.one_apply]

lemma face_tip_common (h : G.IsSRGWith 99 14 1 2) (x i : V) :
    A x i * (∑ k, A x k * A k i) = A x i := by
  rw [face_tip_square h]
  by_cases e : x = i
  · subst i
    simp
  · rw [ite_eq_right e]
    linear_combination (-1 : ℚ) * adj_square_rat (G := G) x i

lemma face_tip_edges (h : G.IsSRGWith 99 14 1 2) : (∑ s, ∑ t, A s t) = 1386 := by
  simp only [degree_sum h,sum_const,card_univ,h.card,nsmul_eq_mul]
  norm_num

lemma face_tip_meet (h : G.IsSRGWith 99 14 1 2) (rs : G.Adj r s) (rt : G.Adj r t)
    (st : G.Adj s t) (a : V) : A r a * A s a = if a = t then 1 else 0 := by
  rw [adj_flip_rat r a,adj_flip_rat s a,mixed_common_one h rs rt st]
  exact if_congr eq_comm rfl rfl

lemma tip_form_load (h : G.IsSRGWith 99 14 1 2) (x r : V) :
    ℓ (tipMark G x) r = 14 * (if r = x then 1 else 0) + 2 * A x r := by
  have t (q : V) : tipMark G x r q = (if r = x then 1 else 0) * A r q +
      A r q * (if q = x then 1 else 0) + A x r * (A r q * A q x) := by
    change A r q * _ = _
    rw [adj_flip_rat q x]
    ring
  rw [loads_apply]
  simp only [t,sum_add_distrib,← mul_sum]
  rw [degree_sum h,face_tip_square h]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  rw [adj_flip_rat r x]
  have d := adj_square_rat (G := G) x r
  by_cases e : r = x
  · subst r
    simp
  · rw [ite_eq_right e,ite_eq_right e,ite_eq_right e]
    linear_combination (-1 : ℚ) * d

lemma tip_form_weight (h : G.IsSRGWith 99 14 1 2) (x r : V) :
    (loadForm G *ᵥ ℓ (tipMark G x)) r = 7/2 * A x r + 2 * (if r = x then 1 else 0) + 1/3 := by
  rw [mixed_load_apply,mulVec,dotProduct]
  simp only [tip_form_load h]
  have t (q : V) : A r q * (14 * (if q = x then 1 else 0) + 2 * A x q) =
      14 * (A r q * if q = x then 1 else 0) + 2 * (A r q * A q x) := by
    rw [adj_flip_rat x q]
    ring
  simp only [t,sum_add_distrib,← mul_sum]
  rw [degree_sum h,face_tip_square h]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  rw [adj_flip_rat r x]
  split <;> ring

lemma tip_form_left (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (x : V) :
    (A * tipMark G x) i j =
      (if i = x then 1 else 0) + (if j = x then 1 else 0) + A x i * A x j := by
  obtain ⟨z,iz,jz⟩ := Diagonal.triangle h ij
  have t (k : V) : A i k * tipMark G x k j =
      A k i * A k j * ((if k = x then 1 else 0) + (if j = x then 1 else 0) + A x k * A x j) := by
    change A i k * (A k j * _) = _
    rw [adj_flip_rat i k]
    ring
  rw [Matrix.mul_apply]
  simp only [t]
  rw [apex_sum h ij iz jz fun k => (if k = x then 1 else 0) + (if j = x then 1 else 0) +
    A x k * A x j,mixed_common_one h jz.symm iz.symm ij.symm,mixed_common_one h ij iz jz]
  ring

lemma tip_form_right (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (x : V) :
    (tipMark G x * A) i j =
      (if i = x then 1 else 0) + (if j = x then 1 else 0) + A x i * A x j := by
  have t : (tipMark G x * A)ᵀ = A * tipMark G x := by
    rw [transpose_mul,adjMatrix_transpose,(tip_mark_symm x).eq]
  have s := congrFun (congrFun t j) i
  rw [tip_form_left h ij.symm] at s
  change (tipMark G x * A) i j = _ at s
  rw [s]
  ring

lemma tip_form_hub (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (x : V) :
    (∑ p, ∑ q, A i p * A p q * (A x p * A x q) * A q j) =
      hubCount G i j x + A x i + A x j - A x i * A x j := by
  have t (p q : V) : A i p * A p q * (A x p * A x q) * A q j =
      A x p * A x q * A p q * (if circuit G p i j q then 1 else 0) +
        (if q = i then A x i * (A x p * A p i) else 0) +
          (if p = j then A x j * (A x q * A q j) else 0) -
            if p = j then if q = i then A x i * A x j else 0 else 0 := by
    have o : A i j = 1 := by simp [ij]
    have o' : A j i = 1 := by simp [ij.symm]
    by_cases a : p = j
    · subst p
      rw [ite_eq_right fun w : circuit G j i j q => w.1 rfl,ite_eq_left rfl,ite_eq_left rfl,o]
      by_cases b : q = i
      · subst q
        rw [ite_eq_left rfl,ite_eq_left rfl,o,o']
        ring
      · rw [ite_eq_right b,ite_eq_right b,adj_flip_rat j q]
        linear_combination (A x j * A x q) * adj_square_rat (G := G) q j
    · rw [ite_eq_right a,ite_eq_right a]
      by_cases b : q = i
      · subst q
        rw [ite_eq_right fun w : circuit G p i j i => w.2.1 rfl,ite_eq_left rfl,o,adj_flip_rat i p]
        linear_combination (A x p * A x i) * adj_square_rat (G := G) p i
      · rw [ite_eq_right b]
        by_cases w : circuit G p i j q
        · rw [ite_eq_left w,show A i p = 1 by simp [w.2.2.1.symm],
            show A q j = 1 by simp [w.2.2.2.2.1.symm]]
          ring
        · rw [ite_eq_right w]
          by_cases c : G.Adj i p
          · by_cases d : G.Adj p q
            · have e : ¬ G.Adj q j := fun e =>
                w ⟨a,fun f => b f.symm,c.symm,ij,e.symm,d.symm⟩
              simp [e]
            · simp [d]
          · simp [c]
  have s1 : (∑ p, ∑ q, if q = i then A x i * (A x p * A p i) else 0) = A x i := by
    simp only [sum_ite_eq',mem_univ,↓reduceIte,← mul_sum]
    exact face_tip_common h x i
  have s2 : (∑ p, ∑ q, if p = j then A x j * (A x q * A q j) else 0) = A x j := by
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,↓reduceIte,← mul_sum]
    exact face_tip_common h x j
  have s3 : (∑ p, ∑ q, if p = j then if q = i then A x i * A x j else 0 else 0) =
      A x i * A x j := by
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,↓reduceIte]
  simp only [t,sum_sub_distrib,sum_add_distrib]
  rw [s1,s2,s3]
  rfl

lemma tip_form_inner (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (x : V) :
    (A * tipMark G x * A) i j = 12 * ((if i = x then 1 else 0) + if j = x then 1 else 0) +
      3 * (A x i + A x j) - 3 * (A x i * A x j) + hubCount G i j x := by
  have t (q : V) : (A * tipMark G x) i q * A q j =
      A x i * (A x q * A q j) + (∑ p, A i p * A p x) * (if q = x then A x j else 0) +
        ∑ p, A i p * A p q * (A x p * A x q) * A q j := by
    rw [Matrix.mul_apply,sum_mul,sum_mul]
    have e : A x i * (A x q * A q j) = ∑ p, if p = x then A x i * (A x q * A q j) else 0 := by
      simp only [sum_ite_eq',mem_univ,↓reduceIte]
    rw [e,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    change A i p * (A p q * _) * A q j = _
    by_cases a : p = x
    · subst p
      by_cases b : q = x
      · subst q
        simp
      · rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_right b,ite_eq_right b,adj_flip_rat i x]
        ring
    · rw [ite_eq_right a,ite_eq_right a]
      by_cases b : q = x
      · subst q
        rw [ite_eq_left rfl,ite_eq_left rfl]
        ring
      · rw [ite_eq_right b,ite_eq_right b]
        ring
  rw [Matrix.mul_apply]
  simp only [t,sum_add_distrib,← mul_sum]
  rw [sum_comm (f := fun q p => A i p * A p q * (A x p * A x q) * A q j),tip_form_hub h ij,
    face_tip_square h,face_tip_square h]
  simp only [sum_ite_eq',mem_univ,↓reduceIte]
  have o : A i j = 1 := by simp [ij]
  have e1 : A x i * (if x = j then 1 else 0) = if j = x then 1 else 0 := by
    by_cases a : j = x
    · subst x
      simp [ij.symm]
    · rw [ite_eq_right a,ite_eq_right fun b => a b.symm,mul_zero]
  have e2 : (if i = x then 1 else 0) * A x j = if i = x then 1 else 0 := by
    by_cases a : i = x
    · subst x
      simp [ij]
    · rw [ite_eq_right a,zero_mul]
  rw [adj_flip_rat i x]
  linear_combination 12 * e1 + 12 * e2

lemma tip_form_edge (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (x : V) :
    mixedImage G (tipMark G x) i j = 28 * (A x i * A x j) - 5/2 * (A x i + A x j) -
      2 * hubCount G i j x + 2/3 := by
  rw [mixed_image_apply]
  change 24 * (tipMark G x i j) - ((A * tipMark G x) i j + (tipMark G x * A) i j) -
    2 * (A * tipMark G x * A) i j + ((loadForm G *ᵥ ℓ (tipMark G x)) i +
      (loadForm G *ᵥ ℓ (tipMark G x)) j) = _
  rw [tip_form_left h ij,tip_form_right h ij,tip_form_inner h ij,tip_form_weight h,
    tip_form_weight h]
  change 24 * (A i j * _) - _ - _ + _ = _
  rw [show A i j = 1 by simp [ij]]
  ring

lemma tip_form_side (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    (∑ j, A y j * hubCount G y j x) = 2 - 2 * (if x = y then 1 else 0) - 2 * A x y := by
  have t (b c : V) : (∑ j, A y j * (A x b * A x c * A b c * if circuit G b y j c then 1 else 0)) =
      A x b * (A b y - if x = y then 1 else 0) * (A x c * A c b) -
        if c = y then A x y * (A x b * A b y) else 0 := by
    by_cases p : G.Adj x b
    · by_cases q : G.Adj x c
      · by_cases r : G.Adj b c
        · have e (j : V) : A y j * (A x b * A x c * A b c * if circuit G b y j c then 1 else 0) =
              A j y * if circuit G y b c j then 1 else 0 := by
            have f : circuit G b y j c ↔ circuit G y b c j :=
              ⟨fun w => ⟨w.2.1,w.1,w.2.2.1.symm,w.2.2.2.2.2.symm,w.2.2.2.2.1.symm,w.2.2.2.1.symm⟩,
                fun w => ⟨w.2.1,w.1,w.2.2.1.symm,w.2.2.2.2.2.symm,w.2.2.2.2.1.symm,
                  w.2.2.2.1.symm⟩⟩
            rw [if_congr f rfl rfl,adj_flip_rat y j]
            simp [p,q,r]
          simp only [e]
          rw [side_count h r p.symm q.symm,adj_flip_rat y b]
          by_cases m : c = y
          · subst c
            simp [p,q,r,r.symm,eq_comm]
          · have n : ¬ y = c := fun e => m e.symm
            simp [p,q,r.symm,m,n,eq_comm (a := x)]
        · have r' : ¬ G.Adj c b := fun e => r e.symm
          by_cases m : c = y
          · subst c
            simp [r,r']
          · simp [r,r',m]
      · by_cases m : c = y
        · subst c
          simp [q]
        · simp [q,m]
    · simp [p]
  have e : (∑ j, A y j * hubCount G y j x) = ∑ b, ∑ c, ∑ j,
      A y j * (A x b * A x c * A b c * if circuit G b y j c then 1 else 0) := by
    simp only [hubCount,hubPair,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_comm
  have f (b : V) : A x b * (A b y - if x = y then 1 else 0) * (∑ c, A x c * A c b) =
      A x b * A b y - (if x = y then 1 else 0) * A x b := by
    linear_combination (A b y - if x = y then 1 else 0) * face_tip_common h x b
  rw [e]
  simp only [t,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,← mul_sum,f]
  rw [face_tip_common h,face_tip_square h,degree_sum h]
  ring

lemma tip_form_total (h : G.IsSRGWith 99 14 1 2) (y : V) : (∑ i, ∑ j, tipMark G y i j) = 42 := by
  have t := tip_form_load h y
  simp only [loads_apply] at t
  simp only [t,sum_add_distrib,← mul_sum]
  rw [degree_sum h]
  simp
  norm_num

lemma tip_form_row (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    (∑ i, ∑ j, tipMark G y i j * A x i) = 12 * A x y + 24 * (if x = y then 1 else 0) + 4 := by
  have t := tip_form_load h y
  simp only [loads_apply] at t
  simp only [← sum_mul,t,add_mul,sum_add_distrib]
  have e (i : V) : 2 * A y i * A x i = 2 * (A x i * A i y) := by
    rw [adj_flip_rat y i]
    ring
  simp only [e,← mul_sum]
  rw [face_tip_square h]
  simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  split <;> ring

lemma tip_form_column (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    (∑ i, ∑ j, tipMark G y i j * A x j) = 12 * A x y + 24 * (if x = y then 1 else 0) + 4 := by
  rw [← tip_form_row h,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [(tip_mark_symm y).apply i j]

lemma tip_form_split (f : V → V → ℚ) (s : ∀ i j, f i j = f j i) (y : V) :
    (∑ i, ∑ j, tipMark G y i j * f i j) = 2 * (∑ j, A y j * f y j) +
      ∑ i, ∑ j, A y i * A y j * A i j * f i j := by
  have t (i j : V) : tipMark G y i j * f i j = (if i = y then A y j * f y j else 0) +
      (if j = y then A y i * f y i else 0) + A y i * A y j * A i j * f i j := by
    change A i j * _ * f i j = _
    by_cases a : i = y
    · subst i
      by_cases b : j = y
      · subst j
        simp
      · simp only [ite_eq_right b,↓reduceIte]
        ring
    · by_cases b : j = y
      · subst j
        simp only [ite_eq_right a,↓reduceIte]
        rw [s i y,adj_flip_rat i y]
        ring
      · simp only [ite_eq_right a,ite_eq_right b]
        ring
  have e : (∑ i, ∑ j, if i = y then A y j * f y j else 0) = ∑ j, A y j * f y j := by
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,↓reduceIte]
  simp only [t,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  rw [e]
  ring

lemma tip_form_cross (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    (∑ i, ∑ j, tipMark G y i j * (A x i * A x j)) = 14 * (if x = y then 1 else 0) + 2 * A x y := by
  have t (i j : V) : A y i * A y j * A i j * (A x i * A x j) =
      (if x = y then 1 else 0) * (A y i * (A y j * A j i)) := by
    by_cases a : G.Adj y i
    · by_cases b : G.Adj y j
      · by_cases c : G.Adj i j
        · by_cases e : x = y
          · subst x
            simp [a,b,c,c.symm]
          · by_cases p : G.Adj x i
            · have q : ¬ G.Adj x j := fun q => e (Diagonal.unique h c p.symm q.symm a.symm b.symm)
              simp [q,e]
            · simp [p,e]
        · have c' : ¬ G.Adj j i := fun e => c e.symm
          simp [c,c']
      · simp [b]
    · simp [a]
  rw [tip_form_split (fun i j => A x i * A x j) fun i j => mul_comm _ _]
  have e (j : V) : A y j * (A x y * A x j) = A x y * (A x j * A j y) := by
    rw [adj_flip_rat y j]
    ring
  simp only [t,e,← mul_sum]
  rw [face_tip_common h]
  simp only [face_tip_common h]
  rw [degree_sum h]
  ring

lemma tip_form_hubs (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    (∑ i, ∑ j, tipMark G y i j * hubCount G i j x) =
      4 - 4 * (if x = y then 1 else 0) - 4 * A x y + 2 * tipCount G y x := by
  rw [tip_form_split (fun i j => hubCount G i j x) fun i j => (hub_swap i j x).symm,
    tip_form_side h,tipCount]
  ring

lemma tip_form_value (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    mixedForm G (tipMark G y) (tipMark G x) =
      280 * (if x = y then 1 else 0) + 4 * A x y - 4 * tipCount G y x := by
  have t (i j : V) : tipMark G y i j * mixedImage G (tipMark G x) i j =
      28 * (tipMark G y i j * (A x i * A x j)) - 5/2 * (tipMark G y i j * A x i) -
        5/2 * (tipMark G y i j * A x j) - 2 * (tipMark G y i j * hubCount G i j x) +
          2/3 * tipMark G y i j := by
    by_cases a : G.Adj i j
    · rw [tip_form_edge h a]
      ring
    · have z : tipMark G y i j = 0 := by
        change A i j * _ = 0
        simp [a]
      rw [z]
      ring
  change (∑ i, ∑ j, tipMark G y i j * mixedImage G (tipMark G x) i j) = _
  simp only [t,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [tip_form_cross h,tip_form_row h,tip_form_column h,tip_form_hubs h,tip_form_total h]
  ring

lemma tip_form_corner (h : G.IsSRGWith 99 14 1 2) (x : V) : tipCount G x x = 0 := by
  rw [tipCount,sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_,zero_div]
  by_cases a : G.Adj x i
  · by_cases b : G.Adj x j
    · by_cases c : G.Adj i j
      · rw [(hub_corner h a b c).2,mul_zero]
      · simp [c]
    · simp [b]
  · simp [a]

lemma tip_self (h : G.IsSRGWith 99 14 1 2) (x : V) :
    mixedForm G (tipMark G x) (tipMark G x) = 280 := by
  rw [tip_form_value h,tip_form_corner h]
  simp

omit [DecidableEq V] in
lemma face_tip_weight (F : V → V → V → ℚ) :
    triangleSum G F = ∑ i, ∑ j, ∑ z, A i j * A i z * A j z * F i j z := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
  by_cases a : G.Adj i j
  · by_cases b : G.Adj i z
    · by_cases c : G.Adj j z
      · simp [a,b,c]
      · simp [c]
    · simp [b]
  · simp [a]

lemma tip_form_prisms (h : G.IsSRGWith 99 14 1 2) :
    (∑ s, ∑ t, A s t * tipCount G s t) = 6 * ((prismPairs G).card : ℚ) := by
  have e (s : V) : (∑ t, A s t * tipCount G s t) =
      1/2 * ∑ i, ∑ j, A i j * A i s * A j s * ∑ t, hubCount G i j t * A t s := by
    have r (t : V) : A s t * tipCount G s t =
        1/2 * ∑ i, ∑ j, A i j * A i s * A j s * (hubCount G i j t * A t s) := by
      rw [tipCount,mul_div_assoc',mul_sum,div_eq_mul_inv,mul_comm _ (2 : ℚ)⁻¹]
      norm_num only
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [adj_flip_rat s t,adj_flip_rat s i,adj_flip_rat s j]
      ring
    simp only [r,← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
  have t := triangle_hubs h
  rw [face_tip_weight] at t
  simp only [e,← mul_sum]
  rw [sum_comm]
  have f (i : V) : (∑ s, ∑ j, A i j * A i s * A j s * ∑ t, hubCount G i j t * A t s) =
      ∑ j, ∑ s, A i j * A i s * A j s * ∑ t, hubCount G i j t * A t s := sum_comm
  simp only [f]
  rw [t]
  ring

theorem tip_adjacent (h : G.IsSRGWith 99 14 1 2) :
    ∑ s, ∑ t, G.adjMatrix ℚ s t * mixedForm G (tipMark G s) (tipMark G t) =
      5544 - 24 * ((prismPairs G).card : ℚ) := by
  have t (s t : V) : A s t * mixedForm G (tipMark G s) (tipMark G t) =
      4 * A s t - 4 * (A s t * tipCount G s t) := by
    rw [tip_form_value h,adj_flip_rat t s]
    by_cases e : t = s
    · subst t
      simp
    · rw [ite_eq_right e]
      linear_combination 4 * adj_square_rat (G := G) s t
  simp only [t,sum_sub_distrib,← mul_sum]
  rw [face_tip_edges h,tip_form_prisms h]
  ring

lemma tip_form_pairs (h : G.IsSRGWith 99 14 1 2) :
    ∑ s, ∑ t, mixedForm G (tipMark G s) (tipMark G t) ^ 2 =
      7783776 - 192 * ((prismPairs G).card : ℚ) + 16 * ∑ s, ∑ t, tipCount G s t ^ 2 := by
  have t (s t : V) : mixedForm G (tipMark G s) (tipMark G t) ^ 2 =
      78400 * (if t = s then 1 else 0) + 16 * A s t - 32 * (A s t * tipCount G s t) +
        16 * tipCount G s t ^ 2 := by
    rw [tip_form_value h,adj_flip_rat t s]
    by_cases e : t = s
    · subst t
      rw [tip_form_corner h]
      simp
      norm_num
    · rw [ite_eq_right e]
      linear_combination 16 * adj_square_rat (G := G) s t
  simp only [t,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [face_tip_edges h,tip_form_prisms h]
  simp only [sum_ite_eq',mem_univ,↓reduceIte,sum_const,card_univ,h.card,nsmul_eq_mul]
  ring

theorem tip_pairs (h : G.IsSRGWith 99 14 1 2) :
    ∑ s, ∑ t, mixedForm G (tipMark G s) (tipMark G t) ^ 2 ≤
      7783776 - 192 * ((prismPairs G).card : ℚ) + 16 * ∑ s, ∑ t, tipCount G s t ^ 2 :=
  (tip_form_pairs h).le

lemma face_tip_dot (i j z : V) (f : V → ℚ) :
    (∑ x, faceTipLoad i j z x * f x) = f i + f j + f z := by
  simp only [faceTipLoad,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,
    ↓reduceIte]

lemma face_tip_mass (i j z : V) : (∑ x, faceTipLoad i j z x) = 3 := by
  simp only [faceTipLoad,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]
  norm_num

lemma face_tip_degree (h : G.IsSRGWith 99 14 1 2) (i j z : V) :
    (∑ x, faceTipNear G i j z x) = 42 := by
  have d (i : V) : (∑ x, A x i) = 14 := by
    simp only [adj_flip_rat _ i]
    exact degree_sum h i
  simp only [faceTipNear,sum_add_distrib,d]
  norm_num

lemma face_tip_next (i j z r : V) :
    (∑ s, A r s * faceTipLoad i j z s) = faceTipNear G i j z r := by
  simp only [mul_comm (A r _)]
  exact face_tip_dot i j z fun s => A r s

lemma face_tip_kind (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z)
    (x : V) : (faceTipLoad i j z x = 1 ∧ faceTipNear G i j z x = 2) ∨
      (faceTipLoad i j z x = 0 ∧ faceTipNear G i j z x = 1) ∨
        (faceTipLoad i j z x = 0 ∧ faceTipNear G i j z x = 0) := by
  unfold faceTipLoad faceTipNear
  by_cases a : i = x
  · subst x
    left
    simp [ij,iz,ij.ne.symm,iz.ne.symm]
    norm_num
  by_cases b : j = x
  · subst x
    left
    simp [ij.symm,jz,ij.ne,jz.ne.symm]
    norm_num
  by_cases c : z = x
  · subst x
    left
    simp [iz.symm,jz.symm,iz.ne,jz.ne]
    norm_num
  right
  have p := mixed_common_one h ij iz jz x
  have q := mixed_common_one h iz ij jz.symm x
  have r := mixed_common_one h jz ij.symm iz.symm x
  rw [ite_eq_right a,ite_eq_right b,ite_eq_right c]
  rw [ite_eq_right c] at p
  rw [ite_eq_right b] at q
  rw [ite_eq_right a] at r
  simp only [_root_.SimpleGraph.adjMatrix_apply] at p q r ⊢
  split_ifs at p q r ⊢ <;>
    first
    | norm_num; done
    | exact (by linarith only [p,q,r] : False).elim

lemma face_tip_corner (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) (x : V) : faceTipLoad i j z x * faceCount G i j z x = 0 := by
  have t (a : V) (e : faceCount G i j z a = 0) :
      (if a = x then (1 : ℚ) else 0) * faceCount G i j z x = 0 := by
    by_cases c : a = x
    · rw [← c,e,mul_zero]
    · rw [ite_eq_right c,zero_mul]
  have a : faceCount G i j z i = 0 := by
    rw [faceCount,(hub_corner h ij iz jz).1,(hub_corner h iz ij jz.symm).1,
      (hub_corner h ij iz jz).2]
    norm_num
  have b : faceCount G i j z j = 0 := by
    rw [faceCount,hub_swap j i,(hub_corner h ij.symm jz iz).1,(hub_corner h ij.symm jz iz).2,
      (hub_corner h jz ij.symm iz.symm).1]
    norm_num
  have c : faceCount G i j z z = 0 := by
    rw [faceCount,hub_swap z i,hub_swap z j,(hub_corner h iz.symm jz.symm ij).1,
      (hub_corner h iz.symm jz.symm ij).2,(hub_corner h jz.symm iz.symm ij.symm).1]
    norm_num
  rw [faceTipLoad,add_mul,add_mul,t i a,t j b,t z c]
  norm_num

lemma face_tip_form (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z)
    (x : V) : mixedForm G (faceMark i j z) (tipMark G x) = 4 + 56 * faceTipLoad i j z x -
      10 * faceTipNear G i j z x - 4 * faceCount G i j z x := by
  rw [face_mark_form,tip_form_edge h ij,tip_form_edge h ij.symm,tip_form_edge h iz,
    tip_form_edge h iz.symm,tip_form_edge h jz,tip_form_edge h jz.symm,hub_swap i j,hub_swap i z,
    hub_swap j z,mixed_common_one h ij iz jz,mixed_common_one h ij.symm jz iz,
    mixed_common_one h iz ij jz.symm,mixed_common_one h iz.symm jz.symm ij,
    mixed_common_one h jz ij.symm iz.symm,mixed_common_one h jz.symm iz.symm ij.symm]
  unfold faceTipLoad faceTipNear faceCount
  ring

lemma face_tip_near (h : G.IsSRGWith 99 14 1 2) (i j z x : V) :
    faceTipNear G i j z x * faceCount G i j z x = hubCount G i j x * A x z +
      hubCount G i z x * A x j + hubCount G j z x * A x i := by
  have t (i j : V) : A x i * hubCount G i j x = 0 := by
    by_cases a : G.Adj x i
    · rw [hub_near h a,mul_zero]
    · simp [a]
  have s (i j : V) : A x j * hubCount G i j x = 0 := by
    rw [hub_swap j i]
    exact t j i
  unfold faceTipNear faceCount
  linear_combination t i j + s i j + t i z + s i z + t j z + s j z

lemma face_tip_count (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) :
    (∑ x, hubCount G i j x) = 12 := by
  rw [← circuit_total h ij]
  simp only [hubCount,hubPair]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have f : circuit G i b c j ↔ circuit G b i j c :=
    ⟨fun w => ⟨w.2.1,w.1,w.2.2.1.symm,w.2.2.2.2.2.symm,w.2.2.2.2.1.symm,w.2.2.2.1.symm⟩,
      fun w => ⟨w.2.1,w.1,w.2.2.1.symm,w.2.2.2.2.2.symm,w.2.2.2.2.1.symm,w.2.2.2.1.symm⟩⟩
  rw [if_congr f rfl rfl]
  by_cases w : circuit G b i j c
  · obtain ⟨z,bz,cz⟩ := Diagonal.triangle h w.2.2.2.2.2.symm
    rw [ite_eq_left w]
    refine Eq.trans (sum_congr rfl fun x _ => ?_)
      (apex_sum h w.2.2.2.2.2.symm bz cz fun _ => 1)
    rw [show A b c = 1 by simp [w.2.2.2.2.2.symm]]
    ring
  · rw [ite_eq_right w]
    exact sum_eq_zero fun x _ => mul_zero _

lemma face_tip_square_sum (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) : (∑ x, mixedForm G (faceMark i j z) (tipMark G x) ^ 2) =
      5904 + 80 * ((∑ x, hubCount G i j x * A x z) + (∑ x, hubCount G i z x * A x j) +
        ∑ x, hubCount G j z x * A x i) + 16 * ∑ x, faceCount G i j z x ^ 2 := by
  have t (x : V) : mixedForm G (faceMark i j z) (tipMark G x) ^ 2 =
      16 + 1544 * faceTipLoad i j z x + 20 * faceTipNear G i j z x - 32 * faceCount G i j z x +
        80 * (faceTipNear G i j z x * faceCount G i j z x) + 16 * faceCount G i j z x ^ 2 := by
    have c := face_tip_corner h ij iz jz x
    rw [face_tip_form h ij iz jz]
    rcases face_tip_kind h ij iz jz x with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · rw [a,one_mul] at c
      rw [a,b,c]
      norm_num
    · rw [a,b]
      ring
    · rw [a,b]
      ring
  have e : (∑ x, faceCount G i j z x) = 36 := by
    simp only [faceCount,sum_add_distrib,face_tip_count h ij,face_tip_count h iz,
      face_tip_count h jz]
    norm_num
  simp only [t,face_tip_near h,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [face_tip_mass,face_tip_degree h,e]
  simp only [sum_const,card_univ,h.card,nsmul_eq_mul]
  norm_num

lemma face_tip_congr {F H : V → V → V → ℚ}
    (p : ∀ i j z, G.Adj i j → G.Adj i z → G.Adj j z → F i j z = H i j z) :
    triangleSum G F = triangleSum G H :=
  le_antisymm (triangle_mono fun i j z a b c => (p i j z a b c).le)
    (triangle_mono fun i j z a b c => (p i j z a b c).ge)

lemma face_tip_hubs (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j z => (∑ x, hubCount G i j x * A x z) + (∑ x, hubCount G i z x * A x j) +
      ∑ x, hubCount G j z x * A x i) = 36 * ((prismPairs G).card : ℚ) := by
  let F (i j z : V) : ℚ := ∑ x, hubCount G i j x * A x z
  have r1 := triangle_rot (G := G) F
  have r2 := triangle_rot (G := G) fun i j z => F j z i
  have t : triangleSum G F = 12 * ((prismPairs G).card : ℚ) := triangle_hubs h
  have e := face_tip_congr (G := G) (F := fun i j z => (∑ x, hubCount G i j x * A x z) +
    (∑ x, hubCount G i z x * A x j) + ∑ x, hubCount G j z x * A x i)
    (H := fun i j z => F i j z + F z i j + F j z i) fun i j z _ _ _ => by
      rw [show (∑ x, hubCount G i z x * A x j) = F z i j from
        sum_congr rfl fun x _ => by rw [hub_swap i z]]
  rw [e,triangle_add (fun i j z => F i j z + F z i j) fun i j z => F j z i,triangle_add F fun
    i j z => F z i j,r2,r1,t]
  ring

lemma face_tip_total (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j k => ∑ t, mixedForm G (faceMark i j k) (tipMark G t) ^ 2) =
      8182944 + 2880 * ((prismPairs G).card : ℚ) +
        16 * triangleSum G (fun i j k => ∑ t, faceCount G i j k t ^ 2) := by
  have e := face_tip_congr (G := G)
    (F := fun i j k => ∑ t, mixedForm G (faceMark i j k) (tipMark G t) ^ 2)
    (H := fun i j z => 5904 * 1 + 80 * ((∑ x, hubCount G i j x * A x z) +
      (∑ x, hubCount G i z x * A x j) + ∑ x, hubCount G j z x * A x i) +
        16 * ∑ x, faceCount G i j z x ^ 2) fun i j z a b c => by
      rw [face_tip_square_sum h a b c,mul_one]
  rw [e,triangle_add,triangle_add,triangle_scale 5904 fun _ _ _ => 1,triangle_scale 80,
    triangle_scale 16,triangle_count h,face_tip_hubs h]
  ring

theorem face_tips (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j k => ∑ t, mixedForm G (faceMark i j k) (tipMark G t) ^ 2) ≤
      8182944 + 2880 * ((prismPairs G).card : ℚ) +
        16 * triangleSum G (fun i j k => ∑ t, faceCount G i j k t ^ 2) :=
  (face_tip_total h).le

lemma face_tip_bound (i j z : V) (rs : G.Adj r s) (rt : G.Adj r t) (st : s ≠ t) :
    faceTipLoad i j z s + faceTipLoad i j z t ≤ faceTipNear G i j z r := by
  have n (x : V) : 0 ≤ A r x * faceTipLoad i j z x := by
    refine mul_nonneg (adj_nonneg_rat _ _) ?_
    unfold faceTipLoad
    split_ifs <;> norm_num
  have m := sum_le_sum_of_subset_of_nonneg (f := fun x => A r x * faceTipLoad i j z x)
    (subset_univ ({s,t} : Finset V)) fun x _ _ => n x
  rw [sum_pair st,face_tip_next,show A r s = 1 by simp [rs],show A r t = 1 by simp [rt],one_mul,
    one_mul] at m
  exact m

lemma face_tip_link (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z)
    (rs : G.Adj r s) :
    faceTipLoad i j z s * (faceTipNear G i j z r - 1 - faceTipLoad i j z r) = 0 := by
  obtain ⟨t,rt,st⟩ := Diagonal.triangle h rs
  have b := face_tip_bound i j z rs rt st.ne
  rcases face_tip_kind h ij iz jz s with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
  · rcases face_tip_kind h ij iz jz r with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩
    · rw [c,d]
      norm_num
    · rw [c,d]
      norm_num
    · rcases face_tip_kind h ij iz jz t with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [a,d,e] at b <;>
        norm_num at b
  · rw [a,zero_mul]
  · rw [a,zero_mul]

lemma face_tip_single_left (a b r s : V) :
    (A * Matrix.single a b (1 : ℚ)) r s = A r a * if b = s then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.single_apply]
  rw [sum_eq_single a]
  · by_cases e : b = s <;> simp [e]
  · intro p _ n
    rw [ite_eq_right fun e => n e.1.symm,mul_zero]
  · simp

lemma face_tip_single_inner (a b r s : V) :
    (A * Matrix.single a b (1 : ℚ) * A) r s = A r a * A s b := by
  rw [Matrix.mul_apply]
  simp only [face_tip_single_left]
  rw [sum_eq_single b,ite_eq_left rfl,adj_flip_rat b s,mul_one]
  · intro p _ n
    rw [ite_eq_right fun e => n e.symm]
    ring
  · simp

omit [Fintype V] in
lemma face_tip_mark (n : r ≠ s) (i j z : V) :
    faceMark i j z r s = faceTipLoad i j z r * faceTipLoad i j z s := by
  have t (a b : V) : Matrix.single a b (1 : ℚ) r s =
      (if a = r then 1 else 0) * if b = s then 1 else 0 := by
    rw [Matrix.single_apply,ite_and]
    by_cases e : a = r <;> simp [e]
  have o (a : V) : (if a = r then (1 : ℚ) else 0) * (if a = s then 1 else 0) = 0 := by
    by_cases e : a = r
    · rw [ite_eq_right fun f => n (e.symm.trans f),mul_zero]
    · rw [ite_eq_right e,zero_mul]
  change Matrix.single i j (1 : ℚ) r s + Matrix.single j i (1 : ℚ) r s +
    Matrix.single i z (1 : ℚ) r s + Matrix.single z i (1 : ℚ) r s +
      Matrix.single j z (1 : ℚ) r s + Matrix.single z j (1 : ℚ) r s = _
  simp only [t,faceTipLoad]
  linear_combination -(o i) - o j - o z

lemma face_tip_mark_left (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) (rs : G.Adj r s) : (A * faceMark i j z) r s =
      faceTipLoad i j z r * faceTipLoad i j z s := by
  have o (a : V) : A r a * (if a = s then 1 else 0) = if a = s then 1 else 0 := by
    by_cases e : a = s
    · subst a
      simp [rs]
    · rw [ite_eq_right e,mul_zero]
  have t := face_tip_link h ij iz jz rs
  simp only [faceMark,Matrix.mul_add,Matrix.add_apply,face_tip_single_left]
  unfold faceTipLoad faceTipNear at *
  linear_combination t - o i - o j - o z

lemma face_tip_mark_right (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) (rs : G.Adj r s) : (faceMark i j z * A) r s =
      faceTipLoad i j z r * faceTipLoad i j z s := by
  have t : (faceMark i j z * A)ᵀ = A * faceMark i j z := by
    rw [transpose_mul,adjMatrix_transpose,(face_mark_symm i j z).eq]
  have q := congrFun (congrFun t s) r
  rw [face_tip_mark_left h ij iz jz rs.symm] at q
  change (faceMark i j z * A) r s = _ at q
  rw [q,mul_comm]

lemma face_tip_mark_inner (h : G.IsSRGWith 99 14 1 2) (rs : G.Adj r s) (rt : G.Adj r t)
    (st : G.Adj s t) (i j z : V) : (A * faceMark i j z * A) r s =
      faceTipNear G i j z r * faceTipNear G i j z s - faceTipLoad i j z t := by
  have o := face_tip_meet h rs rt st
  simp only [faceMark,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,face_tip_single_inner]
  unfold faceTipLoad faceTipNear
  linear_combination -(o i) - o j - o z

lemma face_tip_mark_load (i j z r : V) :
    ℓ (faceMark i j z) r = 2 * faceTipLoad i j z r := by
  have t (a b : V) : (∑ q, Matrix.single a b (1 : ℚ) r q) = if a = r then 1 else 0 := by
    simp only [Matrix.single_apply,ite_and]
    by_cases e : a = r <;> simp [e]
  rw [loads_apply]
  simp only [faceMark,Matrix.add_apply,sum_add_distrib,t]
  unfold faceTipLoad
  ring

lemma face_tip_mark_weight (i j z r : V) : (loadForm G *ᵥ ℓ (faceMark i j z)) r =
    3/4 * faceTipNear G i j z r - faceTipLoad i j z r - 1/6 := by
  have e (q : V) : A r q * (2 * faceTipLoad i j z q) = 2 * (A r q * faceTipLoad i j z q) := by ring
  rw [mixed_load_apply,mulVec,dotProduct]
  simp only [face_tip_mark_load,e,← mul_sum]
  rw [face_tip_next,face_tip_mass]
  ring

lemma face_tip_mark_edge (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) (rs : G.Adj r s) (rt : G.Adj r t) (st : G.Adj s t) :
    mixedImage G (faceMark i j z) r s = 22 * (faceTipLoad i j z r * faceTipLoad i j z s) -
      2 * (faceTipNear G i j z r * faceTipNear G i j z s) + 2 * faceTipLoad i j z t +
        3/4 * (faceTipNear G i j z r + faceTipNear G i j z s) -
          (faceTipLoad i j z r + faceTipLoad i j z s) - 1/3 := by
  rw [mixed_image_apply]
  change 24 * (faceMark i j z r s) - ((A * faceMark i j z) r s + (faceMark i j z * A) r s) -
    2 * (A * faceMark i j z * A) r s + ((loadForm G *ᵥ ℓ (faceMark i j z)) r +
      (loadForm G *ᵥ ℓ (faceMark i j z)) s) = _
  rw [face_tip_mark rs.ne,face_tip_mark_left h ij iz jz rs,face_tip_mark_right h ij iz jz rs,
    face_tip_mark_inner h rs rt st,face_tip_mark_weight,face_tip_mark_weight]
  ring

lemma face_tip_value (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) (rs : G.Adj r s) (rt : G.Adj r t) (st : G.Adj s t) :
    mixedForm G (faceMark r s t) (faceMark i j z) =
      44 * (faceTipLoad i j z r * faceTipLoad i j z s + faceTipLoad i j z s * faceTipLoad i j z t +
        faceTipLoad i j z t * faceTipLoad i j z r) -
      4 * (faceTipNear G i j z r * faceTipNear G i j z s + faceTipNear G i j z s *
        faceTipNear G i j z t + faceTipNear G i j z t * faceTipNear G i j z r) +
      3 * (faceTipNear G i j z r + faceTipNear G i j z s + faceTipNear G i j z t) - 2 := by
  rw [face_mark_form,face_tip_mark_edge h ij iz jz rs rt st,
    face_tip_mark_edge h ij iz jz rs.symm st rt,face_tip_mark_edge h ij iz jz rt rs st.symm,
    face_tip_mark_edge h ij iz jz rt.symm st.symm rs,face_tip_mark_edge h ij iz jz st rs.symm
      rt.symm,face_tip_mark_edge h ij iz jz st.symm rt.symm rs.symm]
  ring

lemma face_self (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z) :
    mixedForm G (faceMark i j z) (faceMark i j z) = 100 := by
  have a : faceTipLoad i j z i = 1 := by simp [faceTipLoad,ij.ne.symm,iz.ne.symm]
  have b : faceTipLoad i j z j = 1 := by simp [faceTipLoad,ij.ne,jz.ne.symm]
  have c : faceTipLoad i j z z = 1 := by simp [faceTipLoad,iz.ne,jz.ne]
  have d : faceTipNear G i j z i = 2 := by simp [faceTipNear,ij,iz]; norm_num
  have e : faceTipNear G i j z j = 2 := by simp [faceTipNear,ij.symm,jz]; norm_num
  have f : faceTipNear G i j z z = 2 := by simp [faceTipNear,iz.symm,jz.symm]; norm_num
  rw [face_tip_value h ij iz jz ij iz jz,a,b,c,d,e,f]
  norm_num

lemma face_tip_pattern {a b c p q r : ℚ} (x : (a = 1 ∧ p = 2) ∨ (a = 0 ∧ p = 1) ∨ (a = 0 ∧ p = 0))
    (y : (b = 1 ∧ q = 2) ∨ (b = 0 ∧ q = 1) ∨ (b = 0 ∧ q = 0))
    (z : (c = 1 ∧ r = 2) ∨ (c = 0 ∧ r = 1) ∨ (c = 0 ∧ r = 0))
    (e : a + b ≤ r) (f : b + c ≤ p) (g : c + a ≤ q) :
    (44 * (a * b + b * c + c * a) - 4 * (p * q + q * r + r * p) + 3 * (p + q + r) - 2) ^ 2 =
      4 * 1 + -3 * (p + q + r) + 2 * (p * q + q * r + r * p) + 24 * (p * q * r) +
        50 * (a + b + c) + 3216 * (a * b + b * c + c * a) := by
  rcases x with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases y with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      first
      | norm_num; done
      | exact (by linarith only [e,f,g] : False).elim

omit [DecidableEq V] in
lemma face_tip_flip (F : V → V → V → ℚ) :
    triangleSum G (fun i j z => F j i z) = triangleSum G F := by
  unfold triangleSum
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun z _ =>
    if_congr ⟨fun p => ⟨p.1.symm,p.2.2,p.2.1⟩,fun p => ⟨p.1.symm,p.2.2,p.2.1⟩⟩ rfl rfl

lemma face_tip_pair (h : G.IsSRGWith 99 14 1 2) (f : V → V → ℚ) :
    triangleSum G (fun r s _ => f r s) = ∑ r, ∑ s, A r s * f r s := by
  rw [face_tip_weight]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  have e (t : V) : A r s * A r t * A s t * f r s = f r s * (A r s * (A r t * A t s)) := by
    rw [adj_flip_rat s t]
    ring
  simp only [e,← mul_sum]
  rw [face_tip_common h]
  ring

lemma face_tip_first (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    triangleSum G (fun r _ _ => f r) = 14 * ∑ r, f r := by
  rw [face_tip_pair h fun r _ => f r]
  simp only [← sum_mul,degree_sum h,← mul_sum]

lemma face_tip_cycle_first (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    triangleSum G (fun r s t => f r + f s + f t) = 42 * ∑ r, f r := by
  have a := triangle_rot (G := G) fun r _ _ => f r
  have b := triangle_rot (G := G) fun _ s _ => f s
  rw [triangle_add (fun r s _ => f r + f s) fun _ _ t => f t,
    triangle_add (fun r _ _ => f r) fun _ s _ => f s,b,a,face_tip_first h]
  ring

lemma face_tip_cycle_pair (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    triangleSum G (fun r s t => f r * f s + f s * f t + f t * f r) =
      3 * ∑ r, ∑ s, A r s * (f r * f s) := by
  have a := triangle_rot (G := G) fun r s _ => f r * f s
  have b := triangle_rot (G := G) fun _ s t => f s * f t
  rw [triangle_add (fun r s t => f r * f s + f s * f t) fun r _ t => f t * f r,
    triangle_add (fun r s _ => f r * f s) fun _ s t => f s * f t,b,a,
      face_tip_pair h fun r s => f r * f s]
  ring

lemma face_tip_again (h : G.IsSRGWith 99 14 1 2) (i j z r : V) :
    (∑ s, A r s * faceTipNear G i j z s) =
      12 * faceTipLoad i j z r - faceTipNear G i j z r + 6 := by
  simp only [faceTipNear,mul_add,sum_add_distrib]
  rw [face_tip_square h,face_tip_square h,face_tip_square h]
  unfold faceTipLoad
  simp only [eq_comm (a := r)]
  ring

omit [Fintype V] [DecidableEq V] in
lemma face_tip_corners (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z) :
    faceTipNear G i j z i + faceTipNear G i j z j + faceTipNear G i j z z = 6 := by
  simp [faceTipNear,ij,iz,jz,ij.symm,iz.symm,jz.symm]
  norm_num

lemma face_tip_load_pair (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z) :
    (∑ r, ∑ s, A r s * (faceTipLoad i j z r * faceTipLoad i j z s)) = 6 := by
  have e (r s : V) : A r s * (faceTipLoad i j z r * faceTipLoad i j z s) =
      faceTipLoad i j z r * (A r s * faceTipLoad i j z s) := by ring
  simp only [e,← mul_sum]
  simp only [face_tip_next]
  rw [face_tip_dot,face_tip_corners ij iz jz]

lemma face_tip_near_pair (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) : (∑ r, ∑ s, A r s * (faceTipNear G i j z r * faceTipNear G i j z s)) =
      276 := by
  have e (r s : V) : A r s * (faceTipNear G i j z r * faceTipNear G i j z s) =
      faceTipNear G i j z r * (A r s * faceTipNear G i j z s) := by ring
  simp only [e,← mul_sum]
  simp only [face_tip_again h]
  have f (r : V) : faceTipNear G i j z r * (12 * faceTipLoad i j z r - faceTipNear G i j z r + 6) =
      22 * faceTipLoad i j z r + 5 * faceTipNear G i j z r := by
    rcases face_tip_kind h ij iz jz r with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> norm_num
  simp only [f,sum_add_distrib,← mul_sum]
  rw [face_tip_mass,face_tip_degree h]
  norm_num

lemma face_tip_match (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) : triangleSum G (fun r s t => A r i * A s j * A t z) =
      (∑ x, hubCount G i j x * A x z) + 2 := by
  have e (t : V) : (∑ r, ∑ s, A r s * A r t * A s t * (A r i * A s j * A t z)) =
      hubCount G i j t * A t z + A z t * A t i + A z t * A t j := by
    have q (r s : V) : A r s * A r t * A s t * (A r i * A s j * A t z) =
        A t z * (A i r * A r s * (A t r * A t s) * A s j) := by
      rw [adj_flip_rat r t,adj_flip_rat s t,adj_flip_rat r i]
      ring
    simp only [q,← mul_sum]
    rw [tip_form_hub h ij,mixed_common_one h ij iz jz,adj_flip_rat z t]
    by_cases o : z = t
    · subst t
      simp
    · rw [ite_eq_right o]
      ring
  rw [face_tip_weight]
  have f (r : V) : (∑ s, ∑ t, A r s * A r t * A s t * (A r i * A s j * A t z)) =
      ∑ t, ∑ s, A r s * A r t * A s t * (A r i * A s j * A t z) := sum_comm
  simp only [f]
  rw [sum_comm]
  simp only [e,sum_add_distrib]
  rw [face_tip_square h,face_tip_square h,ite_eq_right iz.ne.symm,ite_eq_right jz.ne.symm]
  simp [iz.symm,jz.symm]
  ring

lemma face_tip_expand (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) (rs : G.Adj r s) (rt : G.Adj r t) (st : G.Adj s t) :
    faceTipNear G i j z r * faceTipNear G i j z s * faceTipNear G i j z t =
      A r i * A s j * A t z + A s i * A t j * A r z + A t i * A r j * A s z +
        (A s i * A r j * A t z + A t i * A s j * A r z + A r i * A t j * A s z) +
          2 * (faceTipLoad i j z r + faceTipLoad i j z s + faceTipLoad i j z t) := by
  have g (x : V) : faceTipLoad i j z x * faceTipNear G i j z x = 2 * faceTipLoad i j z x := by
    rcases face_tip_kind h ij iz jz x with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> norm_num
  have u (a : V) : A r a * A s a * A t a = 0 := by
    rw [face_tip_meet h rs rt st]
    by_cases e : a = t
    · subst a
      simp
    · rw [ite_eq_right e,zero_mul]
  have x (a : V) := face_tip_meet h rs rt st a
  have y (a : V) := face_tip_meet h rt rs st.symm a
  have w (a : V) := face_tip_meet h st rs.symm rt.symm a
  have gr := g r
  have gs := g s
  have gt := g t
  unfold faceTipLoad faceTipNear at *
  linear_combination (x i + x j + x z) * (A t i + A t j + A t z) +
    (y i + y j + y z) * (A s i + A s j + A s z) + (w i + w j + w z) * (A r i + A r j + A r z) -
      2 * (u i + u j + u z) + gr + gs + gt

lemma face_tip_cubic (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) : triangleSum G (fun r s t =>
      faceTipNear G i j z r * faceTipNear G i j z s * faceTipNear G i j z t) =
        6 * (∑ x, hubCount G i j x * A x z) + 264 := by
  let F (r s t : V) : ℚ := A r i * A s j * A t z
  have m : triangleSum G F = (∑ x, hubCount G i j x * A x z) + 2 := face_tip_match h ij iz jz
  have r1 := triangle_rot (G := G) F
  have r2 := triangle_rot (G := G) fun r s t => F s t r
  have f1 := face_tip_flip (G := G) F
  have f2 := triangle_rot (G := G) fun r s t => F s r t
  have f3 := triangle_rot (G := G) fun r s t => F t s r
  have e := face_tip_congr (G := G)
    (F := fun r s t => faceTipNear G i j z r * faceTipNear G i j z s * faceTipNear G i j z t)
    (H := fun r s t => F r s t + F s t r + F t r s + (F s r t + F t s r + F r t s) +
      2 * (faceTipLoad i j z r + faceTipLoad i j z s + faceTipLoad i j z t))
    fun r s t a b c => face_tip_expand h ij iz jz a b c
  rw [e,triangle_add (fun r s t => F r s t + F s t r + F t r s + (F s r t + F t s r + F r t s))
      fun r s t => 2 * (faceTipLoad i j z r + faceTipLoad i j z s + faceTipLoad i j z t),
    triangle_add (fun r s t => F r s t + F s t r + F t r s) fun r s t =>
      F s r t + F t s r + F r t s,
    triangle_add (fun r s t => F r s t + F s t r) fun r s t => F t r s,
    triangle_add (fun r s t => F r s t) fun r s t => F s t r,
    triangle_add (fun r s t => F s r t + F t s r) fun r s t => F r t s,
    triangle_add (fun r s t => F s r t) fun r s t => F t s r,
    triangle_scale 2 fun r s t => faceTipLoad i j z r + faceTipLoad i j z s + faceTipLoad i j z t,
    face_tip_cycle_first h,face_tip_mass,f3,f2,f1,r2,r1]
  change triangleSum G F + triangleSum G F + triangleSum G F + _ + _ = _
  rw [m]
  ring

lemma face_tip_pair_sum (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z)
    (jz : G.Adj j z) :
    triangleSum G (fun r s t => mixedForm G (faceMark r s t) (faceMark i j z) ^ 2) =
      72432 + 144 * ∑ x, hubCount G i j x * A x z := by
  let d (x : V) : ℚ := faceTipLoad i j z x
  let g (x : V) : ℚ := faceTipNear G i j z x
  have e := face_tip_congr (G := G)
    (F := fun r s t => mixedForm G (faceMark r s t) (faceMark i j z) ^ 2)
    (H := fun r s t => 4 * 1 + -3 * (g r + g s + g t) + 2 * (g r * g s + g s * g t + g t * g r) +
      24 * (g r * g s * g t) + 50 * (d r + d s + d t) + 3216 * (d r * d s + d s * d t + d t * d r))
    fun r s t rs rt st => by
      rw [face_tip_value h ij iz jz rs rt st]
      exact face_tip_pattern (face_tip_kind h ij iz jz r) (face_tip_kind h ij iz jz s)
        (face_tip_kind h ij iz jz t) (face_tip_bound i j z rt.symm st.symm rs.ne)
        (face_tip_bound i j z rs rt st.ne) (face_tip_bound i j z st rs.symm rt.ne.symm)
  have c : triangleSum G (fun r s t => g r * g s * g t) =
      6 * (∑ x, hubCount G i j x * A x z) + 264 := face_tip_cubic h ij iz jz
  have d1 : (∑ x, d x) = 3 := face_tip_mass i j z
  have g1 : (∑ x, g x) = 42 := face_tip_degree h i j z
  have d2 : (∑ r, ∑ s, A r s * (d r * d s)) = 6 := face_tip_load_pair ij iz jz
  have g2 : (∑ r, ∑ s, A r s * (g r * g s)) = 276 := face_tip_near_pair h ij iz jz
  rw [e,triangle_add,triangle_add,triangle_add,triangle_add,triangle_add,
    triangle_scale 4 fun _ _ _ => 1,triangle_scale (-3) fun r s t => g r + g s + g t,
    triangle_scale 2 fun r s t => g r * g s + g s * g t + g t * g r,
    triangle_scale 24 fun r s t => g r * g s * g t,triangle_scale 50 fun r s t => d r + d s + d t,
    triangle_scale 3216 fun r s t => d r * d s + d s * d t + d t * d r,triangle_count h,
    face_tip_cycle_first h g,face_tip_cycle_first h d,face_tip_cycle_pair h g,
    face_tip_cycle_pair h d,c,d1,g1,d2,g2]
  ring

omit [DecidableEq V] in
lemma face_tip_product (F : V → V → V → ℚ) : triangleSum G F =
    ∑ q : V × V × V, A q.1 q.2.1 * A q.1 q.2.2 * A q.2.1 q.2.2 * F q.1 q.2.1 q.2.2 := by
  rw [face_tip_weight]
  simp only [Fintype.sum_prod_type]

omit [DecidableEq V] in
lemma face_tip_exchange (F : V → V → V → V → V → V → ℚ) :
    triangleSum G (fun i j k => triangleSum G fun r s t => F i j k r s t) =
      triangleSum G (fun r s t => triangleSum G fun i j k => F i j k r s t) := by
  simp only [face_tip_product,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => mul_left_comm _ _ _

lemma face_tip_pairs (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j k => triangleSum G (fun r s t =>
      mixedForm G (faceMark i j k) (faceMark r s t) ^ 2)) =
        100390752 + 1728 * ((prismPairs G).card : ℚ) := by
  rw [face_tip_exchange]
  have e := face_tip_congr (G := G)
    (F := fun r s t => triangleSum G fun i j k => mixedForm G (faceMark i j k) (faceMark r s t) ^ 2)
    (H := fun i j z => 72432 * 1 + 144 * ∑ x, hubCount G i j x * A x z) fun r s t a b c => by
      rw [face_tip_pair_sum h a b c,mul_one]
  rw [e,triangle_add,triangle_scale 72432 fun _ _ _ => 1,triangle_scale 144,triangle_count h,
    triangle_hubs h]
  ring

theorem face_pairs (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j k => triangleSum G (fun r s t =>
      mixedForm G (faceMark i j k) (faceMark r s t) ^ 2)) ≤
        100390752 + 1728 * ((prismPairs G).card : ℚ) :=
  (face_tip_pairs h).le

end Conway99.Correspondence
