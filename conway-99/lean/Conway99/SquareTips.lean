module

public import Conway99.MixedTest

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y u v i j k a b c r t : V}

local notation "A" => G.adjMatrix ℚ
local notation "ℓ" => loads V

lemma apex_pair (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (t : V) :
    A t x * A t y = (if t = u then 1 else 0) + if t = v then 1 else 0 := by
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  by_cases o : G.Adj t x ∧ G.Adj t y
  · have c : t ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨o.1.symm,o.2.symm⟩
    rw [w.parents h,mem_insert,mem_singleton] at c
    rcases c with rfl|rfl
    · simp [o.1,o.2,uv]
    · simp [o.1,o.2,uv.symm]
  · have a : t ≠ u := fun g => o ⟨g ▸ xu.symm,g ▸ uy⟩
    have b : t ≠ v := fun g => o ⟨g ▸ vx,g ▸ yv.symm⟩
    rcases not_and_or.mp o with g|g <;> simp [g,a,b]

lemma apex_mate (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x u) : (∑ t, A t x * A t u) = 1 := by
  obtain ⟨z,a,b⟩ := Diagonal.triangle h e
  have t := apex_sum h e a b fun _ => 1
  simpa only [mul_one] using t

lemma apex_degree (h : G.IsSRGWith 99 14 1 2) (x : V) : (∑ t, A t x) = 14 := by
  rw [← degree_sum h x]
  exact sum_congr rfl fun t _ => adj_flip_rat t x

lemma apex_meet (h : G.IsSRGWith 99 14 1 2) (a b : V) :
    (∑ j, A a j * A b j) = 12 * (if a = b then 1 else 0) - A a b + 2 := by
  have t := congrFun (congrFun (adjMatrix_sq_rat h) a) b
  rw [Matrix.mul_apply] at t
  rw [show (∑ j, A a j * A b j) = ∑ j, A a j * A j b from
    sum_congr rfl fun j _ => by rw [adj_flip_rat b j],t]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    TriangleForest.onesMatrix,Matrix.of_apply,mul_one]

lemma apex_load (h : G.IsSRGWith 99 14 1 2) (t c : V) :
    ℓ (tipMark G t) c = 14 * (if c = t then 1 else 0) + 2 * A c t := by
  have r : ℓ (tipMark G t) c = (if c = t then 1 else 0) * (∑ j, A c j) + A c t +
      A t c * ∑ j, A c j * A t j := by
    rw [loads_apply]
    have s (j : V) : tipMark G t c j = (if c = t then 1 else 0) * A c j +
        (if j = t then A c j else 0) + A t c * (A c j * A t j) := by
      change A c j * ((if c = t then 1 else 0) + (if j = t then 1 else 0) + A t c * A t j) = _
      split_ifs <;> ring
    simp only [s,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,↓reduceIte]
  rw [r,degree_sum h,apex_meet h,adj_flip_rat t c]
  by_cases e : G.Adj c t
  · rw [ite_eq_right e.ne,show A c t = 1 by simp [e]]
    ring
  · rw [show A c t = 0 by simp [e]]
    ring

lemma apex_potential (h : G.IsSRGWith 99 14 1 2) (t c : V) :
    (loadForm G *ᵥ ℓ (tipMark G t)) c = 7/2 * A t c + 2 * (if t = c then 1 else 0) + 1/3 := by
  have total : (∑ i, ℓ (tipMark G t) i) = 42 := by
    simp only [apex_load h,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,↓reduceIte,
      apex_degree h]
    norm_num
  have move : (A *ᵥ ℓ (tipMark G t)) c = 14 * A c t + 2 * ∑ j, A c j * A t j := by
    rw [mulVec,dotProduct,mul_sum]
    have s (j : V) : A c j * ℓ (tipMark G t) j =
        (if j = t then 14 * A c j else 0) + 2 * (A c j * A t j) := by
      rw [apex_load h,adj_flip_rat j t]
      split_ifs <;> ring
    simp only [s,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  rw [mixed_load_apply,total,move,apex_meet h,apex_load h,adj_flip_rat t c]
  by_cases e : c = t
  · subst c
    simp
    norm_num
  · rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
    ring

lemma apex_shift (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (t : V) :
    (A * tipMark G t + tipMark G t * A) x y =
      tipMark G t x u + tipMark G t u y + tipMark G t y v + tipMark G t v x := by
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have s := tip_mark_symm (G := G) t
  have one : (A * tipMark G t) x y = tipMark G t u y + tipMark G t v y := by
    have r (j : V) : A x j * tipMark G t j y = A x j * A j y *
        ((if j = t then 1 else 0) + (if y = t then 1 else 0) + A t j * A t y) := by
      change A x j * (A j y * _) = _
      ring
    rw [Matrix.mul_apply]
    simp only [r]
    rw [two_sum h w]
    change _ = A u y * _ + A v y * _
    rw [show A u y = 1 by simp [uy],show A v y = 1 by simp [yv.symm]]
    ring
  have two : (tipMark G t * A) x y = tipMark G t x u + tipMark G t x v := by
    have r (j : V) : tipMark G t x j * A j y = A x j * A j y *
        ((if x = t then 1 else 0) + (if j = t then 1 else 0) + A t x * A t j) := by
      change (A x j * _) * A j y = _
      ring
    rw [Matrix.mul_apply]
    simp only [r]
    rw [two_sum h w]
    change _ = A x u * _ + A x v * _
    rw [show A x u = 1 by simp [xu],show A x v = 1 by simp [vx.symm]]
    ring
  rw [Matrix.add_apply,one,two,s.apply y v,s.apply x v]
  ring

lemma apex_sandwich (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (t : V) :
    (A * tipMark G t * A) x y =
      2 * (A t x + A t y) - 2 * (A t x * A t y) + tripleWalk G x y t := by
  have r : (A * tipMark G t * A) x y = ∑ j, ∑ k, A x j * tipMark G t j k * A k y := by
    rw [Matrix.mul_apply,sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply,sum_mul]
  have s (j k : V) : A x j * tipMark G t j k * A k y =
      (if j = t then A x j * (A j k * A k y) else 0) +
        (if k = t then A x j * A j k * A k y else 0) +
          A t j * A t k * A j k * (A j x * A k y) := by
    change A x j * (A j k * ((if j = t then 1 else 0) + (if k = t then 1 else 0) +
      A t j * A t k)) * A k y = _
    rw [adj_flip_rat j x]
    split_ifs <;> ring
  have f1 : (∑ j, ∑ k, if j = t then A x j * (A j k * A k y) else 0) =
      A x t * ∑ k, A t k * A y k := by
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,↓reduceIte,← mul_sum]
    exact congrArg _ (sum_congr rfl fun k _ => by rw [adj_flip_rat k y])
  have f2 : (∑ j, ∑ k, if k = t then A x j * A j k * A k y else 0) =
      (∑ j, A x j * A t j) * A t y := by
    simp only [sum_ite_eq',mem_univ,↓reduceIte,sum_mul]
    exact sum_congr rfl fun j _ => by rw [adj_flip_rat j t]
  rw [r]
  simp only [s,sum_add_distrib]
  rw [f1,f2,apex_meet h,apex_meet h]
  change _ + tripleWalk G x y t = _
  have e1 : A x t * (if t = y then 1 else 0) = 0 := by
    split
    · next g => rw [g]; simp [w.missing h]
    · ring
  have e2 : (if x = t then 1 else 0) * A t y = 0 := by
    split
    · next g => rw [← g]; simp [w.missing h]
    · ring
  rw [adj_flip_rat t x]
  linear_combination 12 * e1 + 12 * e2

lemma apex_image (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (t : V) :
    mixedImage G (tipMark G t) x y =
      -(tipMark G t x u + tipMark G t u y + tipMark G t y v + tipMark G t v x) -
        2 * (2 * (A t x + A t y) - 2 * (A t x * A t y) + tripleWalk G x y t) +
          7/2 * (A t x + A t y) + 2 * ((if t = x then 1 else 0) + if t = y then 1 else 0) +
            2/3 := by
  have z : tipMark G t x y = 0 := by
    change A x y * _ = 0
    simp [w.missing h]
  rw [mixed_image_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.smul_apply,z,apex_shift h w,apex_sandwich h w]
  change _ + ((loadForm G *ᵥ ℓ (tipMark G t)) x + (loadForm G *ᵥ ℓ (tipMark G t)) y) = _
  rw [apex_potential h,apex_potential h]
  simp only [smul_eq_mul]
  ring

lemma apex_form (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (t : V) :
    mixedForm G (squareMark x u y v) (tipMark G t) =
      8/3 - (A t x + A t y + (A t u + A t v)) + 4 * ((if t = x then 1 else 0) +
        (if t = y then 1 else 0) + (if t = u then 1 else 0) + if t = v then 1 else 0) -
        4 * ((A t x + A t y) * (A t u + A t v)) -
          4 * (tripleWalk G x y t + tripleWalk G u v t) := by
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have side {a b : V} (e : G.Adj a b) : tipMark G t a b =
      (if t = a then 1 else 0) + (if t = b then 1 else 0) + A t a * A t b := by
    change A a b * _ = _
    rw [show A a b = 1 by simp [e],one_mul,if_congr (eq_comm (a := a)) rfl rfl,
      if_congr (eq_comm (a := b)) rfl rfl]
  rw [square_mark_form,apex_image h w,apex_image h w.rot.rot,apex_image h w.rot,
    apex_image h w.rot.rot.rot,triple_swap x y,triple_swap u v,side xu,side uy,side yv,side vx]
  have p := apex_pair h w t
  have q := apex_pair h w.rot t
  linear_combination 8 * p + 8 * q

def apexGap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u y v t : V) : ℚ :=
  if (G.Adj t x ∨ G.Adj t y) ∨ (G.Adj t u ∨ G.Adj t v) then 0
  else (tripleWalk G x y t - tripleWalk G u v t) ^ 2

def diagonalGap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  aroundSum G fun x u y v => ∑ t, apexGap G x u y v t

lemma apex_bound (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (t : V) :
    mixedForm G (squareMark x u y v) (tipMark G t) ^ 2 + 16 * apexGap G x u y v t ≤
      64/9 - 64/3 * (tripleWalk G x y t + tripleWalk G u v t) +
        32 * (tripleWalk G x y t ^ 2 + tripleWalk G u v t ^ 2) -
        13/3 * (A t x + A t y + (A t u + A t v)) +
        38/3 * ((A t x + A t y) * (A t u + A t v)) -
        8 * ((A t x + A t y) * tripleWalk G u v t + (A t u + A t v) * tripleWalk G x y t) -
        122/3 * ((if t = x then 1 else 0) +
        (if t = y then 1 else 0) + (if t = u then 1 else 0) + if t = v then 1 else 0) := by
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have nxy := w.missing h
  have nyx : ¬ G.Adj y x := fun e => nxy e.symm
  have nuv := w.rot.missing h
  have nvu : ¬ G.Adj v u := fun e => nuv e.symm
  rw [apex_form h w,apexGap]
  by_cases c1 : t = x
  · subst c1
    rw [triple_corner h w,triple_away h w]
    simp [nxy,xu,vx.symm,xy,xu.ne,vx.ne.symm]
    norm_num
  by_cases c2 : t = y
  · subst c2
    rw [← triple_swap x t,triple_corner h w.rot.rot,← triple_swap u v,triple_away h w.rot.rot]
    simp [nyx,uy.symm,yv,xy.symm,uy.ne.symm,yv.ne]
    norm_num
  by_cases c3 : t = u
  · subst c3
    rw [triple_corner h w.rot,← triple_swap x y,triple_away h w.rot]
    simp [nuv,xu.symm,uy,uv,xu.ne.symm,uy.ne]
    norm_num
  by_cases c4 : t = v
  · subst c4
    rw [← triple_swap u t,triple_corner h w.rot.rot.rot,triple_away h w.rot.rot.rot]
    simp [nvu,vx,yv.symm,uv.symm,vx.ne,yv.ne.symm]
    norm_num
  rw [ite_eq_right c1,ite_eq_right c2,ite_eq_right c3,ite_eq_right c4]
  have both1 : ¬ (G.Adj t x ∧ G.Adj t y) := fun e => by
    have o : t ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨e.1.symm,e.2.symm⟩
    rw [w.parents h,mem_insert,mem_singleton] at o
    exact o.elim c3 c4
  have both2 : ¬ (G.Adj t u ∧ G.Adj t v) := fun e => by
    have o : t ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨e.1.symm,e.2.symm⟩
    rw [w.rot.parents h,mem_insert,mem_singleton] at o
    exact o.elim c2 c1
  have z1 (e : G.Adj t x ∨ G.Adj t y) : tripleWalk G x y t = 0 := e.elim (triple_near h w)
    fun e => by rw [← triple_swap]; exact triple_near h w.rot.rot e
  have z2 (e : G.Adj t u ∨ G.Adj t v) : tripleWalk G u v t = 0 := e.elim (triple_near h w.rot)
    fun e => by rw [← triple_swap]; exact triple_near h w.rot.rot.rot e
  have o1 (e : G.Adj t x ∨ G.Adj t y) : A t x + A t y = 1 := by
    rcases e with e|e
    · have n : ¬ G.Adj t y := fun f => both1 ⟨e,f⟩
      simp [e,n]
    · have n : ¬ G.Adj t x := fun f => both1 ⟨f,e⟩
      simp [e,n]
  have o2 (e : G.Adj t u ∨ G.Adj t v) : A t u + A t v = 1 := by
    rcases e with e|e
    · have n : ¬ G.Adj t v := fun f => both2 ⟨e,f⟩
      simp [e,n]
    · have n : ¬ G.Adj t u := fun f => both2 ⟨f,e⟩
      simp [e,n]
  by_cases s : G.Adj t x ∨ G.Adj t y
  · rw [ite_eq_left (Or.inl s)]
    by_cases r : G.Adj t u ∨ G.Adj t v
    · rw [z1 s,z2 r,o1 s,o2 r]
      norm_num
    · have nu : ¬ G.Adj t u := fun e => r (Or.inl e)
      have nv : ¬ G.Adj t v := fun e => r (Or.inr e)
      have q : tripleWalk G u v t = 0 ∨ tripleWalk G u v t = 1 := by
        rcases s with e|e
        · exact single_range h w c3 c4 nu e
        · rw [← triple_swap]
          exact single_range h w.rot.rot c4 c3 nv e
      rw [z1 s,o1 s,show A t u = 0 by simp [nu],show A t v = 0 by simp [nv]]
      rcases q with q|q <;> rw [q] <;> norm_num
  · have nx : ¬ G.Adj t x := fun e => s (Or.inl e)
    have ny : ¬ G.Adj t y := fun e => s (Or.inr e)
    rw [show A t x = 0 by simp [nx],show A t y = 0 by simp [ny]]
    by_cases r : G.Adj t u ∨ G.Adj t v
    · have q : tripleWalk G x y t = 0 ∨ tripleWalk G x y t = 1 := by
        rcases r with e|e
        · rw [← triple_swap]
          exact single_range h w.rot c2 c1 ny e
        · exact single_range h w.rot.rot.rot c1 c2 nx e
      rw [ite_eq_left (Or.inr r),z2 r,o2 r]
      rcases q with q|q <;> rw [q] <;> norm_num
    · have nu : ¬ G.Adj t u := fun e => r (Or.inl e)
      have nv : ¬ G.Adj t v := fun e => r (Or.inr e)
      rw [show A t u = 0 by simp [nu],show A t v = 0 by simp [nv]]
      rw [ite_eq_right (not_or.mpr ⟨s,r⟩)]
      exact le_of_eq (by ring)

lemma apex_total (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    (∑ t, tripleWalk G x y t) = 13 * A x y - 12 * (if x = y then 1 else 0) + 26 := by
  have r : (∑ t, tripleWalk G x y t) = ∑ j, ∑ k, A j k * (A j x * A k y) := by
    unfold tripleWalk
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [← sum_mul]
    by_cases e : G.Adj j k
    · rw [apex_mate h e,one_mul]
    · simp [e]
  have s (j : V) : (∑ k, A j k * (A j x * A k y)) =
      (if j = y then 12 * A j x else 0) - A x j * A y j + 2 * A j x := by
    have m := apex_meet h j y
    have e : (∑ k, A j k * (A j x * A k y)) = A j x * ∑ k, A j k * A y k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [adj_flip_rat k y]; ring
    rw [e,m,adj_flip_rat x j,adj_flip_rat y j]
    split_ifs <;> ring
  rw [r]
  simp only [s,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,← mul_sum]
  rw [apex_meet h,apex_degree h,adj_flip_rat y x]
  ring

lemma apex_row (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    (∑ t, mixedForm G (squareMark x u y v) (tipMark G t) ^ 2) + 16 * (∑ t, apexGap G x u y v t) ≤
      -760 * 1 + (32 * ((∑ t, tripleWalk G x y t ^ 2) + ∑ t, tripleWalk G u v t ^ 2) +
        -8 * ((∑ t, A t x * tripleWalk G u v t) + (∑ t, A t u * tripleWalk G y x t) +
          (∑ t, A t y * tripleWalk G v u t) + ∑ t, A t v * tripleWalk G x y t)) := by
  rw [mul_sum,← sum_add_distrib]
  refine (sum_le_sum fun t _ => apex_bound h w t).trans (le_of_eq ?_)
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have cross : (∑ t, (A t x + A t y) * (A t u + A t v)) = 4 := by
    simp only [add_mul,mul_add,sum_add_distrib]
    rw [apex_mate h xu,apex_mate h vx.symm,apex_mate h uy.symm,apex_mate h yv]
    norm_num
  have near : (∑ t, ((A t x + A t y) * tripleWalk G u v t +
      (A t u + A t v) * tripleWalk G x y t)) =
      (∑ t, A t x * tripleWalk G u v t) + (∑ t, A t u * tripleWalk G y x t) +
          (∑ t, A t y * tripleWalk G v u t) + ∑ t, A t v * tripleWalk G x y t := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [triple_swap x y,triple_swap u v]
    ring
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at cross near ⊢
  rw [cross,near,apex_total h,apex_total h,ite_eq_right xy,ite_eq_right uv,
    show A x y = 0 by simp [w.missing h],show A u v = 0 by simp [w.rot.missing h]]
  simp only [apex_degree h,sum_const,card_univ,h.card,nsmul_eq_mul,sum_ite_eq',mem_univ,
    ↓reduceIte]
  ring

lemma apex_cell (h : G.IsSRGWith 99 14 1 2) (tj : G.Adj t j) (tk : G.Adj t k) (jk : G.Adj j k)
    {l m : V} (tl : G.Adj t l) (tm : G.Adj t m) (lm : G.Adj l m) :
    (∑ x, A j x * A l x) * (∑ y, A k y * A m y) =
      4 + 192 * (if j = l then 1 else 0) - 3 * A j l := by
  rw [apex_meet h,apex_meet h]
  by_cases c : j = l
  · subst c
    have e : k = m := Diagonal.unique h tj tk jk tm lm
    subst e
    simp
    norm_num
  by_cases d : G.Adj j l
  · have e : k = l := Diagonal.unique h tj tk jk tl d
    subst e
    have f : m = j := Diagonal.unique h tk tm lm tj jk.symm
    subst f
    simp [c,Ne.symm c,jk,jk.symm]
    norm_num
  · have n : k ≠ m := fun e => c (Diagonal.unique h tk tj jk.symm tl (e ▸ lm.symm))
    have o : ¬ G.Adj k m := fun e => by
      have p : j = m := Diagonal.unique h tk tj jk.symm tm e
      subst p
      exact d lm.symm
    simp [c,n,d,o]
    norm_num

lemma apex_all (h : G.IsSRGWith 99 14 1 2) (t : V) :
    (∑ x, ∑ y, tripleWalk G x y t ^ 2) = 3430 := by
  let W (p : V × V) : ℚ := A t p.1 * A t p.2 * A p.1 p.2
  have r (x y : V) : tripleWalk G x y t = ∑ p : V × V, W p * (A p.1 x * A p.2 y) := by
    rw [Fintype.sum_prod_type]
    rfl
  have s (p q : V × V) : (∑ x, ∑ y, W p * (A p.1 x * A p.2 y) * (W q * (A q.1 x * A q.2 y))) =
      W p * W q * (4 + 192 * (if p.1 = q.1 then 1 else 0) - 3 * A p.1 q.1) := by
    have e : (∑ x, ∑ y, W p * (A p.1 x * A p.2 y) * (W q * (A q.1 x * A q.2 y))) =
        W p * W q * ((∑ x, A p.1 x * A q.1 x) * ∑ y, A p.2 y * A q.2 y) := by
      rw [sum_mul_sum,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [e]
    by_cases a : W p = 0
    · rw [a]; ring
    by_cases b : W q = 0
    · rw [b]; ring
    have g {p : V × V} (n : W p ≠ 0) : G.Adj t p.1 ∧ G.Adj t p.2 ∧ G.Adj p.1 p.2 := by
      refine ⟨?_,?_,?_⟩ <;> by_contra o <;> exact n (by simp [W,o])
    obtain ⟨a1,a2,a3⟩ := g a
    obtain ⟨b1,b2,b3⟩ := g b
    rw [apex_cell h a1 a2 a3 b1 b2 b3]
  have total : (∑ x, ∑ y, tripleWalk G x y t ^ 2) =
      ∑ p : V × V, ∑ q : V × V, W p * W q *
        (4 + 192 * (if p.1 = q.1 then 1 else 0) - 3 * A p.1 q.1) := by
    simp only [r,sq,sum_mul_sum]
    have c1 (x : V) : (∑ y, ∑ p : V × V, ∑ q : V × V,
        W p * (A p.1 x * A p.2 y) * (W q * (A q.1 x * A q.2 y))) =
        ∑ p : V × V, ∑ q : V × V, ∑ y,
          W p * (A p.1 x * A p.2 y) * (W q * (A q.1 x * A q.2 y)) := by
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_comm
    simp only [c1]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => s p q
  have f (g : V → V → ℚ) : (∑ p : V × V, ∑ q : V × V, W p * W q * g p.1 q.1) =
      ∑ j, ∑ l, A t j * A t l * g j l := by
    simp only [Fintype.sum_prod_type,W]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    have e : A t j * A t l * g j l = (∑ k, A t j * A t k * A j k) *
        (∑ m, A t l * A t m * A l m) * g j l := by rw [mixed_corner_sum h,mixed_corner_sum h]
    rw [e,sum_mul_sum,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
  rw [total,f fun j l => 4 + 192 * (if j = l then 1 else 0) - 3 * A j l]
  have u (j : V) : (∑ l, A t j * A t l * (4 + 192 * (if j = l then 1 else 0) - 3 * A j l)) =
      (4 * 14 + 192 - 3) * A t j := by
    have v (l : V) : A t j * A t l * (4 + 192 * (if j = l then 1 else 0) - 3 * A j l) =
        4 * A t j * A t l + (if j = l then 192 * A t j * A t l else 0) -
          3 * (A t j * A t l * A j l) := by
      split_ifs <;> ring
    simp only [v,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,↓reduceIte]
    rw [mixed_corner_sum h,degree_sum h]
    have o : A t j * A t j = A t j := by
      rcases adj_cases (G := G) t j with ⟨_,e⟩|⟨_,e⟩ <;> rw [e] <;> norm_num
    linear_combination 192 * o
  simp only [u,← mul_sum]
  rw [degree_sum h]
  norm_num

lemma apex_same (h : G.IsSRGWith 99 14 1 2) (x : V) :
    196 ≤ ∑ t, tripleWalk G x x t ^ 2 := by
  have e : tripleWalk G x x x = 14 := by
    have s (j k : V) : A x j * A x k * A j k * (A j x * A k x) = A x j * A x k * A j k := by
      rw [adj_flip_rat j x,adj_flip_rat k x]
      rcases adj_cases (G := G) x j with ⟨_,a⟩|⟨_,a⟩ <;>
        rcases adj_cases (G := G) x k with ⟨_,b⟩|⟨_,b⟩ <;> rw [a,b] <;> ring
    simp only [tripleWalk,s]
    rw [← degree_sum h x]
    exact sum_congr rfl fun j _ => mixed_corner_sum h x j
  have t := single_le_sum (f := fun t => tripleWalk G x x t ^ 2) (fun t _ => sq_nonneg _)
    (mem_univ x)
  simp only [e] at t
  linarith only [t]

lemma apex_hub (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i j) (t : V) :
    tripleWalk G i j t = hubCount G i j t + (A t i + A t j - A t i * A t j) := by
  have s (b c : V) : A t b * A t c * A b c * (A b i * A c j) =
      A t b * A t c * A b c * (if circuit G b i j c then 1 else 0) +
        (if b = j then A t b * A t c * A b c else 0) +
          (if c = i then A t c * A t b * A c b else 0) -
            if b = j then if c = i then A t b * A t c else 0 else 0 := by
    rcases adj_cases (G := G) b c with ⟨n,z⟩|⟨bc,o⟩
    · have z' : A c b = 0 := by rw [adj_flip_rat]; exact z
      have q : ¬ (b = j ∧ c = i) := fun q => n (q.1 ▸ q.2 ▸ e.symm)
      have p : (if b = j then if c = i then A t b * A t c else 0 else 0) = 0 := by
        rw [← ite_and,ite_eq_right q]
      rw [z,z',p]
      simp
    have o' : A c b = 1 := by rw [adj_flip_rat]; exact o
    rw [o,o']
    by_cases p : b = j
    · subst p
      have w : ¬ circuit G b i b c := fun w => w.1 rfl
      rw [ite_eq_right w,ite_eq_left rfl,ite_eq_left rfl,o',show A b i = 1 by simp [e.symm]]
      by_cases r : c = i
      · rw [ite_eq_left r,ite_eq_left r]
        ring
      · rw [ite_eq_right r,ite_eq_right r]
        ring
    · rw [ite_eq_right p,ite_eq_right p]
      by_cases r : c = i
      · subst r
        have w : ¬ circuit G b c j c := fun w => w.2.1 rfl
        rw [ite_eq_right w,ite_eq_left rfl,o,show A c j = 1 by simp [e]]
        ring
      · rw [ite_eq_right r]
        have w : (if circuit G b i j c then (1 : ℚ) else 0) = A b i * A c j := by
          by_cases bi : G.Adj b i
          · by_cases cj : G.Adj c j
            · rw [ite_eq_left ⟨p,Ne.symm r,bi,e,cj.symm,bc.symm⟩]
              simp [bi,cj]
            · rw [ite_eq_right fun w => cj w.2.2.2.2.1.symm]
              simp [cj]
          · rw [ite_eq_right fun w => bi w.2.2.1]
            simp [bi]
        rw [w]
        ring
  have f1 : (∑ b, ∑ c, if b = j then A t b * A t c * A b c else 0) = A t j := by
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,↓reduceIte]
    exact mixed_corner_sum h t j
  have f2 : (∑ b, ∑ c, if c = i then A t c * A t b * A c b else 0) = A t i := by
    simp only [sum_ite_eq',mem_univ,↓reduceIte]
    exact mixed_corner_sum h t i
  have f3 : (∑ b, ∑ c, if b = j then if c = i then A t b * A t c else 0 else 0) =
      A t i * A t j := by
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,↓reduceIte]
    ring
  rw [tripleWalk]
  simp only [s,sum_add_distrib,sum_sub_distrib]
  rw [f1,f2,f3]
  change hubCount G i j t + _ + _ - _ = _
  ring

lemma apex_edge (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i j) :
    (∑ t, tripleWalk G i j t ^ 2) =
      39 + ∑ t, hubCount G i j t * (hubCount G i j t - 1) := by
  have s (t : V) : tripleWalk G i j t ^ 2 = tripleWalk G i j t +
      hubCount G i j t * (hubCount G i j t - 1) := by
    rw [apex_hub h e]
    rcases adj_cases (G := G) t i with ⟨_,a⟩|⟨a,a'⟩
    · rcases adj_cases (G := G) t j with ⟨_,b⟩|⟨b,b'⟩
      · rw [a,b]; ring
      · have z : hubCount G i j t = 0 := by rw [← hub_swap]; exact hub_near h b i
        rw [a,b',z]; ring
    · have z : hubCount G i j t = 0 := hub_near h a j
      rw [a',z]; ring
  simp only [s,sum_add_distrib]
  rw [apex_total h,ite_eq_right e.ne,show A i j = 1 by simp [e]]
  norm_num

lemma apex_split (f : V → V → ℚ) :
    (∑ x, ∑ y, f x y) = (∑ x, f x x) + (∑ x, ∑ y, if G.Adj x y then f x y else 0) +
      ∑ x, ∑ y ∈ Diagonal.across G x, f x y := by
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have s (y : V) : f x y = (if x = y then f x y else 0) + (if G.Adj x y then f x y else 0) +
      if y ∈ Diagonal.across G x then f x y else 0 := by
    rw [if_congr (Diagonal.mem_across (G := G)) rfl rfl]
    by_cases a : x = y
    · subst a
      simp
    by_cases b : G.Adj x y <;> simp [a,b]
  rw [sum_congr rfl fun y _ => s y,sum_add_distrib,sum_add_distrib,sum_ite_eq,
    ite_eq_left (mem_univ x),sum_ite_mem,univ_inter]

lemma apex_edges (h : G.IsSRGWith 99 14 1 2) (f : V → V → ℚ) :
    triangleSum G (fun i j _ => f i j) = ∑ i, ∑ j, if G.Adj i j then f i j else 0 := by
  unfold triangleSum
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : G.Adj i j
  · obtain ⟨z,iz,jz⟩ := Diagonal.triangle h e
    rw [ite_eq_left e]
    exact triangle_edge h e iz jz fun i j _ => f i j
  · rw [ite_eq_right e]
    exact sum_eq_zero fun k _ => ite_eq_right fun p => e p.1

lemma apex_square (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (fun x _ y _ => ∑ t, tripleWalk G x y t ^ 2) ≤
      532224 - 2 * ∑ w : Walk G, met w := by
  let f (x y : V) : ℚ := ∑ t, tripleWalk G x y t ^ 2
  have total : (∑ x, ∑ y, f x y) = 339570 := by
    have s : (∑ x, ∑ y, f x y) = ∑ t, ∑ x, ∑ y, tripleWalk G x y t ^ 2 := by
      simp only [f]
      have r (x : V) : (∑ y, ∑ t, tripleWalk G x y t ^ 2) =
          ∑ t, ∑ y, tripleWalk G x y t ^ 2 := sum_comm
      simp only [r]
      exact sum_comm
    rw [s]
    simp only [apex_all h,sum_const,card_univ,h.card,nsmul_eq_mul]
    norm_num
  have same : (19404 : ℚ) ≤ ∑ x, f x x := by
    have s := sum_le_sum (s := univ) fun x (_ : x ∈ univ) => apex_same h x
    simp only [sum_const,card_univ,h.card,nsmul_eq_mul] at s
    refine le_trans (by norm_num) s
  have edge : (∑ x, ∑ y, if G.Adj x y then f x y else 0) =
      54054 + triangleSum G (fun i j _ => ∑ a, hubCount G i j a * (hubCount G i j a - 1)) := by
    have c := triangle_count h
    have r := triangle_mono (G := G) (F := fun i j _ => f i j)
      (H := fun i j _ => 39 * 1 + ∑ a, hubCount G i j a * (hubCount G i j a - 1))
      fun i j z ij _ _ => by rw [mul_one]; exact (apex_edge h ij).le
    have q := triangle_mono (G := G)
      (F := fun i j _ => 39 * 1 + ∑ a, hubCount G i j a * (hubCount G i j a - 1))
      (H := fun i j _ => f i j)
      fun i j z ij _ _ => by rw [mul_one]; exact (apex_edge h ij).ge
    rw [← apex_edges h,le_antisymm r q,triangle_add (fun _ _ _ => 39 * 1)
      fun i j _ => ∑ a, hubCount G i j a * (hubCount G i j a - 1),
      triangle_scale 39 fun _ _ _ => 1,c]
    norm_num
  have split := apex_split (G := G) f
  have around := around_diagonal h f
  change aroundSum G (fun x _ y _ => f x y) ≤ _
  rw [around]
  linarith only [total,same,edge,split,hub_square h]

def apexGate (u v t : V) : ℚ := if t = u ∨ t = v then 0 else 1

def apexWeight (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u v t j k : V) : ℚ :=
  apexGate u v t * (G.adjMatrix ℚ t x * (G.adjMatrix ℚ t j * G.adjMatrix ℚ t k *
    G.adjMatrix ℚ j k * (G.adjMatrix ℚ j u * G.adjMatrix ℚ k v)))

omit [Fintype V] in
lemma apex_weight (x u v t j k : V) : 0 ≤ apexWeight G x u v t j k := by
  have g : (0 : ℚ) ≤ apexGate u v t := by unfold apexGate; split <;> norm_num
  exact mul_nonneg g (mul_nonneg (adj_nonneg_rat _ _) (mul_nonneg (mul_nonneg (mul_nonneg
    (adj_nonneg_rat _ _) (adj_nonneg_rat _ _)) (adj_nonneg_rat _ _))
      (mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _))))

lemma apex_strip (h : G.IsSRGWith 99 14 1 2) (s : strip G a b c i r k) :
    1 * 1 + -1 * prismWalk G a b c i ≤
      ∑ y, if circuit G i a y k then apexWeight G i a k c b r else 0 := by
  obtain ⟨w,l,br⟩ := s
  have low (y : V) : 0 ≤ if circuit G i a y k then apexWeight G i a k c b r else 0 := by
    split
    · exact apex_weight _ _ _ _ _ _
    · exact le_rfl
  by_cases ak : G.Adj a k
  · rw [prism_walk h w br l.2.2.2.1 ak l.2.2.2.2.2.symm,
      show A k r = 1 by simp [l.2.2.2.2.1.symm]]
    exact le_trans (by norm_num) (sum_nonneg fun y _ => low y)
  · have ne : a ≠ k := by
      rintro rfl
      exact w.1 (Diagonal.unique h br w.2.2.1.symm l.2.2.2.2.1 w.2.2.2.1 l.2.2.2.1.symm)
    obtain ⟨y,q⟩ := fourth h ne ak w.2.2.2.2.2.symm l.2.2.2.2.2.symm
    have p : 0 ≤ prismWalk G a b c i := by
      obtain ⟨q,aq,iq⟩ := Diagonal.triangle h w.2.2.2.2.2.symm
      rw [prism_walk h w br l.2.2.2.1 aq iq]
      exact adj_nonneg_rat _ _
    have g : apexGate a k c = 1 :=
      ite_eq_right fun o => o.elim (fun e => w.1 e.symm) l.2.1
    have t : apexWeight G i a k c b r = 1 := by
      rw [apexWeight,g]
      simp [w.2.2.2.2.1,w.2.2.2.1.symm,l.2.2.2.1,br,w.2.2.1.symm,l.2.2.2.2.1]
    have e : (if circuit G i a y k then apexWeight G i a k c b r else 0) = 1 := by
      rw [ite_eq_left q.rot.rev,t]
    have one := single_le_sum (fun y _ => low y) (mem_univ y)
    rw [e] at one
    linarith only [one,p]

lemma apex_strips (h : G.IsSRGWith 99 14 1 2) : 16632 - 12 * ((prismPairs G).card : ℚ) ≤
    aroundSum G (fun x u _ v => ∑ t, apexGate u v t * (A t x * tripleWalk G u v t)) := by
  let F (x u y v t j k : V) : ℚ := if circuit G x u y v then apexWeight G x u v t j k else 0
  have move : (∑ q : V × V × V × V × V × V, ∑ y,
      F q.2.2.2.1 q.1 y q.2.2.2.2.2 q.2.2.1 q.2.1 q.2.2.2.2.1) =
        ∑ x, ∑ u, ∑ y, ∑ v, ∑ t, ∑ j, ∑ k, F x u y v t j k := by
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      { toFun := fun q => (q.1.2.2.2.1,q.1.1,q.2,q.1.2.2.2.2.2,q.1.2.2.1,q.1.2.1,q.1.2.2.2.2.1)
        invFun := fun q => ((q.2.1,q.2.2.2.2.2.1,q.2.2.2.2.1,q.1,q.2.2.2.2.2.2,q.2.2.2.1),q.2.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => rfl
  have around : aroundSum G (fun x u _ v => ∑ t, apexGate u v t * (A t x * tripleWalk G u v t)) =
      ∑ x, ∑ u, ∑ y, ∑ v, ∑ t, ∑ j, ∑ k, F x u y v t j k := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun v _ => ?_
    by_cases w : circuit G x u y v
    · simp only [F,ite_eq_left w,apexWeight,tripleWalk,mul_sum]
    · simp only [F,ite_eq_right w,sum_const_zero]
  have right := around_right h fun x u y v => 1 * 1 + -1 * prismWalk G x u y v
  rw [around_add,around_scale 1 fun _ _ _ _ => 1,around_scale (-1) (prismWalk G),around_count h,
    prism_around h] at right
  have low : (∑ q : V × V × V × V × V × V,
      if strip G q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 then
        1 * 1 + -1 * prismWalk G q.1 q.2.1 q.2.2.1 q.2.2.2.1 else 0) ≤
      ∑ q : V × V × V × V × V × V, ∑ y,
        F q.2.2.2.1 q.1 y q.2.2.2.2.2 q.2.2.1 q.2.1 q.2.2.2.2.1 := by
    refine sum_le_sum fun q _ => ?_
    split
    · next s => exact apex_strip h s
    · refine sum_nonneg fun y _ => ?_
      simp only [F]
      split
      · exact apex_weight _ _ _ _ _ _
      · exact le_rfl
  rw [around,← move]
  linarith only [right,low]

lemma apex_single (h : G.IsSRGWith 99 14 1 2) : 83160 - 12 * ((prismPairs G).card : ℚ) ≤
    aroundSum G (fun x u _ v => ∑ t, A t x * tripleWalk G u v t) := by
  have low := around_mono (G := G)
    (F := fun x u _ v => 4 * 1 + ∑ t, apexGate u v t * (A t x * tripleWalk G u v t))
    (H := fun x u _ v => ∑ t, A t x * tripleWalk G u v t) fun x u y v w => by
      have ⟨xy,uv,xu,uy,yv,vx⟩ := w
      have e (t : V) : A t x * tripleWalk G u v t =
          (if t = u then A t x * tripleWalk G u v t else 0) +
            (if t = v then A t x * tripleWalk G u v t else 0) +
              apexGate u v t * (A t x * tripleWalk G u v t) := by
        unfold apexGate
        by_cases a : t = u
        · subst a
          simp [uv]
        · by_cases b : t = v
          · subst b
            simp [a]
          · simp [a,b]
      have s : (∑ t, A t x * tripleWalk G u v t) = A u x * tripleWalk G u v u +
          A v x * tripleWalk G u v v + ∑ t, apexGate u v t * (A t x * tripleWalk G u v t) := by
        rw [sum_congr rfl fun t _ => e t,sum_add_distrib,sum_add_distrib]
        simp only [sum_ite_eq',mem_univ,↓reduceIte]
      have c : tripleWalk G u v v = 2 := by
        rw [← triple_swap]
        exact triple_corner h w.rot.rot.rot
      rw [s,triple_corner h w.rot,c,show A u x = 1 by simp [xu.symm],show A v x = 1 by simp [vx]]
      norm_num
  rw [around_add,around_scale 4 fun _ _ _ _ => 1,around_count h] at low
  linarith only [low,apex_strips h]

theorem square_tips_gap (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (fun x u y v => ∑ t, mixedForm G (squareMark x u y v) (tipMark G t) ^ 2) +
      16 * diagonalGap G ≤
      18760896 + 384 * ((prismPairs G).card : ℚ) - 128 * ∑ w : Walk G, met w := by
  let S (x _ y _ : V) : ℚ := ∑ t, tripleWalk G x y t ^ 2
  let H (x u _ v : V) : ℚ := ∑ t, A t x * tripleWalk G u v t
  have a := around_mono (G := G) fun x u y v w => apex_row h w
  rw [around_add,around_scale 16 fun x u y v => ∑ t, apexGap G x u y v t] at a
  have s0 : aroundSum G S ≤ 532224 - 2 * ∑ w : Walk G, met w := apex_square h
  have h0 : 83160 - 12 * ((prismPairs G).card : ℚ) ≤ aroundSum G H := apex_single h
  have s1 := around_rot (G := G) S
  have h1 := around_rot (G := G) H
  have h2 := around_rot (G := G) fun x u y v => H u y v x
  have h3 := around_rot (G := G) fun x u y v => H y v x u
  change _ ≤ aroundSum G (fun x u y v => -760 * 1 + (32 * (S x u y v + S u y v x) +
    -8 * (H x u y v + H u y v x + H y v x u + H v x u y))) at a
  rw [around_add (fun _ _ _ _ => -760 * 1),around_scale (-760) fun _ _ _ _ => 1,around_count h,
    around_add,around_scale 32 fun x u y v => S x u y v + S u y v x,
    around_scale (-8) fun x u y v => H x u y v + H u y v x + H y v x u + H v x u y,
    around_add,around_add,around_add,around_add,s1,h3,h2,h1] at a
  change _ ≤ -760 * 16632 + (32 * (aroundSum G S + aroundSum G S) + -8 * (aroundSum G H +
    aroundSum G H + aroundSum G H + aroundSum G H)) at a
  unfold diagonalGap
  linarith only [a,s0,h0]

lemma diagonal_gap_nonneg (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ diagonalGap G := by
  unfold diagonalGap
  rw [around_walks]
  refine sum_nonneg fun w _ => sum_nonneg fun t _ => ?_
  unfold apexGap
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem square_tips (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (fun x u y v => ∑ t, mixedForm G (squareMark x u y v) (tipMark G t) ^ 2) ≤
      18760896 + 384 * ((prismPairs G).card : ℚ) - 128 * ∑ w : Walk G, met w := by
  linarith only [square_tips_gap h,diagonal_gap_nonneg G]

end Conway99.Correspondence
