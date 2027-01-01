module

public import Conway99.ThinProjection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b e f : V} {X Y W : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "M" => edgeHalf G
local notation "Q" => trim G
local notation "d" => impulse x y u v

def edgeWalk (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y p r : V) : ℚ :=
  G.adjMatrix ℚ p x * G.adjMatrix ℚ r y

omit [Fintype V] [DecidableEq V] in
lemma walk_nonneg (x y p r : V) : 0 ≤ edgeWalk G x y p r :=
  mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _)

omit [Fintype V] [DecidableEq V] in
lemma adj_square_rat (x y : V) : A x y * A x y = A x y := by
  rw [_root_.SimpleGraph.adjMatrix_apply]; split <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma walk_square (x y p r : V) : edgeWalk G x y p r * edgeWalk G x y p r = edgeWalk G x y p r := by
  rw [edgeWalk,mul_mul_mul_comm,adj_square_rat,adj_square_rat]

omit [Fintype V] [DecidableEq V] in
lemma adj_flip_rat (x y : V) : A x y = A y x := (G.isSymm_adjMatrix (α := ℚ)).apply y x

lemma walk_mass (h : G.IsSRGWith 99 14 1 2) (m : y ∈ Diagonal.across G x) :
    (∑ p, ∑ r, A p r * edgeWalk G x y p r) = 26 := by
  rw [← adjacent_mass h m]
  symm
  refine Eq.trans (sum_congr rfl fun p s => ?_) (sum_subset (subset_univ _) fun p _ n => ?_)
  · refine Eq.trans (sum_congr rfl fun r t => ?_) (sum_subset (subset_univ _) fun r _ n => ?_)
    · have a : G.Adj p x := by simpa using (show G.Adj x p by simpa using s).symm
      have b : G.Adj r y := by simpa using (show G.Adj y r by simpa using t).symm
      simp [edgeWalk,a,b]
    · have b : ¬ G.Adj r y := fun k => n (by simpa using k.symm)
      simp [edgeWalk,b]
  · have b : ¬ G.Adj p x := fun k => n (by simpa using k.symm)
    exact sum_eq_zero fun r _ => by simp [edgeWalk,b]

lemma common_mass (x y : V) : (∑ i, A i x * A i y) = (#(Diagonal.common G x y) : ℚ) := by
  have t (i : V) : A i x * A i y = if i ∈ Diagonal.common G x y then 1 else 0 := by
    simp only [_root_.SimpleGraph.adjMatrix_apply,Diagonal.mem_common,G.adj_comm x,G.adj_comm y]
    split_ifs <;> simp_all
  simp only [t,sum_boole,filter_mem_eq_inter,univ_inter]

lemma mixed_triangle (h : G.IsSRGWith 99 14 1 2) (s : G.Adj b e)
    (n : ∀ i, G.Adj i b → G.Adj i e → i ≠ a) :
    (∑ p, ∑ r, ∑ k, A p r * A r k * A p k * (edgeWalk G a b p r * edgeWalk G e f r k)) ≤ 2 := by
  have inner (p r : V) : (∑ k, A p r * A r k * A p k * (edgeWalk G a b p r * edgeWalk G e f r k)) ≤
      A p r * A p a * (A r b * A r e) := by
    have w : A p r * (∑ k, A k r * A k p) ≤ A p r := by
      rw [common_mass]
      by_cases g : G.Adj p r
      · rw [Diagonal.card_common,h.of_adj _ _ g.symm]; simp
      simp [g]
    have c : 0 ≤ A p a * (A r b * A r e) :=
      mul_nonneg (adj_nonneg_rat _ _) (mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _))
    calc
      _ ≤ ∑ k, (A p a * (A r b * A r e)) * (A p r * (A k r * A k p)) := by
        refine sum_le_sum fun k _ => ?_
        have o : A k f ≤ 1 := by rw [_root_.SimpleGraph.adjMatrix_apply]; split <;> norm_num
        have t : 0 ≤ (A p a * (A r b * A r e)) * (A p r * (A k r * A k p)) :=
          mul_nonneg c (mul_nonneg (adj_nonneg_rat _ _)
            (mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _)))
        rw [edgeWalk,edgeWalk,adj_flip_rat r k,adj_flip_rat p k]
        nlinarith only [mul_le_mul_of_nonneg_left o t]
      _ = (A p a * (A r b * A r e)) * (A p r * ∑ k, A k r * A k p) := by rw [← mul_sum,← mul_sum]
      _ ≤ (A p a * (A r b * A r e)) * A p r := mul_le_mul_of_nonneg_left w c
      _ = _ := by ring
  refine (sum_le_sum fun p _ => sum_le_sum fun r _ => inner p r).trans ?_
  rw [sum_comm]
  have outer (r : V) : (∑ p, A p r * A p a * (A r b * A r e)) ≤ 2 * (A r b * A r e) := by
    rw [← sum_mul,common_mass]
    by_cases g : G.Adj r b ∧ G.Adj r e
    · have m := n r g.1 g.2
      have t : #(Diagonal.common G r a) ≤ 2 := by
        rw [Diagonal.card_common]
        by_cases k : G.Adj r a
        · rw [h.of_adj _ _ k]; norm_num
        rw [h.of_not_adj m k]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast t)
        (mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _))
    · have z : A r b * A r e = 0 := by
        by_cases k : G.Adj r b
        · simp [show ¬ G.Adj r e from fun l => g ⟨k,l⟩]
        simp [k]
      rw [z,mul_zero,mul_zero]
  refine (sum_le_sum fun r _ => outer r).trans ?_
  rw [← mul_sum,common_mass,Diagonal.card_common,h.of_adj _ _ s]
  norm_num

lemma trim_energy (h : G.IsSRGWith 99 14 1 2) (s : Y.IsSymm) :
    3 * entryPair (Q Y) (Q Y) = 2 * (∑ p, ∑ r, A p r * (Y p r)^2) -
      2 * ∑ p, ∑ r, ∑ k, A p r * A r k * A p k * (Y p r * Y r k) := by
  have t : entryPair (Q Y) (Q Y) = entryPair (Q Y) Y := by
    rw [entry_comm (Q Y) Y,entry_comm (Q Y) (Q Y),dual_pair,trim_dual,
      ← LinearMap.comp_apply,trim_twice h,entry_comm]
  have m {i j : V} (e : G.Adj i j) : M Y i j = Y i j := by rw [half_edge Y e,s.apply i j]; ring
  have k (p r : V) : 3 * (Q Y p r * Y p r) = 2 * (A p r * (Y p r)^2) -
      (∑ k, A p r * A r k * A p k * (Y p r * Y r k)) -
      ∑ k, A p r * A r k * A p k * (Y p r * Y p k) := by
    by_cases e : G.Adj p r
    · obtain ⟨z,a,b⟩ := Diagonal.triangle h e
      have o (g : V → ℚ) : (∑ k, A p r * A r k * A p k * g k) = g z := by
        rw [sum_eq_single z]
        · simp [e,a,b]
        · intro i _ n
          by_cases c : G.Adj p i
          · have f : ¬ G.Adj r i := fun l => n (Diagonal.unique h e c l a b)
            simp [f]
          simp [c]
        · simp
      rw [o fun k => Y p r * Y r k,o fun k => Y p r * Y p k,trim_apply h Y e a b,m e,m b,m a]
      simp only [_root_.SimpleGraph.adjMatrix_apply,ite_eq_left e]
      ring
    rw [trim_off Y e]
    simp [e]
  have c : (∑ p, ∑ r, ∑ k, A p r * A r k * A p k * (Y p r * Y p k)) =
      ∑ p, ∑ r, ∑ k, A p r * A r k * A p k * (Y p r * Y r k) := by
    rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_
    rw [s.apply p r,adj_flip_rat p r]
    ring
  rw [t,entryPair,mul_sum]
  simp only [mul_sum,k,sum_sub_distrib]
  simp only [← mul_sum,c]
  ring

theorem impulse_trim (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    entryPair (Q (A * d * A)) (Q (A * d * A)) ≤ 80 := by
  let B (p r : V) : ℚ := edgeWalk G x y p r + edgeWalk G y x p r
  let C (p r : V) : ℚ := edgeWalk G u v p r + edgeWalk G v u p r
  have s : (A * d * A).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,adjMatrix_transpose,(impulse_symm _ _ _ _).eq,
      Matrix.mul_assoc]
  have t (p r : V) : (A * d * A) p r = B p r - C p r := by
    rw [sandwich_impulse,adj_flip_rat y r,adj_flip_rat x r,adj_flip_rat v r,adj_flip_rat u r]
    simp only [B,C,edgeWalk]
    ring
  have nb (p r : V) : 0 ≤ B p r := add_nonneg (walk_nonneg _ _ _ _) (walk_nonneg _ _ _ _)
  have nc (p r : V) : 0 ≤ C p r := add_nonneg (walk_nonneg _ _ _ _) (walk_nonneg _ _ _ _)
  have cross {x y u v : V} (w : circuit G x u y v) (p r : V) :
      A p r * (edgeWalk G x y p r * edgeWalk G y x p r) = 0 := by
    by_cases a : G.Adj p x ∧ G.Adj r y ∧ G.Adj p y ∧ G.Adj r x
    · have c (i : V) (l : G.Adj i x) (m : G.Adj i y) : i = u ∨ i = v := by
        have e : i ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨l.symm,m.symm⟩
        rwa [w.parents h,mem_insert,mem_singleton] at e
      have n : ¬ G.Adj p r := by
        intro k
        rcases c p a.1 a.2.2.1 with rfl|rfl <;> rcases c r a.2.2.2 a.2.1 with rfl|rfl
        · exact k.ne rfl
        · exact w.rot.missing h k
        · exact w.rot.missing h k.symm
        · exact k.ne rfl
      simp [n]
    have z : edgeWalk G x y p r * edgeWalk G y x p r = 0 := by
      simp only [edgeWalk,_root_.SimpleGraph.adjMatrix_apply]
      by_cases a1 : G.Adj p x <;> by_cases a2 : G.Adj r y <;> by_cases a3 : G.Adj p y <;>
        by_cases a4 : G.Adj r x <;> simp_all
    rw [z,mul_zero]
  have m := (Diagonal.mem_across (G := G)).mpr ⟨w.1,w.missing h⟩
  have m' := (Diagonal.mem_across (G := G)).mpr ⟨w.1.symm,fun k => w.missing h k.symm⟩
  have n := (Diagonal.mem_across (G := G)).mpr ⟨w.2.1,w.rot.missing h⟩
  have n' := (Diagonal.mem_across (G := G)).mpr ⟨w.2.1.symm,fun k => w.rot.missing h k.symm⟩
  have first : (∑ p, ∑ r, A p r * ((A * d * A) p r)^2) ≤ 104 := by
    have k (p r : V) : A p r * ((A * d * A) p r)^2 ≤ A p r * edgeWalk G x y p r +
        A p r * edgeWalk G y x p r + A p r * edgeWalk G u v p r + A p r * edgeWalk G v u p r := by
      rw [t]
      have a := cross w p r
      have b := cross w.rot p r
      have c := mul_nonneg (adj_nonneg_rat (G := G) p r) (mul_nonneg (nb p r) (nc p r))
      have e := walk_square (G := G) x y p r
      have f := walk_square (G := G) y x p r
      have g := walk_square (G := G) u v p r
      have i := walk_square (G := G) v u p r
      have j : A p r * (B p r - C p r)^2 = A p r * (edgeWalk G x y p r * edgeWalk G x y p r) +
          A p r * (edgeWalk G y x p r * edgeWalk G y x p r) +
          A p r * (edgeWalk G u v p r * edgeWalk G u v p r) +
          A p r * (edgeWalk G v u p r * edgeWalk G v u p r) +
          2 * (A p r * (edgeWalk G x y p r * edgeWalk G y x p r)) +
          2 * (A p r * (edgeWalk G u v p r * edgeWalk G v u p r)) -
          2 * (A p r * (B p r * C p r)) := by
        simp only [B,C]; ring
      rw [j,e,f,g,i,a,b]
      linarith only [c]
    refine (sum_le_sum fun p _ => sum_le_sum fun r _ => k p r).trans ?_
    simp only [sum_add_distrib,walk_mass h m,walk_mass h m',walk_mass h n,walk_mass h n']
    norm_num
  have second : -16 ≤ ∑ p, ∑ r, ∑ k, A p r * A r k * A p k *
      ((A * d * A) p r * (A * d * A) r k) := by
    have far {x u y v : V} (w : circuit G x u y v) (i : V) (a : G.Adj i y) (_ : G.Adj i u) :
        i ≠ x := fun e => w.missing h (e ▸ a)
    have c1 := mixed_triangle (f := v) h w.2.2.2.1.symm (far w)
    have c2 := mixed_triangle (f := u) h w.2.2.2.2.1 (far w.rev)
    have c3 := mixed_triangle (f := v) h w.2.2.1 (far w.rot.rot.rev)
    have c4 := mixed_triangle (f := u) h w.2.2.2.2.2.symm (far w.rot.rot)
    have c5 := mixed_triangle (f := x) h w.2.2.2.2.1.symm (far w.rot)
    have c6 := mixed_triangle (f := y) h w.2.2.2.2.2 (far w.rot.rev)
    have c7 := mixed_triangle (f := x) h w.2.2.2.1 (far w.rot.rot.rot.rev)
    have c8 := mixed_triangle (f := y) h w.2.2.1.symm (far w.rot.rot.rot)
    have k (p r k : V) : -(A p r * A r k * A p k * (edgeWalk G x y p r * edgeWalk G u v r k) +
        A p r * A r k * A p k * (edgeWalk G x y p r * edgeWalk G v u r k) +
        A p r * A r k * A p k * (edgeWalk G y x p r * edgeWalk G u v r k) +
        A p r * A r k * A p k * (edgeWalk G y x p r * edgeWalk G v u r k) +
        A p r * A r k * A p k * (edgeWalk G u v p r * edgeWalk G y x r k) +
        A p r * A r k * A p k * (edgeWalk G u v p r * edgeWalk G x y r k) +
        A p r * A r k * A p k * (edgeWalk G v u p r * edgeWalk G y x r k) +
        A p r * A r k * A p k * (edgeWalk G v u p r * edgeWalk G x y r k)) ≤
        A p r * A r k * A p k * ((A * d * A) p r * (A * d * A) r k) := by
      rw [t,t]
      have a : 0 ≤ A p r * A r k * A p k := mul_nonneg (mul_nonneg (adj_nonneg_rat _ _)
        (adj_nonneg_rat _ _)) (adj_nonneg_rat _ _)
      have b := mul_nonneg a (mul_nonneg (nb p r) (nb r k))
      have c := mul_nonneg a (mul_nonneg (nc p r) (nc r k))
      simp only [B,C] at b c ⊢
      linarith only [b,c]
    have l := sum_le_sum (s := univ) fun p _ => sum_le_sum (s := univ) fun r _ =>
      sum_le_sum (s := univ) fun j _ => k p r j
    simp only [sum_neg_distrib,sum_add_distrib] at l
    linarith only [l,c1,c2,c3,c4,c5,c6,c7,c8]
  have e := trim_energy h s
  linarith only [e,first,second]

theorem sandwich_trim (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Q ∘ₗ sandwich G ∘ₗ P) ≤ 41580 := by
  have t (x y : V) : entryPair ((Q ∘ₗ sandwich G ∘ₗ P) (Matrix.single x y 1))
      ((Q ∘ₗ sandwich G ∘ₗ P) (Matrix.single x y 1)) ≤ if y ∈ Diagonal.across G x then 5 else 0 := by
    change entryPair (Q (sandwich G (P (Matrix.single x y 1)))) _ ≤ _
    by_cases m : y ∈ Diagonal.across G x
    · obtain ⟨u,v,w⟩ := circuit_of_across h m
      have e : P (Matrix.single x y 1) = (1/4 : ℚ) • impulse x y u v := by
        rw [← impulse_projection h w]; module
      have r : (Q ∘ₗ sandwich G ∘ₗ P) (Matrix.single x y 1) =
          (1/4 : ℚ) • Q (A * impulse x y u v * A) := by
        change Q (sandwich G (P (Matrix.single x y 1))) = _
        rw [e,map_smul,map_smul,sandwich_apply]
      rw [ite_eq_left m]
      change entryPair ((Q ∘ₗ sandwich G ∘ₗ P) (Matrix.single x y 1)) _ ≤ _
      rw [r,entry_smul,entry_smul_right]
      linarith only [impulse_trim h w]
    have z : P (Matrix.single x y 1) = 0 := by
      apply entry_zero
      rw [entry_trace ((sign_proj h).map_mem _).symm,sign_adjoint h,
        (sign_proj h).map_id _ ((sign_proj h).map_mem _),
        trace_mul_comm,← entry_trace ((sign_proj h).map_mem _).symm,entry_comm,entry_single,
        sign_single h,ite_eq_right m]
    rw [ite_eq_right m]
    change entryPair (Q (sandwich G (P (Matrix.single x y 1))))
      (Q (sandwich G (P (Matrix.single x y 1)))) ≤ 0
    rw [z,map_zero,map_zero]
    simp [entryPair]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => t x y).trans ?_
  have s (x : V) : (∑ y, if y ∈ Diagonal.across G x then (5 : ℚ) else 0) = 420 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,Diagonal.count_across h,nsmul_eq_mul]
    norm_num
  rw [sum_congr rfl fun x _ => s x,sum_const,card_univ,h.card,nsmul_eq_mul]
  norm_num

end Conway99.Correspondence
