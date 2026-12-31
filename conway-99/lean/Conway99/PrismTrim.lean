module

public import Conway99.StarRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs prism_count)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b e f : V} {X Y W : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "M" => edgeHalf G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "d" => impulse x y u v
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma walk_overlap (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    2 * (Diagonal.directions G x y : ℚ) ≤ ∑ p, ∑ r, A p r *
      ((edgeWalk G x y p r + edgeWalk G y x p r) * (edgeWalk G u v p r + edgeWalk G v u p r)) := by
  let g (p r : V) : ℚ := A p r *
    ((edgeWalk G x y p r + edgeWalk G y x p r) * (edgeWalk G u v p r + edgeWalk G v u p r))
  let S := Diagonal.tips G x y
  let T := Diagonal.tips G y x
  have wn := fun a b c e => walk_nonneg (G := G) a b c e
  have n (p r : V) : 0 ≤ g p r := mul_nonneg (adj_nonneg_rat _ _)
    (mul_nonneg (add_nonneg (wn _ _ _ _) (wn _ _ _ _)) (add_nonneg (wn _ _ _ _) (wn _ _ _ _)))
  have s (p r : V) : g p r = g r p := by
    simp only [g,edgeWalk]
    rw [adj_flip_rat p r]
    ring
  have far : x ≠ y := w.1
  have no : ¬ G.Adj x y := w.missing h
  have c (a : V) (l : a ∈ Diagonal.common G x y) : a = u ∨ a = v := by
    rwa [w.parents h,mem_insert,mem_singleton] at l
  have k (p r : V) (hp : p ∈ S) (hr : r ∈ T) : A p r ≤ g p r := by
    by_cases q : G.Adj p r
    · obtain ⟨xp,a,ha,pa⟩ := Diagonal.mem_tips.mp hp
      obtain ⟨yr,b,hb,rb⟩ := Diagonal.mem_tips.mp hr
      have hb' : b ∈ Diagonal.common G x y := by
        rw [Diagonal.mem_common] at hb ⊢
        exact hb.symm
      have ya := (Diagonal.mem_common.mp ha).2
      have xa := (Diagonal.mem_common.mp ha).1
      have ab : a ≠ b := by
        rintro rfl
        have e := Diagonal.unique h pa xp.symm xa.symm q rb.symm
        exact no (e ▸ yr.symm)
      have first : 1 ≤ edgeWalk G x y p r + edgeWalk G y x p r := by
        have o : edgeWalk G x y p r = 1 := by simp [edgeWalk,xp.symm,yr.symm]
        linarith only [o,wn y x p r]
      have second : 1 ≤ edgeWalk G u v p r + edgeWalk G v u p r := by
        rcases c a ha with rfl|rfl <;> rcases c b hb' with rfl|rfl
        · exact (ab rfl).elim
        · have o : edgeWalk G a b p r = 1 := by simp [edgeWalk,pa,rb]
          linarith only [o,wn b a p r]
        · have o : edgeWalk G a b p r = 1 := by simp [edgeWalk,pa,rb]
          linarith only [o,wn b a p r]
        · exact (ab rfl).elim
      have m := mul_le_mul first second zero_le_one (zero_le_one.trans first)
      have o : A p r = 1 := by simp [q]
      simp only [g,o]
      linarith only [m]
    have o : A p r = 0 := by simp [q]
    rw [o]
    exact n p r
  have disjoint : Disjoint (S ×ˢ T) (T ×ˢ S) := by
    rw [Finset.disjoint_left]
    rintro ⟨p,r⟩ hp hr
    simp only [mem_product] at hp hr
    obtain ⟨xp,a,ha,pa⟩ := Diagonal.mem_tips.mp hp.1
    obtain ⟨yp,-⟩ := Diagonal.mem_tips.mp hr.1
    have l : p ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨xp,yp⟩
    rcases c p l with rfl|rfl <;> rcases c a ha with rfl|rfl
    · exact pa.ne rfl
    · exact w.rot.missing h pa
    · exact w.rot.missing h pa.symm
    · exact pa.ne rfl
  have total : (Diagonal.directions G x y : ℚ) = ∑ q ∈ S ×ˢ T, A q.1 q.2 := by
    rw [sum_product,Diagonal.directions,Rigidity.mass]
    push_cast
    refine sum_congr rfl fun a _ => ?_
    rw [Rigidity.hit]
    push_cast
    exact sum_congr rfl fun b _ => by simp [Rigidity.edge]
  have one : (Diagonal.directions G x y : ℚ) ≤ ∑ q ∈ S ×ˢ T, g q.1 q.2 := by
    rw [total]
    exact sum_le_sum fun q m => k q.1 q.2 (mem_product.mp m).1 (mem_product.mp m).2
  have two : (∑ q ∈ T ×ˢ S, g q.1 q.2) = ∑ q ∈ S ×ˢ T, g q.1 q.2 := by
    rw [sum_product,sum_product,sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => s b a
  have all : (∑ q ∈ (S ×ˢ T) ∪ (T ×ˢ S), g q.1 q.2) ≤ ∑ p, ∑ r, g p r := by
    rw [← sum_product',univ_product_univ]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => n q.1 q.2
  rw [sum_union disjoint,two] at all
  linarith only [one,all]

def tipWalk (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u y v : V) : ℚ :=
  ∑ p, ∑ r, ∑ k, G.adjMatrix ℚ p r * G.adjMatrix ℚ r k * G.adjMatrix ℚ p k *
    (edgeWalk G x y p r * edgeWalk G u v r k)

lemma tip_two (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) : tipWalk G x u y v ≤ 2 :=
  mixed_triangle h w.2.2.2.1.symm fun _ a _ e => w.missing h (e ▸ a)

theorem tip_trim (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    3 * entryPair (Q (A * d * A)) (Q (A * d * A)) ≤
      208 - 8 * (Diagonal.directions G x y : ℚ) +
        2 * (tipWalk G x u y v + tipWalk G x v y u + tipWalk G y u x v + tipWalk G y v x u +
          tipWalk G u y v x + tipWalk G u x v y + tipWalk G v y u x + tipWalk G v x u y) := by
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
  have first : (∑ p, ∑ r, A p r * ((A * d * A) p r)^2) ≤
      104 - 4 * (Diagonal.directions G x y : ℚ) := by
    have k (p r : V) : A p r * ((A * d * A) p r)^2 ≤ A p r * edgeWalk G x y p r +
        A p r * edgeWalk G y x p r + A p r * edgeWalk G u v p r + A p r * edgeWalk G v u p r -
        2 * (A p r * ((edgeWalk G x y p r + edgeWalk G y x p r) *
          (edgeWalk G u v p r + edgeWalk G v u p r))) := by
      rw [t]
      have a := cross w p r
      have b := cross w.rot p r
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
      apply le_of_eq
      simp only [B,C]
      ring
    refine (sum_le_sum fun p _ => sum_le_sum fun r _ => k p r).trans ?_
    have o := walk_overlap h w
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at o ⊢
    rw [walk_mass h m,walk_mass h m',walk_mass h n,walk_mass h n']
    linarith only [o]
  have second : -(tipWalk G x u y v + tipWalk G x v y u + tipWalk G y u x v + tipWalk G y v x u +
      tipWalk G u y v x + tipWalk G u x v y + tipWalk G v y u x + tipWalk G v x u y) ≤ ∑ p, ∑ r, ∑ k, A p r * A r k * A p k *
      ((A * d * A) p r * (A * d * A) r k) := by
    have flip {a b e f : V} : (∑ p, ∑ r, ∑ k, A p r * A r k * A p k *
        (edgeWalk G a b p r * edgeWalk G e f r k)) = tipWalk G a e b f := rfl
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
    simp only [flip] at l
    linarith only [l]
  have e := trim_energy h s
  linarith only [e,first,second]

theorem prism_trim (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    entryPair (Q (A * d * A)) (Q (A * d * A)) ≤
      80 - 8/3 * (Diagonal.directions G x y : ℚ) := by
  have t := tip_trim h w
  have a := tip_two h w
  have b := tip_two h w.rev
  have c := tip_two h w.rot.rot.rev
  have e := tip_two h w.rot.rot
  have f := tip_two h w.rot
  have g := tip_two h w.rot.rev
  have i := tip_two h w.rot.rot.rot.rev
  have j := tip_two h w.rot.rot.rot
  linarith only [t,a,b,c,e,f,g,i,j]

theorem sandwich_prism (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Q ∘ₗ sandwich G ∘ₗ P) ≤ 41580 - 2 * ((prismPairs G).card : ℚ) := by
  have t (x y : V) : entryPair ((Q ∘ₗ sandwich G ∘ₗ P) (Matrix.single x y 1))
      ((Q ∘ₗ sandwich G ∘ₗ P) (Matrix.single x y 1)) ≤
        if y ∈ Diagonal.across G x then 5 - (Diagonal.directions G x y : ℚ) / 6 else 0 := by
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
      linarith only [prism_trim h w]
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
  have p : (∑ x, ∑ y ∈ Diagonal.across G x, (Diagonal.directions G x y : ℚ)) =
      12 * ((prismPairs G).card : ℚ) := by exact_mod_cast prism_count h
  have s : (∑ x, ∑ y, if y ∈ Diagonal.across G x then 5 - (Diagonal.directions G x y : ℚ) / 6
      else 0) = 41580 - 2 * ((prismPairs G).card : ℚ) := by
    have r (x : V) : (∑ y, if y ∈ Diagonal.across G x then 5 - (Diagonal.directions G x y : ℚ) / 6
        else 0) = 420 - (∑ y ∈ Diagonal.across G x, (Diagonal.directions G x y : ℚ)) / 6 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_const,
        Diagonal.count_across h,nsmul_eq_mul,sum_div]
      norm_num
    rw [sum_congr rfl fun x _ => r x,sum_sub_distrib,← sum_div,p,sum_const,card_univ,h.card,
      nsmul_eq_mul]
    ring
  exact s.le

lemma thin_prism (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ 36080 - 2 * ((prismPairs G).card : ℚ) := by
  have a := trim_split h (sandwich G ∘ₗ P)
  linarith only [a,sandwich_prism h,starPart_norm h]

lemma source_scaled (h : G.IsSRGWith 99 14 1 2) {C : ℚ}
    (c : entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ C) (f g l : ℚ) :
    entryNorm (jointMove G f g l ∘ₗ thinSource G) ≤ f^2 * C := by
  have t : jointMove G f g l ∘ₗ thinSource G = (-f) • (P ∘ₗ sandwich G ∘ₗ Θ) := by
    apply LinearMap.ext
    intro X
    change jointMove G f g l (boundary G (edgeSection G (Θ X))) = (-f) • P (sandwich G (Θ X))
    rw [source_move h (thin_mem h X),sandwich_apply]
  have r (R : Module.End ℚ (Matrix V V ℚ)) : entryNorm ((-f) • R) = f^2 * entryNorm R := by
    simp only [entryNorm,LinearMap.smul_apply,entry_smul,entry_smul_right,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have w : dualMap (P ∘ₗ sandwich G ∘ₗ Θ) = Θ ∘ₗ sandwich G ∘ₗ P := by
    have p : dualMap (P) = P := dual_unique (sign_dual h)
    rw [dual_comp,dual_comp,thin_dual,sandwich_dual,p,LinearMap.comp_assoc]
  rw [t,r]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← norm_dual,w]
  exact c

theorem edge_rank_test (h : G.IsSRGWith 99 14 1 2) {C f g l t : ℚ}
    (c : entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ C) (p : 0 ≤ g) (r : g ≤ f) (s : 0 ≤ t) (z : ℚ) :
    2 * z * (20790*f + 2079*g + 44*l + t * (f * (4004 + tr (Θ ∘ₗ O)))) -
      ((tr (doubleMove G ∘ₗ doubleMove G)+199584)*f^2 + 29106*f*g + 27027*g^2 +
        (1056+2*tr (negativeLayer G ∘ₗ doubleMove G))*f*l + 792*g*l + 44*l^2 +
        2 * t * (f^2 * C) + t^2 * (f^2 * (49588 + 22 * tr (Θ ∘ₗ O)))) ≤
      z^2 * (2079 - Module.finrank ℚ (squareSpace G)) := by
  have a := weighted_rank (jointMove G f g l) (thinSource G) (joint_dual h f g l) s z
  have b : (Module.finrank ℚ (LinearMap.range (jointMove G f g l)) : ℚ) ≤
      2079 - Module.finrank ℚ (squareSpace G) := by
    have k : (Module.finrank ℚ (LinearMap.range (jointMove G f g l)) : ℚ) +
      Module.finrank ℚ (squareSpace G) ≤ 2079 := by exact_mod_cast joint_range h f g l
    linarith only [k]
  have q := mul_le_mul_of_nonneg_left b (sq_nonneg z)
  rw [source_compress h,LinearMap.smul_comp,LinearMap.comp_smul,map_smul,map_smul,map_smul,
    compress_trace h,joint_first h,joint_second h] at a
  simp only [smul_eq_mul] at a
  have o := mul_le_mul_of_nonneg_left (source_scaled h c f g l) (mul_nonneg zero_le_two s)
  have e := mul_le_mul_of_nonneg_left (compress_square h) (mul_nonneg (sq_nonneg t) (sq_nonneg f))
  have i := mul_le_mul_of_nonneg_left (joint_trace h) (mul_nonneg (p.trans r) p)
  have j := mul_le_mul_of_nonneg_left (contact_trace h) (mul_nonneg p (sub_nonneg.mpr r))
  linarith only [a,q,o,e,i,j]

theorem prism_star_upper (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 760 := by
  have t := edge_rank_test h (thin_prism h) (f := 6) (g := 3) (l := 244) (t := 19/20)
    (by norm_num) (by norm_num) (by norm_num) (622/5)
  by_contra! e
  have k : (761 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  linarith only [t,k,p,prism_moment_bound h,layer_trace h,thin_opposite h]

end Conway99.Correspondence
