module

public import Conway99.ImpulseTrim

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b k : V} {X Y W : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "M" => edgeHalf G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "q" => starInverse G
local notation "ℓ" => loads V
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def opposite (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  edgeHalf G ∘ₗ sandwich G ∘ₗ edgeHalf G + edgeHalf G -
    edgeHalf G ∘ₗ endpoints V ∘ₗ loads V ∘ₗ edgeHalf G

local notation "O" => opposite G

lemma opposite_parts (X : Matrix V V ℚ) :
    O X = M (sandwich G (M X)) + M X - M (endpoints V (ℓ (M X))) := rfl

lemma opposite_dual : dualMap (O) = O := by
  refine dual_unique fun X Y => ?_
  have m (X Y : Matrix V V ℚ) : entryPair (M X) Y = entryPair X (M Y) := by rw [dual_pair,half_dual]
  have s (X Y : Matrix V V ℚ) : entryPair (sandwich G X) Y = entryPair X (sandwich G Y) := by
    rw [dual_pair,sandwich_dual]
  have e : entryPair (M (endpoints V (ℓ (M X)))) Y = entryPair X (M (endpoints V (ℓ (M Y)))) := by
    rw [m,endpoint_loads _ (half_symm Y),← m,entry_comm (M X),endpoint_loads _ (half_symm X),
      dotProduct_comm]
  rw [opposite_parts,opposite_parts,entry_sub,entry_add,entry_sub_right,entry_add_right,e,m,s,m,m]

lemma opposite_half (X : Matrix V V ℚ) : M (O X) = O X := by
  have s : (O X).IsSymm := by
    rw [opposite_parts]
    exact ((half_symm _).add (half_symm _)).sub (half_symm _)
  refine half_fixed s fun i j e => ?_
  rw [opposite_parts,Matrix.sub_apply,Matrix.add_apply,half_off _ e,half_off _ e,half_off _ e]
  norm_num

lemma opposite_apply (X : Matrix V V ℚ) (e : G.Adj i j) :
    O X i j = ∑ a, ∑ b, if circuit G i a b j then M X a b else 0 := by
  let B := M X
  have s : B.IsSymm := half_symm X
  have z {a b : V} (n : ¬ G.Adj a b) : B a b = 0 := half_off X n
  have r (x : V) : ℓ B x = ∑ a ∈ G.neighborFinset x, B a x := by
    rw [loads_apply,← sum_subset (subset_univ (G.neighborFinset x)) fun a _ n => z (by simpa using n)]
    exact sum_congr rfl fun a _ => s.apply a x
  have w : (A * B * A).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,adjMatrix_transpose,s.eq,Matrix.mul_assoc]
  have t (a : V) (m : a ∈ G.neighborFinset i) (b : V) (n : b ∈ G.neighborFinset j) : B a b =
      (if b = i then B a b else 0) + (if a = j then B a b else 0) -
        (if a = j then if b = i then B a b else 0 else 0) +
        if circuit G i a b j then B a b else 0 := by
    have ia : G.Adj i a := by simpa using m
    have jb : G.Adj j b := by simpa using n
    by_cases p : b = i
    · have c : ¬ circuit G i a b j := fun c => c.1 p.symm
      rw [ite_eq_right c,add_zero]
      by_cases l : a = j <;> simp [p,l]
    by_cases l : a = j
    · have c : ¬ circuit G i a b j := fun c => c.2.1 l
      rw [ite_eq_right c,add_zero]
      simp [p,l]
    by_cases k : G.Adj a b
    · have c : circuit G i a b j := ⟨fun f => p f.symm,l,ia,k,jb.symm,e.symm⟩
      rw [ite_eq_left c]
      simp [p,l]
    have c : ¬ circuit G i a b j := fun c => k c.2.2.2.1
    rw [ite_eq_right c]
    simp [p,l,z k]
  have total : (A * B * A) i j = ℓ B i + ℓ B j - B i j +
      ∑ a, ∑ b, if circuit G i a b j then B a b else 0 := by
    have mi : i ∈ G.neighborFinset j := by simpa using e.symm
    have mj : j ∈ G.neighborFinset i := by simpa using e
    rw [neighbor_sandwich,sum_congr rfl fun a m => sum_congr rfl fun b n => t a m b n]
    simp only [sum_add_distrib,sum_sub_distrib]
    have a1 : (∑ a ∈ G.neighborFinset i, ∑ b ∈ G.neighborFinset j, if b = i then B a b else 0) =
        ℓ B i := by
      rw [r]
      exact sum_congr rfl fun a _ => by rw [sum_ite_eq',ite_eq_left mi]
    have a2 : (∑ a ∈ G.neighborFinset i, ∑ b ∈ G.neighborFinset j, if a = j then B a b else 0) =
        ℓ B j := by
      rw [sum_comm,r]
      exact sum_congr rfl fun b _ => by rw [sum_ite_eq',ite_eq_left mj,s.apply b j]
    have a3 : (∑ a ∈ G.neighborFinset i, ∑ b ∈ G.neighborFinset j,
        if a = j then if b = i then B a b else 0 else 0) = B i j := by
      rw [sum_eq_single_of_mem j mj fun a _ n => sum_eq_zero fun b _ => ite_eq_right n]
      simp only [↓reduceIte]
      rw [sum_ite_eq',ite_eq_left mi,s.apply i j]
    have a4 : (∑ a ∈ G.neighborFinset i, ∑ b ∈ G.neighborFinset j,
        if circuit G i a b j then B a b else 0) =
        ∑ a, ∑ b, if circuit G i a b j then B a b else 0 := by
      refine Eq.trans (sum_congr rfl fun a _ => sum_subset (subset_univ _) fun b _ n => ?_)
        (sum_subset (subset_univ _) fun a _ n => ?_)
      · exact ite_eq_right fun c => n (by simpa using c.2.2.2.2.1.symm)
      · exact sum_eq_zero fun b _ => ite_eq_right fun c => n (by simpa using c.2.2.1)
    rw [a1,a2,a3,a4]
  have m2 : M (endpoints V (ℓ B)) i j = ℓ B i + ℓ B j := by
    rw [half_edge _ e]
    change (ℓ B i + ℓ B j + (ℓ B j + ℓ B i)) / 2 = _
    ring
  rw [opposite_parts,Matrix.sub_apply,Matrix.add_apply,half_edge (sandwich G (M X)) e,sandwich_apply,
    w.apply i j]
  change ((A * B * A) i j + (A * B * A) i j) / 2 + B i j - M (endpoints V (ℓ B)) i j = _
  rw [m2,total]
  ring

lemma circuit_total (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    (∑ a, ∑ b, if circuit G x a b y then (1 : ℚ) else 0) = 12 := by
  let c : G.Dart := ⟨(x,y),e⟩
  have t := dart_totals G (fun a b => if circuit G x a b y then (1 : ℚ) else 0)
  have s : (∑ b : G.Dart, if circuit G x b.fst b.snd y then (1 : ℚ) else 0) = 12 := by
    have r (b : G.Dart) : circuit G x b.fst b.snd y ↔ (parallel G).Adj c b := by
      rw [square_iff]
      exact ⟨fun p => p.rev,fun p => p.rev⟩
    simp only [r,sum_boole]
    rw [← _root_.SimpleGraph.neighborFinset_eq_filter,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,parallel_degree h,Nat.cast_ofNat]
  rw [← s,t]
  refine sum_congr rfl fun a _ => ?_
  symm
  exact sum_subset (subset_univ _) fun b _ n => ite_eq_right fun p => n (by simpa using p.2.2.2.1)

lemma opposite_single (e : G.Adj x y) (f : G.Adj i j) :
    O (Matrix.single x y 1) i j =
      ((if circuit G i x y j then 1 else 0) + if circuit G i y x j then 1 else 0) / 2 := by
  have o {a b x y : V} (c : ℚ) (n : ¬ (a = x ∧ b = y)) :
      (if a = x then if b = y then c else 0 else 0) = 0 := by rw [← ite_and,ite_eq_right n]
  have r (a b : V) : (if circuit G i a b j then M (Matrix.single x y 1) a b else 0) =
      (if a = x then if b = y then (if circuit G i x y j then 1/2 else 0) else 0 else 0) +
      if a = y then if b = x then (if circuit G i y x j then 1/2 else 0) else 0 else (0 : ℚ) := by
    by_cases p : a = x ∧ b = y
    · obtain ⟨rfl,rfl⟩ := p
      rw [half_edge _ e,o _ fun k => e.ne k.1]
      simp [e.ne]
    by_cases r : a = y ∧ b = x
    · obtain ⟨rfl,rfl⟩ := r
      rw [half_edge _ e.symm,o _ fun k => e.ne k.2]
      simp [e.ne]
    have n : M (Matrix.single x y (1 : ℚ)) a b = 0 := by
      by_cases g : G.Adj a b
      · rw [half_edge _ g,Matrix.single_apply,Matrix.single_apply,
          ite_eq_right fun k => p ⟨k.1.symm,k.2.symm⟩,ite_eq_right fun k => r ⟨k.2.symm,k.1.symm⟩]
        norm_num
      exact half_off _ g
    rw [n,o _ p,o _ r]
    simp
  rw [opposite_apply _ f]
  simp only [r,sum_add_distrib,← ite_sum_zero,sum_ite_eq',mem_univ,↓reduceIte]
  split_ifs <;> norm_num

lemma opposite_nonneg (e : G.Adj x y) (i j : V) : 0 ≤ O (Matrix.single x y 1) i j := by
  by_cases f : G.Adj i j
  · rw [opposite_single e f]
    split_ifs <;> norm_num
  rw [← opposite_half,half_off _ f]

lemma opposite_mass (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    (∑ i, ∑ j, O (Matrix.single x y 1) i j) = 12 := by
  have c {x y : V} (e : G.Adj x y) : (∑ i, ∑ j, if circuit G i x y j then (1 : ℚ) else 0) = 12 := by
    rw [← circuit_total h e]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => if_congr
      ⟨fun p => p.rev.rot.rot.rot,fun p => p.rot.rev⟩ rfl rfl
  have t (i j : V) : O (Matrix.single x y 1) i j =
      ((if circuit G i x y j then 1 else 0) + if circuit G i y x j then 1 else 0) / 2 := by
    by_cases f : G.Adj i j
    · exact opposite_single e f
    rw [← opposite_half,half_off _ f,ite_eq_right fun p => f p.2.2.2.2.2.symm,
      ite_eq_right fun p => f p.2.2.2.2.2.symm]
    norm_num
  simp only [t,← sum_div,sum_add_distrib,c e,c e.symm]
  norm_num

lemma opposite_square (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) (i j : V) :
    O (Matrix.single x y 1) i j * O (Matrix.single x y 1) i j ≤ O (Matrix.single x y 1) i j / 2 := by
  by_cases f : G.Adj i j
  · rw [opposite_single e f]
    have n : ¬ (circuit G i x y j ∧ circuit G i y x j) := by
      rintro ⟨p,r⟩
      obtain ⟨k,a,b⟩ := Diagonal.triangle h e
      have s := Diagonal.unique h e p.2.2.1.symm r.2.2.1.symm a b
      have t := Diagonal.unique h e r.2.2.2.2.1 p.2.2.2.2.1 a b
      exact f.ne (s.trans t.symm)
    by_cases p : circuit G i x y j
    · rw [ite_eq_left p,ite_eq_right fun r => n ⟨p,r⟩]; norm_num
    rw [ite_eq_right p]
    split_ifs <;> norm_num
  rw [← opposite_half,half_off _ f]
  norm_num

lemma single_off (e : ¬ G.Adj x y) : O (Matrix.single x y 1) = 0 := by
  have t : M (Matrix.single x y (1 : ℚ)) = 0 := by
    ext a b
    by_cases g : G.Adj a b
    · rw [half_edge _ g,Matrix.single_apply,Matrix.single_apply,ite_eq_right,ite_eq_right]
      · simp
      · rintro ⟨rfl,rfl⟩; exact e g.symm
      · rintro ⟨rfl,rfl⟩; exact e g
    rw [half_off _ g,Matrix.zero_apply]
  rw [opposite_parts,t]
  simp

theorem opposite_norm (h : G.IsSRGWith 99 14 1 2) : entryNorm (Q ∘ₗ O) ≤ 5544 := by
  have t (x y : V) : entryPair ((Q ∘ₗ O) (Matrix.single x y 1)) ((Q ∘ₗ O) (Matrix.single x y 1)) ≤
      if G.Adj x y then 4 else 0 := by
    by_cases e : G.Adj x y
    · let Y := O (Matrix.single x y 1)
      have a : entryPair (Q Y) (Q Y) = entryPair (Q Y) Y := by
        rw [entry_comm (Q Y) Y,entry_comm (Q Y) (Q Y),dual_pair,trim_dual,
          ← LinearMap.comp_apply,trim_twice h,entry_comm]
      have m : M Y = Y := opposite_half _
      have r (i j : V) : Q Y i j * Y i j ≤ (1/3) * Y i j := by
        by_cases f : G.Adj i j
        · obtain ⟨k,g,l⟩ := Diagonal.triangle h f
          rw [trim_apply h Y f g l,m]
          nlinarith only [opposite_square h e i j,mul_nonneg (opposite_nonneg e i j)
            (opposite_nonneg e j k),mul_nonneg (opposite_nonneg e i j) (opposite_nonneg e i k)]
        rw [trim_off _ f,zero_mul]
        exact mul_nonneg (by norm_num) (opposite_nonneg e i j)
      rw [ite_eq_left e]
      change entryPair (Q Y) (Q Y) ≤ 4
      rw [a]
      refine (sum_le_sum fun i _ => sum_le_sum fun j _ => r i j).trans ?_
      simp only [← mul_sum]
      rw [opposite_mass h e]
      norm_num
    rw [ite_eq_right e,LinearMap.comp_apply,single_off e,map_zero]
    simp [entryPair]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => t x y).trans ?_
  have s (x : V) : (∑ y, if G.Adj x y then (4 : ℚ) else 0) = 56 := by
    rw [← sum_filter,← _root_.SimpleGraph.neighborFinset_eq_filter,sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,nsmul_eq_mul]
    norm_num
  rw [sum_congr rfl fun x _ => s x,sum_const,card_univ,h.card,nsmul_eq_mul]
  norm_num

omit [Fintype V] in
lemma star_entry (i j : V) : q i j = (if i = j then 5/22 else 0) + A i j / 66 +
    (3/11 * (-2/77) + 1/6 * (1/63)) := by
  simp only [starInverse,projE,projF,onesMatrix,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.of_apply,Matrix.one_apply,smul_eq_mul]
  split_ifs <;> ring

lemma star_far (h : G.IsSRGWith 99 14 1 2) (w : circuit G a x y b)
    (e : G.Adj x z) (f : G.Adj y z) (g : G.Adj a k) (l : G.Adj b k) :
    (q a x + q a y - 2 * q a z) + (q b x + q b y - 2 * q b z) -
      2 * (q k x + q k y - 2 * q k z) ≤ 1/11 := by
  have ax := w.2.2.1
  have xy := w.2.2.2.1
  have yb := w.2.2.2.2.1
  have ba := w.2.2.2.2.2
  have n1 : ¬ G.Adj a y := w.missing h
  have n2 : ¬ G.Adj x b := w.rot.missing h
  have az : ¬ G.Adj a z := fun s => w.1 (Diagonal.unique h e ax.symm s.symm xy f.symm)
  have bz : ¬ G.Adj b z := fun s => w.2.1 (Diagonal.unique h f xy.symm e.symm yb s.symm)
  have kx : ¬ G.Adj k x := fun s => w.2.1 (Diagonal.unique h g ax s ba.symm l.symm)
  have ky : ¬ G.Adj k y := fun s => w.1 (Diagonal.unique h l ba g.symm yb.symm s)
  have d1 : a ≠ z := fun s => n1 (s ▸ f.symm)
  have d2 : b ≠ z := fun s => n2 (s ▸ e)
  have d3 : k ≠ x := fun s => n2 (s ▸ l.symm)
  have d4 : k ≠ y := fun s => n1 (s ▸ g)
  have d5 : k ≠ z := fun s => az (s ▸ g)
  have o : A k z ≤ 1 := by rw [_root_.SimpleGraph.adjMatrix_apply]; split <;> norm_num
  simp only [star_entry,ite_eq_right ax.ne,ite_eq_right w.1,ite_eq_right d1,
    ite_eq_right w.2.1.symm,ite_eq_right yb.ne.symm,ite_eq_right d2,ite_eq_right d3,ite_eq_right d4,
    ite_eq_right d5,show A a x = 1 by simp [ax],show A a y = 0 by simp [n1],
    show A a z = 0 by simp [az],show A b x = 0 by have m : ¬ G.Adj b x := fun s => n2 s.symm; simp [m],
    show A b y = 1 by simp [yb.symm],show A b z = 0 by simp [bz],show A k x = 0 by simp [kx],
    show A k y = 0 by simp [ky]]
  linarith only [o]

lemma star_opposite (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    starPart G (O (Matrix.single x y 1)) x y ≤ 2/33 := by
  obtain ⟨z,f,g⟩ := Diagonal.triangle h e
  let Y := O (Matrix.single x y 1)
  let w : V → ℚ := fun i => q i x + q i y - 2 * q i z
  have s : (q *ᵥ ℓ (Q Y)) x + (q *ᵥ ℓ (Q Y)) y - 2 * (q *ᵥ ℓ (Q Y)) z = w ⬝ᵥ ℓ (Q Y) := by
    have t (i j : V) : q i j = q j i := congrFun (congrFun (star_transpose (G := G)) j) i
    simp only [mulVec,dotProduct,w,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,mul_sum,mul_assoc]
    congr 1
    · congr 1 <;> exact sum_congr rfl fun i _ => by rw [t]
    exact sum_congr rfl fun i _ => by rw [t z i]
  have r : 2 * (w ⬝ᵥ ℓ (Q Y)) = ∑ i, ∑ j, Q (endpoints V w) i j * Y i j := by
    rw [← endpoint_loads _ (trim_symm Y),← trim_dual,← dual_pair,trim_dual]
    rfl
  have p (i j : V) : Q (endpoints V w) i j * Y i j ≤ (1/33) * Y i j := by
    by_cases c : G.Adj i j
    · obtain ⟨k,a,b⟩ := Diagonal.triangle h c
      have b1 (p : circuit G i x y j) : w i + w j - 2 * w k ≤ 1/11 := star_far h p f g a b
      have b2 (p : circuit G i y x j) : w i + w j - 2 * w k ≤ 1/11 := by
        have m := star_far h p g f a b
        simp only [w]
        linarith only [m]
      have n := opposite_nonneg e i j
      have l := opposite_single e c
      rw [trim_endpoints h w c a b]
      by_cases p1 : circuit G i x y j
      · exact mul_le_mul_of_nonneg_right (by linarith only [b1 p1]) n
      by_cases p2 : circuit G i y x j
      · exact mul_le_mul_of_nonneg_right (by linarith only [b2 p2]) n
      have v : Y i j = 0 := by
        change O (Matrix.single x y 1) i j = 0
        rw [l,ite_eq_right p1,ite_eq_right p2]; norm_num
      rw [v,mul_zero,mul_zero]
    rw [trim_off _ c,zero_mul]
    exact mul_nonneg (by norm_num) (opposite_nonneg e i j)
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => p i j
  simp only [← mul_sum] at t
  rw [opposite_mass h e,← r] at t
  rw [star_part_apply,trim_endpoints h _ e f g,s]
  linarith only [t]

theorem thin_opposite (h : G.IsSRGWith 99 14 1 2) : -84 ≤ tr (Θ ∘ₗ O) := by
  have t (x y : V) : (if G.Adj x y then -2/33 else 0) ≤
      (Θ ∘ₗ O) (Matrix.single x y 1) x y := by
    by_cases e : G.Adj x y
    · obtain ⟨z,f,g⟩ := Diagonal.triangle h e
      have a : Q (O (Matrix.single x y 1)) x y = 0 := by
        rw [trim_apply h _ e f g,opposite_half,opposite_single e e,opposite_single e g,
          opposite_single e f]
        have c1 : ¬ circuit G x x y y := fun p => G.loopless.irrefl x p.2.2.1
        have c2 : ¬ circuit G x y x y := fun p => p.1 rfl
        have c3 : ¬ circuit G y x y z := fun p => p.1 rfl
        have c4 : ¬ circuit G y y x z := fun p => G.loopless.irrefl y p.2.2.1
        have c5 : ¬ circuit G x x y z := fun p => G.loopless.irrefl x p.2.2.1
        have c6 : ¬ circuit G x y x z := fun p => p.1 rfl
        simp [c1,c2,c3,c4,c5,c6]
      rw [ite_eq_left e,LinearMap.comp_apply,thinProjection,LinearMap.sub_apply,Matrix.sub_apply,a]
      linarith only [star_opposite h e]
    rw [ite_eq_right e,LinearMap.comp_apply,single_off e,map_zero,Matrix.zero_apply]
  rw [trace_entries]
  refine le_trans ?_ (sum_le_sum fun x _ => sum_le_sum fun y _ => t x y)
  have s (x : V) : (∑ y, if G.Adj x y then (-2/33 : ℚ) else 0) = -28/33 := by
    rw [← sum_filter,← _root_.SimpleGraph.neighborFinset_eq_filter,sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,nsmul_eq_mul]
    norm_num
  rw [sum_congr rfl fun x _ => s x,sum_const,card_univ,h.card,nsmul_eq_mul]
  norm_num

end Conway99.Correspondence
