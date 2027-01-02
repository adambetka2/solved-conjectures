module

public import Conway99.CubeCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b c k r g : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "M" => edgeHalf G
local notation "Q" => trim G
local notation "O" => opposite G
local notation "ℓ" => loads V
local notation "N" => _root_.SimpleGraph.neighborFinset G

def hubPair (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j a b : V) : ℚ :=
  ∑ c, G.adjMatrix ℚ a b * G.adjMatrix ℚ a c * G.adjMatrix ℚ b c *
    (if circuit G b i j c then 1 else 0)

def hubCount (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j a : V) : ℚ :=
  ∑ b, hubPair G i j a b

lemma hub_swap (i j a : V) : hubCount G j i a = hubCount G i j a := by
  unfold hubCount hubPair
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  have e : circuit G c j i b ↔ circuit G b i j c :=
    ⟨fun w => ⟨w.2.1.symm,w.1.symm,w.2.2.2.2.1.symm,w.2.2.2.1.symm,w.2.2.1.symm,w.2.2.2.2.2.symm⟩,
      fun w => ⟨w.2.1.symm,w.1.symm,w.2.2.2.2.1.symm,w.2.2.2.1.symm,w.2.2.1.symm,w.2.2.2.2.2.symm⟩⟩
  rw [if_congr e rfl rfl,adj_flip_rat c b]
  ring

lemma pair_zero (n : ∀ c, G.Adj a b → G.Adj a c → G.Adj b c → ¬ circuit G b i j c) :
    hubPair G i j a b = 0 := by
  refine sum_eq_zero fun c _ => ?_
  by_cases ab : G.Adj a b
  · by_cases ac : G.Adj a c
    · by_cases bc : G.Adj b c
      · rw [ite_eq_right (n c ab ac bc),mul_zero]
      · simp [bc]
    · simp [ac]
  · simp [ab]

lemma pair_third (h : G.IsSRGWith 99 14 1 2) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) :
    hubPair G i j a b = if circuit G b i j c then 1 else 0 := by
  rw [hubPair,sum_eq_single c]
  · simp [ab,ac,bc]
  · intro k _ n
    by_cases ak : G.Adj a k
    · have e : ¬ G.Adj b k := fun bk => n (Diagonal.unique h ab ak bk ac bc)
      simp [e]
    · simp [ak]
  · simp

lemma pair_integer (h : G.IsSRGWith 99 14 1 2) (i j a b : V) :
    hubPair G i j a b = 0 ∨ hubPair G i j a b = 1 := by
  by_cases ab : G.Adj a b
  · obtain ⟨c,ac,bc⟩ := Diagonal.triangle h ab
    rw [pair_third h ab ac bc]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl (pair_zero fun _ e => (ab e).elim)

lemma pair_share (h : G.IsSRGWith 99 14 1 2) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (a b : V) : hubPair G x y a b + hubPair G x z a b ≤ A a b * A b x := by
  by_cases ab : G.Adj a b
  · obtain ⟨c,ac,bc⟩ := Diagonal.triangle h ab
    rw [pair_third h ab ac bc,pair_third h ab ac bc]
    by_cases bx : G.Adj b x
    · rw [show A a b = 1 by simp [ab],show A b x = 1 by simp [bx]]
      by_cases w : circuit G b x y c
      · have n : ¬ circuit G b x z c := fun q =>
          w.2.1 (Diagonal.unique h yz xy.symm xz.symm w.2.2.2.2.1 q.2.2.2.2.1)
        rw [ite_eq_left w,ite_eq_right n]; norm_num
      · rw [ite_eq_right w]
        split <;> norm_num
    · rw [ite_eq_right fun w => bx w.2.2.1,ite_eq_right fun w => bx w.2.2.1]
      simp [bx]
  · rw [pair_zero fun _ e => (ab e).elim,pair_zero fun _ e => (ab e).elim]
    simp [ab]

lemma hub_share (h : G.IsSRGWith 99 14 1 2) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (ax : a ≠ x) (n : ¬ G.Adj a x) : hubCount G x y a + hubCount G x z a ≤ 2 := by
  have t := sum_le_sum (s := univ) fun b _ => pair_share h xy xz yz a b
  have s := congrFun (congrFun (adjMatrix_sq_rat h) a) x
  rw [Matrix.mul_apply] at s
  rw [s] at t
  rw [hubCount,hubCount,← sum_add_distrib]
  refine t.trans ?_
  simp [ax,n,onesMatrix]

lemma hub_near (h : G.IsSRGWith 99 14 1 2) (ax : G.Adj a x) (y : V) : hubCount G x y a = 0 := by
  refine sum_eq_zero fun b _ => pair_zero fun c ab ac bc w => ?_
  exact w.2.1 (Diagonal.unique h ab ax w.2.2.1 ac bc)

lemma hub_corner (h : G.IsSRGWith 99 14 1 2) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    hubCount G x y x = 0 ∧ hubCount G y z x = 0 := by
  refine ⟨sum_eq_zero fun b _ => pair_zero fun c ab ac bc w => ?_,
    sum_eq_zero fun b _ => pair_zero fun c ab ac bc w => ?_⟩
  · have cz : c = z := Diagonal.unique h xy ac w.2.2.2.2.1 xz yz
    exact w.1 (Diagonal.unique h xz ab (cz ▸ bc.symm) xy yz.symm)
  · exact w.1 (Diagonal.unique h xy ab w.2.2.1.symm xz yz)

lemma hub_single (h : G.IsSRGWith 99 14 1 2) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (ax : G.Adj a x) (ay : a ≠ y) (n : ¬ G.Adj a y) : hubCount G y z a ≤ 1 := by
  have t (b : V) : hubPair G y z a b ≤ A a b * A b y - if b = x then 1 else 0 := by
    by_cases e : b = x
    · subst b
      rw [pair_zero fun c ab ac bc w => ?_]
      · simp [ax,xy]
      · exact w.2.1 (Diagonal.unique h xz xy yz.symm bc w.2.2.2.2.1)
    · have p := pair_share h yz xy.symm xz.symm a b
      have q : 0 ≤ hubPair G y x a b := (pair_integer h y x a b).elim (fun e => e.ge) fun e => by
        rw [e]; norm_num
      rw [ite_eq_right e]
      linarith only [p,q]
  have s := congrFun (congrFun (adjMatrix_sq_rat h) a) y
  rw [Matrix.mul_apply] at s
  have u := sum_le_sum (s := univ) fun b _ => t b
  rw [sum_sub_distrib,s,sum_ite_eq'] at u
  refine u.trans ?_
  simp [ay,n,onesMatrix]
  norm_num

lemma hub_integer (h : G.IsSRGWith 99 14 1 2) (i j a : V) : ∃ n : ℕ, hubCount G i j a = n := by
  classical
  refine ⟨#{b | hubPair G i j a b = 1},?_⟩
  rw [hubCount,← sum_boole]
  refine sum_congr rfl fun b _ => ?_
  rcases pair_integer h i j a b with e|e <;> simp [e]

end Conway99.Correspondence
