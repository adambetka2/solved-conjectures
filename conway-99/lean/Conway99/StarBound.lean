module

public import Conway99.LayerRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b k : V} {X Y W K : Matrix V V ℚ} {f g : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "B" => potential G
local notation "E" => projE G
local notation "F" => projF G
local notation "M" => edgeHalf G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "S" => starEdge G
local notation "ℓ" => loads V
local notation "e'" => endpoints V
local notation "N" => _root_.SimpleGraph.neighborFinset G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def tripleWalk (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y i : V) : ℚ :=
  ∑ j, ∑ k, G.adjMatrix ℚ i j * G.adjMatrix ℚ i k * G.adjMatrix ℚ j k *
    (G.adjMatrix ℚ j x * G.adjMatrix ℚ k y)

lemma triple_swap (x y i : V) : tripleWalk G y x i = tripleWalk G x y i := by
  rw [tripleWalk,sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [adj_flip_rat k j]; ring

lemma triple_integer (x y i : V) : ∃ n : ℤ, tripleWalk G x y i = n := by
  refine ⟨∑ j, ∑ k, (if G.Adj i j then 1 else 0) * (if G.Adj i k then 1 else 0) *
    (if G.Adj j k then 1 else 0) * ((if G.Adj j x then 1 else 0) * (if G.Adj k y then 1 else 0)),?_⟩
  push_cast
  simp only [tripleWalk,_root_.SimpleGraph.adjMatrix_apply]

lemma triple_corner (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    tripleWalk G x y x = 2 := by
  have s (k : V) : (∑ j, A x j * A x k * A j k * (A j x * A k y)) = A x k * A k y := by
    by_cases e : G.Adj x k
    · have t := common_sum h e
      have r : (∑ j, A x j * A x k * A j k * (A j x * A k y)) =
          (A x k * A k y) * ∑ j ∈ N x, A k j := by
        rw [mul_sum,← sum_subset (subset_univ (N x)) fun j _ n => by
          rw [show A x j = 0 by simpa using n]; ring]
        refine sum_congr rfl fun j m => ?_
        have q : A x j = 1 := by simpa using m
        rw [adj_flip_rat j x,q,adj_flip_rat j k]
        ring
      rw [r,t,mul_one]
    · simp [e]
  have t := congrFun (congrFun (adjMatrix_sq_rat h) x) y
  rw [Matrix.mul_apply] at t
  rw [tripleWalk,sum_comm]
  simp only [s]
  rw [t]
  simp [w.1,w.missing h,onesMatrix]

lemma triple_away (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    tripleWalk G u v x = 0 := by
  refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  rcases adj_cases (G := G) x j with ⟨_,c⟩|⟨xj,_⟩
  · rw [c]; ring
  rcases adj_cases (G := G) x k with ⟨_,c⟩|⟨xk,_⟩
  · rw [c]; ring
  rcases adj_cases (G := G) j k with ⟨_,c⟩|⟨jk,_⟩
  · rw [c]; ring
  rcases adj_cases (G := G) j u with ⟨_,c⟩|⟨ju,_⟩
  · rw [c]; ring
  rcases adj_cases (G := G) k v with ⟨_,c⟩|⟨kv,_⟩
  · rw [c]; ring
  have ku : k = u := Diagonal.unique h xj xk jk w.2.2.1 ju
  exact (w.rot.missing h (ku ▸ kv)).elim

lemma trim_corner (h : G.IsSRGWith 99 14 1 2) (s : Y.IsSymm) (i : V) :
    ℓ (Q Y) i = ((Y * A) i i - ∑ j, ∑ k, A i j * A i k * A j k * Y j k) / 3 := by
  have m {i j : V} (e : G.Adj i j) : M Y i j = Y i j := by
    rw [half_edge _ e,s.apply i j]; ring
  have t (j : V) : Q Y i j = A i j * Y i j - (A i j * Y i j +
      ∑ k, A i j * A i k * A j k * (Y j k + Y i k)) / 3 := by
    by_cases e : G.Adj i j
    · obtain ⟨z,a,b⟩ := Diagonal.triangle h e
      have r : (∑ k, A i j * A i k * A j k * (Y j k + Y i k)) = Y j z + Y i z := by
        rw [← apex_sum h e a b fun k => Y j k + Y i k]
        exact sum_congr rfl fun k _ => by
          rw [show A i j = 1 by simp [e],adj_flip_rat i k,adj_flip_rat j k]; ring
      rw [trim_apply h _ e a b,m e,m a,m b,r,show A i j = 1 by simp [e]]
      ring
    · rw [trim_off _ e]
      simp [e]
  have one (k : V) : (∑ j, A i j * A i k * A j k * Y i k) = A i k * Y i k := by
    by_cases e : G.Adj i k
    · have c := common_sum h e
      have r : (∑ j, A i j * A i k * A j k * Y i k) = (A i k * Y i k) * ∑ j ∈ N i, A k j := by
        rw [mul_sum,← sum_subset (subset_univ (N i)) fun j _ n => by
          rw [show A i j = 0 by simpa using n]; ring]
        refine sum_congr rfl fun j q => ?_
        rw [show A i j = 1 by simpa using q,adj_flip_rat j k]
        ring
      rw [r,c,mul_one]
    · simp [e]
  have d : (Y * A) i i = ∑ j, A i j * Y i j := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [adj_flip_rat j i]; ring
  have o : (∑ j, ∑ k, A i j * A i k * A j k * (Y j k + Y i k)) =
      (∑ j, ∑ k, A i j * A i k * A j k * Y j k) + ∑ j, A i j * Y i j := by
    simp only [mul_add,sum_add_distrib]
    rw [sum_comm (f := fun j k => A i j * A i k * A j k * Y i k)]
    simp only [one]
  rw [loads_apply]
  simp only [t,sum_sub_distrib,← sum_div,sum_add_distrib,o,d]
  ring

local notation "d" => impulse x y u v

lemma impulse_mark (i : V) : ℓ d i = (if i = x then 1 else 0) + (if i = y then 1 else 0) -
    (if i = u then 1 else 0) - (if i = v then 1 else 0) := by
  rw [impulse_load]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.single_apply]

lemma impulse_near (i : V) : (A *ᵥ ℓ d) i = A i x + A i y - A i u - A i v := by
  rw [mulVec,dotProduct]
  simp only [impulse_mark,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,↓reduceIte]

lemma triple_impulse (i : V) :
    (∑ j, ∑ k, A i j * A i k * A j k * (A * d * A) j k) =
      2 * (tripleWalk G x y i - tripleWalk G u v i) := by
  have a := triple_swap (G := G) x y i
  have b := triple_swap (G := G) u v i
  have c : (∑ j, ∑ k, A i j * A i k * A j k * (A * d * A) j k) =
      tripleWalk G x y i + tripleWalk G y x i - tripleWalk G u v i - tripleWalk G v u i := by
    simp only [tripleWalk,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [sandwich_impulse,adj_flip_rat y k,adj_flip_rat x k,adj_flip_rat v k,adj_flip_rat u k]
    ring
  linarith only [a,b,c]

lemma sandwich_symm : (A * d * A).IsSymm := by
  rw [Matrix.IsSymm,transpose_mul,transpose_mul,adjMatrix_transpose,(impulse_symm _ _ _ _).eq,
    Matrix.mul_assoc]

lemma sandwich_turn (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (i : V) :
    (A * d * A * A) i i = 2 * (A *ᵥ ℓ d) i + 2 * ℓ d i := by
  have dz : (A * d) i i = 0 := by
    rw [symm_adj (impulse_symm _ _ _ _),impulse_mul]
    have zero {a b : V} (e : ¬ G.Adj a b) : (if i = a then A b i else 0) = 0 := by
      split
      · next g => rw [g,adj_flip_rat]; simp [e]
      · rfl
    rw [zero (w.missing h),zero fun g => w.missing h g.symm,zero (w.rot.missing h),
      zero fun g => w.rot.missing h g.symm]
    ring
  have m : (A * d * A) i i = -2 * ℓ d i := by
    rw [sandwich_impulse,impulse_mark]
    have ⟨xy,uv,xu,uy,yv,vx⟩ := w
    have p : A i x * A i y = (if i = u then 1 else 0) + if i = v then 1 else 0 := by
      by_cases o : G.Adj i x ∧ G.Adj i y
      · have c : i ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨o.1.symm,o.2.symm⟩
        rw [w.parents h,mem_insert,mem_singleton] at c
        rcases c with rfl|rfl
        · simp [o.1,o.2,uv]
        · simp [o.1,o.2,uv.symm]
      · have a : i ≠ u := fun g => o ⟨g ▸ xu.symm,g ▸ uy⟩
        have b : i ≠ v := fun g => o ⟨g ▸ vx,g ▸ yv.symm⟩
        rcases not_and_or.mp o with g|g <;> simp [g,a,b]
    have q : A i u * A i v = (if i = x then 1 else 0) + if i = y then 1 else 0 := by
      by_cases o : G.Adj i u ∧ G.Adj i v
      · have c : i ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨o.1.symm,o.2.symm⟩
        rw [w.rot.parents h,mem_insert,mem_singleton] at c
        rcases c with rfl|rfl
        · simp [o.1,o.2,xy.symm]
        · simp [o.1,o.2,xy]
      · have a : i ≠ x := fun g => o ⟨g ▸ xu,g ▸ vx.symm⟩
        have b : i ≠ y := fun g => o ⟨g ▸ uy.symm,g ▸ yv⟩
        rcases not_and_or.mp o with g|g <;> simp [g,a,b]
    rw [adj_flip_rat x i,adj_flip_rat y i,adj_flip_rat u i,adj_flip_rat v i]
    linear_combination 2 * p - 2 * q
  have o : (A * d * onesMatrix V) i i = (A *ᵥ ℓ d) i := by
    rw [loads_ones,loads_mul]
  rw [Matrix.mul_assoc (A * d),adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.smul_apply,dz,m,o]
  simp only [smul_eq_mul]
  ring

def markDefect (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u y v i : V) : ℚ :=
  tripleWalk G x y i - tripleWalk G u v i - 2 * loads V (impulse x y u v) i

lemma trim_marks (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (i : V) :
    ℓ (Q (A * d * A)) i = 2/3 * ((A *ᵥ ℓ d) i - ℓ d i - markDefect G x u y v i) := by
  rw [trim_corner h sandwich_symm,sandwich_turn h w,triple_impulse,markDefect]
  ring

lemma defect_bound (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (i : V) :
    markDefect G x u y v i * ℓ d i = 0 ∧
      0 ≤ markDefect G x u y v i ^ 2 + (A *ᵥ ℓ d) i * markDefect G x u y v i := by
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have zero : (i = x ∨ i = y ∨ i = u ∨ i = v) → markDefect G x u y v i = 0 := by
    rw [markDefect,impulse_mark]
    rintro (g|g|g|g) <;> rw [g]
    · rw [triple_corner h w,triple_away h w]
      simp [xy,xu.ne,vx.ne.symm]
    · rw [← triple_swap x y,triple_corner h w.rot.rot,← triple_swap u v,triple_away h w.rot.rot]
      simp [xy.symm,uy.ne.symm,yv.ne]
    · rw [triple_corner h w.rot,← triple_swap x y,triple_away h w.rot]
      simp [uv,xu.ne.symm,uy.ne]
    · rw [← triple_swap u v,triple_corner h w.rot.rot.rot,triple_away h w.rot.rot.rot]
      simp [uv.symm,vx.ne,yv.ne.symm]
  by_cases c : i = x ∨ i = y ∨ i = u ∨ i = v
  · rw [zero c]; norm_num
  simp only [not_or] at c
  obtain ⟨c1,c2,c3,c4⟩ := c
  have t : ℓ d i = 0 := by
    rw [impulse_mark,ite_eq_right c1,ite_eq_right c2,ite_eq_right c3,ite_eq_right c4]; ring
  refine ⟨by rw [t,mul_zero],?_⟩
  obtain ⟨n,p⟩ := triple_integer (G := G) x y i
  obtain ⟨m,q⟩ := triple_integer (G := G) u v i
  have e : markDefect G x u y v i = ((n-m : ℤ) : ℚ) := by
    rw [markDefect,t,p,q]; push_cast; ring
  have r1 : A i x + A i y ≤ 1 := by
    rcases adj_cases (G := G) i x with ⟨a,a'⟩|⟨a,a'⟩ <;>
      rcases adj_cases (G := G) i y with ⟨b,b'⟩|⟨b,b'⟩ <;> rw [a',b'] <;> norm_num
    have o : i ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨a.symm,b.symm⟩
    rw [w.parents h,mem_insert,mem_singleton] at o
    exact o.elim c3 c4
  have r2 : A i u + A i v ≤ 1 := by
    rcases adj_cases (G := G) i u with ⟨a,a'⟩|⟨a,a'⟩ <;>
      rcases adj_cases (G := G) i v with ⟨b,b'⟩|⟨b,b'⟩ <;> rw [a',b'] <;> norm_num
    have o : i ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨a.symm,b.symm⟩
    rw [w.rot.parents h,mem_insert,mem_singleton] at o
    exact o.elim c2 c1
  have s1 : 0 ≤ A i x + A i y := add_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _)
  have s2 : 0 ≤ A i u + A i v := add_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _)
  rw [e,impulse_near]
  rcases lt_trichotomy (n-m) 0 with o|o|o
  · have l : ((n-m : ℤ) : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt o
    nlinarith only [l,r1,r2,s1,s2]
  · rw [o]; norm_num
  · have l : (1 : ℚ) ≤ ((n-m : ℤ) : ℚ) := by exact_mod_cast o
    nlinarith only [l,r1,r2,s1,s2]

lemma mark_values (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    ℓ d ⬝ᵥ ℓ d = 4 ∧ (A *ᵥ ℓ d) ⬝ᵥ ℓ d = -8 ∧ (∑ i, ℓ d i) = 0 ∧
      (A *ᵥ ℓ d) ⬝ᵥ (A *ᵥ ℓ d) = 56 := by
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have pick (f : V → ℚ) : f ⬝ᵥ ℓ d = f x + f y - f u - f v := by
    rw [dotProduct]
    simp only [impulse_mark,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_ite,mul_one,
      mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  have total : (∑ i, ℓ d i) = 0 := by
    have t := pick (1 : V → ℚ)
    rw [one_dotProduct] at t
    rw [t]; norm_num
  have a : (A *ᵥ ℓ d) ⬝ᵥ ℓ d = -8 := by
    rw [pick]
    simp only [impulse_near]
    have n1 : ¬ G.Adj y x := fun g => w.missing h g.symm
    have n2 : ¬ G.Adj v u := fun g => w.rot.missing h g.symm
    simp [w.missing h,n1,w.rot.missing h,n2,xu,xu.symm,uy,uy.symm,yv,yv.symm,vx,vx.symm]
    norm_num
  have b : ℓ d ⬝ᵥ ℓ d = 4 := by
    rw [pick]
    simp only [impulse_mark]
    simp [xy,xy.symm,uv,uv.symm,xu.ne,xu.ne.symm,uy.ne,uy.ne.symm,yv.ne,yv.ne.symm,vx.ne,vx.ne.symm]
    norm_num
  refine ⟨b,a,total,?_⟩
  have o : onesMatrix V *ᵥ ℓ d = 0 := by
    funext i
    rw [mulVec,dotProduct]
    simpa [onesMatrix] using total
  have s : A *ᵥ (A *ᵥ ℓ d) = (12 : ℚ) • ℓ d - A *ᵥ ℓ d := by
    rw [mulVec_mulVec,adjMatrix_sq_rat h,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,o]
    module
  have t : (A *ᵥ ℓ d) ⬝ᵥ (A *ᵥ ℓ d) = (A *ᵥ (A *ᵥ ℓ d)) ⬝ᵥ ℓ d := by
    rw [dotProduct_mulVec,← mulVec_transpose,adjMatrix_transpose]
  rw [t,s,sub_dotProduct,smul_dotProduct,a,b,smul_eq_mul]
  norm_num

lemma star_value (h : G.IsSRGWith 99 14 1 2) (Y : Matrix V V ℚ) :
    entryPair (starPart G Y) (starPart G Y) =
      2 * ((starInverse G *ᵥ ℓ (Q Y)) ⬝ᵥ ℓ (Q Y)) := by
  have m (X Y : Matrix V V ℚ) : entryPair (starPart G X) Y = entryPair X (starPart G Y) := by
    rw [dual_pair,star_dual]
  have s : starPart G Y = S (starInverse G *ᵥ ℓ (Q Y)) := star_part_apply Y
  rw [m]
  conv_lhs => rw [s,starPart_edge h,entry_comm]
  have r := star_ray (G := G) (starInverse G *ᵥ ℓ (Q Y)) Y
  linarith only [r]

lemma inverse_value (z : (∑ i, f i) = 0) :
    (starInverse G *ᵥ f) ⬝ᵥ f = 5/22 * (f ⬝ᵥ f) + ((A *ᵥ f) ⬝ᵥ f) / 66 := by
  have t (i : V) : (starInverse G *ᵥ f) i = 5/22 * f i + (A *ᵥ f) i / 66 := by
    simp only [mulVec,dotProduct,star_entry,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,
      mem_univ,↓reduceIte,← mul_sum,z,mul_zero,add_zero,sum_div]
    exact congrArg _ (sum_congr rfl fun j _ => by ring)
  simp only [dotProduct,t,add_mul,sum_add_distrib,mul_sum,sum_div]
  congr 1 <;> exact sum_congr rfl fun i _ => by ring

lemma positive_lower (h : G.IsSRGWith 99 14 1 2) (z : (∑ i, f i) = 0) :
    0 ≤ (A *ᵥ f) ⬝ᵥ f + 4 * (f ⬝ᵥ f) := by
  have o : onesMatrix V *ᵥ f = 0 := by
    funext i
    rw [mulVec,dotProduct]
    simpa [onesMatrix] using z
  have e : E *ᵥ f = (1/7 : ℚ) • (A *ᵥ f + (4 : ℚ) • f) := by
    rw [projE,smul_mulVec,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,o]
    module
  have s : (E *ᵥ f) ⬝ᵥ (E *ᵥ f) = (E *ᵥ f) ⬝ᵥ f := by
    rw [dotProduct_mulVec,← mulVec_transpose,projE_transpose,mulVec_mulVec,projE_mul_self h]
  have p := dotProduct_self_nonneg (E *ᵥ f)
  rw [s,e,smul_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at p
  linarith only [p]

theorem star_square_lower (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    76/99 * ((A *ᵥ ℓ d) ⬝ᵥ ℓ (Q (A * d * A))) - 232/11 ≤
      entryPair (starPart G (A * d * A)) (starPart G (A * d * A)) := by
  let t := ℓ d
  let a := A *ᵥ t
  let m := markDefect G x u y v
  let q := ℓ (Q (A * d * A))
  obtain ⟨tt,at',tz,aa⟩ := mark_values h w
  have e : q = (2/3 : ℚ) • (a - t - m) := funext fun i => trim_marks h w i
  have qz : (∑ i, q i) = 0 := trim_total h _
  have mt : m ⬝ᵥ t = 0 := sum_eq_zero fun i _ => (defect_bound h w i).1
  have mm : 0 ≤ m ⬝ᵥ m + a ⬝ᵥ m := by
    rw [dotProduct,dotProduct,← sum_add_distrib]
    exact sum_nonneg fun i _ => by linarith only [(defect_bound h w i).2]
  have qq : q ⬝ᵥ q = 4/9 * (76 + m ⬝ᵥ m - 2 * (a ⬝ᵥ m)) := by
    rw [e]
    simp only [smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,smul_eq_mul]
    rw [dotProduct_comm t a,dotProduct_comm m a,dotProduct_comm t m,mt]
    linear_combination 4/9 * aa - 8/9 * at' + 4/9 * tt
  have aq : a ⬝ᵥ q = 2/3 * (64 - a ⬝ᵥ m) := by
    rw [e]
    simp only [dotProduct_smul,dotProduct_sub,smul_eq_mul]
    linear_combination 2/3 * aa - 2/3 * at'
  have tq : t ⬝ᵥ q = -8 := by
    rw [e]
    simp only [dotProduct_smul,dotProduct_sub,smul_eq_mul]
    rw [dotProduct_comm t a,dotProduct_comm t m,mt]
    linear_combination 2/3 * at' - 2/3 * tt
  have pz : (∑ i, (q - (5/3 : ℚ) • t) i) = 0 := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
    rw [qz,tz]; ring
  have low := positive_lower (G := G) h pz
  have sym : (A *ᵥ q) ⬝ᵥ t = a ⬝ᵥ q := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,adjMatrix_transpose]
  have ex : (A *ᵥ (q - (5/3 : ℚ) • t)) ⬝ᵥ (q - (5/3 : ℚ) • t) =
      (A *ᵥ q) ⬝ᵥ q - 10/3 * (a ⬝ᵥ q) + 25/9 * (a ⬝ᵥ t) := by
    rw [mulVec_sub,mulVec_smul]
    simp only [smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,smul_eq_mul]
    rw [sym]
    ring
  have ey : (q - (5/3 : ℚ) • t) ⬝ᵥ (q - (5/3 : ℚ) • t) =
      q ⬝ᵥ q - 10/3 * (t ⬝ᵥ q) + 25/9 * (t ⬝ᵥ t) := by
    simp only [smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,smul_eq_mul]
    rw [dotProduct_comm q t]
    ring
  rw [ex,ey] at low
  have at2 : a ⬝ᵥ t = -8 := at'
  have tt2 : t ⬝ᵥ t = 4 := tt
  rw [star_value h]
  change 76/99 * (a ⬝ᵥ q) - 232/11 ≤ 2 * ((starInverse G *ᵥ q) ⬝ᵥ q)
  rw [inverse_value qz]
  linarith only [low,qq,aq,tq,mm,at2,tt2]

end Conway99.Correspondence
