module

public import Conway99.ResidueStar

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "E₇" => residuePlus G
local notation "F₇" => residueMinus G
local notation "P₇" => residueForms (residuePlus G) (residueMinus G)
local notation "T₇" => residueKernel G

variable {X : Matrix V V 𝔽} {x y u v : V}

local notation "S₇" => PrismRank.seidel G
local notation "A₇" => G.adjMatrix 𝔽
local notation "H₇" => residueMerged G
local notation "U₇" => residueOverlap G

variable {w : ↥(residueSites G) → 𝔽}

local notation "Y₇" => residueMatrix G w
local notation "C₇" => residueCompatible G
local notation "B₇" => residueObstruction G

omit [DecidableEq V] in
lemma residue_neighbor_total {z : V → 𝔽} (a : z ∈ H₇) (x : V) :
    (∑ i : G.neighborSet x, z i.1) = 3 * z x := by
  have t := congrFun (residue_merged_mem.mp a) x
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at t
  rw [← t]
  exact (Finset.sum_subtype (p := fun j => j ∈ G.neighborSet x)
    (G.neighborFinset x) (fun j => by simp) z).symm

lemma residue_difference (h : G.IsSRGWith 99 14 1 2) (a : G.Adj x u) (b : G.Adj x v) :
    ∃ z ∈ U₇, z x = 0 ∧ ∀ i, G.Adj x i →
      z i = (if i = u then 1 else 0) - (if i = v then 1 else 0) := by
  let i : G.neighborSet x := ⟨u,a⟩
  let j : G.neighborSet x := ⟨v,b⟩
  obtain ⟨z,m,e⟩ := residue_interpolate h x
    (fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0))
  refine ⟨z,m,?_,?_⟩
  · have c := residue_neighbor_total (G := G) (residue_sup_le (Submodule.mem_sup_left m.1)) x
    simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sub_self] at c
    exact (mul_eq_zero.mp c.symm).resolve_left (by decide)
  · intro l d
    have k := e ⟨l,d⟩
    rw [k]
    congr 1
    · congr 1
      exact propext Subtype.ext_iff
    · congr 1
      exact propext Subtype.ext_iff

lemma residue_outside_sum (z f : V → 𝔽) (e : z x = 0)
    (r : ∀ i, G.Adj x i → z i = (if i = u then 1 else 0) - (if i = v then 1 else 0))
    (a : G.Adj x u) (b : G.Adj x v)
    (s : ∀ i, i ≠ x → ¬ G.Adj x i → f i = 0) :
    (∑ i, z i * f i) = f u - f v := by
  have c (i : V) : z i * f i =
      ((if i = u then 1 else 0) - (if i = v then 1 else 0)) * f i := by
    by_cases p : G.Adj x i
    · rw [r i p]
    by_cases q : i = x
    · subst i
      rw [e,ite_eq_right a.ne,ite_eq_right b.ne,sub_zero]
    rw [s i q p,mul_zero,mul_zero]
  simp only [c,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]

lemma residue_corner_zero (h : G.IsSRGWith 99 14 1 2)
    (p : ResidueEqual G X) (a : G.Adj x u) (b : G.Adj x v)
    (r : ∀ z ∈ U₇, z x = 0 → z ⬝ᵥ (X *ᵥ z) = 0)
    (s : ∀ i j, i ≠ x → j ≠ x → ¬ G.Adj x i → X i j = 0) : X u v = 0 := by
  obtain ⟨z,m,e,d⟩ := residue_difference h a b
  have c (i : V) (q : i ≠ x) (t : ¬ G.Adj x i) : (X *ᵥ z) i = 0 := by
    refine sum_eq_zero fun j _ => ?_
    change X i j * z j = 0
    by_cases l : j = x
    · rw [l,e,mul_zero]
    rw [s i j q l t,zero_mul]
  have g (i : V) (q : i ≠ x) : (X *ᵥ z) i = X i u - X i v := by
    rw [Matrix.mulVec,dotProduct_comm]
    exact residue_outside_sum z (X i) e d a b
      (fun j n t => (p.symm.apply j i).trans (s j i n q t))
  have k := r z m e
  rw [dotProduct,residue_outside_sum z (X *ᵥ z) e d a b c,g u a.ne.symm,g v b.ne.symm,
    p.diag,p.diag,p.symm.apply u v] at k
  have t : 2 * X u v = 0 := by linear_combination -k
  exact (mul_eq_zero.mp t).resolve_left (by decide)

theorem residue_single_star (h : G.IsSRGWith 99 14 1 2)
    (p : ResidueEqual G X) (x : V)
    (r : ∀ z ∈ U₇, z x = 0 → z ⬝ᵥ (X *ᵥ z) = 0)
    (s : ∀ i j, i ≠ x → j ≠ x → ¬ G.Adj x i → X i j = 0) : X = 0 := by
  have a (i j : V) (q : i ≠ x) (t : j ≠ x) : X i j = 0 := by
    by_cases b : G.Adj x i
    · by_cases c : G.Adj x j
      · exact residue_corner_zero h p b c r s
      exact (p.symm.apply j i).trans (s j i t q c)
    exact s i j q t b
  have b (j : V) : X x j = 0 := by
    by_cases q : x = j
    · rw [q,p.diag]
    by_cases e : G.Adj x j
    · exact p.edge e
    obtain ⟨i,k,c⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨q,e⟩)
    exact (p.square c).trans (a i k c.2.2.1.ne.symm c.2.2.2.2.2.ne)
  ext i j
  by_cases q : i = x
  · exact q ▸ b j
  by_cases t : j = x
  · subst j
    exact (p.symm.apply x i).trans (b i)
  exact a i j q t

theorem residue_star_independent (h : G.IsSRGWith 99 14 1 2) (x : V) (m : w ∈ C₇)
    (s : ∀ i j, i ≠ x → j ≠ x → ¬ G.Adj x i → Y₇ i j = 0) : w = 0 := by
  have t := residue_single_star h (residue_equal h w) x
    (fun _ z _ => residue_compatible_pair h m z.1 z.2) s
  apply LinearMap.ker_eq_bot'.mp (residue_spread_ker (G := G))
  funext p
  exact congrArg (fun M : Matrix V V 𝔽 => M p.1 p.2) t

end Conway99.Correspondence
