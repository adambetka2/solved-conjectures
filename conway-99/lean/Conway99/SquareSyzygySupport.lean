module

public import Conway99.SquareSyzygyOverlap
public import Conway99.GridTests

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)
local notation "δ₀" => squareSyzygyExtend G
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ} {S : Finset V}

local notation "L₀" => SquareSyzygyLevel G g t
local notation "P₀" => squareSyzygyLabels G g t

open TriangleForest
local notation "F₀" => projF G

local notation "χ₀" => marker

lemma squareSyzygy_indicator_apply (S : Finset V) (i : V) :
    ((F₀) *ᵥ (χ₀) S) i =
      (1/7 : ℚ) * (3 * (χ₀) S i - (hit G S i : ℚ) + S.card / 9) := by
  have t : (G.adjMatrix ℚ *ᵥ (χ₀) S) i = (hit G S i : ℚ) := by
    rw [hit_eq]
    change (∑ j, (G.adjMatrix ℚ) i j * (χ₀) S j) = _
    simp only [marker,mul_ite,mul_one,mul_zero,← sum_filter,
      filter_mem_eq_inter,univ_inter,_root_.SimpleGraph.adjMatrix_apply]
    have v : S.filter (G.Adj i) = S ∩ G.neighborFinset i := by ext; simp
    rw [v]
    simp
  have u : (TriangleForest.onesMatrix V *ᵥ (χ₀) S) i = (S.card : ℚ) := by
    change (∑ j, (1 : ℚ) * (χ₀) S j) = _
    simp [marker]
  rw [projF,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.smul_mulVec]
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,t,u]
  ring

lemma squareSyzygy_projection (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    ∑ i ∈ S, ((F₀) *ᵥ (χ₀) S) i = ((F₀) *ᵥ (χ₀) S) ⬝ᵥ ((F₀) *ᵥ (χ₀) S) := by
  let w := (χ₀) S
  have a : ∑ i ∈ S, ((F₀) *ᵥ w) i = w ⬝ᵥ ((F₀) *ᵥ w) := by
    change _ = ∑ i, (if i ∈ S then (1 : ℚ) else 0) * ((F₀) *ᵥ w) i
    simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  have b : w ᵥ* (F₀) = (F₀) *ᵥ w := by rw [← Matrix.mulVec_transpose,projF_transpose]
  change ∑ i ∈ S, ((F₀) *ᵥ w) i = ((F₀) *ᵥ w) ⬝ᵥ ((F₀) *ᵥ w)
  rw [a]
  calc
    _ = w ⬝ᵥ ((F₀) *ᵥ ((F₀) *ᵥ w)) := by rw [mulVec_mulVec,projF_mul_self h]
    _ = _ := by rw [dotProduct_mulVec,b]

theorem squareSyzygy_internal (h : G.IsSRGWith 99 14 1 2) (a : S.Nonempty) :
    ∃ i ∈ S, 9 * hit G S i ≤ 27 + (S.card : ℤ) := by
  by_contra! p
  have d : ∑ i ∈ S, ((F₀) *ᵥ (χ₀) S) i < 0 := by
    apply sum_neg _ a
    intro i b
    rw [squareSyzygy_indicator_apply,show (χ₀) S i = 1 from ite_eq_left b]
    have r : 27 + (S.card : ℚ) < 9 * (hit G S i : ℚ) := by exact_mod_cast p i b
    linarith
  rw [squareSyzygy_projection h] at d
  exact (not_lt_of_ge (TriangleForest.dotProduct_self_nonneg _)) d

theorem squareSyzygy_internal_equal (h : G.IsSRGWith 99 14 1 2)
    (a : ∀ i ∈ S, 27 + (S.card : ℤ) ≤ 9 * hit G S i) :
    ∀ i, 9 * hit G S i = (if i ∈ S then 27 else 0) + (S.card : ℤ) := by
  have d : ∑ i ∈ S, ((F₀) *ᵥ (χ₀) S) i ≤ 0 := by
    refine sum_nonpos fun i b => ?_
    rw [squareSyzygy_indicator_apply,show (χ₀) S i = 1 from ite_eq_left b]
    have r : 27 + (S.card : ℚ) ≤ 9 * (hit G S i : ℚ) := by exact_mod_cast a i b
    linarith
  rw [squareSyzygy_projection h] at d
  have e := TriangleForest.eq_zero_of_dotProduct_self_eq_zero
    (le_antisymm d (TriangleForest.dotProduct_self_nonneg _))
  intro i
  have f := squareSyzygy_indicator_apply (G:=G) S i
  rw [e,Pi.zero_apply] at f
  have v : 9 * (hit G S i : ℚ) = (if i ∈ S then 27 else 0) + (S.card : ℚ) := by
    unfold marker at f
    split <;> rename_i b <;> simp only [b,↓reduceIte] at f <;> linarith
  exact_mod_cast v

theorem squareSyzygy_label_size (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (n : (P₀).Nonempty) : 9 ≤ (P₀).card := by
  obtain ⟨i,m,e⟩ := squareSyzygy_internal h n
  obtain ⟨j,k,s⟩ := squareSyzygy_label.mp m
  have a := SquareSyzygyLevel.degree h p s
  omega

theorem squareSyzygy_label_grid (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (n : (P₀).card = 9) : (P₀) ∈ grids G := by
  have a : ∀ i ∈ (P₀), 27 + ((P₀).card : ℤ) ≤ 9 * hit G (P₀) i := by
    intro i m
    obtain ⟨j,k,s⟩ := squareSyzygy_label.mp m
    have d := SquareSyzygyLevel.degree h p s
    omega
  refine mem_grids.mpr ⟨n,fun i m => ?_⟩
  have u := squareSyzygy_internal_equal h a i
  rw [ite_eq_left m] at u
  omega

theorem squareSyzygy_label_short (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (n : (P₀).Nonempty) :
    ∃ i ∈ (P₀), ∀ j k, (L₀) i j k →
      45 ≤ ((P₀).card : ℤ) + 9 * (Diagonal.turn G j k i + Diagonal.turn G k j i) := by
  obtain ⟨i,m,e⟩ := squareSyzygy_internal h n
  refine ⟨i,m,fun j k s => ?_⟩
  have a := SquareSyzygyLevel.inside h p s
  omega

theorem squareSyzygy_label_threshold (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (n : (P₀).Nonempty) (d : ℤ)
    (q : ∀ i ∈ (P₀), ∃ j k, (L₀) i j k ∧ Diagonal.turn G j k i + Diagonal.turn G k j i ≤ d) :
    45 ≤ ((P₀).card : ℤ) + 9 * d := by
  obtain ⟨i,m,e⟩ := squareSyzygy_label_short h p n
  obtain ⟨j,k,s,v⟩ := q i m
  have a := e j k s
  omega

end Conway99.Correspondence
