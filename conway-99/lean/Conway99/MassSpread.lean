module

public import Conway99.ShiftTrace
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module

theorem spread_dimension {ι : Type*} [Fintype ι] (M : Submodule ℚ (ι → ℚ)) (c : ι → ℚ)
    (a : ∀ i, 0 ≤ c i) (h : ∀ f ∈ M, ∀ i, f i ^ 2 ≤ c i * ∑ j, f j ^ 2) :
    (finrank ℚ M : ℚ) ≤ ∑ i, c i := by
  let B : LinearMap.BilinForm ℚ M :=
    (dotProductBilin ℚ ℚ).compl₁₂ M.subtype M.subtype
  have e (u v : M) : B u v = ∑ i, u.val i * v.val i := rfl
  have s : LinearMap.IsSymm B := ⟨fun u v => by
    simp only [e,RingHom.id_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _⟩
  obtain ⟨b,o⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) s
  let N (k : Fin (finrank ℚ M)) : ℚ := ∑ i, (b k).val i ^ 2
  have p (k) : 0 < N k := by
    have x : ∃ i, (b k).val i ≠ 0 := by
      by_contra! z
      exact b.ne_zero k (Subtype.ext (funext z))
    obtain ⟨i,x⟩ := x
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,by positivity⟩
  have q (k l) : ∑ i, (b k).val i * (b l).val i = if k = l then N k else 0 := by
    split_ifs with x
    · subst x
      exact sum_congr rfl fun i _ => (sq _).symm
    · exact o x
  let t (i : ι) : ℚ := ∑ k, (b k).val i ^ 2 / N k
  let g (i : ι) : M := ∑ k, ((b k).val i / N k) • b k
  have v (i j) : (g i).val j = ∑ k, (b k).val i / N k * (b k).val j := by
    simp [g,Finset.sum_apply]
  have d (i) : (g i).val i = t i := by
    rw [v]
    exact sum_congr rfl fun k _ => by ring
  have n (i) : ∑ j, (g i).val j ^ 2 = t i := by
    simp only [v,sq,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    have m (l) : ∑ j, (b k).val i / N k * (b k).val j * ((b l).val i / N l * (b l).val j) =
        (b k).val i / N k * ((b l).val i / N l) * if k = l then N k else 0 := by
      rw [← q k l,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp only [m,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
    field_simp [(p k).ne']
  have r (i) : t i ≤ c i := by
    have w := h (g i).val (g i).property i
    rw [d,n] at w
    have z : 0 ≤ t i := sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (p k).le
    rcases z.eq_or_lt with y | y
    · rw [← y]
      exact a i
    · nlinarith
  calc
    (finrank ℚ M : ℚ) = ∑ k : Fin (finrank ℚ M), (1 : ℚ) := by simp
    _ = ∑ k, ∑ i, (b k).val i ^ 2 / N k := by
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_div,div_self (p k).ne']
    _ = ∑ i, t i := sum_comm
    _ ≤ _ := sum_le_sum fun i _ => r i

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

theorem spread_shares (c : V → V → ℚ) (a : ∀ i j, 0 ≤ c i j)
    (w : ∀ X ∈ squareSpace G, ∀ i j, i ≠ j → ¬G.Adj i j →
      X i j ^ 2 ≤ c i j * ∑ x, ∑ y, X x y ^ 2) :
    (finrank ℚ (squareSpace G) : ℚ) ≤
      ∑ i, ∑ j, if i ≠ j ∧ ¬G.Adj i j then c i j else 0 := by
  let e : (V → V → ℚ) ≃ₗ[ℚ] (V × V → ℚ) := (LinearEquiv.curry ℚ ℚ V V).symm
  let M : Submodule ℚ (V × V → ℚ) := (squareSpace G : Submodule ℚ (V → V → ℚ)).map e.toLinearMap
  have d : finrank ℚ M = finrank ℚ (squareSpace G) := LinearEquiv.finrank_map_eq e _
  have t := spread_dimension M (fun q => if q.1 ≠ q.2 ∧ ¬G.Adj q.1 q.2 then c q.1 q.2 else 0)
    (fun q => by
      split_ifs
      · exact a _ _
      · exact le_rfl) (by
    rintro _ ⟨X,p,rfl⟩ ⟨i,j⟩
    have o : Opposed G X := p.1
    change X i j ^ 2 ≤ _ * ∑ q : V × V, X q.1 q.2 ^ 2
    rw [Fintype.sum_prod_type]
    dsimp only
    split_ifs with x
    · exact w X p i j x.1 x.2
    · have z : X i j = 0 := by
        by_cases y : i = j
        · subst y
          exact o.diag i
        · exact o.edge (by
            by_contra n
            exact x ⟨y,n⟩)
      simp [z])
  rw [d,Fintype.sum_prod_type] at t
  exact t

theorem spread_ceiling (h : G.IsSRGWith 99 14 1 2) (c : ℚ) (a : 0 ≤ c)
    (w : ∀ X ∈ squareSpace G, ∀ i j, i ≠ j → ¬G.Adj i j →
      X i j ^ 2 ≤ c * ∑ x, ∑ y, X x y ^ 2) :
    (finrank ℚ (squareSpace G) : ℚ) ≤ 8316 * c := by
  have t := spread_shares (G := G) (fun _ _ => c) (fun _ _ => a) w
  have r (i : V) : (∑ j, if i ≠ j ∧ ¬G.Adj i j then c else 0) = 84 * c := by
    have n : #{j | i ≠ j ∧ ¬G.Adj i j} = 84 := by
      have x : ({j | i ≠ j ∧ ¬G.Adj i j} : Finset V) = Gᶜ.neighborFinset i := by
        ext j
        simp [_root_.SimpleGraph.compl_adj]
      rw [x,_root_.SimpleGraph.card_neighborFinset_eq_degree,_root_.SimpleGraph.degree_compl,
        h.card,h.regular.degree_eq]
    rw [← sum_filter,sum_const,n,nsmul_eq_mul]
    norm_num
  simp only [r,sum_const,card_univ,h.card,nsmul_eq_mul] at t
  push_cast at t
  linarith

theorem spread_threshold (h : G.IsSRGWith 99 14 1 2)
    (w : ∀ X ∈ squareSpace G, ∀ i j, i ≠ j → ¬G.Adj i j →
      378 * X i j ^ 2 ≤ 25 * ∑ x, ∑ y, X x y ^ 2) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  have t := spread_ceiling h (25/378) (by norm_num) fun X p i j x y => by
    have := w X p i j x y
    linarith
  norm_num at t
  exact_mod_cast t

end Conway99.Correspondence
