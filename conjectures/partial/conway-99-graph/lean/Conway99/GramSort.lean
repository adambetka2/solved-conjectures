module

public import Conway99.GramSound
public import Conway99.GramModel
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace GramSearch

theorem lt_iff_lt_card_of_monotone {N : ℕ} (g : Fin N → ℕ) (hg : Monotone g) (τ : ℕ) (i : Fin N) :
    g i < τ ↔ (i : ℕ) < (Finset.univ.filter fun j => g j < τ).card := by
  constructor
  · intro h
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j => g j < τ := by
      intro j hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, lt_of_le_of_lt (hg (Finset.mem_Iic.mp hj)) h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hn
    have hsub : (Finset.univ.filter fun j => g j < τ) ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra hji
      exact hn (lt_of_le_of_lt (hg (not_lt.mp hji)) hj.2)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem eq_of_monotone_of_card {N : ℕ} (g h : Fin N → ℕ) (hg : Monotone g) (hh : Monotone h)
    (hc : ∀ τ, (Finset.univ.filter fun j => g j < τ).card =
      (Finset.univ.filter fun j => h j < τ).card) (i : Fin N) : g i = h i := by
  have key : ∀ τ, g i < τ ↔ h i < τ := fun τ => by
    rw [lt_iff_lt_card_of_monotone g hg, lt_iff_lt_card_of_monotone h hh, hc]
  have h1 := (key (h i + 1)).mpr (Nat.lt_succ_self _)
  have h2 := (key (g i + 1)).mp (Nat.lt_succ_self _)
  omega

theorem keyOf_range' (S : Spec) (τ : ℕ) (f : ℕ → ℤ) (t len : ℕ) :
    keyOf S τ ((List.range' t len).map f) t =
      ∑ u ∈ Finset.range len, S.wt τ (S.typ (t + u)) (f (t + u)) := by
  induction len generalizing t with
  | zero => rfl
  | succ len ih =>
    rw [Finset.sum_range_succ']
    simp only [List.range'_succ, List.map_cons, keyOf, Nat.add_zero]
    rw [ih (t + 1), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show t + 1 + u = t + (u + 1) by omega]

theorem keyOf_range (S : Spec) (τ : ℕ) (f : ℕ → ℤ) (len : ℕ) :
    keyOf S τ ((List.range len).map f) 0 = ∑ u ∈ Finset.range len, S.wt τ (S.typ u) (f u) := by
  have h := keyOf_range' S τ f 0 len
  rw [← List.range_eq_range'] at h
  rw [h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Nat.zero_add]

theorem keyOf_full (S : Spec) (τ : ℕ) (f : ℕ → ℤ) (a : ℕ) (ha : a ≤ S.n)
    (hwt : ∀ τ τ' v, ¬ τ' < τ → S.wt τ τ' v = 0)
    (htail : ∀ u, a ≤ u → u < S.n → τ ≤ S.typ u) :
    keyOf S τ ((List.range a).map f) 0 = ∑ u : Fin S.n, S.wt τ (S.typ u) (f u) := by
  rw [keyOf_range, Fin.sum_univ_eq_sum_range (fun u => S.wt τ (S.typ u) (f u)) S.n]
  refine Finset.sum_subset (fun u hu => ?_) (fun u hu hnu => ?_)
  · rw [Finset.mem_range] at hu ⊢
    omega
  · rw [Finset.mem_range] at hu hnu
    exact hwt _ _ _ (not_lt.mpr (htail u (not_lt.mp hnu) hu))

theorem exists_model {N : ℕ} (S : Spec) (hN : S.n = N) (G₀ : Matrix (Fin N) (Fin N) ℤ)
    (τ₀ : Fin N → ℕ) (B : ℕ) (hm : 0 < S.m) (hsymm : G₀.IsSymm) (hGG : G₀ * G₀ = S.m • G₀)
    (htr : G₀.trace = 4 * S.m) (hdiag : ∀ s, G₀ s s = S.nrm (τ₀ s))
    (hval : ∀ s t, s ≠ t → G₀ s t ∈ S.val (τ₀ s) (τ₀ t))
    (hsum : ∀ t, ∑ s, G₀ s t = 0)
    (hcsum : ∀ t, ∑ s, S.cls (τ₀ s) * G₀ s t = 0)
    (hmono : ∀ j, j < N → ∀ i, i ≤ j → S.typ i ≤ S.typ j)
    (hB₀ : ∀ s, τ₀ s < B) (hB : ∀ i, i < N → S.typ i < B)
    (hcount : ∀ τ, τ < B → (Finset.univ.filter fun s : Fin N => τ₀ s < τ).card =
      (Finset.univ.filter fun i : Fin N => S.typ i < τ).card)
    (hwt : ∀ τ τ' v, ¬ τ' < τ → S.wt τ τ' v = 0)
    (hclsTail : ∀ u, u < N → S.lastC < u → S.cls (S.typ u) = 0)
    (hclsLast : S.lastC < N → S.cls (S.typ S.lastC) * S.cls (S.typ S.lastC) = 1) :
    ∃ G : ℕ → ℕ → ℤ, Model S G := by
  subst hN
  have hlex : ∀ i j : Fin S.n, i ≤ j →
      τ₀ (Tuple.sort (fun s => toLex (τ₀ s, ∑ k, S.wt (τ₀ s) (τ₀ k) (G₀ s k))) i) <
        τ₀ (Tuple.sort (fun s => toLex (τ₀ s, ∑ k, S.wt (τ₀ s) (τ₀ k) (G₀ s k))) j) ∨
      τ₀ (Tuple.sort (fun s => toLex (τ₀ s, ∑ k, S.wt (τ₀ s) (τ₀ k) (G₀ s k))) i) =
        τ₀ (Tuple.sort (fun s => toLex (τ₀ s, ∑ k, S.wt (τ₀ s) (τ₀ k) (G₀ s k))) j) ∧
      ∑ k, S.wt (τ₀ (Tuple.sort (fun s => toLex (τ₀ s, ∑ k, S.wt (τ₀ s) (τ₀ k) (G₀ s k))) i))
          (τ₀ k) (G₀ (Tuple.sort (fun s => toLex (τ₀ s, ∑ k, S.wt (τ₀ s) (τ₀ k) (G₀ s k))) i) k) ≤
        ∑ k, S.wt (τ₀ (Tuple.sort (fun s => toLex (τ₀ s, ∑ k, S.wt (τ₀ s) (τ₀ k) (G₀ s k))) j))
          (τ₀ k) (G₀ (Tuple.sort (fun s => toLex (τ₀ s, ∑ k, S.wt (τ₀ s) (τ₀ k) (G₀ s k))) j) k) :=
    fun i j hij => Prod.Lex.toLex_le_toLex.mp
      (Tuple.monotone_sort (fun s => toLex (τ₀ s, ∑ k, S.wt (τ₀ s) (τ₀ k) (G₀ s k))) hij)
  generalize Tuple.sort (fun s => toLex (τ₀ s, ∑ k, S.wt (τ₀ s) (τ₀ k) (G₀ s k))) = e at hlex
  have hτmono : Monotone fun i : Fin S.n => τ₀ (e i) := fun i j hij => by
    rcases hlex i j hij with h | h
    · exact le_of_lt h
    · exact le_of_eq h.1
  have htypmono : Monotone fun i : Fin S.n => S.typ i := fun i j hij => hmono j j.2 i hij
  have hcount' : ∀ τ, (Finset.univ.filter fun j : Fin S.n => τ₀ (e j) < τ).card =
      (Finset.univ.filter fun j : Fin S.n => S.typ j < τ).card := by
    intro τ
    have h1 : (Finset.univ.filter fun j : Fin S.n => τ₀ (e j) < τ).card =
        (Finset.univ.filter fun s : Fin S.n => τ₀ s < τ).card :=
      Finset.card_equiv e (fun i => by simp)
    rw [h1]
    by_cases hτ : τ < B
    · exact hcount τ hτ
    · rw [Finset.filter_true_of_mem (fun s _ => lt_of_lt_of_le (hB₀ s) (not_lt.mp hτ)),
        Finset.filter_true_of_mem
          (fun (i : Fin S.n) _ => lt_of_lt_of_le (hB i i.2) (not_lt.mp hτ))]
  have htyp : ∀ i : Fin S.n, τ₀ (e i) = S.typ i :=
    eq_of_monotone_of_card _ _ hτmono htypmono hcount'
  have hsymm' : (G₀.submatrix e e).IsSymm := hsymm.submatrix e
  have hGG' : G₀.submatrix e e * G₀.submatrix e e = S.m • G₀.submatrix e e := by
    rw [Matrix.submatrix_mul_equiv, hGG]
    rfl
  have htr' : (G₀.submatrix e e).trace = 4 * S.m := by
    rw [← htr]
    exact Equiv.sum_comp e fun s => G₀ s s
  have hsum' : ∀ j : Fin S.n, ∑ i : Fin S.n, G₀.submatrix e e i j = 0 := fun j =>
    (Equiv.sum_comp e fun s => G₀ s (e j)).trans (hsum (e j))
  have hcsum' : ∀ j : Fin S.n,
      ∑ i : Fin S.n, (fun u => S.cls (S.typ u)) i * G₀.submatrix e e i j = 0 := fun j => by
    have h := (Equiv.sum_comp e fun s => S.cls (τ₀ s) * G₀ s (e j)).trans (hcsum (e j))
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    change S.cls (S.typ (i : ℕ)) * G₀ (e i) (e j) = S.cls (τ₀ (e i)) * G₀ (e i) (e j)
    rw [htyp i]
  have hkey : ∀ x (hx : x < S.n) (a' : ℕ), a' ≤ S.n →
      (∀ u, a' ≤ u → u < S.n → S.typ x ≤ S.typ u) →
      keyOf S (S.typ x) ((List.range a').map (ext (G₀.submatrix e e) x)) 0 =
        ∑ k, S.wt (τ₀ (e ⟨x, hx⟩)) (τ₀ k) (G₀ (e ⟨x, hx⟩) k) := by
    intro x hx a' ha' htail
    rw [keyOf_full S (S.typ x) (ext (G₀.submatrix e e) x) a' ha' hwt htail,
      ← Equiv.sum_comp e fun k => S.wt (τ₀ (e ⟨x, hx⟩)) (τ₀ k) (G₀ (e ⟨x, hx⟩) k)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [htyp ⟨x, hx⟩, htyp u, ext_of_lt (G₀.submatrix e e) hx u.2]
    rfl
  refine ⟨ext (G₀.submatrix e e), ?_⟩
  exact
    { symm := ext_symm hsymm'
      diag := fun a ha => by
        rw [ext_of_lt (G₀.submatrix e e) ha ha, ← htyp ⟨a, ha⟩]
        exact hdiag (e ⟨a, ha⟩)
      vals := fun a b ha hb hab => by
        rw [ext_of_lt (G₀.submatrix e e) ha hb, ← htyp ⟨a, ha⟩, ← htyp ⟨b, hb⟩]
        exact hval (e ⟨a, ha⟩) (e ⟨b, hb⟩)
          (fun h => hab (congrArg Fin.val (e.injective h)))
      cs := model_cs hm hsymm' hGG'
      psd := model_psd hm hsymm' hGG'
      iso := model_iso hm hsymm' hGG'
      rank := model_rank hm.ne' hsymm' hGG' htr'
      tf := model_tf hsymm' hGG'
      sum0 := model_sum hsum'
      csum := model_csum (fun u => S.cls (S.typ u)) hcsum'
      clsTail := hclsTail
      clsLast := hclsLast
      keys := fun a ha0 ha ht => by
        rw [hkey (a - 1) (by omega) (a - 1) (by omega) (fun u hu hn => hmono u hn (a - 1) hu),
          hkey a ha a (le_of_lt ha) (fun u hu hn => hmono u hn a hu)]
        rcases hlex ⟨a - 1, by omega⟩ ⟨a, ha⟩ (by
          rw [Fin.le_def]
          exact Nat.sub_le a 1) with h | h
        · rw [htyp, htyp] at h
          exact absurd h (by rw [ht]; exact lt_irrefl _)
        · exact h.2 }

end GramSearch

end Conway99
