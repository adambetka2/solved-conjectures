module

public import Conway99.RowCoverage

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
variable {K : V → V → ℤ} {i : V}

omit [DecidableEq V] in
lemma Residual.minimum (r : Residual G K) (hi : i ∈ rows K) :
    2 ≤ energy (K i) := by
  have a := (r.balance i).support_two (mem_rows.mp hi)
  have b := support_energy (K i)
  omega

omit [DecidableEq V] in
lemma Residual.ordinary (r : Residual G K) (hi : i ∈ rows K) (u : i ∉ light K) :
    4 ≤ energy (K i) := by
  obtain ⟨t,ht⟩ := even_energy (r.balance i).zero
  have := r.minimum hi
  rw [mem_light] at u
  omega

lemma Residual.target_sum (r : Residual G K) :
    2 * ((light K).card : ℤ) ≤ ∑ j ∈ targets K, energy (K j) := by
  have e (i : V) (hi : i ∈ light K) : ∑ j ∈ targets K, K i j ^ 2 = 2 := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) (mem_light.mp hi)
    intro x _ hx
    have q : K i x = 0 := by
      by_contra v
      exact hx (mem_targets.mpr ⟨i,hi,v⟩)
    simp [q]
  calc
    _ = ∑ i ∈ light K, ∑ j ∈ targets K, K i j ^ 2 := by
      rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => sq_nonneg _)) ?_
      exact le_of_eq (sum_congr rfl fun i _ => r.square i j)

lemma Residual.row_budget (_r : Residual G K) (a : ℤ)
     (good : ∀ i ∈ rows K, i ∉ light K → a ≤ energy (K i)) :
    a * (rows K).card - (a-2) * (light K).card ≤ totalEnergy K := by
  have f (i : V) : a * mark (rows K) i - (a-2) * mark (light K) i ≤ energy (K i) := by
    by_cases v : i ∈ light K
    · simp only [mark,ite_eq_left v,ite_eq_left (light_inside K v),mem_light.mp v]
      linarith
    rw [mark_zero _ v,mark]
    split
    · rename_i e; linarith [good i e v]
    · linarith [energy_nonneg (K i)]
  have t := sum_le_sum (s := univ) (fun i _ => f i)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,mark_sum,mark_sum] at t
  exact t

lemma Residual.outer_budget (r : Residual G K) (a : ℤ)
    (pa : 2 ≤ a) (qa : a ≤ 4) :
    a * ((rows K).card - ((targets K).card : ℤ)) - (a-2) * (light K).card +
      (∑ j ∈ targets K, energy (K j)) ≤ totalEnergy K := by
  have f (i : V) : a * (mark (rows K) i - mark (targets K) i) -
      (a-2) * mark (light K) i + mark (targets K) i * energy (K i) ≤ energy (K i) := by
    have m : 0 ≤ mark (light K) i := by unfold mark; split <;> norm_num
    by_cases u : i ∈ targets K
    · simp only [mark,ite_eq_left u,ite_eq_left (r.contained u)] at m ⊢
      nlinarith
    rw [mark_zero _ u]
    by_cases v : i ∈ light K
    · simp only [mark,ite_eq_left v,ite_eq_left (light_inside K v),mem_light.mp v]
      linarith
    rw [mark_zero _ v,mark]
    split
    · rename_i e; linarith [r.ordinary e v]
    · linarith [energy_nonneg (K i)]
  have t := sum_le_sum (s := univ) (fun i _ => f i)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_sub_distrib,← mul_sum,
    mark_sum,mark_sum,mark_sum,sum_mark] at t
  exact t

lemma Residual.single_pair (r : Residual G K) (h : G.IsSRGWith 99 14 1 2)
    (few : (targets K).card ≤ 2) (u : (light K).Nonempty) :
    (light K).card + 24 ≤ (rows K).card := by
  have e (x : V) (hx : x ∈ light K) : carrier (K x) = targets K := by
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_targets.mpr ⟨x,hx,mem_carrier.mp hy⟩
    · rw [r.light_size hx]
      exact few
  obtain ⟨i,hi⟩ := u
  have b : ∀ x ∉ rows K \ light K, hit G (carrier (K i)) x ≠ 1 := by
    intro x hx
    by_cases v : x ∈ rows K
    · have a : x ∈ light K := by simpa [v] using hx
      rw [e i hi,← e x a]
      intro t
      obtain ⟨y,hy,xy,_⟩ := hit_one t
      exact mem_carrier.mp hy (r.onEdge xy)
    exact (r.balance i).no_single v
  have t := single_limit h b
  rw [r.light_size hi,card_sdiff_of_subset (light_inside K)] at t
  norm_num at t
  omega

lemma Residual.boundary (r : Residual G K) (h : G.IsSRGWith 99 14 1 2)
    (sm : totalEnergy K ≤ 140) (ne : K ≠ 0) :
    (targets K).card = 3 ∧ (rows K).card = 38 ∧
      (∑ j ∈ targets K, energy (K j)) ≤ 2 * (light K).card ∧ 140 ≤ totalEnergy K := by
  have a := r.row_budget 2 fun _ hi _ => r.minimum hi
  have b := r.row_budget 4 fun _ hi hu => r.ordinary hi hu
  have c := r.outer_budget 2 (by decide) (by decide)
  have d := r.outer_budget 4 (by decide) (by decide)
  have sH := r.target_sum
  have t := r.paired.bound h r.contained (by omega) (by omega) (by omega)
  rcases t with few|⟨u,v⟩
  · have m : (rows K).card ≤ 37 := by omega
    have e := r.row_budget 8 fun i hi e =>
      ((r.balance i).small h (mem_rows.mp hi) m).resolve_left (mt mem_light.mpr e)
    by_cases u : (light K).Nonempty
    · have := r.single_pair h few u
      omega
    have s : (light K).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp u)
    have t : (rows K).card ≤ 17 := by omega
    have f := r.row_budget 10 fun i hi _ =>
      (r.balance i).tiny h (mem_rows.mp hi) t
    have := r.min_rows h ne
    omega
  · exact ⟨u,v,by omega,by omega⟩

theorem residual_gap (h : G.IsSRGWith 99 14 1 2) : EnergyGap G := by
  intro K r
  by_cases ne : K = 0
  · exact Or.inr ne
  left
  by_contra! sm
  have := (r.boundary h (by omega) ne).2.2.2
  omega

end Conway99.Transport
