module

public import Conway99.ResidualGap

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
variable {K : V → V → ℤ} {S H : Finset V} {i j : V}

def ExchangeLaw (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (K : V → V → ℤ) : Prop :=
  ∀ x y, (∑ z, edge G x z * K z y) + (∑ z, K x z * edge G z y) = -K x y

omit [DecidableEq V] in
lemma ExchangeLaw.invariant (a : ExchangeLaw G K)
    (z : ∀ i, ∑ j ∈ H, K i j = 0) (x : V) :
    ∑ i, hit G H i * K x i = 0 := by
  have t := sum_congr (s₁ := H) rfl (fun y _ => a x y)
  rw [sum_add_distrib,sum_comm, sum_comm (s := H),sum_neg_distrib,z] at t
  simp only [← mul_sum,z,mul_zero,sum_const_zero,zero_add,neg_zero] at t
  simpa only [hit, mul_comm _ (K x _)] using t

lemma Residual.tight_sum (r : Residual G K)
    (t : (∑ j ∈ targets K, energy (K j)) ≤ 2 * (light K).card) (i : V) :
    ∑ j ∈ targets K, K i j = 0 := by
  have e (x : V) (hx : x ∈ light K) (j : V) (hj : j ∉ targets K) : K x j = 0 := by
    by_contra v
    exact hj (mem_targets.mpr ⟨x,hx,v⟩)
  by_cases u : i ∈ light K
  · rw [sum_subset (subset_univ _) (fun j _ hj => e i u j hj)]
    exact (r.balance i).zero
  have D (x : V) (hx : x ∈ light K) : ∑ j ∈ targets K, K x j ^ 2 = 2 := by
    rw [sum_subset (subset_univ _) (fun j _ hj => by simp [e x hx j hj])]
    exact mem_light.mp hx
  have m : ∑ x ∈ insert i (light K), ∑ j ∈ targets K, K x j ^ 2 ≤ 2 * (light K).card := by
    apply le_trans _ t
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sq_nonneg _) (le_of_eq (sum_congr rfl fun x _ => r.square x j))
  rw [sum_insert u,sum_congr rfl D,sum_const,nsmul_eq_mul] at m
  refine sum_eq_zero fun j hj => ?_
  have l := single_le_sum (f := fun x => K i x ^ 2) (fun _ _ => sq_nonneg _) hj
  nlinarith

lemma Residual.target_partner (r : Residual G K) (a : ExchangeLaw G K)
    (t : (∑ j ∈ targets K, energy (K j)) ≤ 2 * (light K).card) (hi : i ∈ targets K) :
    ∃ j ∈ targets K, i ≠ j ∧ hit G (targets K) i = hit G (targets K) j := by
  obtain ⟨x,hx,xi⟩ := mem_targets.mp hi
  have hc : i ∈ carrier (K x) := mem_carrier.mpr xi
  have z : ((carrier (K x)).erase i).card = 1 := by rw [card_erase_of_mem hc,r.light_size hx]
  obtain ⟨j,hj⟩ := card_eq_one.mp z
  have p := mem_erase.mp (hj.symm ▸ mem_singleton_self j : j ∈ (carrier (K x)).erase i)
  refine ⟨j,mem_targets.mpr ⟨x,hx,mem_carrier.mp p.2⟩,p.1.symm,?_⟩
  have e : carrier (K x) = {i,j} := by rw [← hj,insert_erase hc]
  have s := row_on_carrier (K x) (fun _ => 1)
  simp only [e,sum_pair p.1.symm,one_mul,(r.balance x).zero] at s
  have q := a.invariant (r.tight_sum t) x
  rw [← row_on_carrier,e,sum_pair p.1.symm] at q
  exact mul_right_cancel₀ xi (by linarith [congrArg (fun z => hit G (targets K) j * z) s])

omit [Fintype V] in
lemma pairing_even (f : V → V → ℤ) (sym : ∀ i j, f i j = f j i) (dia : ∀ i, f i i = 0)
    (H : Finset V) : ∃ a : ℤ, (∑ i ∈ H, ∑ j ∈ H, f i j) = 2*a := by
  induction H using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x T hx ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a + ∑ j ∈ T, f x j,?_⟩
    simp only [sum_insert hx,dia,sum_add_distrib,ha]
    rw [sum_congr rfl fun y _ => sym y x]
    ring

omit [Fintype V] in
lemma mass_even (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    ∃ a : ℤ, mass G H H = 2*a :=
  pairing_even (edge G) Rigidity.symm (fun x => by simp [edge]) H

omit [Fintype V] in
lemma equal_on_three {f : V → ℤ} (three : H.card = 3)
    (p : ∀ i ∈ H, ∃ j ∈ H, i ≠ j ∧ f i = f j) :
    ∃ t, ∀ i ∈ H, f i = t := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨u,hu,xu,e⟩ := p x hx
  refine ⟨f x,?_⟩
  intro y hy
  by_contra v
  obtain ⟨w,hw,yw,d⟩ := p y hy
  have sub : ({x,u} : Finset V) ∪ {y,w} ⊆ H := union_subset
    (insert_subset hx (singleton_subset_iff.mpr hu))
    (insert_subset hy (singleton_subset_iff.mpr hw))
  have dis : Disjoint ({x,u} : Finset V) {y,w} := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> exact v (by omega)
  have := card_le_card sub
  rw [card_union_of_disjoint dis,three] at this
  simp [xu,yw] at this

theorem Residual.strict (r : Residual G K) (h : G.IsSRGWith 99 14 1 2)
    (a : ExchangeLaw G K) (ne : K ≠ 0) : 140 < totalEnergy K := by
  by_contra! sm
  obtain ⟨u,v,t,_⟩ := r.boundary h sm ne
  obtain ⟨d,f⟩ := equal_on_three u (fun _ => r.target_partner a t)
  have e : mass G (targets K) (targets K) = 3*d := by
    rw [mass,sum_congr rfl f,sum_const,nsmul_eq_mul,u]
    norm_num
  have p := r.paired
  obtain ⟨l,s⟩ := high_union h r.contained (fun _ hx =>
    ⟨p.no_single hx,p.no_two h (by omega) (by omega) hx⟩)
  rw [u,v] at l s
  obtain ⟨k,hk⟩ := mass_even G (targets K)
  norm_num at l s
  omega

end Conway99.Transport
