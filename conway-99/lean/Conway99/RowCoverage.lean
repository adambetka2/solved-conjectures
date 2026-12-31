module

public import Conway99.TargetPairs
public import Conway99.SmallRows

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
variable {K : V → V → ℤ} {S : Finset V} {w : V → ℤ} {i j : V}

omit [DecidableEq V] in
@[simp] lemma mem_rows : i ∈ rows K ↔ K i ≠ 0 := by simp [rows,energy_zero]

omit [DecidableEq V] in
@[simp] lemma mem_light : i ∈ light K ↔ energy (K i) = 2 := by simp [light]

@[simp] lemma mem_targets : i ∈ targets K ↔ ∃ j ∈ light K, K j i ≠ 0 := by
  simp [targets]

omit [DecidableEq V] in
lemma light_inside (K : V → V → ℤ) : light K ⊆ rows K := by
  intro i hi
  simp [rows,mem_light.mp hi]

lemma Residual.contained (r : Residual G K) : targets K ⊆ rows K := by
  intro i hi
  obtain ⟨j,_,hj⟩ := mem_targets.mp hi
  exact (r.balance j).inside (mem_carrier.mpr hj)

omit [DecidableEq V] in
lemma Residual.light_size (r : Residual G K) (hi : i ∈ light K) :
    (carrier (K i)).card = 2 := by
  have a := (r.balance i).support_two (mem_rows.mp (light_inside K hi))
  have b := support_energy (K i)
  rw [mem_light.mp hi] at b
  omega

lemma Residual.paired (r : Residual G K) : Paired G (rows K) (targets K) := by
  intro x hx
  obtain ⟨i,hi,e⟩ := mem_targets.mp hx
  have hc : x ∈ carrier (K i) := mem_carrier.mpr e
  have z : ((carrier (K i)).erase x).card = 1 := by rw [card_erase_of_mem hc,r.light_size hi]
  obtain ⟨y,hy⟩ := card_eq_one.mp z
  have a := mem_erase.mp (hy.symm ▸ mem_singleton_self y : y ∈ (carrier (K i)).erase x)
  refine ⟨y,mem_targets.mpr ⟨i,hi,mem_carrier.mp a.2⟩,a.1.symm,?_⟩
  have hxy : carrier (K i) = {x,y} := by rw [← hy,insert_erase hc]
  intro v hv
  have f := (r.balance i).no_single hv
  rw [hxy,hit,sum_pair a.1.symm,edge,edge] at f
  constructor
  · intro j
    by_contra q
    simp [q,j] at f
  · intro j
    by_contra q
    simp [q,j] at f

lemma Balanced.has_positive (b : Balanced G S w) (ne : w ≠ 0) : ∃ i, 0 < w i := by
  by_contra! h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have u := sum_nonpos (s := univ.erase i) (fun x _ => h x)
  rw [sum_erase_eq_sub (mem_univ i),b.zero] at u
  exact hi (le_antisymm (h i) (by simp; omega))

lemma Balanced.cover (h : G.IsSRGWith 99 14 1 2)
    (b : Balanced G S w) (hj : 0 < w j) :
    14 ≤ hit G S j + 2 * ((positive (-w)).card : ℤ) := by
  apply degree_cover h
  · simp [hj.le]
  intro x hx e
  by_contra! q
  have v : ∀ i ∈ positive (-w), ¬ G.Adj x i := q
  have pos : 0 < ∑ y, edge G x y * w y := by
    refine sum_pos' ?_ ⟨j,mem_univ _,by simpa [edge,e] using hj⟩
    intro i _
    by_cases t : G.Adj x i
    · have a : i ∉ positive (-w) := fun c => v i c t
      simp only [mem_positive,Pi.neg_apply] at a
      rw [edge,ite_eq_left t,one_mul]
      omega
    simp [edge,t]
  rw [b.outside x hx] at pos
  exact (lt_irrefl _ pos)

lemma Residual.row_room (r : Residual G K) (hi : i ∈ rows K) :
    1 + ((carrier (K i)).card : ℤ) + hit G (rows K) i ≤ (rows K).card := by
  have f : Disjoint (carrier (K i)) ((rows K).filter (G.Adj i)) := by
    rw [disjoint_left]
    intro x hx m
    exact mem_carrier.mp hx (r.onEdge (mem_filter.mp m).2)
  have a : i ∉ carrier (K i) ∪ (rows K).filter (G.Adj i) := by simp [r.diag]
  have s : insert i (carrier (K i) ∪ (rows K).filter (G.Adj i)) ⊆ rows K :=
    insert_subset hi (union_subset (r.balance i).inside (filter_subset _ _))
  have u := card_le_card s
  rw [card_insert_of_notMem a,card_union_of_disjoint f] at u
  rw [hit_card]
  omega

lemma Residual.min_rows (r : Residual G K) (h : G.IsSRGWith 99 14 1 2)
    (ne : K ≠ 0) : 15 ≤ (rows K).card := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  have p : (rows K).Nonempty := ⟨x,mem_rows.mpr hx⟩
  obtain ⟨i,hi,m⟩ := exists_min_image (rows K) (fun a => (carrier (K a)).card) p
  have b := r.balance i
  have n := mem_rows.mp hi
  obtain ⟨j,hj⟩ := b.has_positive n
  obtain ⟨k,hk⟩ := b.neg.has_positive (neg_ne_zero.mpr n)
  have jS := b.inside (positive_inside _ (mem_positive.mpr hj))
  have kS := b.neg.inside (positive_inside _ (mem_positive.mpr hk))
  have a := b.cover h hj
  have t := b.neg.cover h hk
  rw [neg_neg] at t
  have c := r.row_room jS
  have d := r.row_room kS
  have e := m j jS
  have f := m k kS
  have g := split_size (K i)
  omega

end Conway99.Transport
