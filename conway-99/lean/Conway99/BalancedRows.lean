module

public import Conway99.TransportEnergy

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
variable {S T : Finset V} {w : V → ℤ} {x y : V}

omit [DecidableEq V] in
@[simp] lemma mem_carrier : x ∈ carrier w ↔ w x ≠ 0 := by simp [carrier]

omit [DecidableEq V] in
lemma energy_nonneg (w : V → ℤ) : 0 ≤ energy w := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq V] in
lemma energy_zero : energy w = 0 ↔ w = 0 := by
  constructor
  · intro h
    funext x
    have e := single_le_sum (f := fun y => w y ^ 2)
      (fun z _ => sq_nonneg _) (mem_univ x)
    change w x ^ 2 ≤ energy w at e
    simp only [Pi.zero_apply]
    nlinarith
  · rintro rfl
    simp [energy]

omit [DecidableEq V] in
lemma unit_sq {a : ℤ} (e : a ≠ 0) : 1 ≤ a^2 := by
  rcases lt_or_gt_of_ne e with h|h <;> nlinarith

omit [DecidableEq V] in
lemma support_energy (w : V → ℤ) : ((carrier w).card : ℤ) ≤ energy w := by
  simp only [carrier,energy,← sum_boole]
  refine sum_le_sum fun i _ => ?_
  split
  · exact unit_sq (by assumption)
  · exact sq_nonneg _

lemma energy_excess (hw : ∃ x, 2 ≤ |w x|) :
    ((carrier w).card : ℤ) + 3 ≤ energy w := by
  obtain ⟨i,hi⟩ := hw
  have B : (carrier w).card + (3:ℤ) =
      ∑ x, (mark (carrier w) x + if x = i then 3 else 0) := by
    rw [sum_add_distrib,mark_sum,sum_ite_eq',ite_eq_left (mem_univ _)]
  rw [B]
  refine sum_le_sum fun x _ => ?_
  by_cases e : x = i
  · subst x
    simp only [mark,mem_carrier,ite_true]
    split <;> nlinarith [sq_abs (w i)]
  rw [ite_eq_right e,add_zero]
  unfold mark
  split
  · exact unit_sq (mem_carrier.mp (by assumption))
  · exact sq_nonneg _

omit [DecidableEq V] in
lemma even_energy (h : ∑ x, w x = 0) : ∃ t : ℤ, energy w = 2*t := by
  have ev (x : V) : 2 ∣ w x ^ 2 - w x := by
    rw [sq,← mul_sub_one]
    rcases Int.even_or_odd (w x) with ⟨a,ha⟩ | ⟨a,ha⟩
    · exact dvd_mul_of_dvd_left ⟨a,by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨a,by omega⟩ _
  have s := dvd_sum (s := univ) (fun x _ => ev x)
  rw [sum_sub_distrib,h,sub_zero] at s
  exact s

omit [Fintype V] [DecidableEq V] in
lemma hit_card (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    hit G S x = (S.filter (G.Adj x)).card := by
  simp [hit,edge]

omit [Fintype V] [DecidableEq V] in
lemma hit_one (e : hit G T x = 1) :
    ∃ a ∈ T, G.Adj x a ∧ ∀ b ∈ T, G.Adj x b → b = a := by
  rw [hit_card] at e
  obtain ⟨a,h⟩ := card_eq_one.mp (show (T.filter (G.Adj x)).card = 1 by omega)
  have f := mem_filter.mp (h.symm ▸ mem_singleton_self a : a ∈ T.filter (G.Adj x))
  exact ⟨a,f.1,f.2,fun b hb ab =>
    mem_singleton.mp (h ▸ mem_filter.mpr ⟨hb,ab⟩ : b ∈ ({a} : Finset V))⟩

omit [Fintype V] [DecidableEq V] in
lemma hit_zero (d : hit G T x = 0) (hy : y ∈ T) : ¬ G.Adj x y := by
  intro e
  have a := single_le_sum (f := edge G x) (fun z _ => by
    unfold edge
    split <;> norm_num) hy
  change edge G x y ≤ hit G T x at a
  simp [d,edge,e] at a

omit [DecidableEq V] in
lemma row_on_carrier (w : V → ℤ) (f : V → ℤ) :
    ∑ y ∈ carrier w, f y * w y = ∑ y, f y * w y :=
  sum_subset (subset_univ _) fun y _ hy => by
    simp only [mem_carrier,not_not] at hy
    rw [hy,mul_zero]

omit [DecidableEq V] in
lemma Balanced.no_single (b : Balanced G S w) (hx : x ∉ S) : hit G (carrier w) x ≠ 1 := by
  intro e
  obtain ⟨a,ha,xa,u⟩ := hit_one e
  have q := b.outside x hx
  rw [← row_on_carrier, sum_eq_single_of_mem a ha (fun y hy ne => by
    have : ¬ G.Adj x y := fun adj => ne (u y hy adj)
    simp [edge,this]),edge,ite_eq_left xa,one_mul] at q
  exact mem_carrier.mp ha q

omit [DecidableEq V] in
lemma Balanced.no_cosingle (b : Balanced G S w) (hx : x ∉ S) :
    hit G (carrier w) x ≠ ((carrier w).card : ℤ) - 1 := by
  intro e
  have r : ((carrier w).filter fun a => ¬ G.Adj x a).card = 1 := by
    rw [hit_card] at e
    have := card_filter_add_card_filter_not (s := carrier w) (p := G.Adj x)
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp r
  have m := mem_filter.mp (ha.symm ▸ mem_singleton_self a :
    a ∈ (carrier w).filter fun y => ¬ G.Adj x y)
  have z : ∑ y, (1 - edge G x y) * w y = 0 := by
    simp only [sub_mul,one_mul,sum_sub_distrib,b.zero,b.outside x hx,sub_zero]
  rw [← row_on_carrier,sum_eq_single_of_mem a m.1 (fun y hy ne => by
    have j : G.Adj x y := by
      by_contra q
      have v : y ∈ (carrier w).filter fun t => ¬ G.Adj x t := mem_filter.mpr ⟨hy,q⟩
      rw [ha,mem_singleton] at v
      exact ne v
    simp [edge,j]),edge,ite_eq_right m.2,sub_zero,one_mul] at z
  exact mem_carrier.mp m.1 z

omit [DecidableEq V] in
lemma Balanced.support_two (b : Balanced G S w) (hw : w ≠ 0) : 2 ≤ (carrier w).card := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hw
  have m : x ∈ carrier w := mem_carrier.mpr hx
  by_contra! h
  have er : carrier w = {x} := eq_singleton_iff_unique_mem.mpr
    ⟨m,fun y hy => card_le_one.mp (by omega) y hy x m⟩
  have s := row_on_carrier w (fun _ => 1)
  simp only [er,sum_singleton,one_mul,b.zero] at s
  exact hx s

end Conway99.Transport
