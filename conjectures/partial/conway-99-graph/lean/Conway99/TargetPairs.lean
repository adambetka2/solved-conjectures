module

public import Conway99.TargetBounds

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
variable {S H T : Finset V} {x y : V}

lemma degree_cover (h : G.IsSRGWith 99 14 1 2) (hx : x ∉ T)
    (out : ∀ i ∉ S, G.Adj i x → ∃ j ∈ T, G.Adj i j) :
    14 ≤ hit G S x + 2 * (T.card : ℤ) := by
  have B (i : V) :
      edge G x i ≤ mark S i * edge G x i + hit G {x} i * hit G T i := by
    have q := hit_nonneg (G := G) T i
    have e : hit G {x} i = edge G x i := by rw [hit,sum_singleton,Rigidity.symm]
    rw [e]
    by_cases v : G.Adj i x
    · rw [edge,ite_eq_left v.symm]
      by_cases d : i ∈ S
      · simp [mark,d,q]
      obtain ⟨j,hj,hij⟩ := out i d v
      have z := (hit_zero (G := G) (x := i) (T := T) · hj hij)
      rw [mark_zero S d]
      have : hit G T i ≠ 0 := z
      omega
    · have a : ¬ G.Adj x i := fun e => v e.symm
      simp [edge,a]
  have z := sum_le_sum (s := univ) (fun i _ => B i)
  rw [degree h,sum_add_distrib,sum_mark,moment h,disjoint_iff_inter_eq_empty.mp
    (disjoint_singleton_left.mpr hx),card_empty,card_singleton] at z
  change 14 ≤ hit G S x + _ at z
  norm_num at z
  linarith [mass_nonneg (G := G) {x} T]

def Paired (G : _root_.SimpleGraph V) (S H : Finset V) : Prop :=
  ∀ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ∀ z ∉ S, (G.Adj z x ↔ G.Adj z y)

omit [Fintype V] [DecidableEq V] in
lemma Paired.no_single (p : Paired G S H) (hx : x ∉ S) : hit G H x ≠ 1 := by
  intro e
  obtain ⟨u,hu,xu,f⟩ := hit_one e
  obtain ⟨v,hv,uv,r⟩ := p u hu
  exact uv (f v hv ((r x hx).mp xu)).symm

lemma Paired.dense (p : Paired G S H) (h : G.IsSRGWith 99 14 1 2) :
    ∀ x ∈ H, 12 ≤ hit G S x := by
  intro x hx
  obtain ⟨y,_,xy,r⟩ := p x hx
  have t := degree_cover h (S := S) (x := x) (T := {y}) (by simpa) fun i hi e =>
    ⟨y,mem_singleton_self _,(r i hi).mp e⟩
  rw [card_singleton] at t
  omega

lemma Paired.no_two (p : Paired G S H) (h : G.IsSRGWith 99 14 1 2)
    (big : 3 ≤ H.card) (sm : S.card < 40) (hx : x ∉ S) :
    hit G H x ≠ 2 := by
  intro e
  let P := H.filter (G.Adj x)
  let N := H.filter fun a => ¬ G.Adj x a
  have a : P.card = 2 := by rw [hit_card] at e; unfold P; omega
  have b : 0 < N.card := by
    have z : P.card + N.card = H.card := card_filter_add_card_filter_not (G.Adj x)
    omega
  have pp : Paired G S P := by
    intro u hu
    obtain ⟨t,z⟩ := mem_filter.mp hu
    obtain ⟨v,hv,uv,f⟩ := p u t
    exact ⟨v,mem_filter.mpr ⟨hv,(f x hx).mp z⟩,uv,f⟩
  obtain ⟨u,hu⟩ := card_pos.mp b
  obtain ⟨t,z⟩ := mem_filter.mp hu
  obtain ⟨v,hv,uv,f⟩ := p u t
  have pn : Paired G S {u,v} := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact ⟨v,by simp,uv,f⟩
    · exact ⟨u,by simp,uv.symm,fun i hi => (f i hi).symm⟩
  have dis : Disjoint P {u,v} := by
    rw [disjoint_left]
    intro i hi hj
    have g := (mem_filter.mp hi).2
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact z g
    · exact z ((f x hx).mpr g)
  exact (not_le.mpr sm) (pair_limit h dis a (by simp [uv])
    (fun _ hi => ⟨pp.no_single hi,pn.no_single hi⟩))

lemma Paired.bound (p : Paired G S H) (h : G.IsSRGWith 99 14 1 2) (sub : H ⊆ S)
    (ms : S.card ≤ 70) (m1 : S.card ≤ H.card + 35) (m2 : 3 * S.card ≤ H.card + 140) :
    H.card ≤ 2 ∨ (H.card = 3 ∧ S.card = 38) := by
  have d := p.dense h
  by_cases e : H.card ≤ 2
  · exact Or.inl e
  right
  have a : 3 ≤ (H.card : ℤ) := by omega
  have b : (S.card : ℤ) ≤ 70 := by omega
  have c : (S.card : ℤ) ≤ (H.card : ℤ) + 35 := by omega
  have f : 3 * (S.card : ℤ) ≤ (H.card : ℤ) + 140 := by omega
  have j : (H.card : ℤ) ≤ S.card := by exact_mod_cast card_le_card sub
  by_cases sm : (H.card : ℤ) ≤ 4
  · have u := three_limit h sub (fun _ hx =>
      ⟨p.no_single hx,p.no_two h (by omega) (by omega) hx⟩)
    have l : (H.card : ℤ) = 3 := by
      by_contra v
      have g : (H.card : ℤ) = 4 := by omega
      nlinarith
    rw [l] at u
    norm_num at u
    omega
  exfalso
  by_cases q : (H.card : ℤ) ≤ 7
  · have cov : 12 * (H.card : ℤ) ≤ mass G S H := by
      rw [mass_symm]
      simpa [mass,mul_comm] using sum_le_sum (s := H) (f := fun _ => (12:ℤ)) d
    have B (x : V) (hx : x ∉ S) : 3 * hit G H x - hit G H x * hit G H x ≤ 1 * hit G H x := by
      rcases lt_or_gt_of_ne (p.no_single hx) with t|t <;> nlinarith
    obtain ⟨l,u⟩ := union_limits h sub 1 B
    nlinarith [show 5 ≤ (H.card : ℤ) by omega]
  by_cases r : (H.card : ℤ) ≤ 14
  · have g := target_moment h d 3 (by decide)
    nlinarith [show 8 ≤ (H.card : ℤ) by omega]
  by_cases l : (H.card : ℤ) ≤ 20
  · have g := target_moment h d 4 (by decide)
    nlinarith [show 15 ≤ (H.card : ℤ) by omega]
  have k : (H.card : ℤ) ≤ 54 := by
    by_contra! t
    nlinarith [large_degree h sub d,show 55 ≤ (S.card : ℤ) by omega]
  have g := target_quadratic h (H := H) (by omega) d
  nlinarith [show 21 ≤ (H.card : ℤ) by omega,
    mul_le_mul_of_nonneg_right f (show 0 ≤ (H.card : ℤ) + 6 by omega)]

end Conway99.Transport
