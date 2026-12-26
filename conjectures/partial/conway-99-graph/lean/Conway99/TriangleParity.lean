module

public import Conway99.RootAxes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

variable {c : V → ZMod 2}

def TriangleParity (G : SimpleGraph V) (c : V → ZMod 2) : Prop :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c y + c z = c x

def lit (c : V → ZMod 2) := univ.filter fun x => c x ≠ 0

omit [DecidableEq V] in
lemma mem_lit : x ∈ lit c ↔ c x ≠ 0 := by simp [lit]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma TriangleParity.add {b : V → ZMod 2} (p : TriangleParity G c) (q : TriangleParity G b) :
    TriangleParity G (c+b) := by
  intro x y z u v w
  simp only [Pi.add_apply, add_add_add_comm (c y) (b y),p u v w,q u v w]

lemma Root.star_sum {full : Bool} (r : Root G x full) {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ y ∈ G.neighborFinset x, f y = ∑ i, (f (r.pt i true) + f (r.pt i false)) := by
  let p : Node × Bool → V := fun t => r.pt t.1 t.2
  have pf : Function.Injective p := fun _ _ e => Prod.ext (r.inj e).1 (r.inj e).2
  have b : G.neighborFinset x = univ.image p := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset,mem_image,mem_univ,true_and]
    constructor
    · intro t
      obtain ⟨i,s,e⟩ := r.onto _ t
      exact ⟨(i,s),e⟩
    · rintro ⟨t,rfl⟩
      exact r.touch _ _
  rw [b,sum_image pf.injOn,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,p]

omit [DecidableEq V] in
lemma TriangleParity.star (p : TriangleParity G c) (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ y ∈ G.neighborFinset x, c y = c x := by
  classical
  obtain ⟨r⟩ := any_chart h x
  have s (i : Node) : c (r.pt i true) + c (r.pt i false) = c x :=
    p (r.touch i true) (r.touch i false) (r.flip i true)
  rw [r.star_sum]
  simp only [s,sum_const,card_univ,nsmul_eq_mul]
  have k : (Fintype.card Node : ZMod 2) = 1 := by decide
  rw [k,one_mul]

omit [DecidableEq V] in
lemma TriangleParity.total_zero (p : TriangleParity G c) (h : G.IsSRGWith 99 14 1 2) :
    ∑ x, c x = 0 := by
  calc
    _ = ∑ x, ∑ y, if G.Adj x y then c y else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, ← p.star h x]
      congr
      ext
      simp
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun y _ => ?_
      simp_rw [G.adj_comm (v := y)]
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have E : univ.filter (G.Adj y) = G.neighborFinset y := by ext; simp
      rw [E,SimpleGraph.card_neighborFinset_eq_degree,h.regular y]
      have k : (14 : ZMod 2) = 0 := by decide
      simp [k]

lemma TriangleParity.inside (p : TriangleParity G c) (h : G.IsSRGWith 99 14 1 2)
    (b : x ∈ lit c) : hit G (lit c) x = 7 := by
  obtain ⟨r⟩ := any_chart h x
  have s (i : Node) : mark (lit c) (r.pt i true) + mark (lit c) (r.pt i false) = 1 := by
    have e : c (r.pt i true) + c (r.pt i false) ≠ 0 := by
      rw [p (r.touch i true) (r.touch i false) (r.flip i true)]
      exact mem_lit.mp b
    have I : ∀ a b : ZMod 2, a+b ≠ 0 →
        (if a ≠ 0 then (1:ℤ) else 0) + (if b ≠ 0 then 1 else 0) = 1 := by decide
    simp only [mark,mem_lit]
    exact I _ _ e
  have e : hit G (lit c) x = ∑ y ∈ G.neighborFinset x, mark (lit c) y := by
    simp only [hit,edge,mark,← sum_filter]
    congr 1
    ext y
    simp [and_comm]
  rw [e,r.star_sum]
  simp only [s,sum_const,card_univ]
  decide

lemma TriangleParity.outside_moments (p : TriangleParity G c) (h : G.IsSRGWith 99 14 1 2) :
    (∑ x ∈ (lit c)ᶜ, hit G (lit c) x) = 7 * (lit c).card ∧
    (∑ x ∈ (lit c)ᶜ, hit G (lit c) x ^ 2) = 2 * (lit c).card * ((lit c).card - (22:ℤ)) := by
  let S := lit c
  have E : mass G S S = 7 * S.card := by
    unfold mass
    rw [sum_congr rfl (g := fun _ => 7) (fun _ m => p.inside h m)]
    simp [S,mul_comm]
  have F : (∑ x ∈ S, hit G S x * hit G S x) = 49 * S.card := by
    rw [sum_congr rfl (g := fun _ => 49) (fun _ m => by rw [p.inside h m]; decide)]
    simp [S,mul_comm]
  have U := sum_add_sum_compl S (hit G S)
  have W := sum_add_sum_compl S (fun x => hit G S x * hit G S x)
  rw [total h S] at U
  rw [F,moment h S S,inter_self,E] at W
  change mass G S S + _ = _ at U
  rw [E] at U
  change (∑ x ∈ Sᶜ, hit G S x) = 7 * S.card ∧
    (∑ x ∈ Sᶜ, hit G S x ^ 2) = 2 * S.card * (S.card - (22:ℤ))
  simp only [sq]
  constructor <;> linarith

theorem TriangleParity.weight (p : TriangleParity G c) (h : G.IsSRGWith 99 14 1 2)
    (n : c ≠ 0) : 36 ≤ (lit c).card ∧ (lit c).card ≤ 60 := by
  have t : 0 < ((lit c).card : ℤ) := by
    have d : ∃ x, c x ≠ 0 := Function.ne_iff.mp n
    exact_mod_cast card_pos.mpr (d.imp fun _ m => mem_lit.mpr m)
  have m := p.outside_moments h
  have u := sum_mul_sq_le_sq_mul_sq (lit c)ᶜ (fun _ => (1:ℤ)) (hit G (lit c))
  simp only [one_mul,one_pow,m.1,m.2,sum_const,nsmul_eq_mul,mul_one] at u
  have a : ((lit c)ᶜ.card : ℤ) = 99 - (lit c).card := by
    rw [card_compl,h.card,Nat.cast_sub (h.card ▸ card_le_univ _)]
    norm_num
  rw [a] at u
  have z : (0:ℤ) ≤ ((lit c).card - (36:ℤ)) * (121-2*(lit c).card) := by
    apply nonneg_of_mul_nonneg_right _ t
    linarith
  constructor
  · by_contra q
    have k : ((lit c).card : ℤ) ≤ 35 := by omega
    exact (not_lt_of_ge z) (mul_neg_of_neg_of_pos (by omega) (by omega))
  · by_contra q
    exact (not_lt_of_ge z) (mul_neg_of_pos_of_neg (by omega) (by omega))

lemma parity_pair (b : ZMod 2) : b + b = 0 := by revert b; decide

lemma TriangleParity.remote_zero (p : TriangleParity G c) (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ y ∈ across G x, c y = 0 := by
  have E : ∀ y, c y =
      (if y = x then c x else 0) + (if G.Adj x y then c y else 0) +
      (if x ≠ y ∧ ¬ G.Adj x y then c y else 0) := by
    intro y
    by_cases v : x = y
    · subst y
      simp
    by_cases q : G.Adj x y <;> simp [v,Ne.symm v,q]
  have z := sum_congr (s₁ := univ) rfl (fun y _ => E y)
  have f : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  simp only [p.total_zero h,sum_add_distrib,← sum_filter,f,p.star h x] at z
  simpa [filter_eq',across,parity_pair] using z.symm

end Conway99.Cells
