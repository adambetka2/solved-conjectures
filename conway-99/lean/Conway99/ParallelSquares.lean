module

public import Conway99.SignedTransport

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Conway99.Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B : Matrix V V ℤ} {x y : V}

def reach (B : Matrix V V ℤ) (x : V) := univ.filter fun y => (B * B) x y = 2

structure Cyclic (G : SimpleGraph V) [DecidableRel G.Adj] (B : Matrix V V ℤ) : Prop where
  nn : ∀ x y, 0 ≤ B x y
  edges : ∀ x y, B x y + B y x = edge G x y
  out : ∀ x, ∑ y, B x y = 7
  tri : ∀ x y, B y x ≤ (B * B) x y

structure Flat (B : Matrix V V ℤ) (x : V) : Prop where
  pos : ∀ y, (B * B) x y = B y x + 2 * mark (reach B x) y
  neg : ∀ y, (Bᵀ * Bᵀ) x y = B x y + 2 * mark (reach Bᵀ x) y
  comm : ∀ y, (B * Bᵀ) x y = (Bᵀ * B) x y

omit [DecidableEq V] in
lemma back (b : Cyclic G B) (h : G.IsSRGWith 99 14 1 2) : Cyclic G Bᵀ where
  nn x y := b.nn y x
  edges x y := by simpa [add_comm] using b.edges x y
  out x := by
    have e := sum_congr (s₁ := univ) rfl (fun y _ => b.edges x y)
    rw [sum_add_distrib, b.out, degree h] at e
    simp only [transpose_apply]
    linarith
  tri x y := by
    rw [← transpose_mul]
    exact b.tri y x

lemma turn (a : Flat B x) : Flat Bᵀ x where
  pos := a.neg
  neg := by simpa using a.pos
  comm := by simpa using fun y => (a.comm y).symm

omit [DecidableEq V] in
lemma binary (b : Cyclic G B) (x y : V) : B x y = 0 ∨ B x y = 1 := by
  have e := b.edges x y
  unfold edge at e
  have := b.nn x y
  have := b.nn y x
  split at e <;> omega

omit [DecidableEq V] in
lemma arc (b : Cyclic G B) (p : 0 < B x y) : G.Adj x y := by
  by_contra n
  have e := b.edges x y
  simp [edge,n] at e
  linarith [b.nn y x]

lemma sq_sum (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (x y : V) :
    (B * B) x y + (B * Bᵀ) x y + (Bᵀ * B) x y + (Bᵀ * Bᵀ) x y =
      (if x = y then 12 else 0) + 2 - edge G x y := by
  rw [← pair h x y]
  simp only [Matrix.mul_apply, transpose_apply, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← b.edges z x, ← b.edges z y]
  ring

omit [DecidableEq V] in
lemma zero_diag (b : Cyclic G B) (x : V) : (B * B) x x = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun y _ => ?_
  have e := b.edges x y
  rcases binary b x y with q|q
  · rw [q,zero_mul]
  · have a := arc b (show 0 < B x y by omega)
    simp [q,edge,a] at e
    rw [e,mul_zero]

omit [DecidableEq V] in
lemma prod_nn {D : Matrix V V ℤ} (b : Cyclic G B) (d : Cyclic G D) (x y : V) :
    0 ≤ (B * D) x y := by
  rw [Matrix.mul_apply]
  exact sum_nonneg fun z _ => mul_nonneg (b.nn x z) (d.nn z y)

lemma apart (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (p : y ∈ reach B x) :
    x ≠ y ∧ ¬G.Adj x y ∧ B x y = 0 ∧ B y x = 0 ∧ (Bᵀ * Bᵀ) x y = 0 ∧
    (B * Bᵀ) x y = 0 ∧ (Bᵀ * B) x y = 0 := by
  have r := (mem_filter.mp p).2
  have n : x ≠ y := by rintro rfl; rw [zero_diag b] at r; omega
  have s := sq_sum h b x y
  rw [ite_eq_right n] at s
  have d := back b h
  have := prod_nn b d x y
  have := prod_nn d b x y
  have := prod_nn d d x y
  have := b.nn x y
  have := b.nn y x
  have e := b.edges x y
  unfold edge at e s
  by_cases u : G.Adj x y
  · rw [ite_eq_left u] at s; exfalso; omega
  · rw [ite_eq_right u] at e s; refine ⟨n,u,?_⟩; omega

lemma reach_count (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (a : Flat B x) :
    (reach B x).card = 21 := by
  have e : (∑ y, ∑ z, B x z * B z y) = ∑ y, (Bᵀ x y + 2 * mark (reach B x) y) :=
    sum_congr rfl fun y _ => a.pos y
  rw [sum_add_distrib, ← mul_sum, mark_sum, (back b h).out x, sum_comm] at e
  simp_rw [← mul_sum, b.out] at e
  rw [← sum_mul, b.out] at e
  omega

def outs (B : Matrix V V ℤ) (x : V) := univ.filter fun y => B x y = 1

omit [DecidableEq V] in
lemma out_count (b : Cyclic G B) (x : V) : (outs B x).card = 7 := by
  have e := b.out x
  rw [sum_congr rfl (g := fun y => if B x y = 1 then 1 else 0)
    (fun y _ => by rcases binary b x y with q|q <;> simp [q]),
    ← sum_filter, sum_const, nsmul_eq_mul] at e
  unfold outs
  omega

omit [DecidableEq V] in
lemma out_arc (b : Cyclic G B) {u : V} (m : u ∈ outs B y) : G.Adj y u :=
  arc b (by rw [(mem_filter.mp m).2]; norm_num)

lemma target_hit (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (p : y ∈ reach B x) :
    hit G (outs Bᵀ y) x = 2 := by
  have e : hit G (outs Bᵀ y) x = (B * B) x y + (Bᵀ * B) x y := by
    unfold hit outs
    rw [sum_filter, Matrix.mul_apply, Matrix.mul_apply, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    simp only [transpose_apply]
    rcases binary b z y with q|q <;> simp [q,b.edges]
  rw [e,(mem_filter.mp p).2,(apart h b p).2.2.2.2.2.2]
  norm_num

lemma source_hit (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (p : y ∈ reach Bᵀ x) :
    hit G (outs B y) x = 2 := by
  simpa using target_hit h (back b h) p

lemma reach_fans (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (R : Finset V) (y : V) :
    fan G R (reach B) y 7 ∧ fan G R (reach Bᵀ) y 7 := by
  constructor
  · exact ⟨outs Bᵀ y, out_count (back b h) y, fun _ m => out_arc (back b h) m,
      fun _ _ p => ⟨(apart h b p).1,target_hit h b p⟩⟩
  · exact ⟨outs B y, out_count b y, fun _ m => out_arc b m,
      fun _ _ p => ⟨(apart h (back b h) p).1,source_hit h b p⟩⟩

lemma restricted_fan (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (R : Finset V)
    {z : V} (e : 0 < B z y) :
    fan G (R.filter (fun x => y ∈ reach B x)) (reach Bᵀ) z 6 := by
  have m : y ∈ outs B z := mem_filter.mpr ⟨mem_univ _,by rcases binary b z y with w|w <;> omega⟩
  refine ⟨(outs B z).erase y, by rw [card_erase_of_mem m,out_count b],
    fun _ n => out_arc b (mem_of_mem_erase n), ?_⟩
  intro x r p
  refine ⟨(apart h (back b h) p).1, ?_⟩
  have l := source_hit h b p
  have t := (apart h b (mem_filter.mp r).2).2.1
  unfold hit at l ⊢
  rw [← add_sum_erase _ _ m, show edge G x y = 0 by simp [edge,t],zero_add] at l
  exact l

lemma cubic (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (x y : V) :
    (B * B * B) x y + (B * B * Bᵀ) x y + (B * Bᵀ * B) x y + (B * Bᵀ * Bᵀ) x y =
      12 * B x y + 14 - (B * B) x y - (B * Bᵀ) x y := by
  have e : ∀ z, B x z * (B * B) z y + B x z * (B * Bᵀ) z y +
      B x z * (Bᵀ * B) z y + B x z * (Bᵀ * Bᵀ) z y =
      (if z = y then 12 * B x z else 0) + 2 * B x z -
      B x z * B z y - B x z * Bᵀ z y := by
    intro z
    have q := sq_sum h b z y
    rw [← b.edges z y] at q
    rw [transpose_apply]
    by_cases w : z = y
    · rw [ite_eq_left w] at q ⊢
      linarith [congrArg (fun t => B x z * t) q]
    · rw [ite_eq_right w] at q ⊢
      linarith [congrArg (fun t => B x z * t) q]
  have l := sum_congr (s₁ := univ) rfl (fun z _ => e z)
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,b.out] at l
  simp only [Matrix.mul_assoc]
  exact l


lemma third (a : Flat B x) (D : Matrix V V ℤ) (y : V) :
    (B * B * D) x y = (Bᵀ * D) x y + 2 * flow D (reach B x) y := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  unfold flow
  simp_rw [a.pos,add_mul, mul_assoc]
  simp only [mark, ite_mul, one_mul, zero_mul, sum_add_distrib, ← mul_sum, ← sum_filter]
  rw [show univ.filter (· ∈ reach B x) = reach B x by ext; simp]
  rfl

lemma interchange (a : Flat B x) (D : Matrix V V ℤ) (y : V) :
    (B * Bᵀ * D) x y = (Bᵀ * B * D) x y := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [a.comm]

lemma swap_last (a : Flat B y) (D : Matrix V V ℤ) (x : V) :
    (D * B * Bᵀ) x y = (D * Bᵀ * B) x y := by
  change (D * B * Bᵀ)ᵀ y x = (D * Bᵀ * B)ᵀ y x
  simp only [transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
  exact interchange a Dᵀ x

lemma local_laws (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B)
    (a : Flat B x) (p : y ∈ reach B x) :
    let i := flow B (reach B x) y
    let o := flow Bᵀ (reach B x) y
    let j := flow B (reach Bᵀ x) y
    let k := flow Bᵀ (reach Bᵀ x) y
    i + o = j + k ∧ o + k ≤ 5 ∧
    (Flat B y → i + 2 * o + j = 5 ∧ o + 2 * j + k = 5) := by
  obtain ⟨_,_,xy,yx,w,u,v⟩ := apart h b p
  have t := (mem_filter.mp p).2
  have l := cubic h b x y
  have r := cubic h (back b h) x y
  have d := cubic h b y x
  have tr : ∀ M : Matrix V V ℤ, M y x = Mᵀ x y := fun _ => rfl
  rw [tr (B * B * B),tr (B * B * Bᵀ),tr (B * Bᵀ * B),tr (B * Bᵀ * Bᵀ),
    tr (B * B),tr (B * Bᵀ)] at d
  simp only [transpose_mul,transpose_transpose,← Matrix.mul_assoc] at d
  simp only [transpose_transpose,transpose_apply] at r
  have e := third a B y
  have f := third a Bᵀ y
  have g := third (turn a) B y
  have j := third (turn a) Bᵀ y
  simp only [transpose_transpose] at g j
  have m := interchange a B y
  have n := interchange a Bᵀ y
  have q : (B * B) x y ≤ (B * Bᵀ * Bᵀ) x y := by
    rw [Matrix.mul_assoc,Matrix.mul_apply,Matrix.mul_apply]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ((back b h).tri z y) (b.nn x z)
  dsimp only
  refine ⟨by linarith, by linarith, ?_⟩
  intro ay
  have s := swap_last ay B x
  have z := swap_last ay Bᵀ x
  constructor <;> linarith

def middle (B : Matrix V V ℤ) (x y : V) :=
  (reach B x).filter (fun v => B v y = 1)

omit [DecidableEq V] in
lemma mid_card (b : Cyclic G B) (x y : V) :
    ((middle B x y).card : ℤ) = flow B (reach B x) y := by
  unfold flow middle
  rw [sum_congr rfl (g := fun z => if B z y = 1 then 1 else 0)
    (fun z _ => by rcases binary b z y with w|w <;> simp [w]),
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

omit [DecidableEq V] in
lemma step_bound {D : Matrix V V ℤ} (b : Cyclic G B) (d : Cyclic G D) (x u y : V) :
    B x u * D u y ≤ (B * D) x y := by
  rw [Matrix.mul_apply]
  exact single_le_sum (f := fun z => B x z * D z y)
    (fun z _ => mul_nonneg (b.nn x z) (d.nn z y)) (mem_univ u)

lemma middle_hit (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B)
    (a : Flat B x) (q : (Bᵀ * B) x y = 0)
    {u : V} (mu : u ∈ middle Bᵀ y x) : hit G (middle B x y) u = 2 := by
  obtain ⟨pu, xu⟩ := mem_filter.mp mu
  change B x u = 1 at xu
  have d := back b h
  have l : (B * B) u y = 2 := by
    have e := (mem_filter.mp pu).2
    rw [← transpose_mul] at e
    exact e
  have sub : middle B x y ⊆ outs Bᵀ y := by
    intro v m
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  have low : (B * B) u y ≤ hit G (middle B x y) u := by
    rw [Matrix.mul_apply, hit, ← sum_filter_of_ne (s := univ)
      (p := fun v => v ∈ middle B x y) (f := fun v => B u v * B v y) (by
        intro v _ nv
        have uv : B u v = 1 := (binary b u v).resolve_left (left_ne_zero_of_mul nv)
        have vy : B v y = 1 := (binary b v y).resolve_left (right_ne_zero_of_mul nv)
        have j := step_bound b b x u v
        have k := step_bound d b x v y
        change B v x * B v y ≤ _ at k
        rw [q,vy,mul_one] at k
        rw [xu,uv,a.pos] at j
        by_contra e
        have r : v ∉ reach B x := fun t => e (mem_filter.mpr ⟨t,vy⟩)
        rw [mark_zero _ r] at j
        omega), show univ.filter (· ∈ middle B x y) = middle B x y by ext; simp]
    refine sum_le_sum fun v m => ?_
    have e := b.edges u v
    rw [(mem_filter.mp m).2,mul_one]
    linarith [b.nn v u]
  have up : hit G (middle B x y) u ≤ hit G (outs Bᵀ y) u :=
    sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => by unfold edge; split <;> norm_num)
  rw [l] at low
  have r : y ∈ reach B u := mem_filter.mpr ⟨mem_univ _,l⟩
  linarith [target_hit h b r]

lemma cycle_bound (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B)
    (a : Flat B x) (c : Flat B y) (q : (Bᵀ * B) x y = 0)
    (r : (B * Bᵀ) x y = 0) :
    flow B (reach B x) y = 0 ∨ 3 ≤ flow B (reach B x) y := by
  have d := back b h
  have n : y ∉ middle Bᵀ y x := by
    intro m
    have e := (mem_filter.mp (mem_filter.mp m).1).2
    rw [zero_diag d] at e
    omega
  have l := fan_bound h y (middle B x y) (middle Bᵀ y x)
    (fun z m => (out_arc d (y := y) (u := z)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩)))
    n (fun u m => middle_hit h b a q m)
  have f := third a B y
  have g := third (turn c) Bᵀ x
  rw [transpose_transpose] at g
  have e : (Bᵀ * Bᵀ * Bᵀ) y x = (B * B * B) x y := by
    rw [← transpose_mul, ← transpose_mul, transpose_apply,Matrix.mul_assoc]
  have z : (B * Bᵀ) y x = (B * Bᵀ) x y := by
    conv => lhs; change (B * Bᵀ)ᵀ x y
    rw [transpose_mul,transpose_transpose]
  rw [e,z,r] at g
  rw [q] at f
  have eq : flow Bᵀ (reach Bᵀ y) x = flow B (reach B x) y := by linarith
  rw [mid_card b,mid_card d,eq] at l
  have non : 0 ≤ flow B (reach B x) y := sum_nonneg fun v _ => b.nn v y
  by_contra! p
  have pos : 0 < flow B (reach B x) y := by omega
  nlinarith [mul_neg_of_pos_of_neg pos (sub_neg.mpr p.2)]

lemma side_of_flat (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B)
    (S : Finset V) (a : Flat B x) (good : ∀ y ∈ Sᶜ, Flat B y) :
    side S (reach B x) (reach Bᵀ x) B := by
  intro y p
  have d := back b h
  obtain ⟨bal,bud,laws⟩ := local_laws h b a p
  refine ⟨sum_nonneg fun z _ => b.nn z y, sum_nonneg fun z _ => b.nn y z,
    sum_nonneg fun z _ => b.nn z y,bal,bud,?_⟩
  intro n
  have c := good y (mem_compl.mpr n)
  obtain ⟨_,_,_,_,_,u,v⟩ := apart h b p
  have w := cycle_bound h d (turn a) (turn c)
  rw [transpose_transpose] at w
  exact ⟨(laws c).1,(laws c).2,cycle_bound h b a c v u,w u v⟩

theorem defect_mass (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B)
    (S : Finset V) (good : ∀ x ∈ Sᶜ, Flat B x) :
    16632 ≤ 546 * (S.card : ℤ) + 15 * mass G S S := by
  refine transport_bound h S (reach B) (reach Bᵀ) B b.nn b.edges
    (fun x m => side_of_flat h b S (good x m) good) ?_ ?_
    (fun y _ => (reach_fans h b Sᶜ y).1)
    (fun y _ => (reach_fans h b Sᶜ y).2)
    (fun _ _ _ _ e => restricted_fan h b Sᶜ e)
  · intro x m
    have w := side_of_flat h (back b h) S (turn (good x m))
      (fun y n => turn (good y n))
    rw [transpose_transpose] at w
    exact w
  · intro x m
    rw [reach_count h b (good x m),reach_count h (back b h) (turn (good x m))]

theorem parallel_defects (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B)
    (S : Finset V) (good : ∀ x ∈ Sᶜ, Flat B x) : 27 ≤ S.card :=
  defect_lower h S (defect_mass h b S good)

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma through {C D : Matrix V V ℤ} (s : Finset V)
    (xs : ∀ u, C x u ≠ 0 → G.Adj x u) (sy : ∀ u, D u y ≠ 0 → G.Adj y u)
    (support : ∀ u, G.Adj x u → G.Adj y u → u ∈ s) :
    (C * D) x y = ∑ u ∈ s, C x u * D u y := by
  rw [Matrix.mul_apply]
  symm
  apply sum_subset (subset_univ _)
  intro u _ n
  by_contra v
  exact n (support u (xs u (left_ne_zero_of_mul v)) (sy u (right_ne_zero_of_mul v)))

omit [DecidableEq V] in
lemma one_parent (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    ∃ z, G.Adj x z ∧ G.Adj y z ∧ ∀ u, G.Adj x u → G.Adj y u → u = z := by
  have c := h.of_adj _ _ e
  rw [← Set.toFinset_card,card_eq_one] at c
  obtain ⟨z,hz⟩ := c
  have t : ∀ u, G.Adj x u ∧ G.Adj y u ↔ u = z := by
    intro u
    simpa [SimpleGraph.mem_commonNeighbors] using
      (show u ∈ (G.commonNeighbors x y).toFinset ↔ u ∈ ({z} : Finset V) by rw [hz])
  exact ⟨z,((t z).mpr rfl).1,((t z).mpr rfl).2,fun u a b => (t u).mp ⟨a,b⟩⟩

lemma two_parents (h : G.IsSRGWith 99 14 1 2) (n : x ≠ y) (e : ¬G.Adj x y) :
    ∃ u v, u ≠ v ∧ G.Adj x u ∧ G.Adj y u ∧ G.Adj x v ∧ G.Adj y v ∧
      ∀ z, G.Adj x z → G.Adj y z → z ∈ ({u,v} : Finset V) := by
  have c := h.of_not_adj n e
  rw [← Set.toFinset_card,card_eq_two] at c
  obtain ⟨u,v,ne,hu⟩ := c
  have t : ∀ z, G.Adj x z ∧ G.Adj y z ↔ z ∈ ({u,v} : Finset V) := by
    intro z
    rw [← hu]
    simp [SimpleGraph.mem_commonNeighbors]
  exact ⟨u,v,ne,((t u).mpr (by simp)).1,((t u).mpr (by simp)).2,
    ((t v).mpr (by simp)).1,((t v).mpr (by simp)).2,fun z a b => (t z).mp ⟨a,b⟩⟩

def cyclicEdges (G : SimpleGraph V) [DecidableRel G.Adj] (B : Matrix V V ℤ) :=
  (∀ i j, B i j = 0 ∨ B i j = 1) ∧ (∀ i j, B i j + B j i = edge G i j) ∧
  ∀ i j k, G.Adj i j → G.Adj j k → G.Adj k i → B i j = B j k

def parallelAt (G : SimpleGraph V) (B : Matrix V V ℤ) (x : V) :=
  ∀ u y v, x ≠ y → u ≠ v → G.Adj x u → G.Adj u y → G.Adj y v → G.Adj v x →
    B x u = B v y

omit [Fintype V] [DecidableEq V] in
lemma edge_arc (b : cyclicEdges G B) (e : B x y ≠ 0) : G.Adj x y := by
  by_contra n
  have a := b.2.1 x y
  simp [edge,n] at a
  have := b.1 y x
  have := b.1 x y
  omega

omit [Fintype V] [DecidableEq V] in
lemma flip_edges (b : cyclicEdges G B) : cyclicEdges G Bᵀ :=
  ⟨fun i j => b.1 j i,fun i j => by simpa [add_comm] using b.2.1 i j,
   fun i j k a c d => (b.2.2 k j i c.symm a.symm d.symm).symm⟩

omit [DecidableEq V] in
lemma cycle_count (h : G.IsSRGWith 99 14 1 2) (b : cyclicEdges G B) (x y : V) :
    (∑ z, B x z * B z y * B y x) = B y x := by
  by_cases n : B y x = 0
  · simp [n]
  have e := (edge_arc b n).symm
  obtain ⟨z,u,v,t⟩ := one_parent h e
  have f : (B * B) x y = B x z * B z y := by
    rw [through (G := G) {z} (fun _ q => edge_arc b q) (fun _ q => (edge_arc b q).symm)
      (fun a l r => mem_singleton.mpr (t a l r)),sum_singleton]
  rw [← sum_mul,← Matrix.mul_apply,f,b.2.2 x z y u v.symm e.symm,b.2.2 z y x v.symm e.symm u]
  rw [(b.1 y x).resolve_left n]; norm_num

omit [DecidableEq V] in
lemma directed (h : G.IsSRGWith 99 14 1 2) (b : cyclicEdges G B) : Cyclic G B where
  nn i j := by rcases b.1 i j with q|q <;> omega
  edges := b.2.1
  out i := by
    have e : ∑ j, B j i = ∑ j, B i j := by
      calc
        _ = ∑ j, ∑ k, B i k * B k j * B j i := sum_congr rfl fun j _ => (cycle_count h b i j).symm
        _ = ∑ k, B i k := by
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          have g := cycle_count h (flip_edges b) i k
          simp only [transpose_apply] at g
          refine Eq.trans ?_ g
          exact sum_congr rfl fun j _ => by ring
    have l := sum_congr (s₁ := univ) rfl (fun j _ => b.2.1 i j)
    rw [sum_add_distrib, degree h,e] at l
    omega
  tri i j := by
    have e := cycle_count h b i j
    rw [← sum_mul,← Matrix.mul_apply] at e
    rcases b.1 j i with a|a
    · rw [a,Matrix.mul_apply]
      exact sum_nonneg fun z _ => mul_nonneg (by have := b.1 i z; omega) (by have := b.1 z j; omega)
    · rw [a,mul_one] at e
      omega

omit [Fintype V] [DecidableEq V] in
lemma parallel_rev (b : cyclicEdges G B) (p : parallelAt G B x) : parallelAt G Bᵀ x := by
  intro u y v n m a c d e
  have l := b.2.1 x u
  have r := b.2.1 v y
  rw [edge,ite_eq_left a] at l
  rw [edge,ite_eq_left d.symm] at r
  simp only [transpose_apply]
  linarith [p u y v n m a c d e]

lemma edge_law (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (e : G.Adj x y) :
    (B * B) x y = B y x ∧ (B * Bᵀ) x y = 0 ∧ (Bᵀ * B) x y = 0 := by
  have d := back b h
  have l := sq_sum h b x y
  have r := b.edges x y
  rw [ite_eq_right e.ne,edge,ite_eq_left e] at l
  rw [edge,ite_eq_left e] at r
  have q : B x y ≤ (Bᵀ * Bᵀ) x y := d.tri x y
  have u := prod_nn b d x y
  have v := prod_nn d b x y
  have w := b.tri x y
  omega

lemma paired (h : G.IsSRGWith 99 14 1 2) (b : cyclicEdges G B)
    (p : parallelAt G B x) (y : V) :
    (B * B) x y = B y x + 2 * mark (reach B x) y ∧
    (B * Bᵀ) x y = (Bᵀ * B) x y := by
  have c := directed h b
  have d := back c h
  by_cases n : x = y
  · subst y
    have z := zero_diag c x
    have w : B x x = 0 := by
      have l := b.2.1 x x
      simp [edge] at l
      omega
    constructor
    · simp [mark,reach,z,w]
    · have eq : ∀ i j, B i j * B i j = B i j := by
        intro i j
        rcases b.1 i j with l|l <;> simp [l]
      simp only [Matrix.mul_apply,transpose_apply,eq]
      exact (c.out x).trans (d.out x).symm
  by_cases e : G.Adj x y
  · obtain ⟨z,u,v⟩ := edge_law h c e
    have r : y ∉ reach B x := fun m => (apart h c m).2.1 e
    rw [mark_zero _ r,z,u,v]
    simp
  obtain ⟨u,v,m,xu,yu,xv,yv,s⟩ := two_parents h n e
  have t := p u y v n m xu yu.symm yv xv.symm
  have t' := p v y u n m.symm xv yv.symm yu xu.symm
  have a : ∀ {C D : Matrix V V ℤ}, cyclicEdges G C → cyclicEdges G D →
      (C * D) x y = C x u * D u y + C x v * D v y := by
    intro C D f g
    rw [through (G := G) {u,v} (fun _ q => edge_arc f q) (fun _ q => (edge_arc g q).symm) s,
      sum_pair m]
  have z : B y x = 0 := by by_contra q; exact e (edge_arc b q).symm
  constructor
  · have f : (B * B) x y = 2 * (B x u * B x v) := by
      rw [a b b,← t,← t']; ring
    have g : B x u * B x v = 0 ∨ B x u * B x v = 1 := by
      rcases b.1 x u with l|l <;> simp [l,b.1 x v]
    rcases g with w|w <;> simp [mark,reach,f,w,z]
  · have r := parallel_rev b p u y v n m xu yu.symm yv xv.symm
    have r' := parallel_rev b p v y u n m.symm xv yv.symm yu xu.symm
    simp only [transpose_apply] at r r'
    rw [a b (flip_edges b),a (flip_edges b) b]
    simp only [transpose_apply]
    rw [t,t',r,r']
    ring

theorem square_mass (h : G.IsSRGWith 99 14 1 2) (b : cyclicEdges G B)
    (S : Finset V) (good : ∀ x ∈ Sᶜ, parallelAt G B x) :
    16632 ≤ 546 * (S.card : ℤ) + 15 * mass G S S := by
  apply defect_mass h (directed h b) S
  intro x m
  have d := paired h b (good x m)
  exact ⟨fun y => (d y).1,fun y => (paired h (flip_edges b) (parallel_rev b (good x m)) y).1,
    fun y => (d y).2⟩

theorem square_defects (h : G.IsSRGWith 99 14 1 2) (b : cyclicEdges G B)
    (S : Finset V) (good : ∀ x ∈ Sᶜ, parallelAt G B x) : 27 ≤ S.card :=
  defect_lower h S (square_mass h b S good)

inductive Step (G : SimpleGraph V) (S : Finset V) : V × V → V × V → Prop
  | triangle (x u y : V) : G.Adj x u → G.Adj u y → G.Adj y x → Step G S (x,u) (u,y)
  | square (x u y v : V) : x ∉ S → x ≠ y → u ≠ v → G.Adj x u → G.Adj u y →
      G.Adj y v → G.Adj v x → Step G S (x,u) (v,y)

def move (G : SimpleGraph V) (S : Finset V) (d e : V × V) :=
  Step G S d e ∨ Step G S d.swap e.swap

def orientedMove (T : V × V → V × V → Prop) (d e : V × V) :=
  T d e ∨ T d.swap e.swap

omit [DecidableEq V] in
lemma orient_classes (T : V × V → V × V → Prop)
    (no : ∀ i j, G.Adj i j → ¬ Relation.EqvGen (orientedMove T) (i,j) (j,i)) :
    ∃ D : Matrix V V ℤ, (∀ i j, D i j = 0 ∨ D i j = 1) ∧
      (∀ i j, D i j + D j i = edge G i j) ∧
      ∀ i j k l, G.Adj i j → G.Adj k l → T (i,j) (k,l) → D i j = D k l := by
  let f := Fintype.equivFin (V × V)
  let c := fun d : V × V => f (Quot.mk (orientedMove T) d).out
  have diff : ∀ i j, G.Adj i j → c (i,j) ≠ c (j,i) := by
    intro i j e eq
    have r := f.injective eq
    apply no i j e
    apply Quot.eqvGen_exact
    exact (Quot.out_eq _).symm.trans ((congrArg (Quot.mk (orientedMove T)) r).trans (Quot.out_eq _))
  let D : Matrix V V ℤ := Matrix.of fun i j =>
    if G.Adj i j ∧ c (i,j) < c (j,i) then 1 else 0
  have same : ∀ i j k l, G.Adj i j → G.Adj k l → T (i,j) (k,l) →
      D i j = D k l := by
    intro i j k l e a t
    have q : c (i,j) = c (k,l) :=
      congrArg (fun z : Quot (orientedMove T) => f z.out) (Quot.sound (Or.inl t))
    have r : c (j,i) = c (l,k) :=
      congrArg (fun z : Quot (orientedMove T) => f z.out)
        (Quot.sound (show orientedMove T (j,i) (l,k) from Or.inr t))
    simp [D,e,a,q,r]
  refine ⟨D,?_,?_,same⟩
  · intro i j
    simp only [D,Matrix.of_apply]
    split <;> simp
  · intro i j
    by_cases e : G.Adj i j
    · rcases lt_or_gt_of_ne (diff i j e) with l | l
      · simp [D,edge,e,e.symm,l,not_lt.mpr l.le]
      · simp [D,edge,e,e.symm,l,not_lt.mpr l.le]
    · simp [D,edge,e,show ¬ G.Adj j i from fun a => e a.symm]

theorem reversal_of_mass (h : G.IsSRGWith 99 14 1 2) (S : Finset V)
    (small : 546 * (S.card : ℤ) + 15 * mass G S S < 16632) :
    ∃ x u, G.Adj x u ∧ Relation.EqvGen (move G S) (x,u) (u,x) := by
  by_contra! no
  obtain ⟨D,bits,o,same⟩ := orient_classes (G := G) (Step G S) no
  have b : cyclicEdges G D :=
    ⟨bits,o,fun i j k e a d => same i j j k e a (.triangle i j k e a d)⟩
  have cnt := square_mass h b S (fun x hx u y v n m xu uy yv vx =>
    same x u v y xu yv.symm (.square x u y v (mem_compl.mp hx) n m xu uy yv vx))
  omega

theorem forced_reversal (h : G.IsSRGWith 99 14 1 2) (S : Finset V) (small : S.card ≤ 26) :
    ∃ x u, G.Adj x u ∧ Relation.EqvGen (move G S) (x,u) (u,x) := by
  apply reversal_of_mass h S
  by_contra! e
  have := defect_lower h S e
  omega

end Conway99.Transport
