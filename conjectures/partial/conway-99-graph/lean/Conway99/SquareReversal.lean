module

public import Conway99.ParallelSquares

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Conway99.Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B : Matrix V V ℤ} {x y z : V}

def exterior (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :=
  ((G.neighborFinset x).erase y).erase z

lemma other_corner (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) (a : G.Adj x z)
    (b : G.Adj y z) {u : V} (m : u ∈ exterior G x y z) :
    ∃! v, v ∈ exterior G y x z ∧ G.Adj u v := by
  simp only [exterior,mem_erase,SimpleGraph.mem_neighborFinset] at m ⊢
  obtain ⟨uz,uy,xu⟩ := m
  have n : ¬ G.Adj y u := by
    intro yu
    obtain ⟨_,_,_,t⟩ := one_parent h e
    exact uz ((t u xu yu).trans (t z a b).symm)
  obtain ⟨v,w,vw,yv,uv,yw,uw,f⟩ := two_parents h uy.symm n
  have t : ∃ v, v ≠ x ∧ G.Adj y v ∧ G.Adj u v ∧
      ∀ p, G.Adj y p → G.Adj u p → p ≠ x → p = v := by
    have r := f x e.symm xu.symm
    simp only [mem_insert,mem_singleton] at f r
    rcases r with r|r
    · subst v
      exact ⟨w,vw.symm,yw,uw,fun p g j np => (f p g j).resolve_left np⟩
    · subst w
      exact ⟨v,vw,yv,uv,fun p g j np => (f p g j).resolve_right np⟩
  obtain ⟨v,vx,yv,uv,t⟩ := t
  have vz : v ≠ z := by
    rintro rfl
    obtain ⟨_,_,_,l⟩ := one_parent h a
    exact uy ((l u xu uv.symm).trans (l y e b.symm).symm)
  exact ⟨v,⟨⟨vz,vx,yv⟩,uv⟩,fun p d => t p d.1.2.2 d.2 d.1.2.1⟩

def net (B : Matrix V V ℤ) (x y : V) := B x y - B y x
def divergence (G : SimpleGraph V) [DecidableRel G.Adj] (B : Matrix V V ℤ) (x : V) :=
  ∑ y ∈ G.neighborFinset x, net B x y

lemma external_sum (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) (B : Matrix V V ℤ) :
    (∑ u ∈ exterior G x y z, net B x u) =
    divergence G B x - net B x y - net B x z := by
  have u : y ∈ G.neighborFinset x := by simpa using e
  have v : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm, by simpa using a⟩
  unfold divergence exterior
  linarith [sum_erase_add _ (net B x) u, sum_erase_add _ (net B x) v]

lemma compare_side (h : G.IsSRGWith 99 14 1 2) (o : ∀ i j, B i j + B j i = edge G i j)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) (p : parallelAt G B x) :
    divergence G B x - net B x y - net B x z =
    divergence G B y - net B y x - net B y z := by
  rw [← external_sum e a b, ← external_sum e.symm b a]
  choose f hf uf using fun u (m : u ∈ exterior G x y z) =>
    (other_corner h e a b m)
  choose g hg ug using fun v (m : v ∈ exterior G y x z) =>
    (other_corner h e.symm b a m)
  refine sum_bij' f g (fun u m => (hf u m).1) (fun v m => (hg v m).1) ?_ ?_ ?_
  · intro u m
    exact (ug (f u m) (hf u m).1 u ⟨m,(hf u m).2.symm⟩).symm
  · intro v m
    exact (uf (g v m) (hg v m).1 v ⟨m,(hg v m).2.symm⟩).symm
  · intro u m
    obtain ⟨mv,uv⟩ := hf u m
    have l := m
    simp only [exterior,mem_erase,SimpleGraph.mem_neighborFinset] at l mv
    have t := p u (f u m) y mv.2.1.symm l.2.1 l.2.2 uv mv.2.2.symm e.symm
    have i := o x u
    have j := o y (f u m)
    rw [edge,ite_eq_left l.2.2] at i
    rw [edge,ite_eq_left mv.2.2] at j
    unfold net
    linarith

def meets (G : SimpleGraph V) (S : Finset V) :=
  ∀ i j k, G.Adj i j → G.Adj j k → G.Adj k i → i ∉ S ∨ j ∉ S ∨ k ∉ S

def externalLaw (G : SimpleGraph V) [DecidableRel G.Adj] (B : Matrix V V ℤ) :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
    divergence G B x - net B x y - net B x z =
    divergence G B y - net B y x - net B y z

lemma compare_all (h : G.IsSRGWith 99 14 1 2) (o : ∀ i j, B i j + B j i = edge G i j)
    (S : Finset V) (m : meets G S) (p : ∀ i ∈ Sᶜ, parallelAt G B i) : externalLaw G B := by
  intro i j k a b c
  rcases m i j k a c b.symm with r|r|r
  · exact compare_side h o a b c (p i (mem_compl.mpr r))
  · exact (compare_side h o a.symm c b (p j (mem_compl.mpr r))).symm
  · have t := p k (mem_compl.mpr r)
    linarith [compare_side h o b.symm c.symm a t,compare_side h o c.symm b.symm a.symm t]

omit [DecidableEq V] in
lemma local_pairing (h : G.IsSRGWith 99 14 1 2) (law : externalLaw G B) (x : V) :
    ∑ y ∈ G.neighborFinset x, divergence G B y = 11 * divergence G B x := by
  have a : ∀ y ∈ G.neighborFinset x, ∃ z, G.Adj x z ∧ G.Adj y z ∧
      ∀ u, G.Adj x u → G.Adj y u → u = z :=
    fun y m => one_parent h (by simpa using m)
  choose f hf jf tf using a
  let r := divergence G B
  have l : ∑ y ∈ G.neighborFinset x, ((r x - r y) - 3 * net B x y) = 0 := by
    refine sum_involution f ?_ (fun y m _ => (jf y m).ne.symm)
      (fun y m => by simpa using hf y m) ?_
    · intro y m
      have e : G.Adj x y := by simpa using m
      have w := law x y (f y m) e (hf y m) (jf y m)
      have t := law x (f y m) y (hf y m) e (jf y m).symm
      unfold net at w t ⊢
      unfold r
      linarith
    · intro y m
      symm
      exact tf _ _ y (by simpa using m) (jf y m).symm
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree,h.regular] at l
  have q : ∑ i ∈ G.neighborFinset x, net B x i = r x := rfl
  rw [q] at l
  push_cast at l
  change ∑ y ∈ G.neighborFinset x, r y = 11 * r x
  linarith

omit [DecidableEq V] in
lemma local_action (h : G.IsSRGWith 99 14 1 2) (law : externalLaw G B) (x : V) :
    ∑ y, edge G x y * divergence G B y = 11 * divergence G B x := by
  simp only [edge,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [show univ.filter (G.Adj x) = G.neighborFinset x by ext; simp]
  exact local_pairing h law x

lemma no_eleven (h : G.IsSRGWith 99 14 1 2) (r : V → ℤ)
    (eq : ∀ x, ∑ y, edge G x y * r y = 11 * r x) (x : V) :
    120 * r x = 2 * ∑ z, r z := by
  have sq : (∑ y, edge G x y * ∑ z, edge G y z * r z) = 121 * r x := by
    simp_rw [eq,show ∀ y, edge G x y * (11 * r y) = 11 * (edge G x y * r y) from fun _ => by ring]
    rw [← mul_sum,eq]; ring
  simp only [mul_sum,← mul_assoc] at sq
  rw [sum_comm] at sq
  have k : ∀ z, ∑ y, edge G x y * edge G y z * r z =
      (if z = x then 12 * r z else 0) + 2 * r z - edge G x z * r z := by
    intro z
    rw [← sum_mul, sum_congr rfl (g := fun y => edge G y x * edge G y z)
      (fun y _ => by rw [Rigidity.symm (G := G) x y]),pair h]
    simp only [eq_comm (a := x) (b := z)]
    simp [sub_mul,add_mul,ite_mul]
  simp_rw [k] at sq
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),← mul_sum,eq] at sq
  linarith

lemma cyclic_of_law (h : G.IsSRGWith 99 14 1 2) (law : externalLaw G B)
    (o : ∀ i j, B i j + B j i = edge G i j) (i j k : V)
    (a : G.Adj i j) (b : G.Adj j k) (c : G.Adj k i) : B i j = B j k := by
  have r := no_eleven h _ (local_action h law)
  have f := law i j k a c.symm b
  have g := law j k i b a.symm c
  have x := o i j
  have y := o j k
  have z := o k i
  rw [edge,ite_eq_left a] at x
  rw [edge,ite_eq_left b] at y
  rw [edge,ite_eq_left c] at z
  unfold net at f g
  linarith [r i,r j,r k]


inductive Crossing (G : SimpleGraph V) (S : Finset V) : V × V → V × V → Prop
  | across (x u y v : V) : x ∉ S → x ≠ y → u ≠ v → G.Adj x u → G.Adj u y →
      G.Adj y v → G.Adj v x → Crossing G S (x,u) (v,y)

theorem square_reversal (h : G.IsSRGWith 99 14 1 2) (S : Finset V) (m : meets G S)
    (small : 546 * (S.card : ℤ) + 15 * mass G S S < 16632) :
    ∃ x u, G.Adj x u ∧ Relation.EqvGen (orientedMove (Crossing G S)) (x,u) (u,x) := by
  by_contra! no
  obtain ⟨D,bits,o,same⟩ := orient_classes (G := G) (Crossing G S) no
  have p : ∀ x ∈ Sᶜ, parallelAt G D x := fun x hx u y v n k xu uy yv vx =>
    same x u v y xu yv.symm (.across x u y v (mem_compl.mp hx) n k xu uy yv vx)
  have b : cyclicEdges G D := ⟨bits,o,cyclic_of_law h (compare_all h o S m p) o⟩
  exact (not_lt.mpr (square_mass h b S p)) small

theorem square_reversal_small (h : G.IsSRGWith 99 14 1 2) (S : Finset V) (m : meets G S)
    (small : S.card ≤ 26) :
    ∃ x u, G.Adj x u ∧ Relation.EqvGen (orientedMove (Crossing G S)) (x,u) (u,x) := by
  apply square_reversal h S m
  by_contra! e
  have := defect_lower h S e
  omega

end Conway99.Transport
