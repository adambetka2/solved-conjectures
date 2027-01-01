module

public import Conway99.MixedDimension

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {x y z u v : V}

structure Opposed (G : _root_.SimpleGraph V) (Y : Matrix V V ℚ) : Prop where
  symm : Y.IsSymm
  diag : ∀ i, Y i i = 0
  edge : ∀ ⦃i j⦄, G.Adj i j → Y i j = 0
  square : ∀ ⦃i u j v⦄, circuit G i u j v → Y i j = -Y u v

def signs (G : _root_.SimpleGraph V) : Submodule ℚ (Matrix V V ℚ) where
  carrier := {Y | Opposed G Y}
  add_mem' := by
    rintro X Y (p : Opposed G X) (q : Opposed G Y)
    exact ⟨p.symm.add q.symm, fun i => by rw [Matrix.add_apply,p.diag,q.diag,add_zero],
      fun i j e => by rw [Matrix.add_apply,p.edge e,q.edge e,add_zero],
      fun i u j v e => by rw [Matrix.add_apply,p.square e,q.square e,Matrix.add_apply,neg_add]⟩
  zero_mem' := ⟨Matrix.isSymm_zero,fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ => by simp⟩
  smul_mem' := by
    rintro c X (p : Opposed G X)
    exact ⟨p.symm.smul c, fun i => by rw [Matrix.smul_apply,p.diag,smul_zero],
      fun i j e => by rw [Matrix.smul_apply,p.edge e,smul_zero],
      fun i u j v e => by rw [Matrix.smul_apply,p.square e,Matrix.smul_apply,smul_neg]⟩

def signProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) where
  toFun X := Matrix.of fun i j => if j ∈ across G i then
    (X i j + X j i - ∑ u ∈ common G i j, ∑ v ∈ common G i j, if u = v then 0 else X u v) / 4
    else 0
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, ite_zero_add, sum_add_distrib]
    split <;> ring
  map_smul' c X := by
    ext i j
    have t (u v : V) : (if u = v then 0 else c * X u v) =
        c * (if u = v then 0 else X u v) := by split <;> simp
    simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, t, ← mul_sum]
    split <;> ring

lemma sign_apply (X : Matrix V V ℚ) (x y : V) :
    signProjection G X x y = if y ∈ across G x then
      (X x y + X y x - ∑ u ∈ common G x y, ∑ v ∈ common G x y, if u = v then 0 else X u v) / 4
      else 0 := rfl

lemma sign_circuit (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) (q : circuit G x u y v) :
    signProjection G X x y = (X x y + X y x - (X u v + X v u)) / 4 := by
  rw [sign_apply, ite_eq_left (mem_across.mpr ⟨q.1,q.missing h⟩), q.parents h]
  simp only [sum_pair q.2.1, q.2.1, q.2.1.symm, ↓reduceIte, zero_add, add_zero]

lemma circuit_of_across (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    ∃ u v, circuit G x u y v := by
  obtain ⟨n,e⟩ := mem_across.mp m
  obtain ⟨u,v,b,i,j,k,l,_⟩ := two_parents h n e
  exact ⟨u,v,n,b,i,j.symm,l,k.symm⟩

lemma sign_proj (h : G.IsSRGWith 99 14 1 2) : LinearMap.IsProj (signs G) (signProjection G) := by
  constructor
  · intro X
    refine ⟨?_,?_,?_,?_⟩
    · change (signProjection G X)ᵀ = _
      ext i j
      rw [transpose_apply, sign_apply, sign_apply, common_symm G j i, add_comm (X j i)]
      simp only [mem_across, ne_comm (a := j), G.adj_comm j i]
    · intro i
      simp [sign_apply]
    · intro i j e
      simp [sign_apply, e]
    · intro i u j v q
      rw [sign_circuit h X q, sign_circuit h X q.rot]
      ring
  · intro X p
    have s : Opposed G X := p
    ext i j
    by_cases m : j ∈ across G i
    · obtain ⟨u,v,q⟩ := circuit_of_across h m
      rw [sign_circuit h X q, s.symm.apply i j, s.symm.apply u v, s.square q]
      ring
    rw [sign_apply, ite_eq_right m]
    by_cases e : i = j
    · subst j; exact (s.diag i).symm
    exact (s.edge (by_contra fun a => m (mem_across.mpr ⟨e,a⟩))).symm

lemma sign_single (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    signProjection G (Matrix.single x y 1) x y = if y ∈ across G x then 1/4 else 0 := by
  split
  · next m =>
      obtain ⟨u,v,q⟩ := circuit_of_across h m
      rw [sign_circuit h _ q]
      simp [q.1, q.2.2.1.ne, q.2.2.2.2.2.ne.symm]
  next m => rw [sign_apply, ite_eq_right m]

theorem signs_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (signs G) = 2079 := by
  apply rank_projector (sign_proj h)
  simp only [sign_single h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    count_across h, nsmul_eq_mul, card_univ, h.card]
  norm_num

omit [DecidableEq V] in
lemma Opposed.shift_diag (p : Opposed G Y) (x : V) : shift G Y x x = 0 := by
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply, symm_adj p.symm,
    _root_.SimpleGraph.mul_adjMatrix_apply, p.diag,
    sum_eq_zero (fun u m => p.edge ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))]
  simp

lemma Opposed.exterior_sum (p : Opposed G Y) (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (∑ i ∈ exterior G x y z, Y y i) = (Y * G.adjMatrix ℚ) y x := by
  have m : y ∈ G.neighborFinset x := by simpa using e
  have n : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm, by simpa using a⟩
  rw [_root_.SimpleGraph.mul_adjMatrix_apply, exterior]
  have s := sum_erase_add _ (Y y) m
  have t := sum_erase_add _ (Y y) n
  rw [p.diag, add_zero] at s
  rw [p.edge b, add_zero] at t
  exact t.trans s

lemma Opposed.shift_edge (p : Opposed G Y) (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    shift G Y x y = 0 := by
  obtain ⟨z,i,j⟩ := Diagonal.triangle h e
  let a : G.Dart := ⟨(x,y),e⟩
  have m : (∑ b ∈ (parallel G).neighborFinset a, Y y b.fst) =
      - ∑ b ∈ (parallel G).neighborFinset a, Y x b.snd := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun b k => ?_
    have q : circuit G x y b.snd b.fst :=
      square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k)
    rw [p.square q, neg_neg]
  have s : (Y * G.adjMatrix ℚ) y x = -(Y * G.adjMatrix ℚ) x y := by
    rw [← p.exterior_sum e i j, ← p.exterior_sum e.symm j i]
    exact (parallel_sum (a := a) h i j (Y y)).symm.trans
      (m.trans (congrArg Neg.neg (parallel_sum_snd (a := a) h i j (Y x))))
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply, symm_adj p.symm, p.edge e, s]
  ring

end Conway99.Correspondence
