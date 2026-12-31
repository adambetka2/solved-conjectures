module

public import Conway99.BalancedPeriods
public import Conway99.ThinRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {x y u v : V}

local notation "End'" => Module.End ℚ (Matrix V V ℚ)

structure EqualSides (G : _root_.SimpleGraph V) (Y : Matrix V V ℚ) : Prop where
  symm : Y.IsSymm
  diag : ∀ i, Y i i = 0
  edge : ∀ ⦃i j⦄, G.Adj i j → Y i j = 0
  square : ∀ ⦃i u j v⦄, circuit G i u j v → Y i j = Y u v

def equalSquares (G : _root_.SimpleGraph V) : Submodule ℚ (Matrix V V ℚ) where
  carrier := {Y | EqualSides G Y}
  add_mem' := by
    rintro X Y (p : EqualSides G X) (q : EqualSides G Y)
    exact ⟨p.symm.add q.symm, fun i => by rw [Matrix.add_apply,p.diag,q.diag,add_zero],
      fun i j e => by rw [Matrix.add_apply,p.edge e,q.edge e,add_zero],
      fun i u j v e => by rw [Matrix.add_apply,p.square e,q.square e,Matrix.add_apply]⟩
  zero_mem' := ⟨Matrix.isSymm_zero,fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  smul_mem' := by
    rintro c X (p : EqualSides G X)
    exact ⟨p.symm.smul c, fun i => by rw [Matrix.smul_apply,p.diag,smul_zero],
      fun i j e => by rw [Matrix.smul_apply,p.edge e,smul_zero],
      fun i u j v e => by rw [Matrix.smul_apply,p.square e,Matrix.smul_apply]⟩

def farHalf (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' where
  toFun X := Matrix.of fun i j => if j ∈ across G i then (X i j + X j i) / 2 else 0
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply,Matrix.add_apply]
    split <;> ring
  map_smul' c X := by
    ext i j
    simp only [Matrix.of_apply,RingHom.id_apply,Matrix.smul_apply,smul_eq_mul]
    split <;> ring

def equalProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' :=
  farHalf G - signProjection G

lemma far_apply (X : Matrix V V ℚ) (x y : V) :
    farHalf G X x y = if y ∈ across G x then (X x y + X y x) / 2 else 0 := rfl

lemma far_dual : dualMap (farHalf G) = farHalf G := by
  refine dual_unique fun X Y => ?_
  have a (X Y : Matrix V V ℚ) : entryPair (farHalf G X) Y =
      (∑ i, ∑ j, if j ∈ across G i then X i j * Y i j / 2 else 0) +
        ∑ i, ∑ j, if j ∈ across G i then X j i * Y i j / 2 else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [far_apply]
    split <;> ring
  rw [entry_comm X,a,a]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases m : i ∈ across G j
  · rw [ite_eq_left m,ite_eq_left (Diagonal.reverse m),mul_comm]
  rw [ite_eq_right m,ite_eq_right fun n => m (Diagonal.reverse n)]

lemma equal_off (X : Matrix V V ℚ) (m : y ∉ across G x) : equalProjection G X x y = 0 := by
  change farHalf G X x y - signProjection G X x y = 0
  rw [far_apply,sign_apply,ite_eq_right m,ite_eq_right m,sub_zero]

lemma equal_circuit (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) (q : circuit G x u y v) :
    equalProjection G X x y = (X x y + X y x + (X u v + X v u)) / 4 := by
  change farHalf G X x y - signProjection G X x y = _
  rw [far_apply,sign_circuit h X q,ite_eq_left (mem_across.mpr ⟨q.1,q.missing h⟩)]
  ring

lemma equal_proj (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.IsProj (equalSquares G) (equalProjection G) := by
  constructor
  · intro X
    refine ⟨?_,fun i => equal_off X (by simp),fun i j e => equal_off X (by simp [e]),?_⟩
    · ext i j
      rw [transpose_apply]
      by_cases m : j ∈ across G i
      · obtain ⟨a,b,q⟩ := circuit_of_across h m
        rw [equal_circuit h X q,equal_circuit h X q.rot.rot]
        ring
      rw [equal_off X m,equal_off X fun n => m (Diagonal.reverse n)]
    intro i a j b q
    rw [equal_circuit h X q,equal_circuit h X q.rot]
    ring
  · intro X p
    have s : EqualSides G X := p
    ext i j
    by_cases m : j ∈ across G i
    · obtain ⟨a,b,q⟩ := circuit_of_across h m
      rw [equal_circuit h X q,s.symm.apply i j,s.symm.apply a b,s.square q]
      ring
    rw [equal_off X m]
    by_cases e : i = j
    · subst j; exact (s.diag i).symm
    exact (s.edge (by_contra fun a => m (mem_across.mpr ⟨e,a⟩))).symm

lemma equal_dual (h : G.IsSRGWith 99 14 1 2) : dualMap (equalProjection G) = equalProjection G := by
  refine dual_unique fun X Y => ?_
  change entryPair (farHalf G X - signProjection G X) Y =
    entryPair X (farHalf G Y - signProjection G Y)
  rw [entry_sub,entry_sub_right,dual_pair,far_dual,sign_dual h]

theorem equal_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (equalSquares G) = 2079 := by
  apply rank_projector (equal_proj h)
  have e (x y : V) : equalProjection G (Matrix.single x y 1) x y =
      if y ∈ across G x then 1/4 else 0 := by
    split
    · next m =>
        obtain ⟨u,v,q⟩ := circuit_of_across h m
        rw [equal_circuit h _ q]
        simp [q.1,q.2.2.1.ne,q.2.2.2.2.2.ne.symm]
    next m => exact equal_off _ m
  simp only [e, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    count_across h, nsmul_eq_mul, card_univ, h.card]
  norm_num

lemma dual_equal (h : G.IsSRGWith 99 14 1 2) : squareDual G ≤ equalSquares G := by
  intro X p
  obtain ⟨a,b,c,d,_⟩ := (dual_iff h).mp p
  exact ⟨a,b,c,d⟩

theorem equal_range (h : G.IsSRGWith 99 14 1 2) (K : End') (a : K ∘ₗ equalProjection G = K)
    (b : ∀ X ∈ centeredDual G, K X = 0) :
    Module.finrank ℚ (LinearMap.range K) + Module.finrank ℚ (squareSpace G) ≤ 2013 := by
  have e : (equalSquares G).map K = LinearMap.range K := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,_,rfl⟩
      exact ⟨X,rfl⟩
    rintro _ ⟨X,rfl⟩
    exact ⟨equalProjection G X,(equal_proj h).map_mem X,LinearMap.congr_fun a X⟩
  have v := restrict_rank (equalSquares G) K
  rw [e,equal_dimension h] at v
  have u : centeredDual G ≤ equalSquares G ⊓ LinearMap.ker K :=
    fun X q => ⟨dual_equal h q.1,b X q⟩
  have i := Submodule.finrank_mono u
  have c := centered_dual_rank h
  have d := dual_square_identity h
  omega

end Conway99.Correspondence
