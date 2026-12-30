module

public import Conway99.BalancedPeriods

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module

variable {ι : Type*} [Fintype ι]

theorem reduction_dimension (p : ℕ) [Fact p.Prime] (U : Submodule ℚ (ι → ℚ))
    (W : Submodule (ZMod p) (ι → ZMod p))
    (h : ∀ x : ι → ℤ, (fun i => (x i : ℚ)) ∈ U → (fun i => (x i : ZMod p)) ∈ W) :
    finrank ℚ U ≤ finrank (ZMod p) W := by
  classical
  let c : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) :=
    { toFun := fun x i => (x i : ℚ)
      map_add' := fun x y => by funext i; simp
      map_smul' := fun a x => by funext i; simp }
  let L : Submodule ℤ (ι → ℤ) := (U.restrictScalars ℤ).comap c
  obtain ⟨n,s⟩ := Submodule.smithNormalForm (Pi.basisFun ℤ ι) L
  let e (j : Fin n) : ι → ℤ := s.bM (s.f j)
  have m (j : Fin n) : c (e j) ∈ U := by
    have t : c (s.bN j : ι → ℤ) ∈ U := (s.bN j).2
    rw [s.snf j,map_smul] at t
    have z : s.a j ≠ 0 := by
      intro z
      have o : s.bN j = 0 := by
        apply Subtype.ext
        rw [s.snf j,z,zero_smul]
        rfl
      exact s.bN.ne_zero j o
    have q : ((s.a j : ℚ)⁻¹) • (s.a j • c (e j)) ∈ U := U.smul_mem _ t
    have r : ((s.a j : ℚ)⁻¹) • (s.a j • c (e j)) = c (e j) := by
      have z' : (s.a j : ℚ) ≠ 0 := by exact_mod_cast z
      funext i
      simp only [Pi.smul_apply,smul_eq_mul,zsmul_eq_mul]
      field_simp
      rfl
    rwa [r] at q
  have span : U ≤ Submodule.span ℚ (Set.range fun j => c (e j)) := by
    intro x mx
    obtain ⟨d,z,w⟩ : ∃ d : ℕ, d ≠ 0 ∧ ∀ i, ∃ k : ℤ, (d : ℚ) * x i = k := by
      refine ⟨∏ i, (x i).den,prod_ne_zero_iff.mpr fun i _ => (x i).den_nz,fun i => ?_⟩
      refine ⟨(∏ j ∈ univ.erase i, (x j).den : ℕ) * (x i).num,?_⟩
      rw [← mul_prod_erase univ (fun j => (x j).den) (mem_univ i)]
      push_cast
      have o := Rat.den_mul_eq_num (x i)
      rw [mul_comm ((x i).den : ℚ),mul_assoc,o]
    choose y hy using w
    have cy : c y = (d : ℚ) • x := by
      funext i
      change (y i : ℚ) = (d : ℚ) * x i
      rw [hy]
    have l : y ∈ L := by
      change c y ∈ U
      rw [cy]
      exact U.smul_mem _ mx
    have k : c y ∈ Submodule.span ℚ (Set.range fun j => c (e j)) := by
      have o := s.bN.sum_repr ⟨y,l⟩
      have o' : y = ∑ j, s.bN.repr ⟨y,l⟩ j • (s.a j • e j) := by
        calc
          y = ((∑ j, s.bN.repr ⟨y,l⟩ j • s.bN j : L) : ι → ℤ) := (congrArg Subtype.val o).symm
          _ = _ := by
            rw [Submodule.coe_sum]
            exact sum_congr rfl fun j _ => by rw [Submodule.coe_smul,s.snf j]
      rw [o',map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul,map_smul,smul_smul]
      have v : (s.bN.repr ⟨y,l⟩ j * s.a j) • c (e j) =
          (((s.bN.repr ⟨y,l⟩ j * s.a j : ℤ) : ℚ)) • c (e j) := by
        funext i
        simp only [Pi.smul_apply,zsmul_eq_mul,smul_eq_mul]
      rw [v]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
    have z' : (d : ℚ) ≠ 0 := by exact_mod_cast z
    have r : x = (d : ℚ)⁻¹ • c y := by rw [cy,smul_smul,inv_mul_cancel₀ z',one_smul]
    rw [r]
    exact Submodule.smul_mem _ _ k
  have upper : finrank ℚ U ≤ n := by
    refine (Submodule.finrank_mono span).trans ?_
    exact (finrank_range_le_card _).trans (by simp)
  let r : ℤ →+* ZMod p := Int.castRingHom _
  let f (j : Fin n) : W := ⟨fun i => (e j i : ZMod p),h (e j) (m j)⟩
  have indep : LinearIndependent (ZMod p) f := by
    let B := (Pi.basisFun ℤ ι).toMatrix s.bM
    let C := s.bM.toMatrix (Pi.basisFun ℤ ι)
    have one : C * B = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
    have two : C.map r * B.map r = 1 := by
      rw [← Matrix.map_mul,one]
      exact Matrix.map_one r (map_zero r) (map_one r)
    have cols : LinearIndependent (ZMod p) (fun j : ι => (B.map r).transpose j) := by
      rw [Fintype.linearIndependent_iff]
      intro g eq i
      have v : (B.map r).mulVec g = 0 := by
        funext a
        have w := congrFun eq a
        simpa [Matrix.mulVec,dotProduct,mul_comm] using w
      have w := congrArg (fun q => (C.map r).mulVec q) v
      simp only [Matrix.mulVec_mulVec,two,Matrix.one_mulVec,Matrix.mulVec_zero] at w
      exact congrFun w i
    have sub := cols.comp s.f s.f.injective
    refine LinearIndependent.of_comp W.subtype ?_
    convert sub using 1
    funext j i
    have k : B i (s.f j) = e j i := by
      change (Pi.basisFun ℤ ι).toMatrix s.bM i (s.f j) = _
      rw [Basis.toMatrix_apply,Pi.basisFun_repr]
    change (e j i : ZMod p) = r (B i (s.f j))
    rw [k]
    rfl
  have lower := indep.fintype_card_le_finrank
  rw [Fintype.card_fin] at lower
  exact upper.trans lower

section Parity

open Matrix CornerForms Transport

variable {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

def paritySpace : Submodule (ZMod 2) (V × V → ZMod 2) where
  carrier := {X | (∀ x y, X (x,y) = X (y,x)) ∧ (∀ x, X (x,x) = 0) ∧
    (∀ x y, G.Adj x y → X (x,y) = 0) ∧ (∀ x u y v, circuit G x u y v → X (x,y) = X (u,v)) ∧
    ∀ x y, (∑ z ∈ G.neighborFinset x, X (z,y)) + (∑ z ∈ G.neighborFinset y, X (x,z)) = X (x,y)}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩
    refine ⟨fun x y => by simp [a x y,a' x y],fun x => by simp [b,b'],
      fun x y k => by simp [c x y k,c' x y k],fun x u y v k => by simp [d x u y v k,d' x u y v k],
      fun x y => ?_⟩
    simp only [Pi.add_apply,sum_add_distrib]
    rw [← e x y,← e' x y]
    ring
  smul_mem' := by
    rintro r X ⟨a,b,c,d,e⟩
    refine ⟨fun x y => by simp [a x y],fun x => by simp [b],fun x y k => by simp [c x y k],
      fun x u y v k => by simp [d x u y v k],fun x y => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,← mul_add]
    rw [e x y]

omit [DecidableEq V] in
theorem parity_dimension :
    finrank ℚ (squareSpace G) ≤ finrank (ZMod 2) (paritySpace G) := by
  let q : Matrix V V ℚ ≃ₗ[ℚ] (V × V → ℚ) :=
    { toFun := fun X i => X i.1 i.2
      invFun := fun f => Matrix.of fun i j => f (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← LinearEquiv.finrank_map_eq q (squareSpace G)]
  refine reduction_dimension 2 _ _ fun x m => ?_
  obtain ⟨X,hX,eq⟩ := m
  have v (i j : V) : X i j = (x (i,j) : ℚ) := congrFun eq (i,j)
  have s := hX.1
  have w := hX.2
  have o : (-1 : ZMod 2) = 1 := by decide
  refine ⟨fun i j => ?_,fun i => ?_,fun i j e => ?_,fun i a j b e => ?_,fun i j => ?_⟩
  · have t : x (i,j) = x (j,i) := by
      have k := s.symm.apply j i
      rw [v,v] at k
      exact_mod_cast k
    exact congrArg _ t
  · have t : x (i,i) = 0 := by
      have k := s.diag i
      rw [v] at k
      exact_mod_cast k
    simp [t]
  · have t : x (i,j) = 0 := by
      have k := s.edge e
      rw [v] at k
      exact_mod_cast k
    simp [t]
  · have t : x (i,j) = -x (a,b) := by
      have k := s.square e
      rw [v,v] at k
      exact_mod_cast k
    change (x (i,j) : ZMod 2) = x (a,b)
    rw [t]
    push_cast
    rw [← neg_one_mul,o,one_mul]
  · have t : (∑ z ∈ G.neighborFinset i, x (z,j)) + (∑ z ∈ G.neighborFinset j, x (i,z)) +
        x (i,j) = 0 := by
      have z : shift G X = 0 := LinearMap.mem_ker.mp w.2
      have k := congrFun (congrFun z i) j
      rw [shift_apply,Matrix.add_apply,Matrix.add_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
        _root_.SimpleGraph.mul_adjMatrix_apply,Matrix.zero_apply] at k
      simp only [v] at k
      exact_mod_cast k
    have k := congrArg (Int.cast : ℤ → ZMod 2) t
    push_cast at k
    have c := eq_neg_of_add_eq_zero_left k
    rw [← neg_one_mul,o,one_mul] at c
    exact c

end Parity

end Conway99.Correspondence
