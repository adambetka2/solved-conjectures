module

public import Conway99.CommutingResidues

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


def rootExterior (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Submodule 𝔽 (Matrix V V 𝔽) where
  carrier := {Z | Z ∈ evenSpace G ∧ ∀ j ∉ across G x, ∀ i, Z i j = 0}
  zero_mem' := ⟨(evenSpace G).zero_mem,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨p,q⟩ ⟨u,v⟩
    exact ⟨(evenSpace G).add_mem p u,fun j n i => by rw [Matrix.add_apply,q j n,v j n,add_zero]⟩
  smul_mem' := by
    rintro c X ⟨p,q⟩
    exact ⟨(evenSpace G).smul_mem c p,fun j n i => by rw [Matrix.smul_apply,q j n,smul_zero]⟩

def rootTests (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Matrix V V 𝔽 →ₗ[𝔽] (V × V × V × V → 𝔽) × (V → 𝔽) × (V × V → 𝔽) × (V × V → 𝔽) where
  toFun Z := (turning G Z, fun j => ∑ i, Z i j,
    fun t => if G.Adj x t.1 ∧ G.Adj x t.2 then
      ∑ i ∈ G.neighborFinset t.1, ∑ j ∈ G.neighborFinset t.2, Z i j else 0,
    fun t => if t.2 ∈ across G x ∧ t.1 ∈ tips G x t.2 then bracket G Z t.1 t.2 else 0)
  map_add' X Y := by
    simp only [map_add,Prod.mk_add_mk,Matrix.add_apply,sum_add_distrib,ite_add_zero,
      Pi.add_def]
  map_smul' c X := by
    simp only [map_smul,RingHom.id_apply,Prod.smul_mk,Matrix.smul_apply,← Finset.smul_sum,
      Pi.smul_def,smul_ite,smul_zero]

noncomputable def rootRank (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  finrank 𝔽 ((rootExterior G x).map (rootTests G x))

variable {Z : Matrix V V 𝔽}

lemma commuting_tests :
    rootTests G x Z = 0 ↔ turning G Z = 0 ∧ (∀ j, ∑ i, Z i j = 0) ∧
      (∀ a b, G.Adj x a → G.Adj x b →
        (∑ i ∈ G.neighborFinset a, ∑ j ∈ G.neighborFinset b, Z i j) = 0) ∧
      ∀ p ∈ across G x, ∀ a ∈ tips G x p, bracket G Z a p = 0 := by
  simp only [rootTests,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_eq_zero,funext_iff,
    Pi.zero_apply,ite_eq_right_iff,Prod.forall,and_imp]
  tauto

lemma commuting_pass {n : ℕ} (e : Z ∈ rootResidues G x n) :
    Z ∈ rootExterior G x ⊓ LinearMap.ker (rootTests G x) := by
  obtain ⟨a,b⟩ := commuting_binary e
  have t : bracket G Z + (Z + bracket G Z) = Z := by
    rw [add_left_comm,matrix_same,add_zero]
  have s := b.supported
  have c := b.centered
  have r := b.incidence
  rw [t] at s c r
  exact ⟨⟨a,s⟩,LinearMap.mem_ker.mpr (commuting_tests.mpr
    ⟨boundaryTurn_eq_zero.mpr b.signed.binary.1.2.2.2,c,r,b.opposite⟩)⟩

omit [DecidableEq V] in
lemma binary_signed (m : Z ∈ evenSpace G) (d : bracket G Z = Z) : DiagonalLiftSigned G Z := by
  refine ⟨m.1,m.2.1,fun i j => m.2.2.1 i j,fun i a j b t => ?_,fun i j => ?_⟩
  · rw [m.2.2.2 i a j b t,neg_eq_of_add_eq_zero_right (two_same _)]
  rw [← bracket_value,d,two_same]

omit [DecidableEq V] in
lemma binary_equal (m : Z ∈ evenSpace G) (d : bracket G Z = 0) : DiagonalLiftEqual G Z := by
  refine ⟨m.1,m.2.1,fun i j => m.2.2.1 i j,fun i a j b => m.2.2.2 i a j b,fun i j => ?_⟩
  exact CharTwo.add_eq_zero.mp (by rw [← bracket_value,d,Matrix.zero_apply])

theorem commuting_initial (h : G.IsSRGWith 99 14 1 2) (x : V) :
    rootResidues G x 1 = rootExterior G x ⊓ LinearMap.ker (rootTests G x) := by
  refine le_antisymm (fun _ e => commuting_pass e) ?_
  rintro Z ⟨⟨m,s⟩,q⟩
  obtain ⟨e,c,r,t⟩ := commuting_tests.mp (LinearMap.mem_ker.mp q)
  have a := (boundaryTurn_bracket h m).mp e
  have b := binary_signed a (bracket_twice h Z)
  have u := binary_equal ((evenSpace G).add_mem m a)
    (by rw [map_add,bracket_twice h,matrix_same])
  have v : bracket G Z + (Z + bracket G Z) = Z := by rw [add_left_comm,matrix_same,add_zero]
  have l : RootPair G x (bracket G Z) (Z + bracket G Z) :=
    ⟨b,u,by rw [v]; exact s,by rw [v]; exact c,by rw [v]; exact r,t⟩
  refine ⟨_,_,l,?_⟩
  change (bracket G Z + (Z + bracket G Z)).map (diagonalLiftReduce 1) = Z
  rw [v]
  ext i j
  rw [Matrix.map_apply]
  obtain ⟨a,k⟩ := ZMod.intCast_surjective (Z i j)
  rw [← k,map_intCast]

end Conway99.Correspondence
