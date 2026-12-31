module

public import Conway99.SquareSyzygyNegativeTarget

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X Y Z : Matrix V V ℚ} {h : G.IsSRGWith 99 14 1 2}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "𝓐" => Matrix V V ℚ
local notation "𝓡" => squareSyzygyFormRow (V:=V)
variable {S T : Submodule ℚ (Matrix V V ℚ)}

theorem squareSyzygy_double_rank {P Q W ι : Type*}
    [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P]
    [AddCommGroup Q] [Module ℚ Q] [AddCommGroup W] [Module ℚ W] [Fintype ι]
    (f : P →ₗ[ℚ] Q) (g : ι → P →ₗ[ℚ] W) (w : ι → ℚ)
    (s : ∀ a b, (∀ j, g j (a + w j • b) = 0) → f a = 0 ∧ f b = 0) :
    2 * finrank ℚ (LinearMap.range f) ≤ ∑ j, finrank ℚ (LinearMap.range (g j)) := by
  let L : (P × P) →ₗ[ℚ] ((j : ι) → ↥(LinearMap.range (g j))) :=
    LinearMap.pi fun j => (g j).rangeRestrict.comp
      (LinearMap.fst ℚ P P + w j • LinearMap.snd ℚ P P)
  have k : LinearMap.ker L ≤ (LinearMap.ker f).prod (LinearMap.ker f) := by
    rintro ⟨a,b⟩ d
    obtain ⟨p,q⟩ := s a b fun j =>
      congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp d) j)
    exact ⟨LinearMap.mem_ker.mpr p,LinearMap.mem_ker.mpr q⟩
  have b := Submodule.finrank_mono k
  rw [((LinearMap.ker f).prodEquiv (LinearMap.ker f)).finrank_eq,finrank_prod] at b
  have a := L.finrank_range_add_finrank_ker
  rw [finrank_prod] at a
  have c := L.range.finrank_le
  rw [finrank_pi_fintype] at c
  have d := f.finrank_range_add_finrank_ker
  omega

structure SquareSyzygyCopy (G : _root_.SimpleGraph V) (S : Submodule ℚ (Matrix V V ℚ)) : Prop where
  symm : ∀ Z ∈ S, Z.IsSymm
  diag : ∀ Z ∈ S, ∀ i, Z i i = 0
  edge : ∀ Z ∈ S, ∀ ⦃i j⦄, G.Adj i j → Z i j = 0
  flip : ∀ Z ∈ S, ∀ ⦃i u j v⦄, circuit G i u j v → Z u v = 0 → Z i j = 0

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma SquareSyzygyCopy.mono (p : SquareSyzygyCopy G S) (e : T ≤ S) :
    SquareSyzygyCopy G T :=
  ⟨fun _ a => p.symm _ (e a),fun _ a => p.diag _ (e a),
   fun _ a => p.edge _ (e a),fun _ a => p.flip _ (e a)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma squareSyzygy_copy_signs (s : S ≤ signs G) : SquareSyzygyCopy G S := by
  have a : ∀ Z ∈ S, Opposed G Z := fun _ p => s p
  refine ⟨fun _ p => (a _ p).symm,fun _ p => (a _ p).diag,fun _ p => (a _ p).edge,?_⟩
  intro Z p i u j v q d
  rw [(a _ p).square q,d,neg_zero]

noncomputable def squareSyzygyRowRank (S : Submodule ℚ (Matrix V V ℚ)) (i : V) :=
  finrank ℚ (S.map (squareSyzygyFormRow i))

def squareSyzygyDelete (S : Submodule ℚ (Matrix V V ℚ)) (i : V) :=
  S ⊓ LinearMap.ker (squareSyzygyFormRow i)

omit [Fintype V] [DecidableEq V] in
lemma squareSyzygy_member_delete :
    Z ∈ squareSyzygyDelete S i ↔ Z ∈ S ∧ ∀ j, Z i j = 0 := by
  rw [squareSyzygyDelete,Submodule.mem_inf,LinearMap.mem_ker,funext_iff]
  rfl

omit [DecidableEq V] in
lemma squareSyzygy_delete_rank (S : Submodule ℚ (Matrix V V ℚ)) (i : V) :
    squareSyzygyRowRank S i + finrank ℚ (squareSyzygyDelete S i) = finrank ℚ S :=
  restrict_rank S ((𝓡) i)

omit [DecidableEq V] in
lemma squareSyzygy_row_mono (e : T ≤ S) (i : V) :
    squareSyzygyRowRank T i ≤ squareSyzygyRowRank S i :=
  Submodule.finrank_mono (Submodule.map_mono e)

end Conway99.Correspondence
