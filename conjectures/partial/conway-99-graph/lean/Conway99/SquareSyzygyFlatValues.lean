module

public import Conway99.SquareSyzygySupportDebt

public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}
local notation "L₀" => SquareSyzygyLevel G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
variable {l w : V}
local notation "R₀" => squareSyzygyRootPairs G g t

local notation "r₀" => squareSyzygyRepeat G g t
local notation "d₀" => squareSyzygyShortfall G g t

open TriangleForest
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "p₀" => (Finset.card (squareSyzygyLabels G g t) : ℤ)
local notation "δ₀" => squareSyzygyExtend G

lemma squareSyzygy_separate {ι : Type*} [Fintype ι] (P : Submodule ℚ (ι → ℚ)) :
    ∃ f ∈ P, ∀ i j, f i = f j → ∀ g ∈ P, g i = g j := by
  classical
  let I := {e : ι × ι // ∃ g ∈ P, g e.1 ≠ g e.2}
  let q (j : ι) : Module.Dual ℚ (ι → ℚ) :=
    { toFun := fun g => g j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let l : I → Module.Dual ℚ (ι → ℚ) :=
    fun e => q e.val.1 - q e.val.2
  have a : ∀ e, ∃ g ∈ P, l e g ≠ 0 := by
    intro e
    obtain ⟨g,m,n⟩ := e.property
    exact ⟨g,m,sub_ne_zero.mpr n⟩
  obtain ⟨f,p,d⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists P l a
  refine ⟨f,p,fun i j e g m => ?_⟩
  by_contra v
  exact d ⟨(i,j),g,m,v⟩ (sub_eq_zero.mpr e)

theorem squareSyzygy_value_rank {ι : Type*} [Fintype ι] (P : Submodule ℚ (ι → ℚ)) :
    ∃ f ∈ P, finrank ℚ P ≤ (univ.image f).card := by
  classical
  obtain ⟨f,p,d⟩ := squareSyzygy_separate P
  have a (x : ↥(univ.image f)) : ∃ i, f i = x.val := by
    obtain ⟨i,_,e⟩ := mem_image.mp x.property
    exact ⟨i,e⟩
  choose q hq using a
  let e : P →ₗ[ℚ] (↥(univ.image f) → ℚ) :=
    { toFun := fun g x => g.val (q x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have m : Function.Injective e := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro g z
    apply Subtype.ext
    funext j
    let x : ↥(univ.image f) := ⟨f j,mem_image_of_mem f (mem_univ _)⟩
    exact (d _ j (hq x) _ g.property).symm.trans (congrFun z x)
  have w := LinearMap.finrank_le_finrank_of_injective m
  rw [finrank_pi,Fintype.card_coe] at w
  exact ⟨f,p,w⟩

noncomputable def squareSyzygyValues (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) := univ.image (squareSyzygyKeep h g)

theorem squareSyzygy_flat_values (h : G.IsSRGWith 99 14 1 2) :
    ∃ g ∈ LinearMap.ker (G₀), squareSyzygyFreeFlat h ≤ (squareSyzygyValues h g).card := by
  obtain ⟨_,⟨g,m,rfl⟩,d⟩ := squareSyzygy_value_rank
    ((LinearMap.ker (G₀)).map (squareSyzygyKeep h))
  exact ⟨g,m,d⟩

end Conway99.Correspondence
