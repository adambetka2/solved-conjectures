module

public import Conway99.ResidueBalance
public import Conway99.CornerSpace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "E₇" => residuePlus G
local notation "F₇" => residueMinus G
local notation "P₇" => residueForms (residuePlus G) (residueMinus G)
local notation "T₇" => residueKernel G

variable {X : Matrix V V 𝔽} {x y u v : V}

local notation "S₇" => PrismRank.seidel G
local notation "A₇" => G.adjMatrix 𝔽
local notation "H₇" => residueMerged G
local notation "U₇" => residueOverlap G

variable {w : ↥(residueSites G) → 𝔽}

local notation "Y₇" => residueMatrix G w
local notation "C₇" => residueCompatible G
local notation "B₇" => residueObstruction G

open CornerForms

def residueStar (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Matrix (G.neighborSet x) (G.neighborSet x) 𝔽 :=
  (PrismRank.seidel G).submatrix Subtype.val Subtype.val

noncomputable def residueMate (h : G.IsSRGWith 99 14 1 2) {x : V}
    (i : G.neighborSet x) : G.neighborSet x :=
  ⟨mate h x i.1,(mate_adj h i.2).1⟩

lemma residue_star_apply (h : G.IsSRGWith 99 14 1 2) (x : V)
    (u : G.neighborSet x → 𝔽) (i : G.neighborSet x) :
    (residueStar G x *ᵥ u) i = u i + 2 * u (residueMate h i) - ∑ j, u j := by
  have a (j : G.neighborSet x) : G.Adj i.1 j.1 ↔ residueMate h i = j := by
    refine ⟨fun p => Subtype.ext (mate_eq h i.2 j.2 p),?_⟩
    rintro rfl
    exact (mate_adj h i.2).2
  simp only [Matrix.mulVec,dotProduct,residueStar,Matrix.submatrix_apply,PrismRank.seidel,
    Matrix.of_apply,Rigidity.edge,Int.cast_ite,Int.cast_one,Int.cast_zero,a,
    Subtype.val_inj,sub_mul,add_mul,one_mul,ite_mul,zero_mul,sum_sub_distrib,
    sum_add_distrib,sum_ite_eq,mem_univ,ite_true,mul_assoc,← mul_sum]

lemma residue_star_injective (h : G.IsSRGWith 99 14 1 2) (x : V) :
    Function.Injective (residueStar G x).mulVecLin := by
  rw [← LinearMap.ker_eq_bot]
  refine LinearMap.ker_eq_bot'.mpr ?_
  intro u p
  have a (i : G.neighborSet x) : u i + 2 * u (residueMate h i) - ∑ j, u j = 0 := by
    rw [← residue_star_apply h]
    exact congrFun p i
  have b (i : G.neighborSet x) : 3 * u i = ∑ j, u j := by
    have e : residueMate h (residueMate h i) = i := Subtype.ext (mate_mate h i.2)
    have c := a (residueMate h i)
    rw [e] at c
    linear_combination 2 * c - a i
  have d := sum_congr (s₁ := univ) rfl (fun i _ => b i)
  rw [← mul_sum,sum_const,card_univ,_root_.SimpleGraph.card_neighborSet_eq_degree,
    h.regular,nsmul_eq_mul] at d
  have e : (↑(14 : ℕ) : 𝔽) = 0 := by decide
  rw [e,zero_mul] at d
  have f : (3 : 𝔽) ≠ 0 := by decide
  funext i
  exact (mul_eq_zero.mp ((b i).trans ((mul_eq_zero.mp d).resolve_left f))).resolve_left f

theorem residue_interpolate (h : G.IsSRGWith 99 14 1 2) (x : V)
    (u : G.neighborSet x → 𝔽) :
    ∃ z ∈ U₇, ∀ i : G.neighborSet x, z i.1 = u i := by
  obtain ⟨v,rfl⟩ := LinearMap.surjective_of_injective (residue_star_injective h x) u
  refine ⟨∑ j : G.neighborSet x, v j • (S₇).col j.1,
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (residue_seidel_column h _)),?_⟩
  intro i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,
    Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,residueStar,Matrix.submatrix_apply,mul_comm]

end Conway99.Correspondence
