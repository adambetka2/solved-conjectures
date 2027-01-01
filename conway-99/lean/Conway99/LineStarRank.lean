module

public import Conway99.LineStarClosure

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l x : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "C" => closedPeriods G
local notation "P" => periodSpace G
local notation "R" => Cells.Root G x false

local notation "F" => lineStarForm G
variable {a b d : Fin 7} {r : Cells.Root G x false} {t : ℚ}

local notation "I₇" => Fin 7
local notation "S₇" => Sym2 (Fin 7) → ℚ

def lineStarMargins : (S₇) →ₗ[ℚ] ((I₇ → ℚ) × (I₇ → ℚ)) where
  toFun z := (fun i => z s(i,i), fun i => ∑ j, z s(i,j))
  map_add' z w := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' t z := by ext <;> simp [Finset.mul_sum]

lemma lineStarMargins_surj : Function.Surjective lineStarMargins := by
  rintro ⟨d,y⟩
  let f := y - d
  let u : I₇ → I₇ → ℚ := fun i j => (f i + f j) / 5 - (∑ k, f k) / 30
  have E (i j) : u i j = u j i := by simp [u,add_comm]
  let g : I₇ → I₇ → ℚ := fun i j => u i j + if i = j then d i - u i i else 0
  have D (i j) : g i j = g j i := by
    by_cases h : i = j
    · subst j; rfl
    simp [g,h,Ne.symm h,E i j]
  refine ⟨Sym2.lift ⟨g,D⟩,Prod.ext ?_ ?_⟩
  · funext i
    change Sym2.lift ⟨g,D⟩ s(i,i) = d i
    rw [Sym2.lift_mk]
    simp [g]
  · funext i
    change ∑ j, Sym2.lift ⟨g,D⟩ s(i,j) = y i
    simp only [Sym2.lift_mk,g,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    unfold u
    rw [sum_sub_distrib,← sum_div,sum_add_distrib,sum_const,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
    norm_num
    unfold f
    simp only [Pi.sub_apply]
    ring

theorem lineStarMargins_rank : finrank ℚ (LinearMap.ker lineStarMargins) = 14 := by
  have e := lineStarMargins.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr lineStarMargins_surj,finrank_top,Module.finrank_prod,
    Module.finrank_pi,Module.finrank_pi,Sym2.card,Fintype.card_fin] at e
  norm_num [Nat.choose] at e
  omega

end Conway99.Correspondence
