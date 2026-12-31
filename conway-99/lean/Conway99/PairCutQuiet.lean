module

public import Conway99.PairCutReflection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "Γ" => pairCutOperator G

def pairCutEigen (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (r : ℚ) :=
  symSpace V ⊓ LinearMap.ker (Matrix.diagLinearMap V ℚ ℚ) ⊓
    Module.End.eigenspace (pairCutOperator G) r

def pairCutFiber (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (r : ℚ) :=
  pairCutSpace G ⊓ Module.End.eigenspace (pairCutOperator G) r

lemma pairCut_fiber_le (r : ℚ) : pairCutFiber G r ≤ pairCutEigen G r := by
  intro X p
  have t : PairCutLocal G X := p.1
  exact ⟨⟨t.symm,LinearMap.mem_ker.mpr (funext t.diag)⟩,p.2⟩

lemma pairCut_quiet_local (h : G.IsSRGWith 99 14 1 2) (p : X ∈ quietPeriods G) :
    PairCutLocal G X := by
  obtain ⟨d,f⟩ := (quiet_iff h).mp p
  obtain ⟨s,a,b,_,_⟩ := (dual_iff h).mp d
  refine ⟨s,a,(pairCut_center X).mpr (centered_rows h (quiet_periods_le h p).1),?_,?_⟩
  · intro i j e
    unfold pairCutFrame
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_apply,Matrix.smul_apply]
    rcases e with rfl|e
    · rw [a,dual_product_diag h d,smul_zero,zero_add]
    rw [b e,f e,smul_zero,zero_add]
  intro i j k e g t
  rw [b e,b t,b g.symm,zero_add,zero_add]

theorem pairCut_quiet_exact (h : G.IsSRGWith 99 14 1 2) :
    pairCutFiber G (-32) = quietPeriods G := by
  have t (X : Matrix V V ℚ) : R * X = X * R ↔ A * X = X * A := by
    have d := pairCut_bracket (G := G) X
    rw [← sub_eq_zero,d,smul_eq_zero,commutator_apply,sub_eq_zero]
    norm_num
  apply le_antisymm
  · intro X v
    have p : PairCutLocal G X := v.1
    have g : Γ X = (-32 : ℚ) • X := Module.End.mem_eigenspace_iff.mp v.2
    have y := pairCut_reflection h p (t := -1) (.inr rfl) (by norm_num at g ⊢; exact g)
    have z := pairCut_frame_iff h p (t := -1)
    norm_num at y z
    have b : ∀ ⦃i j⦄, G.Adj i j → X i j = 0 := by
      intro i j e
      have c := pairCut_edge h p e
      rw [g,Matrix.smul_apply,y,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at c
      linarith
    refine (quiet_iff h).mpr ⟨(dual_iff h).mpr ⟨p.symm,p.diag,b,?_,(t _).mp (z.mp y)⟩,?_⟩
    · intro i u j v q
      have c := pairCut_far h p q
      rw [g,Matrix.smul_apply,y,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at c
      linarith
    intro i j e
    have c := p.near (.inr e)
    unfold pairCutFrame at c
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,b e] at c
    linarith
  intro X v
  have p := pairCut_quiet_local h v
  obtain ⟨_,_,b,f,d⟩ := (dual_iff h).mp v.1
  have z := pairCut_frame_iff h p (t := -1)
  norm_num at z
  have u := z.mpr ((t _).mpr d)
  refine ⟨p,Module.End.mem_eigenspace_iff.mpr ?_⟩
  ext i j
  by_cases n : i = j
  · subst j
    change (if i = i then 0 else _) = _
    rw [ite_eq_left rfl,Matrix.smul_apply,p.diag,smul_zero]
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases e : G.Adj i j
  · have c := pairCut_edge h p e
    rw [u,Matrix.smul_apply,smul_eq_mul] at c
    linarith [b e]
  obtain ⟨k,l,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,e⟩)
  have c := pairCut_far h p q
  rw [u,Matrix.smul_apply,smul_eq_mul] at c
  linarith [f q]

theorem pairCut_quiet_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) ≤
    528 + finrank ℚ (pairCutEigen G (-32)) := by
  have a := quiet_square_bound h
  rw [← pairCut_quiet_exact h] at a
  exact a.trans (by gcongr; exact Submodule.finrank_mono (pairCut_fiber_le _))

end Conway99.Correspondence
