module

public import Conway99.PrimeReduction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def residueLift {ι : Type*} (H : Submodule ℚ (ι → ℚ)) : Submodule 𝔽 (ι → 𝔽) where
  carrier := {u | ∃ z : ι → ℤ, (fun i => (z i : ℚ)) ∈ H ∧ ∀ i, (z i : 𝔽) = u i}
  zero_mem' := ⟨0,by simp only [Pi.zero_apply,Int.cast_zero]; exact H.zero_mem,by simp⟩
  add_mem' := by
    rintro u v ⟨x,p,r⟩ ⟨y,q,s⟩
    refine ⟨x+y,?_,?_⟩
    · simpa only [Pi.add_apply,Int.cast_add,← Pi.add_def] using H.add_mem p q
    intro i
    simp [r,s]
  smul_mem' := by
    rintro a u ⟨x,p,r⟩
    let b : ℤ := a.cast
    refine ⟨b • x,?_,?_⟩
    · have e : (fun i => ((b • x) i : ℚ)) = (b : ℚ) • (fun i => (x i : ℚ)) := by
        funext i
        simp
      rw [e]
      exact H.smul_mem _ p
    intro i
    simp [b,r]

lemma residue_lift_dimension {ι : Type*} [Fintype ι] (H : Submodule ℚ (ι → ℚ)) :
    finrank ℚ H ≤ finrank 𝔽 (residueLift H) :=
  reduction_dimension 7 H _ fun z p => ⟨z,p,fun _ => rfl⟩

def residuePlus (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  residueLift (eigenspaceE G)

def residueMinus (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  residueLift (eigenspaceF G)

def residueOverlap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  residuePlus G ⊓ residueMinus G

local notation "E₇" => residuePlus G
local notation "F₇" => residueMinus G

theorem residue_mode_lower (h : G.IsSRGWith 99 14 1 2) :
    54 ≤ finrank 𝔽 E₇ ∧ 44 ≤ finrank 𝔽 F₇ := by
  rw [← finrank_eigenspaceE h,← finrank_eigenspaceF h]
  exact ⟨residue_lift_dimension _,residue_lift_dimension _⟩

omit [DecidableEq V] in
lemma residue_integer_equation {z : V → ℤ} {b : ℤ}
    (p : (fun i => (z i : ℚ)) ∈
      Module.End.eigenspace (G.adjMatrix ℚ).mulVecLin (b : ℚ)) :
    (G.adjMatrix ℤ) *ᵥ z = b • z := by
  have a := Module.End.mem_eigenspace_iff.mp p
  funext i
  have c := congrFun a i
  rw [Matrix.mulVecLin_apply,_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at c
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul]
  apply Int.cast_injective (α := ℚ)
  push_cast
  exact c

omit [DecidableEq V] in
lemma residue_mod_equation {z : V → ℤ} {b : ℤ} {u : V → 𝔽}
    (p : (G.adjMatrix ℤ) *ᵥ z = b • z) (q : ∀ i, (z i : 𝔽) = u i) :
    (G.adjMatrix 𝔽) *ᵥ u = (b : 𝔽) • u := by
  funext i
  have a := congrArg (Int.cast : ℤ → 𝔽) (congrFun p i)
  simp only [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,
    smul_eq_mul,Int.cast_sum,Int.cast_mul,q] at a ⊢
  exact a

omit [DecidableEq V] in
lemma residue_plus_three {u : V → 𝔽} (p : u ∈ E₇) :
    (G.adjMatrix 𝔽) *ᵥ u = (3 : 𝔽) • u := by
  obtain ⟨z,m,e⟩ := p
  have a := residue_integer_equation (G := G) (z := z) (b := 3) (by simpa [eigenspaceE] using m)
  simpa using residue_mod_equation a e

omit [DecidableEq V] in
lemma residue_minus_three {u : V → 𝔽} (p : u ∈ F₇) :
    (G.adjMatrix 𝔽) *ᵥ u = (3 : 𝔽) • u := by
  obtain ⟨z,m,e⟩ := p
  have a := residue_integer_equation (G := G) (z := z) (b := -4) (by simpa [eigenspaceF] using m)
  rw [← show ((-4 : ℤ) : 𝔽) = 3 by decide]
  exact residue_mod_equation a e

omit [DecidableEq V] in
lemma residue_cross_pair {X : Matrix V V ℚ} {u v : V → ℚ}
    (e : u ∈ eigenspaceE G) (f : v ∈ eigenspaceF G)
    (c : G.adjMatrix ℚ * X = X * G.adjMatrix ℚ) :
    u ⬝ᵥ X *ᵥ v = 0 := by
  have a : (G.adjMatrix ℚ) *ᵥ u = (3 : ℚ) • u := Module.End.mem_eigenspace_iff.mp e
  have b : (G.adjMatrix ℚ) *ᵥ v = (-4 : ℚ) • v := Module.End.mem_eigenspace_iff.mp f
  have t := Matrix.dotProduct_mulVec u (G.adjMatrix ℚ) (X *ᵥ v)
  rw [← Matrix.mulVec_transpose,TriangleForest.adjMatrix_transpose,a,smul_dotProduct,
    Matrix.mulVec_mulVec,c,← Matrix.mulVec_mulVec,b,Matrix.mulVec_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at t
  linarith

lemma residue_orthogonal (h : G.IsSRGWith 99 14 1 2)
    {X : Matrix V V ℚ} (p : X ∈ squareDual G) {z : V × V → ℤ}
    (b : ∀ i j, X i j = (z (i,j) : ℚ)) {u v : V → 𝔽} (e : u ∈ E₇) (f : v ∈ F₇) :
    ∑ i, ∑ j, u i * v j * (z (i,j) : 𝔽) = 0 := by
  obtain ⟨x,a,c⟩ := e
  obtain ⟨y,d,g⟩ := f
  have t := residue_cross_pair a d ((dual_iff h).mp p).2.2.2.2
  have l : ∑ i, ∑ j, x i * y j * z (i,j) = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp only [Matrix.mulVec,dotProduct,b,mul_sum] at t
    rw [← t]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have w := congrArg (Int.cast : ℤ → 𝔽) l
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_zero,c,g] using w

end Conway99.Correspondence
