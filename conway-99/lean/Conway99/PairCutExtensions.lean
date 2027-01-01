module

public import Conway99.PairCutQuiet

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
local notation "H" => pairCutPair
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G

lemma pairCut_extended (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) (d : ∀ i, X i i = 0)
    (q : ∀ ⦃i u j v⦄, circuit G i u j v → X i j = -X u v) : X ∈ extendedSquares G := by
  refine Submodule.mem_sup.mpr ⟨X - edgeHalf G X,?_,_,half_close _,
    sub_add_cancel _ _⟩
  refine show Opposed G (X - edgeHalf G X) from ⟨s.sub (half_symm X),?_,?_,?_⟩
  · intro i
    rw [Matrix.sub_apply,d,half_off X (G.loopless.irrefl i),sub_zero]
  · intro i j e
    rw [Matrix.sub_apply,half_edge X e,s.apply i j]
    ring
  intro i u j v c
  rw [Matrix.sub_apply,Matrix.sub_apply,half_off X (c.missing h),
    half_off X (c.rot.missing h),sub_zero,sub_zero,q c]

lemma pairCut_extension_eq (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (residueExtension G) = E₀ := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro X p
    obtain ⟨s,d,a,q⟩ := residue_extension_law h p
    exact ⟨pairCut_extended h s d q,s,a⟩
  rw [LinearMap.finrank_range_of_inj (residue_extension_injective h),finrank_prod,thin_rank h,
    dual_dimension h,dual_square_identity h]
  omega

lemma pairCut_extended_triangle (h : G.IsSRGWith 99 14 1 2) (p : X ∈ E₀)
    (e : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k) : X i j + X j k + X k i = 0 := by
  rw [← pairCut_extension_eq h] at p
  obtain ⟨⟨Y,B⟩,rfl⟩ := p
  have d := residue_extension_decompose h (Y,B)
  have f : Opposed G Y.val := Y.2.1
  have t := boundary_signs h (edgeSection G B.val)
  have c {l m : V} (g : G.Adj l m) : residueExtension G (Y,B) l m = B.val l m := by
    rw [d,Matrix.add_apply,Matrix.add_apply,f.edge g,t.edge g,zero_add,zero_add]
  rw [c e,c b,c a.symm]
  exact (thin_characterization h B.property).triangle e a b

def pairCutProbe (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (skewProjection G).comp (commutator G)

omit [DecidableEq V] in
lemma pairCut_commute_edge (s : X.IsSymm) (e : G.Adj i j) :
    pairCutProbe G X i j = C₀ X i j := by
  change (if G.Adj i j then (C₀ X i j - C₀ X j i) / 2 else 0) = _
  rw [ite_eq_left e,commutator_apply,Matrix.sub_apply,Matrix.sub_apply,
    symm_adj s i j,symm_adj s j i]
  ring

omit [DecidableEq V] in
lemma pairCut_probe_zero (s : X.IsSymm) :
    pairCutProbe G X = 0 ↔ ∀ ⦃i j⦄, G.Adj i j → C₀ X i j = 0 := by
  constructor
  · intro t i j e
    rw [← pairCut_commute_edge s e,t,Matrix.zero_apply]
  intro t
  ext i j
  by_cases e : G.Adj i j
  · rw [pairCut_commute_edge s e,t e,Matrix.zero_apply]
  exact (skew_proj.map_mem (C₀ X)).2 e

lemma pairCut_mixed_eq (p : X ∈ mixed G) : C₀ X = -(X * R) := by
  have a := pairCut_shift (G := G) X
  rw [show shift G X = 0 from p.2,smul_zero,add_eq_zero_iff_eq_neg] at a
  have t := pairCut_bracket (G := G) X
  rw [a] at t
  ext i j
  have c := congrArg (fun M => M i j) t
  simp only [Matrix.neg_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at c ⊢
  linarith

lemma pairCut_mixed_diag (p : X ∈ mixed G) (i : V) : (X * R) i i = 0 := by
  have d := pairCut_shift (G := G) X
  rw [show shift G X = 0 from p.2,smul_zero] at d
  have c := congrArg (fun M => M i i) d
  rw [Matrix.add_apply,pairCut_frame_swap p.1,Matrix.zero_apply] at c
  linarith

lemma pairCut_local_iff (h : G.IsSRGWith 99 14 1 2) (p : X ∈ E₀) :
    PairCutLocal G X ↔ pairCutProbe G X = 0 := by
  have m : X ∈ mixed G := p.2
  rw [pairCut_probe_zero m.1]
  constructor
  · intro d i j e
    rw [pairCut_mixed_eq m,Matrix.neg_apply,d.near (.inr e),neg_zero]
  intro t
  have s := (residue_extension_law h (show X ∈ LinearMap.range (residueExtension G)
    by rw [pairCut_extension_eq h]; exact p)).2.1
  refine ⟨m.1,s,(pairCut_center _).mpr (shift_centered h m.2),?_,
    fun _ _ _ => pairCut_extended_triangle h p⟩
  rintro i j (rfl|e)
  · exact pairCut_mixed_diag m i
  have d := t e
  rwa [pairCut_mixed_eq m,Matrix.neg_apply,neg_eq_zero] at d

theorem pairCut_positive_eq (h : G.IsSRGWith 99 14 1 2) :
    pairCutFiber G 33 = (E₀) ⊓ LinearMap.ker (pairCutProbe G) := by
  apply le_antisymm
  · intro X p
    have d : PairCutLocal G X := p.1
    have a := (pairCut_positive_iff h d).mp (Module.End.mem_eigenspace_iff.mp p.2)
    have m : X ∈ E₀ := ⟨pairCut_extended h d.symm d.diag a.2,d.symm,a.1⟩
    exact ⟨m,(pairCut_local_iff h m).mp d⟩
  intro X p
  have d := (pairCut_local_iff h p.1).mpr p.2
  have y : X ∈ LinearMap.range (residueExtension G) := by rw [pairCut_extension_eq h]; exact p.1
  have m := (residue_extension_law h y).2.2
  exact ⟨d,Module.End.mem_eigenspace_iff.mpr ((pairCut_positive_iff h d).mpr m)⟩

end Conway99.Correspondence
