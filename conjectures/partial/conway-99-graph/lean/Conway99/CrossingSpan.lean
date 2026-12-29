module

public import Conway99.CrossingKernels
public import Conway99.RationalProjector
public import Conway99.PlaneTransfer
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype V] [DecidableEq V] in
lemma edge_cast (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (Matrix.of (edge G)).map (Int.castRingHom ℚ) = G.adjMatrix ℚ := by
  ext i j
  rw [Matrix.map_apply,Matrix.of_apply,_root_.SimpleGraph.adjMatrix_apply,edge]
  split <;> simp

lemma quarter_cast : quarter.map (Int.castRingHom ℚ) = rationalQuarter := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarter,rationalQuarter]

omit [Fintype ι] [DecidableEq ι] in
lemma Corners.restriction_form (c : Corners G) (Q : Matrix V ι ℚ) (L : Face G) :
    planeForm (c.restriction Q L) = Qᵀ * (c.form L).map (Int.castRingHom ℚ) * Q := by
  rw [form,pencil,Matrix.map_mul,Matrix.map_mul,quarter_cast,Matrix.transpose_map,planeForm,
    restriction,Matrix.transpose_mul,Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

lemma Corners.spin_cast (c : Corners G) (s : Finset (Face G)) :
    (c.spin s).map (Int.castRingHom ℚ) =
      ∑ L, orientation s L • (c.form L).map (Int.castRingHom ℚ) := by
  rw [spin,← RingHom.mapMatrix_apply,map_sum]
  refine sum_congr rfl fun L _ => ?_
  rw [orientation]
  split
  · rw [map_neg,RingHom.mapMatrix_apply,neg_smul,one_smul]
  rw [RingHom.mapMatrix_apply,one_smul]

omit [Fintype ι] [DecidableEq ι] in
lemma Corners.sheet_restriction (c : Corners G) (Q : Matrix V ι ℚ) (s : Finset (Face G)) :
    sheet (c.restriction Q) s = Qᵀ * (c.spin s).map (Int.castRingHom ℚ) * Q := by
  rw [c.spin_cast,Matrix.mul_sum,Matrix.sum_mul,sheet,combination]
  refine sum_congr rfl fun L _ => ?_
  rw [c.restriction_form,Matrix.mul_smul,Matrix.smul_mul]

omit [DecidableEq V] in
lemma mem_threeSpace {x : V → ℚ} : x ∈ threeSpace G ↔ G.adjMatrix ℚ *ᵥ x = (3 : ℚ) • x := by
  rw [threeSpace,Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply]

lemma lift_row (h : G.IsSRGWith 99 14 1 2) (i : V) :
    (liftThree G).map (Int.castRingHom ℚ) i ∈ threeSpace G := by
  have a : liftThree G * Matrix.of (edge G) = (3 : ℤ) • liftThree G := by
    have e := center_lift h
    rw [center,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one] at e
    exact (sub_eq_zero.mp e).symm
  have b := congrArg (fun M => M.map (Int.castRingHom ℚ)) a
  simp only [Matrix.map_mul,edge_cast,cast_scale,map_ofNat] at b
  rw [mem_threeSpace,← Matrix.vecMul_transpose,_root_.SimpleGraph.transpose_adjMatrix]
  exact congrFun b i

omit [DecidableEq V] [DecidableEq ι] in
lemma orthogonal_range (Q : Matrix V ι ℚ) {y e : V → ℚ} (o : Qᵀ *ᵥ y = 0)
    (m : e ∈ LinearMap.range Q.mulVecLin) : e ⬝ᵥ y = 0 := by
  obtain ⟨a,rfl⟩ := m
  rw [Matrix.mulVecLin_apply,← Matrix.vecMul_transpose,← Matrix.dotProduct_mulVec,o,
    dotProduct_zero]

omit [DecidableEq V] in
lemma integer_multiple (x : V → ℚ) :
    ∃ (b : ℤ) (z : V → ℤ), b ≠ 0 ∧ ∀ i, ((z i : ℤ) : ℚ) = b * x i := by
  obtain ⟨b,k⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  have e (i : V) : ∃ z : ℤ, ((z : ℤ) : ℚ) = (b : ℤ) * x i := by
    obtain ⟨z,a⟩ := RingHom.mem_rangeS.mp (k i)
    rw [eq_intCast,zsmul_eq_mul] at a
    exact ⟨z,a⟩
  choose z a using e
  exact ⟨b,z,nonZeroDivisors.ne_zero b.property,a⟩

lemma Corners.whole_vector (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (s : Finset (Face G))
    {z : V → ℤ} (e : Matrix.of (edge G) *ᵥ z = (3 : ℤ) • z)
    (w : (liftThree G * c.spin s) *ᵥ z = 0) : z = 0 := by
  have a : (Matrix.of fun i (_ : Fin 2) => z i) = 0 := by
    apply c.whole_injective h s
    · ext i j
      exact congrFun e i
    ext i j
    exact congrFun w i
  funext i
  exact congrFun (congrFun a i) 0

lemma Corners.rational_injective (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) {x : V → ℚ} (e : G.adjMatrix ℚ *ᵥ x = (3 : ℚ) • x)
    (w : ((liftThree G).map (Int.castRingHom ℚ) * (c.spin s).map (Int.castRingHom ℚ)) *ᵥ x = 0) :
    x = 0 := by
  obtain ⟨b,z,n,k⟩ := integer_multiple x
  have f : (Int.castRingHom ℚ) ∘ z = (b : ℚ) • x := funext k
  have u : z = 0 := by
    apply c.whole_vector h s
    · funext i
      apply Int.cast_injective (α := ℚ)
      have a := RingHom.map_mulVec (Int.castRingHom ℚ) (Matrix.of (edge G)) z i
      rw [edge_cast,f,Matrix.mulVec_smul,e] at a
      rw [eq_intCast] at a
      rw [a,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,
        Int.cast_mul,k i]
      push_cast
      ring
    funext i
    apply Int.cast_injective (α := ℚ)
    have a := RingHom.map_mulVec (Int.castRingHom ℚ) (liftThree G * c.spin s) z i
    rw [Matrix.map_mul,f,Matrix.mulVec_smul,w,smul_zero,eq_intCast] at a
    rw [a]
    rfl
  funext i
  have a := k i
  rw [u,Pi.zero_apply,Int.cast_zero] at a
  exact (mul_eq_zero.mp a.symm).resolve_left (Int.cast_ne_zero.mpr n)

omit [DecidableEq V] [DecidableEq ι] in
lemma frame_member {Q : Matrix V ι ℚ}
    (spanning : Submodule.span ℚ (Set.range Q.col) = threeSpace G) (v : ι → ℚ) :
    Q *ᵥ v ∈ threeSpace G := by
  rw [← spanning,← Matrix.range_mulVecLin]
  exact ⟨v,rfl⟩

lemma Corners.sheet_regular (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (Q : Matrix V ι ℚ)
    (independent : LinearIndependent ℚ Q.col)
    (spanning : Submodule.span ℚ (Set.range Q.col) = threeSpace G) (s : Finset (Face G)) :
    (sheet (c.restriction Q) s).det ≠ 0 := by
  intro d
  obtain ⟨v,n,k⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
  apply n
  apply Matrix.mulVec_injective_iff.mpr independent
  rw [Matrix.mulVec_zero]
  apply c.rational_injective h s (mem_threeSpace.mp (frame_member spanning v))
  have o : Qᵀ *ᵥ ((c.spin s).map (Int.castRingHom ℚ) *ᵥ (Q *ᵥ v)) = 0 := by
    rw [c.sheet_restriction] at k
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    exact k
  rw [← Matrix.mulVec_mulVec]
  funext i
  apply orthogonal_range Q o
  rw [Matrix.range_mulVecLin,spanning]
  exact lift_row h i

theorem crossing_span (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (Q : Matrix V ι ℚ)
    (independent : LinearIndependent ℚ Q.col)
    (spanning : Submodule.span ℚ (Set.range Q.col) = threeSpace G) :
    Submodule.span ℚ (Q.mulVec '' crossingKernels (c.restriction Q)) = threeSpace G := by
  rw [← spanning,← Matrix.range_mulVecLin,← Submodule.map_top,
    ← kernels_span (c.sheet_regular h Q independent spanning),Submodule.map_span,
    Matrix.coe_mulVecLin]

theorem crossing_statement (h : G.IsSRGWith 99 14 1 2) : CrossingSpan G ι :=
  fun c Q independent spanning => crossing_span h c Q independent spanning

theorem crossing_functional (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (Q : Matrix V ι ℚ)
    (independent : LinearIndependent ℚ Q.col)
    (spanning : Submodule.span ℚ (Set.range Q.col) = threeSpace G) (φ : threeSpace G →ₗ[ℚ] ℚ)
    (vanishing : ∀ (L : Face G) (t : Face G → ℚ) (v : ι → ℚ) (x : threeSpace G),
      IsCrossing (c.restriction Q) L t → combination (c.restriction Q) t *ᵥ v = 0 →
      x = Q *ᵥ v → φ x = 0) : φ = 0 := by
  have a : threeSpace G ≤ (LinearMap.ker φ).map (threeSpace G).subtype := by
    conv_lhs => rw [← crossing_span h c Q independent spanning]
    rw [Submodule.span_le]
    rintro _ ⟨v,⟨L,t,p,k⟩,rfl⟩
    exact ⟨⟨Q *ᵥ v,frame_member spanning v⟩,vanishing L t v _ p k rfl,rfl⟩
  ext x
  obtain ⟨y,z,e⟩ := a x.property
  rw [← Subtype.ext e]
  exact z

omit [DecidableEq V] in
theorem frame_exists (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ∃ Q : Matrix V (Fin (Module.finrank ℚ (threeSpace G))) ℚ, LinearIndependent ℚ Q.col ∧
      Submodule.span ℚ (Set.range Q.col) = threeSpace G := by
  let b := Module.finBasis ℚ (threeSpace G)
  refine ⟨Matrix.of fun i j => (b j : V → ℚ) i,?_,?_⟩
  · exact b.linearIndependent.map' (threeSpace G).subtype (Submodule.ker_subtype _)
  change Submodule.span ℚ (Set.range ((threeSpace G).subtype ∘ b)) = threeSpace G
  rw [Set.range_comp,Submodule.span_image,b.span_eq,Submodule.map_subtype_top]

theorem threeSpace_finrank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (threeSpace G) = 54 := TriangleForest.finrank_eigenspaceE h

omit [Fintype V] in
lemma lift_projector (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (liftThree G).map (Int.castRingHom ℚ) = (77 : ℚ) • TriangleForest.projE G := by
  ext i j
  simp only [liftThree, TriangleForest.projE, Matrix.map_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, constantMatrix,
    Matrix.of_apply, TriangleForest.onesMatrix, edge, _root_.SimpleGraph.adjMatrix_apply,
    Int.coe_castRingHom]
  split_ifs <;> norm_num

end Conway99.Transport
