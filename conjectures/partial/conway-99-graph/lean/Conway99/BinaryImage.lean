module

public import Conway99.PlaneParity
public import Conway99.KernelBasis
public import Conway99.CauchyBinet
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def binaryImage (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule (ZMod 2) (V → ZMod 2) :=
  LinearMap.range (G.adjMatrix (ZMod 2)).mulVecLin

def Corners.binaryBlock (c : Corners G) (L : Face G) : Matrix V (Fin 2) (ZMod 2) :=
  Matrix.of fun i =>
    ![(if i = c.x L then (1 : ZMod 2) else 0) + (if i = c.z L then 1 else 0),
      (if i = c.y L then (1 : ZMod 2) else 0) + (if i = c.z L then 1 else 0)]

def Corners.projectedCols (c : Corners G) (U : Finset (Face G)) :
    ↥U × Fin 2 → V → ZMod 2 :=
  fun p => (G.adjMatrix (ZMod 2) * c.binaryBlock p.1.1).col p.2

def IsBinaryTriangleBasis (c : Corners G) (U : Finset (Face G)) : Prop :=
  U.card = 27 ∧
    LinearIndependent (ZMod 2) (c.projectedCols U) ∧
    Submodule.span (ZMod 2) (Set.range (c.projectedCols U)) = binaryImage G

noncomputable def binaryTriangleBases (c : Corners G) : Finset (Finset (Face G)) := by
  classical exact Finset.univ.filter (IsBinaryTriangleBasis c)

noncomputable def singleTriangleBases (c : Corners G) (L : Face G) :
    Finset (Finset (Face G)) :=
  (binaryTriangleBases c).filter fun U => L ∈ U

noncomputable def pairTriangleBases (c : Corners G) (L M : Face G) :
    Finset (Finset (Face G)) :=
  (binaryTriangleBases c).filter fun U => L ∈ U ∧ M ∈ U

@[simp] lemma mem_binaryTriangleBases (c : Corners G) {U : Finset (Face G)} :
    U ∈ binaryTriangleBases c ↔ IsBinaryTriangleBasis c U := by
  classical
  simp [binaryTriangleBases]

@[simp] lemma mem_singleTriangleBases (c : Corners G) (L : Face G) {U : Finset (Face G)} :
    U ∈ singleTriangleBases c L ↔ IsBinaryTriangleBasis c U ∧ L ∈ U := by
  simp [singleTriangleBases]

@[simp] lemma mem_pairTriangleBases (c : Corners G) (L M : Face G) {U : Finset (Face G)} :
    U ∈ pairTriangleBases c L M ↔ IsBinaryTriangleBasis c U ∧ L ∈ U ∧ M ∈ U := by
  simp [pairTriangleBases]

lemma binaryAdj_eq_map (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix (ZMod 2) = binaryCast.mapMatrix (Matrix.of (edge G)) := by
  ext i j
  by_cases h : G.Adj i j <;> simp [edge, binaryCast, h]

lemma binaryAdj_sq (h : G.IsSRGWith 99 14 1 2) :
    G.adjMatrix (ZMod 2) * G.adjMatrix (ZMod 2) = G.adjMatrix (ZMod 2) := by
  rw [binaryAdj_eq_map]
  exact red_square h

lemma liftThree_map_binaryCast (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (liftThree G).map binaryCast = G.adjMatrix (ZMod 2) := by
  rw [binaryAdj_eq_map, ← RingHom.mapMatrix_apply, red_lift]

lemma Corners.binaryBlock_eq_map (c : Corners G) (L : Face G) :
    c.binaryBlock L = (c.directions L).map binaryCast := by
  ext i j
  fin_cases j <;>
    simp [binaryBlock, directions, pulse, mark, binaryCast, sub_eq_add_neg,
      ZMod.neg_eq_self_mod_two]

lemma quarter_map_binaryCast : quarter.map binaryCast = binaryJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma Corners.binaryBlock_form (c : Corners G) (L : Face G) :
    c.binaryBlock L * binaryJ * (c.binaryBlock L)ᵀ = (c.form L).map binaryCast := by
  rw [c.binaryBlock_eq_map, ← quarter_map_binaryCast, form, pencil, Matrix.map_mul,
    Matrix.map_mul, Matrix.transpose_map]

lemma Corners.sum_binaryBlock_form (c : Corners G) (h : G.IsSRGWith 99 14 1 2) :
    ∑ L : Face G, c.binaryBlock L * binaryJ * (c.binaryBlock L)ᵀ = G.adjMatrix (ZMod 2) := by
  have hsp : binaryCast.mapMatrix (c.spin ∅) = binaryCast.mapMatrix (Matrix.of (edge G)) :=
    c.spin_parity h ∅
  rw [binaryAdj_eq_map, ← hsp]
  ext i j
  simp only [c.binaryBlock_form, Matrix.sum_apply, Matrix.map_apply, RingHom.mapMatrix_apply,
    Corners.spin, Finset.notMem_empty, ↓reduceIte, map_sum]

lemma Corners.sum_projected_binaryBlock_form (c : Corners G) (h : G.IsSRGWith 99 14 1 2) :
    ∑ L : Face G,
        (G.adjMatrix (ZMod 2) * c.binaryBlock L) * binaryJ *
          (G.adjMatrix (ZMod 2) * c.binaryBlock L)ᵀ =
      G.adjMatrix (ZMod 2) := by
  have hterm : ∀ L : Face G,
      (G.adjMatrix (ZMod 2) * c.binaryBlock L) * binaryJ *
          (G.adjMatrix (ZMod 2) * c.binaryBlock L)ᵀ =
        G.adjMatrix (ZMod 2) * (c.binaryBlock L * binaryJ * (c.binaryBlock L)ᵀ) *
          G.adjMatrix (ZMod 2) := by
    intro L
    rw [Matrix.transpose_mul, _root_.SimpleGraph.transpose_adjMatrix]
    simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, c.sum_binaryBlock_form h, binaryAdj_sq h, binaryAdj_sq h]

lemma Corners.binaryBlock_interaction_self (c : Corners G) (L : Face G) :
    (c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock L = binaryJ := by
  obtain ⟨hxy, hxz, hyz⟩ := c.sides L
  have hcol0 : (c.binaryBlock L).col 0 =
      fun i => (if i = c.x L then (1 : ZMod 2) else 0) + (if i = c.z L then 1 else 0) := rfl
  have hcol1 : (c.binaryBlock L).col 1 =
      fun i => (if i = c.y L then (1 : ZMod 2) else 0) + (if i = c.z L then 1 else 0) := rfl
  have hrow : ∀ a b : V,
      (fun i => (if i = a then (1 : ZMod 2) else 0) + (if i = b then 1 else 0)) ⬝ᵥ
        (G.adjMatrix (ZMod 2) *ᵥ
          fun i => (if i = c.x L then (1 : ZMod 2) else 0) + (if i = c.z L then 1 else 0)) =
        G.adjMatrix (ZMod 2) a (c.x L) + G.adjMatrix (ZMod 2) a (c.z L) +
          G.adjMatrix (ZMod 2) b (c.x L) + G.adjMatrix (ZMod 2) b (c.z L) := by
    intro a b
    simp only [dotProduct, Matrix.mulVec, add_mul, mul_add, Finset.sum_add_distrib, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  have hrow' : ∀ a b : V,
      (fun i => (if i = a then (1 : ZMod 2) else 0) + (if i = b then 1 else 0)) ⬝ᵥ
        (G.adjMatrix (ZMod 2) *ᵥ
          fun i => (if i = c.y L then (1 : ZMod 2) else 0) + (if i = c.z L then 1 else 0)) =
        G.adjMatrix (ZMod 2) a (c.y L) + G.adjMatrix (ZMod 2) a (c.z L) +
          G.adjMatrix (ZMod 2) b (c.y L) + G.adjMatrix (ZMod 2) b (c.z L) := by
    intro a b
    simp only [dotProduct, Matrix.mulVec, add_mul, mul_add, Finset.sum_add_distrib, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h111 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
  ext i j
  rw [Matrix.mul_assoc]
  change (c.binaryBlock L).col i ⬝ᵥ (G.adjMatrix (ZMod 2) *ᵥ (c.binaryBlock L).col j) = binaryJ i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · change (c.binaryBlock L).col 0 ⬝ᵥ (G.adjMatrix (ZMod 2) *ᵥ (c.binaryBlock L).col 0) = binaryJ 0 0
    rw [hcol0, hrow]
    simp [binaryJ, hxz, hxz.symm, h11]
  · change (c.binaryBlock L).col 0 ⬝ᵥ (G.adjMatrix (ZMod 2) *ᵥ (c.binaryBlock L).col 1) = binaryJ 0 1
    rw [hcol0, hcol1, hrow']
    simp [binaryJ, hxy, hxz, hyz.symm, h111]
  · change (c.binaryBlock L).col 1 ⬝ᵥ (G.adjMatrix (ZMod 2) *ᵥ (c.binaryBlock L).col 0) = binaryJ 1 0
    rw [hcol1, hcol0, hrow]
    simp [binaryJ, hxy.symm, hyz, hxz.symm, h111]
  · change (c.binaryBlock L).col 1 ⬝ᵥ (G.adjMatrix (ZMod 2) *ᵥ (c.binaryBlock L).col 1) = binaryJ 1 1
    rw [hcol1, hrow']
    simp [binaryJ, hyz, hyz.symm, h11]

lemma dotProduct_self_eq_zero_of_mem_binaryImage (h : G.IsSRGWith 99 14 1 2)
    {u : V → ZMod 2} (hu : u ∈ binaryImage G) : dotProduct u u = 0 := by
  obtain ⟨w, rfl⟩ := hu
  change dotProduct (G.adjMatrix (ZMod 2) *ᵥ w) (G.adjMatrix (ZMod 2) *ᵥ w) = 0
  have h1 : dotProduct (G.adjMatrix (ZMod 2) *ᵥ w) (G.adjMatrix (ZMod 2) *ᵥ w) =
      dotProduct w (G.adjMatrix (ZMod 2) *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec]
    have htr : (G.adjMatrix (ZMod 2) *ᵥ w) ᵥ* G.adjMatrix (ZMod 2) = G.adjMatrix (ZMod 2) *ᵥ w := by
      conv_lhs =>
        rhs
        rw [← _root_.SimpleGraph.transpose_adjMatrix G (α := ZMod 2)]
      rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, binaryAdj_sq h]
    rw [htr, dotProduct_comm]
  rw [h1]
  have h2 : dotProduct w (G.adjMatrix (ZMod 2) *ᵥ w) =
      ∑ p : V × V, w p.1 * G.adjMatrix (ZMod 2) p.1 p.2 * w p.2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2, sum_involution_zmod2 Finset.univ
    (fun p : V × V => w p.1 * G.adjMatrix (ZMod 2) p.1 p.2 * w p.2)
    Prod.swap (fun _ _ => Finset.mem_univ _) (fun p _ => Prod.swap_swap p)
    (fun p _ => by
      simp only [Prod.fst_swap, Prod.snd_swap, _root_.SimpleGraph.adjMatrix_apply, G.adj_comm p.2 p.1]
      ring)]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hEq : p.2 = p.1 := congrArg Prod.fst (Finset.mem_filter.mp hp).2
  simp [hEq]

lemma binaryImage_form_nondegenerate (h : G.IsSRGWith 99 14 1 2)
    {u : V → ZMod 2} (hu : u ∈ binaryImage G)
    (horth : ∀ v ∈ binaryImage G, dotProduct u v = 0) : u = 0 := by
  obtain ⟨w, rfl⟩ := hu
  ext i
  have hmem : G.adjMatrix (ZMod 2) *ᵥ Pi.single i (1 : ZMod 2) ∈ binaryImage G :=
    ⟨Pi.single i 1, rfl⟩
  have h0 : dotProduct (G.adjMatrix (ZMod 2) *ᵥ w) (G.adjMatrix (ZMod 2) *ᵥ Pi.single i 1) = 0 :=
    horth _ hmem
  rw [Matrix.dotProduct_mulVec] at h0
  have htr : (G.adjMatrix (ZMod 2) *ᵥ w) ᵥ* G.adjMatrix (ZMod 2) = G.adjMatrix (ZMod 2) *ᵥ w := by
    conv_lhs =>
      rhs
      rw [← _root_.SimpleGraph.transpose_adjMatrix G (α := ZMod 2)]
    rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, binaryAdj_sq h]
  rw [htr, dotProduct_single, mul_one] at h0
  exact h0

lemma liftThree_trace (h : G.IsSRGWith 99 14 1 2) : (liftThree G).trace = 4158 := by
  simp only [Matrix.trace, Matrix.diag, lift_diagonal, Finset.sum_const, Finset.card_univ, h.card,
    nsmul_eq_mul]
  norm_num

lemma exists_liftThree_factorization (h : G.IsSRGWith 99 14 1 2) :
    ∃ (B : Matrix V (Fin 54) ℤ) (X C : Matrix (Fin 54) V ℤ),
      C * B = 1 ∧ liftThree G = B * X ∧ X * B = (77 : ℤ) • 1 ∧
        liftThree G * B = (77 : ℤ) • B := by
  obtain ⟨r, B, X, C, hCB, hNX, hXB, hNB, htr, _⟩ :=
    Conway99.exists_kernel_basis (liftThree G) 77 (lift_square h)
  rw [liftThree_trace h] at htr
  have hr : r = 54 := by omega
  subst hr
  exact ⟨B, X, C, hCB, hNX, hXB, hNB⟩

theorem finrank_binaryImage (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank (ZMod 2) (binaryImage G) = 54 := by
  obtain ⟨B, X, _, _, hNX, hXB, _⟩ := exists_liftThree_factorization h
  let B₂ : Matrix V (Fin 54) (ZMod 2) := B.map binaryCast
  let X₂ : Matrix (Fin 54) V (ZMod 2) := X.map binaryCast
  have hBX₂ : B₂ * X₂ = G.adjMatrix (ZMod 2) := by
    rw [← liftThree_map_binaryCast, hNX, Matrix.map_mul]
  have hXB₂ : X₂ * B₂ = 1 := by
    have h1 := congrArg (Matrix.map · binaryCast) hXB
    rw [Matrix.map_mul, cast_scale, Matrix.map_one binaryCast (map_zero _) (map_one _)] at h1
    have h77 : binaryCast 77 = (1 : ZMod 2) := by decide
    rw [h77, one_smul] at h1
    exact h1
  have hrange : binaryImage G = LinearMap.range B₂.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨X₂ *ᵥ v, ?_⟩
      change B₂ *ᵥ (X₂ *ᵥ v) = G.adjMatrix (ZMod 2) *ᵥ v
      rw [Matrix.mulVec_mulVec, hBX₂]
    · rintro _ ⟨y, rfl⟩
      refine ⟨B₂ *ᵥ y, ?_⟩
      change G.adjMatrix (ZMod 2) *ᵥ (B₂ *ᵥ y) = B₂ *ᵥ y
      rw [Matrix.mulVec_mulVec, ← hBX₂, Matrix.mul_assoc, hXB₂, Matrix.mul_one]
  have hinj : Function.Injective B₂.mulVecLin := by
    intro y₁ y₂ hy
    have h1 := congrArg (fun v => X₂ *ᵥ v) hy
    change X₂ *ᵥ (B₂ *ᵥ y₁) = X₂ *ᵥ (B₂ *ᵥ y₂) at h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXB₂, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
    exact h1
  rw [hrange]
  have heq := LinearEquiv.ofInjective B₂.mulVecLin hinj
  rw [← heq.finrank_eq, Module.finrank_pi, Fintype.card_fin]

lemma isBinaryTriangleBasis_iff_exists_basis (c : Corners G) (U : Finset (Face G)) :
    IsBinaryTriangleBasis c U ↔
      U.card = 27 ∧
        ∃ b : Module.Basis (↥U × Fin 2) (ZMod 2) (binaryImage G),
          ∀ p : ↥U × Fin 2, (b p : V → ZMod 2) = c.projectedCols U p := by
  have hmem : ∀ p : ↥U × Fin 2, c.projectedCols U p ∈ binaryImage G := fun p =>
    ⟨(c.binaryBlock p.1.1).col p.2, by
      ext i
      simp [Corners.projectedCols, Matrix.mulVec, Matrix.col, Matrix.mul_apply, dotProduct]⟩
  let v : ↥U × Fin 2 → binaryImage G := fun p => ⟨c.projectedCols U p, hmem p⟩
  constructor
  · rintro ⟨hcard, hli, hspan⟩
    have hli' : LinearIndependent (ZMod 2) v :=
      LinearIndependent.of_comp (binaryImage G).subtype hli
    have hspan' : ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
      intro x _
      have hx : (x : V → ZMod 2) ∈ Submodule.span (ZMod 2) (Set.range (c.projectedCols U)) := by
        rw [hspan]
        exact x.2
      have hmap : Submodule.map (binaryImage G).subtype (Submodule.span (ZMod 2) (Set.range v)) =
          Submodule.span (ZMod 2) (Set.range (c.projectedCols U)) := by
        rw [LinearMap.map_span, ← Set.range_comp]
        rfl
      rw [← hmap, Submodule.mem_map] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have : y = x := Subtype.ext hyx
      rwa [← this]
    refine ⟨hcard, Module.Basis.mk hli' hspan', fun p => ?_⟩
    simp [v]
  · rintro ⟨hcard, b, hb⟩
    have hvb : v = ⇑b := funext fun p => Subtype.ext (hb p).symm
    refine ⟨hcard, ?_, ?_⟩
    · have hcomp : c.projectedCols U = (binaryImage G).subtype ∘ v := rfl
      rw [hcomp, hvb]
      exact b.linearIndependent.map' (binaryImage G).subtype (Submodule.ker_subtype _)
    · have hmap : Submodule.map (binaryImage G).subtype (Submodule.span (ZMod 2) (Set.range v)) =
          Submodule.span (ZMod 2) (Set.range (c.projectedCols U)) := by
        rw [LinearMap.map_span, ← Set.range_comp]
        rfl
      rw [← hmap, hvb, b.span_eq, Submodule.map_top, Submodule.range_subtype]

end Conway99.Transport
