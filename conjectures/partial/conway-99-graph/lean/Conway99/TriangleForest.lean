module

public import Conway99.ForestDeterminant
public import Conway99.RationalProjector
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
set_option autoImplicit false

namespace Conway99.TriangleForest

open Finset Matrix SimpleGraph

variable {V : Type*} [DecidableEq V]

structure TriangleSelection (G : SimpleGraph V) where
  x : Fin 27 → V
  y : Fin 27 → V
  z : Fin 27 → V
  adj_xy : ∀ i, G.Adj (x i) (y i)
  adj_xz : ∀ i, G.Adj (x i) (z i)
  adj_yz : ∀ i, G.Adj (y i) (z i)
  distinct : Function.Injective fun i => ({x i, y i, z i} : Finset V)

namespace TriangleSelection

variable {G : SimpleGraph V}

def edgeIndexEquiv : Fin 27 × Fin 2 ≃ Fin 54 := finProdFinEquiv

def edgeEndpoints (T : TriangleSelection G) (k : Fin 54) : V × V :=
  let p := edgeIndexEquiv.symm k
  if p.2 = 0 then (T.x p.1, T.z p.1) else (T.y p.1, T.z p.1)

lemma edgeEndpoints_adj (T : TriangleSelection G) (k : Fin 54) :
    G.Adj (T.edgeEndpoints k).1 (T.edgeEndpoints k).2 := by
  unfold edgeEndpoints
  dsimp only
  split_ifs
  · exact T.adj_xz _
  · exact T.adj_yz _

lemma edgeEndpoints_ne (T : TriangleSelection G) (k : Fin 54) :
    (T.edgeEndpoints k).1 ≠ (T.edgeEndpoints k).2 :=
  (T.edgeEndpoints_adj k).ne

def diffMatrixInt (T : TriangleSelection G) : Matrix V (Fin 54) ℤ :=
  Matrix.of fun v k =>
    let e := T.edgeEndpoints k
    (if v = e.1 then (1 : ℤ) else 0) - (if v = e.2 then 1 else 0)

def diffMatrix (T : TriangleSelection G) : Matrix V (Fin 54) ℚ :=
  Matrix.of fun v k =>
    let e := T.edgeEndpoints k
    (if v = e.1 then (1 : ℚ) else 0) - (if v = e.2 then 1 else 0)

lemma diffMatrix_eq_map (T : TriangleSelection G) :
    T.diffMatrix = T.diffMatrixInt.map (Int.castRingHom ℚ) := by
  ext v k
  simp [diffMatrix, diffMatrixInt]

def edgeGraph (T : TriangleSelection G) : SimpleGraph V where
  Adj u v := ∃ k : Fin 54,
    ((T.edgeEndpoints k).1 = u ∧ (T.edgeEndpoints k).2 = v) ∨
    ((T.edgeEndpoints k).1 = v ∧ (T.edgeEndpoints k).2 = u)
  symm := ⟨fun _ _ ⟨k, h⟩ => ⟨k, h.symm⟩⟩
  loopless := ⟨fun _ ⟨k, h⟩ => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact T.edgeEndpoints_ne k (h1.trans h2.symm)
    · exact T.edgeEndpoints_ne k (h1.trans h2.symm)⟩

lemma edgeGraph_le (T : TriangleSelection G) : T.edgeGraph ≤ G := by
  intro u v ⟨k, h⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact T.edgeEndpoints_adj k
  · exact (T.edgeEndpoints_adj k).symm

lemma edgeGraph_adj_endpoints (T : TriangleSelection G) (k : Fin 54) :
    T.edgeGraph.Adj (T.edgeEndpoints k).1 (T.edgeEndpoints k).2 :=
  ⟨k, Or.inl ⟨rfl, rfl⟩⟩

lemma edgeGraph_adj_xz (T : TriangleSelection G) (i : Fin 27) :
    T.edgeGraph.Adj (T.x i) (T.z i) := by
  refine ⟨edgeIndexEquiv (i, 0), Or.inl ?_⟩
  simp [edgeEndpoints]

lemma edgeGraph_adj_yz (T : TriangleSelection G) (i : Fin 27) :
    T.edgeGraph.Adj (T.y i) (T.z i) := by
  refine ⟨edgeIndexEquiv (i, 1), Or.inl ?_⟩
  simp [edgeEndpoints]

lemma connectedComponentMk_endpoints (T : TriangleSelection G) (k : Fin 54) :
    T.edgeGraph.connectedComponentMk (T.edgeEndpoints k).1 =
      T.edgeGraph.connectedComponentMk (T.edgeEndpoints k).2 :=
  ConnectedComponent.connectedComponentMk_eq_of_adj (T.edgeGraph_adj_endpoints k)

lemma connectedComponentMk_endpoint_eq_z (T : TriangleSelection G) (k : Fin 54) :
    T.edgeGraph.connectedComponentMk (T.edgeEndpoints k).2 =
      T.edgeGraph.connectedComponentMk (T.z (edgeIndexEquiv.symm k).1) := by
  unfold edgeEndpoints
  dsimp only
  split_ifs <;> rfl

variable [Fintype V]

noncomputable def componentFinset (T : TriangleSelection G) (c : T.edgeGraph.ConnectedComponent) :
    Finset V :=
  letI := Classical.decEq T.edgeGraph.ConnectedComponent
  Finset.univ.filter fun v => T.edgeGraph.connectedComponentMk v = c

noncomputable def componentSize (T : TriangleSelection G) (c : T.edgeGraph.ConnectedComponent) : ℕ :=
  (T.componentFinset c).card

noncomputable def trianglesInComponent (T : TriangleSelection G)
    (c : T.edgeGraph.ConnectedComponent) : Finset (Fin 27) :=
  letI := Classical.decEq T.edgeGraph.ConnectedComponent
  Finset.univ.filter fun i => T.edgeGraph.connectedComponentMk (T.z i) = c

noncomputable def componentMatrixInt (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) : Matrix V (Fin 45) ℤ :=
  letI := Classical.decEq T.edgeGraph.ConnectedComponent
  Matrix.of fun v i => if T.edgeGraph.connectedComponentMk v = e i then 1 else 0

noncomputable def componentMatrix (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) : Matrix V (Fin 45) ℚ :=
  letI := Classical.decEq T.edgeGraph.ConnectedComponent
  Matrix.of fun v i => if T.edgeGraph.connectedComponentMk v = e i then 1 else 0

omit [Fintype V] in
lemma componentMatrix_eq_map (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    T.componentMatrix e = (T.componentMatrixInt e).map (Int.castRingHom ℚ) := by
  classical
  ext v i
  simp [componentMatrix, componentMatrixInt]

lemma mem_componentFinset (T : TriangleSelection G) (c : T.edgeGraph.ConnectedComponent) (v : V) :
    v ∈ T.componentFinset c ↔ T.edgeGraph.connectedComponentMk v = c := by
  classical
  simp [componentFinset]

lemma componentSize_pos (T : TriangleSelection G) (c : T.edgeGraph.ConnectedComponent) :
    0 < T.componentSize c := by
  obtain ⟨v, hv⟩ := c.exists_rep
  exact Finset.card_pos.mpr ⟨v, (T.mem_componentFinset c v).mpr hv⟩

lemma componentSize_eq_ncard (T : TriangleSelection G) (c : T.edgeGraph.ConnectedComponent) :
    T.componentSize c = c.supp.ncard := by
  classical
  have h : (T.componentFinset c : Set V) = c.supp := by
    ext v
    simp [mem_componentFinset, ConnectedComponent.mem_supp_iff]
  rw [← h, Set.ncard_coe_finset]
  rfl

noncomputable def stepCoeff (T : TriangleSelection G) {u v : V}
    (hadj : T.edgeGraph.Adj u v) : Fin 54 → ℤ :=
  let k := Classical.choose hadj
  let s : ℤ := if (T.edgeEndpoints k).1 = u then 1 else -1
  fun j => if j = k then s else 0

omit [Fintype V] in
lemma stepCoeff_edge_eq (T : TriangleSelection G) {u v : V} (hadj : T.edgeGraph.Adj u v) :
    let k := Classical.choose hadj
    s((T.edgeEndpoints k).1, (T.edgeEndpoints k).2) = s(u, v) := by
  dsimp only
  rcases Classical.choose_spec hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]

omit [Fintype V] in
lemma stepCoeff_self_ne_zero (T : TriangleSelection G) {u v : V} (hadj : T.edgeGraph.Adj u v) :
    T.stepCoeff hadj (Classical.choose hadj) ≠ 0 := by
  change (if Classical.choose hadj = Classical.choose hadj then
    (if (T.edgeEndpoints (Classical.choose hadj)).1 = u then (1 : ℤ) else -1) else 0) ≠ 0
  simp only [↓reduceIte]
  split_ifs <;> decide

omit [Fintype V] in
lemma diffMatrixInt_mulVec_stepCoeff (T : TriangleSelection G) {u v : V}
    (hadj : T.edgeGraph.Adj u v) :
    T.diffMatrixInt *ᵥ T.stepCoeff hadj =
      fun w => (if w = u then (1 : ℤ) else 0) - (if w = v then 1 else 0) := by
  have hk := Classical.choose_spec hadj
  funext w
  simp only [Matrix.mulVec, dotProduct, stepCoeff, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, diffMatrixInt, Matrix.of_apply]
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, ↓reduceIte, h2, mul_one]
  · simp only [h1, h2, hadj.ne.symm, ↓reduceIte]
    ring

noncomputable def walkCoeff (T : TriangleSelection G) :
    ∀ {a b : V}, T.edgeGraph.Walk a b → (Fin 54 → ℤ)
  | _, _, Walk.nil => 0
  | _, _, Walk.cons hadj q => T.stepCoeff hadj + T.walkCoeff q

omit [Fintype V] in
lemma diffMatrixInt_mulVec_walkCoeff (T : TriangleSelection G) {a b : V}
    (p : T.edgeGraph.Walk a b) :
    T.diffMatrixInt *ᵥ T.walkCoeff p =
      fun w => (if w = a then (1 : ℤ) else 0) - (if w = b then 1 else 0) := by
  induction p with
  | nil =>
    funext w
    simp [walkCoeff]
  | cons hadj q ih =>
    unfold walkCoeff
    rw [Matrix.mulVec_add, T.diffMatrixInt_mulVec_stepCoeff hadj, ih]
    funext w
    simp only [Pi.add_apply]
    ring

omit [Fintype V] in
lemma walkCoeff_eq_zero_of_notMem_edges (T : TriangleSelection G) {a b : V}
    (p : T.edgeGraph.Walk a b) {k : Fin 54}
    (hk : s((T.edgeEndpoints k).1, (T.edgeEndpoints k).2) ∉ p.edges) :
    T.walkCoeff p k = 0 := by
  induction p with
  | nil => rfl
  | @cons u v w hadj q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hk
    unfold walkCoeff
    rw [Pi.add_apply, ih hk.2, add_zero]
    have hne : k ≠ Classical.choose hadj := by
      intro h
      apply hk.1
      rw [h]
      exact T.stepCoeff_edge_eq hadj
    change (if k = Classical.choose hadj then
      (if (T.edgeEndpoints (Classical.choose hadj)).1 = u then (1 : ℤ) else -1) else 0) = 0
    simp [hne]

lemma diffMatrix_rank_eq (T : TriangleSelection G) [DecidableRel G.Adj]
    (hrank : (projE G * T.diffMatrix).rank = 54) :
    T.diffMatrix.rank = 54 := by
  have hle1 : (projE G * T.diffMatrix).rank ≤ T.diffMatrix.rank :=
    Matrix.rank_mul_le_right (projE G) T.diffMatrix
  have hle2 : T.diffMatrix.rank ≤ 54 := by
    simpa using Matrix.rank_le_card_width T.diffMatrix
  omega

lemma diffMatrix_mulVecLin_injective (T : TriangleSelection G) [DecidableRel G.Adj]
    (hrank : (projE G * T.diffMatrix).rank = 54) :
    Function.Injective T.diffMatrix.mulVecLin := by
  have hker := T.diffMatrix.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, T.diffMatrix_rank_eq hrank,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hker
  have h0 : Module.finrank ℚ (LinearMap.ker T.diffMatrix.mulVecLin) = 0 := by omega
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp h0

lemma projE_mul_diffMatrix_mulVecLin_injective (T : TriangleSelection G) [DecidableRel G.Adj]
    (hrank : (projE G * T.diffMatrix).rank = 54) :
    Function.Injective (projE G * T.diffMatrix).mulVecLin := by
  have hker := (projE G * T.diffMatrix).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, hrank,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hker
  have h0 : Module.finrank ℚ (LinearMap.ker (projE G * T.diffMatrix).mulVecLin) = 0 := by omega
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp h0

theorem edgeGraph_isAcyclic (T : TriangleSelection G) [DecidableRel G.Adj]
    (hrank : (projE G * T.diffMatrix).rank = 54) :
    T.edgeGraph.IsAcyclic := by
  intro v p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ u _ hadj q =>
    have hnodup : (Walk.cons hadj q).edges.Nodup := hp.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnodup
    let cInt : Fin 54 → ℤ := T.walkCoeff (Walk.cons hadj q)
    let cRat : Fin 54 → ℚ := fun k => (cInt k : ℚ)
    have hzeroInt : T.diffMatrixInt *ᵥ cInt = 0 := by
      rw [T.diffMatrixInt_mulVec_walkCoeff]
      funext w
      simp
    have hzeroRat : T.diffMatrix *ᵥ cRat = 0 := by
      funext w
      have hw := congrFun hzeroInt w
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hw ⊢
      have hcast : ∑ k, T.diffMatrix w k * cRat k =
          ((∑ k, T.diffMatrixInt w k * cInt k : ℤ) : ℚ) := by
        rw [T.diffMatrix_eq_map]
        push_cast
        rfl
      rw [hcast, hw, Int.cast_zero]
    have hcRat0 : cRat = 0 :=
      T.diffMatrix_mulVecLin_injective hrank (by simpa [Matrix.mulVecLin_apply] using hzeroRat)
    let k₀ := Classical.choose hadj
    have hk₀_notMem : s((T.edgeEndpoints k₀).1, (T.edgeEndpoints k₀).2) ∉ q.edges := by
      rw [T.stepCoeff_edge_eq hadj]
      exact hnodup.1
    have hq0 : T.walkCoeff q k₀ = 0 := T.walkCoeff_eq_zero_of_notMem_edges q hk₀_notMem
    have hcInt_ne : cInt k₀ ≠ 0 := by
      dsimp only [cInt, walkCoeff]
      rw [Pi.add_apply, hq0, add_zero]
      exact T.stepCoeff_self_ne_zero hadj
    have hcRat_k0 : (cInt k₀ : ℚ) = 0 := congrFun hcRat0 k₀
    exact hcInt_ne (by exact_mod_cast hcRat_k0)

lemma ker_diffMatrix_transpose_eq_range_canonical (T : TriangleSelection G) :
    letI := Classical.decEq T.edgeGraph.ConnectedComponent
    let Zc : Matrix V T.edgeGraph.ConnectedComponent ℚ :=
      Matrix.of fun v c => if T.edgeGraph.connectedComponentMk v = c then 1 else 0
    LinearMap.ker T.diffMatrixᵀ.mulVecLin = LinearMap.range Zc.mulVecLin := by
  classical
  dsimp only
  let Zc : Matrix V T.edgeGraph.ConnectedComponent ℚ :=
    Matrix.of fun v c => if T.edgeGraph.connectedComponentMk v = c then 1 else 0
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hf
    have hadj_eq : ∀ u v : V, T.edgeGraph.Adj u v → f u = f v := by
      intro u v ⟨k, hk⟩
      have hfk := congrFun hf k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        diffMatrix, Matrix.of_apply, Pi.zero_apply, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hfk
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hfk; linarith
      · rw [h1, h2] at hfk; linarith
    have hwalk_eq : ∀ {u v : V} (p : T.edgeGraph.Walk u v), f u = f v := by
      intro u v p
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
    let α : T.edgeGraph.ConnectedComponent → ℚ :=
      ConnectedComponent.lift f fun _ _ p _ => hwalk_eq p
    refine ⟨α, ?_⟩
    funext v
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  · rintro ⟨α, rfl⟩
    funext k
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      diffMatrix, Matrix.of_apply, Pi.zero_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [T.connectedComponentMk_endpoints k, sub_self]

theorem card_connectedComponent (T : TriangleSelection G) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (hrank : (projE G * T.diffMatrix).rank = 54) :
    Nat.card T.edgeGraph.ConnectedComponent = 45 := by
  classical
  let Zc : Matrix V T.edgeGraph.ConnectedComponent ℚ :=
    Matrix.of fun v c => if T.edgeGraph.connectedComponentMk v = c then 1 else 0
  have hZc_inj : Function.Injective Zc.mulVecLin := by
    intro α β hαβ
    funext c
    obtain ⟨v, hv_eq⟩ := c.exists_rep
    have hv' : T.edgeGraph.connectedComponentMk v = c := hv_eq
    rw [← hv']
    have hv := congrFun hαβ v
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Zc] using hv
  have hfin_ker :
      Module.finrank ℚ (LinearMap.ker T.diffMatrixᵀ.mulVecLin) =
        Fintype.card T.edgeGraph.ConnectedComponent := by
    rw [T.ker_diffMatrix_transpose_eq_range_canonical]
    have hr := Zc.mulVecLin.finrank_range_add_finrank_ker
    have hk : LinearMap.ker Zc.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hZc_inj
    rw [hk, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at hr
    exact hr
  have hnull := T.diffMatrixᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, T.diffMatrix_rank_eq hrank,
    hfin_ker, Module.finrank_fintype_fun_eq_card, hG.card] at hnull
  rw [Nat.card_eq_fintype_card]
  omega

theorem nonempty_equiv_connectedComponent (T : TriangleSelection G) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (hrank : (projE G * T.diffMatrix).rank = 54) :
    Nonempty (Fin 45 ≃ T.edgeGraph.ConnectedComponent) := by
  classical
  have hcard : Fintype.card T.edgeGraph.ConnectedComponent = 45 := by
    rw [← Nat.card_eq_fintype_card]
    exact T.card_connectedComponent hG hrank
  exact ⟨Fintype.equivOfCardEq (by simp [hcard])⟩

theorem componentSize_eq_two_mul_triangles_add_one (T : TriangleSelection G) [DecidableRel G.Adj]
    (hrank : (projE G * T.diffMatrix).rank = 54) (c : T.edgeGraph.ConnectedComponent) :
    T.componentSize c = 2 * (T.trianglesInComponent c).card + 1 := by
  classical
  let Vc := {v : V // T.edgeGraph.connectedComponentMk v = c}
  let Ec := {k : Fin 54 // T.edgeGraph.connectedComponentMk (T.z (edgeIndexEquiv.symm k).1) = c}
  let Bc : Matrix Vc Ec ℚ := T.diffMatrix.submatrix Subtype.val Subtype.val
  have hEc_card : Fintype.card Ec = 2 * (T.trianglesInComponent c).card := by
    let eE : Ec ≃ {i : Fin 27 // T.edgeGraph.connectedComponentMk (T.z i) = c} × Fin 2 :=
      { toFun := fun k => (⟨(edgeIndexEquiv.symm k.1).1, k.2⟩, (edgeIndexEquiv.symm k.1).2)
        invFun := fun p => ⟨edgeIndexEquiv (p.1.1, p.2), by simpa using p.1.2⟩
        left_inv := fun k => by ext; simp
        right_inv := fun p => by
          rcases p with ⟨⟨i, hi⟩, s⟩
          ext <;> simp }
    rw [Fintype.card_congr eE, Fintype.card_prod, Fintype.card_fin, mul_comm]
    congr 1
    rw [Fintype.card_subtype]
    rfl
  have hBc_inj : Function.Injective Bc.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα
    let α' : Fin 54 → ℚ := fun k =>
      if hk : T.edgeGraph.connectedComponentMk (T.z (edgeIndexEquiv.symm k).1) = c then
        α ⟨k, hk⟩
      else 0
    have hBα' : T.diffMatrix *ᵥ α' = 0 := by
      funext v
      by_cases hv : T.edgeGraph.connectedComponentMk v = c
      · have h1 := congrFun hα ⟨v, hv⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Bc,
          Matrix.submatrix_apply] at h1 ⊢
        rw [← h1]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin 54 => T.edgeGraph.connectedComponentMk (T.z (edgeIndexEquiv.symm k).1) = c)]
        have hzero : ∑ k ∈ Finset.univ.filter
            (fun k : Fin 54 => ¬ T.edgeGraph.connectedComponentMk (T.z (edgeIndexEquiv.symm k).1) = c),
            T.diffMatrix v k * α' k = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          simp [α', (Finset.mem_filter.mp hk).2]
        rw [hzero, add_zero]
        rw [Finset.sum_subtype (Finset.univ.filter fun k : Fin 54 =>
          T.edgeGraph.connectedComponentMk (T.z (edgeIndexEquiv.symm k).1) = c)
          (p := fun k : Fin 54 => T.edgeGraph.connectedComponentMk (T.z (edgeIndexEquiv.symm k).1) = c)
          (fun k => by simp)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [α', k.2]
      · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : T.edgeGraph.connectedComponentMk (T.z (edgeIndexEquiv.symm k).1) = c
        · have h2 : T.edgeGraph.connectedComponentMk (T.edgeEndpoints k).2 = c := by
            rw [T.connectedComponentMk_endpoint_eq_z k, hk]
          have h1 : T.edgeGraph.connectedComponentMk (T.edgeEndpoints k).1 = c := by
            rw [T.connectedComponentMk_endpoints k, h2]
          have hne1 : v ≠ (T.edgeEndpoints k).1 := fun h => hv (h ▸ h1)
          have hne2 : v ≠ (T.edgeEndpoints k).2 := fun h => hv (h ▸ h2)
          simp [diffMatrix, hne1, hne2]
        · simp [α', hk]
    have hα'0 : α' = 0 :=
      T.diffMatrix_mulVecLin_injective hrank (by simpa [Matrix.mulVecLin_apply] using hBα')
    funext k
    have := congrFun hα'0 k.1
    simpa [α', k.2] using this
  have hBc_rank : Bc.rank = Fintype.card Ec := by
    rw [← Matrix.finrank_range_mulVecLin]
    have hr := Bc.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hBc_inj, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card] at hr
    exact hr
  have hker_BcT : LinearMap.ker Bcᵀ.mulVecLin = Submodule.span ℚ {fun _ : Vc => (1 : ℚ)} := by
    ext f
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hf
      have hadj : ∀ {u v : V} (hu : T.edgeGraph.connectedComponentMk u = c)
          (hv : T.edgeGraph.connectedComponentMk v = c),
          T.edgeGraph.Adj u v → f ⟨u, hu⟩ = f ⟨v, hv⟩ := by
        intro u v hu hv ⟨k, hk⟩
        have hk_mem : T.edgeGraph.connectedComponentMk (T.z (edgeIndexEquiv.symm k).1) = c := by
          rw [← T.connectedComponentMk_endpoint_eq_z k]
          rcases hk with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [h2, hv]
          · rw [← T.connectedComponentMk_endpoints k, h1, hv]
        have hfk := congrFun hf ⟨k, hk_mem⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Bc, Matrix.submatrix_apply, diffMatrix, Matrix.of_apply, Pi.zero_apply] at hfk
        have h1c : T.edgeGraph.connectedComponentMk (T.edgeEndpoints k).1 = c := by
          rw [T.connectedComponentMk_endpoints k, T.connectedComponentMk_endpoint_eq_z k, hk_mem]
        have h2c : T.edgeGraph.connectedComponentMk (T.edgeEndpoints k).2 = c := by
          rw [T.connectedComponentMk_endpoint_eq_z k, hk_mem]
        have hsum : ∑ x : Vc,
            ((if x.1 = (T.edgeEndpoints k).1 then (1 : ℚ) else 0) -
              (if x.1 = (T.edgeEndpoints k).2 then 1 else 0)) * f x =
            f ⟨(T.edgeEndpoints k).1, h1c⟩ - f ⟨(T.edgeEndpoints k).2, h2c⟩ := by
          simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
          have hs1 : ∑ x : Vc, (if x.1 = (T.edgeEndpoints k).1 then f x else 0) =
              f ⟨(T.edgeEndpoints k).1, h1c⟩ := by
            rw [Finset.sum_eq_single ⟨(T.edgeEndpoints k).1, h1c⟩]
            · simp
            · intro x _ hx
              have hne : x.1 ≠ (T.edgeEndpoints k).1 := fun h => hx (Subtype.ext h)
              simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hs2 : ∑ x : Vc, (if x.1 = (T.edgeEndpoints k).2 then f x else 0) =
              f ⟨(T.edgeEndpoints k).2, h2c⟩ := by
            rw [Finset.sum_eq_single ⟨(T.edgeEndpoints k).2, h2c⟩]
            · simp
            · intro x _ hx
              have hne : x.1 ≠ (T.edgeEndpoints k).2 := fun h => hx (Subtype.ext h)
              simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hs1, hs2]
        rw [hsum] at hfk
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have he1 : (⟨(T.edgeEndpoints k).1, h1c⟩ : Vc) = ⟨u, hu⟩ := Subtype.ext h1
          have he2 : (⟨(T.edgeEndpoints k).2, h2c⟩ : Vc) = ⟨v, hv⟩ := Subtype.ext h2
          rw [he1, he2] at hfk; linarith
        · have he1 : (⟨(T.edgeEndpoints k).1, h1c⟩ : Vc) = ⟨v, hv⟩ := Subtype.ext h1
          have he2 : (⟨(T.edgeEndpoints k).2, h2c⟩ : Vc) = ⟨u, hu⟩ := Subtype.ext h2
          rw [he1, he2] at hfk; linarith
      have hwalk : ∀ {u v : V} (p : T.edgeGraph.Walk u v)
          (hu : T.edgeGraph.connectedComponentMk u = c)
          (hv : T.edgeGraph.connectedComponentMk v = c), f ⟨u, hu⟩ = f ⟨v, hv⟩ := by
        intro u v p
        induction p with
        | nil => intro hu hv; rfl
        | @cons a b d hab q ih =>
          intro ha hd
          have hb : T.edgeGraph.connectedComponentMk b = c :=
            (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm.trans ha
          exact (hadj ha hb hab).trans (ih hb hd)
      obtain ⟨v₀, hv₀⟩ := c.exists_rep
      refine ⟨f ⟨v₀, hv₀⟩, ?_⟩
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      have hreach : T.edgeGraph.Reachable v₀ x.1 :=
        ConnectedComponent.exact (hv₀.trans x.2.symm)
      exact hreach.elim fun p => hwalk p hv₀ x.2
    · rintro ⟨a, rfl⟩
      funext k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Bc, Matrix.submatrix_apply, diffMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        mul_one, Pi.zero_apply]
      have h1c : T.edgeGraph.connectedComponentMk (T.edgeEndpoints k.1).1 = c := by
        rw [T.connectedComponentMk_endpoints k.1, T.connectedComponentMk_endpoint_eq_z k.1, k.2]
      have h2c : T.edgeGraph.connectedComponentMk (T.edgeEndpoints k.1).2 = c := by
        rw [T.connectedComponentMk_endpoint_eq_z k.1, k.2]
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
      have hs1 : ∑ x : Vc, (if x.1 = (T.edgeEndpoints k.1).1 then a else 0) = a := by
        rw [Finset.sum_eq_single ⟨(T.edgeEndpoints k.1).1, h1c⟩]
        · simp
        · intro x _ hx; simp [show x.1 ≠ (T.edgeEndpoints k.1).1 from fun h => hx (Subtype.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs2 : ∑ x : Vc, (if x.1 = (T.edgeEndpoints k.1).2 then a else 0) = a := by
        rw [Finset.sum_eq_single ⟨(T.edgeEndpoints k.1).2, h2c⟩]
        · simp
        · intro x _ hx; simp [show x.1 ≠ (T.edgeEndpoints k.1).2 from fun h => hx (Subtype.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hs1, hs2, sub_self]
  have hker_dim : Module.finrank ℚ (LinearMap.ker Bcᵀ.mulVecLin) = 1 := by
    rw [hker_BcT]
    obtain ⟨v₀, hv₀⟩ := c.exists_rep
    have hne : (fun _ : Vc => (1 : ℚ)) ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨v₀, hv₀⟩
      norm_num at this
    exact finrank_span_singleton hne
  have hnull := Bcᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, hBc_rank, hEc_card, hker_dim,
    Module.finrank_fintype_fun_eq_card] at hnull
  have hVc_card : Fintype.card Vc = T.componentSize c := by
    rw [Fintype.card_subtype]
    rfl
  omega

theorem componentSize_odd (T : TriangleSelection G) [DecidableRel G.Adj]
    (hrank : (projE G * T.diffMatrix).rank = 54) (c : T.edgeGraph.ConnectedComponent) :
    Odd (T.componentSize c) :=
  ⟨(T.trianglesInComponent c).card, T.componentSize_eq_two_mul_triangles_add_one hrank c⟩

lemma componentMatrixInt_transpose_mul_diffMatrixInt (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    (T.componentMatrixInt e)ᵀ * T.diffMatrixInt = 0 := by
  classical
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, componentMatrixInt, diffMatrixInt,
    Matrix.of_apply, Matrix.zero_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [T.connectedComponentMk_endpoints k, sub_self]

lemma componentMatrix_transpose_mul_diffMatrix (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    (T.componentMatrix e)ᵀ * T.diffMatrix = 0 := by
  classical
  ext i k
  have h := congrFun (congrFun (T.componentMatrixInt_transpose_mul_diffMatrixInt e) i) k
  rw [T.componentMatrix_eq_map, T.diffMatrix_eq_map]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.zero_apply,
    eq_intCast] at h ⊢
  have hcast : ∑ v, ((T.componentMatrixInt e v i : ℤ) : ℚ) * ((T.diffMatrixInt v k : ℤ) : ℚ) =
      ((∑ v, T.componentMatrixInt e v i * T.diffMatrixInt v k : ℤ) : ℚ) := by
    push_cast
    rfl
  rw [hcast, h, Int.cast_zero]

lemma componentMatrixInt_transpose_mul_self (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    (T.componentMatrixInt e)ᵀ * T.componentMatrixInt e =
      Matrix.diagonal fun i => (T.componentSize (e i) : ℤ) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, componentMatrixInt, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hterm : ∀ v : V,
        (if T.edgeGraph.connectedComponentMk v = e i then (1 : ℤ) else 0) *
          (if T.edgeGraph.connectedComponentMk v = e i then 1 else 0) =
        if T.edgeGraph.connectedComponentMk v = e i then 1 else 0 := by
      intro v; split_ifs <;> norm_num
    simp_rw [hterm]
    rw [Finset.sum_boole]
    rfl
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : T.edgeGraph.connectedComponentMk v = e i
    · simp [hv, hij]
    · simp [hv]

omit [Fintype V] in
lemma componentMatrix_mulVecLin_injective (T : TriangleSelection G)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    Function.Injective (T.componentMatrix e).mulVecLin := by
  classical
  intro α β hαβ
  funext i
  obtain ⟨v, hv_eq⟩ := (e i).exists_rep
  have hv : T.edgeGraph.connectedComponentMk v = e i := hv_eq
  have h := congrFun hαβ v
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, componentMatrix, Matrix.of_apply] at h
  have hsum : ∀ γ : Fin 45 → ℚ,
      ∑ j, (if T.edgeGraph.connectedComponentMk v = e j then (1 : ℚ) else 0) * γ j = γ i := by
    intro γ
    rw [Finset.sum_eq_single i]
    · simp [hv]
    · intro j _ hji
      have hne : T.edgeGraph.connectedComponentMk v ≠ e j :=
        fun h => hji (e.injective (h.symm.trans hv))
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  rwa [hsum α, hsum β] at h

theorem range_diffMatrix_eq_ker_componentMatrix_transpose (T : TriangleSelection G)
    [DecidableRel G.Adj] (hG : G.IsSRGWith 99 14 1 2)
    (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    LinearMap.range T.diffMatrix.mulVecLin = LinearMap.ker (T.componentMatrix e)ᵀ.mulVecLin := by
  have hle : LinearMap.range T.diffMatrix.mulVecLin ≤
      LinearMap.ker (T.componentMatrix e)ᵀ.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      T.componentMatrix_transpose_mul_diffMatrix e, Matrix.zero_mulVec]
  have hZrank : (T.componentMatrix e).rank = 45 := by
    rw [← Matrix.finrank_range_mulVecLin]
    have hr := (T.componentMatrix e).mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr (T.componentMatrix_mulVecLin_injective e), finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
    exact hr
  have hker_dim : Module.finrank ℚ (LinearMap.ker (T.componentMatrix e)ᵀ.mulVecLin) = 54 := by
    have hr := (T.componentMatrix e)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, hZrank,
      Module.finrank_fintype_fun_eq_card, hG.card] at hr
    omega
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [Matrix.finrank_range_mulVecLin, T.diffMatrix_rank_eq hrank, hker_dim]

lemma range_projE_mul_diffMatrix_eq_eigenspaceE (T : TriangleSelection G) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (hrank : (projE G * T.diffMatrix).rank = 54) :
    LinearMap.range (projE G * T.diffMatrix).mulVecLin = eigenspaceE G := by
  have hle : LinearMap.range (projE G * T.diffMatrix).mulVecLin ≤ eigenspaceE G := by
    rintro _ ⟨v, rfl⟩
    rw [← range_projE_eq_eigenspaceE hG]
    exact ⟨T.diffMatrix *ᵥ v, by simp [Matrix.mulVec_mulVec]⟩
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [Matrix.finrank_range_mulVecLin, hrank, finrank_eigenspaceE hG]

lemma one_sub_projE_mul_componentMatrix_injective (T : TriangleSelection G) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    Function.Injective (((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro α hα
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at hα
  have hmem : T.componentMatrix e *ᵥ α ∈ eigenspaceE G := by
    rw [← range_projE_eq_eigenspaceE hG]
    exact ⟨T.componentMatrix e *ᵥ α, hα.symm⟩
  rw [← T.range_projE_mul_diffMatrix_eq_eigenspaceE hG hrank, LinearMap.mem_range] at hmem
  obtain ⟨β, hβ⟩ := hmem
  have hdot : (T.componentMatrix e *ᵥ α) ⬝ᵥ (T.componentMatrix e *ᵥ α) = 0 := by
    calc (T.componentMatrix e *ᵥ α) ⬝ᵥ (T.componentMatrix e *ᵥ α)
        = (T.componentMatrix e *ᵥ α) ⬝ᵥ ((projE G * T.diffMatrix) *ᵥ β) := by rw [← hβ]; rfl
      _ = (T.componentMatrix e *ᵥ α) ⬝ᵥ (projE G *ᵥ (T.diffMatrix *ᵥ β)) := by
            rw [Matrix.mulVec_mulVec]
      _ = (projE G *ᵥ (T.componentMatrix e *ᵥ α)) ⬝ᵥ (T.diffMatrix *ᵥ β) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, projE_transpose]
      _ = (T.componentMatrix e *ᵥ α) ⬝ᵥ (T.diffMatrix *ᵥ β) := by rw [← hα]
      _ = α ⬝ᵥ (((T.componentMatrix e)ᵀ * T.diffMatrix) *ᵥ β) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.mulVec_mulVec, dotProduct_comm]
      _ = 0 := by rw [T.componentMatrix_transpose_mul_diffMatrix e, Matrix.zero_mulVec,
            dotProduct_zero]
  have hZα : T.componentMatrix e *ᵥ α = 0 := eq_zero_of_dotProduct_self_eq_zero hdot
  exact T.componentMatrix_mulVecLin_injective e (by simpa [Matrix.mulVecLin_apply] using hZα)

noncomputable def projectedComponentVec (T : TriangleSelection G) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent)
    (i : Fin 45) : eigenspaceD G :=
  ⟨((1 : Matrix V V ℚ) - projE G) *ᵥ (T.componentMatrix e).col i,
    (one_sub_projE_isOrthProj hG ((T.componentMatrix e).col i)).1⟩

theorem projectedComponentVec_linearIndependent (T : TriangleSelection G) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    LinearIndependent ℚ (T.projectedComponentVec hG e) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hval : ∑ i : Fin 45, α i • (((1 : Matrix V V ℚ) - projE G) *ᵥ (T.componentMatrix e).col i) = 0 := by
    have h := congrArg Subtype.val hα
    simpa [projectedComponentVec] using h
  have hmv : (((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e) *ᵥ α = 0 := by
    rw [← hval]
    funext v
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.col_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => by ring
  have hα0 : α = 0 :=
    T.one_sub_projE_mul_componentMatrix_injective hG hrank e
      (by rw [Matrix.mulVecLin_apply, hmv, map_zero])
  intro i
  exact congrFun hα0 i

noncomputable def projectedComponentBasis (T : TriangleSelection G) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    Module.Basis (Fin 45) ℚ (eigenspaceD G) :=
  basisOfLinearIndependentOfCardEqFinrank
    (T.projectedComponentVec_linearIndependent hG hrank e)
    (by rw [Fintype.card_fin, finrank_eigenspaceD hG])

lemma projectedComponentBasis_apply (T : TriangleSelection G) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) (i : Fin 45) :
    ((T.projectedComponentBasis hG hrank e i : eigenspaceD G) : V → ℚ) =
      ((1 : Matrix V V ℚ) - projE G) *ᵥ (T.componentMatrix e).col i := by
  simp [projectedComponentBasis, projectedComponentVec]

lemma range_one_sub_projE_mul_componentMatrix_eq_eigenspaceD (T : TriangleSelection G)
    [DecidableRel G.Adj] (hG : G.IsSRGWith 99 14 1 2)
    (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    LinearMap.range (((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e).mulVecLin =
      eigenspaceD G := by
  have hle : LinearMap.range (((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e).mulVecLin ≤
      eigenspaceD G := by
    rintro _ ⟨v, rfl⟩
    rw [← range_one_sub_projE_eq_eigenspaceD hG]
    exact ⟨T.componentMatrix e *ᵥ v, by simp [Matrix.mulVec_mulVec]⟩
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hr := (((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr (T.one_sub_projE_mul_componentMatrix_injective hG hrank e),
    finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  rw [hr, finrank_eigenspaceD hG]

theorem det_gram_eq_prod_componentSize (T : TriangleSelection G) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    ((T.componentMatrix e)ᵀ * T.componentMatrix e).det =
      ∏ i : Fin 45, (T.componentSize (e i) : ℚ) ∧
    (T.diffMatrixᵀ * T.diffMatrix).det =
      ∏ i : Fin 45, (T.componentSize (e i) : ℚ) := by
  classical
  have hrep : ∀ i : Fin 45, ∃ r : V, T.edgeGraph.connectedComponentMk r = e i :=
    fun i => (e i).exists_rep
  choose r hr using hrep
  have hwalk : ∀ v : V, Nonempty (T.edgeGraph.Walk v (r (e.symm (T.edgeGraph.connectedComponentMk v)))) := by
    intro v
    apply ConnectedComponent.exact
    rw [hr, Equiv.apply_symm_apply]
  let p : ∀ v : V, T.edgeGraph.Walk v (r (e.symm (T.edgeGraph.connectedComponentMk v))) :=
    fun v => Classical.choice (hwalk v)
  let a : V → Fin 54 → ℤ := fun v => T.walkCoeff (p v)
  have ha : ∀ v : V, T.diffMatrixInt *ᵥ a v =
      fun w => (if w = v then (1 : ℤ) else 0) -
        (if w = r (e.symm (T.edgeGraph.connectedComponentMk v)) then 1 else 0) :=
    fun v => T.diffMatrixInt_mulVec_walkCoeff (p v)
  let R_int : Matrix V (Fin 45) ℤ := Matrix.of fun v i => if v = r i then 1 else 0
  let S_int : Matrix (Fin 54 ⊕ Fin 45) V ℤ :=
    Matrix.of fun x v =>
      Sum.elim (fun k => a v k)
        (fun i => if i = e.symm (T.edgeGraph.connectedComponentMk v) then 1 else 0) x
  let A_col : Matrix (Fin 54) (Fin 45) ℤ :=
    Matrix.of fun k i => ∑ v ∈ T.componentFinset (e i), a v k
  have hYS : fromCols T.diffMatrixInt R_int * S_int = 1 := by
    ext u v
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr,
      S_int, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.one_apply]
    have h1 : ∑ k : Fin 54, T.diffMatrixInt u k * a v k =
        (if u = v then (1 : ℤ) else 0) -
          (if u = r (e.symm (T.edgeGraph.connectedComponentMk v)) then 1 else 0) :=
      congrFun (ha v) u
    have h2 : ∑ i : Fin 45, R_int u i * (if i = e.symm (T.edgeGraph.connectedComponentMk v) then 1 else 0) =
        if u = r (e.symm (T.edgeGraph.connectedComponentMk v)) then 1 else 0 := by
      simp [R_int, mul_ite]
    rw [h1, h2, sub_add_cancel]
  have hUZ : T.diffMatrixInt * A_col +
      R_int * Matrix.diagonal (fun i => (T.componentSize (e i) : ℤ)) = T.componentMatrixInt e := by
    ext u i
    rw [Matrix.add_apply, Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, A_col, Matrix.of_apply, R_int, componentMatrixInt]
    have h1 : ∑ k : Fin 54, T.diffMatrixInt u k * ∑ v ∈ T.componentFinset (e i), a v k =
        ∑ v ∈ T.componentFinset (e i),
          ((if u = v then (1 : ℤ) else 0) - (if u = r i then 1 else 0)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' : e.symm (T.edgeGraph.connectedComponentMk v) = i := by
        rw [(T.mem_componentFinset (e i) v).mp hv, Equiv.symm_apply_apply]
      have h := congrFun (ha v) u
      simpa [Matrix.mulVec, dotProduct, hv'] using h
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum1 : ∑ v ∈ T.componentFinset (e i), (if u = v then (1 : ℤ) else 0) =
        if T.edgeGraph.connectedComponentMk u = e i then 1 else 0 := by
      by_cases hu : T.edgeGraph.connectedComponentMk u = e i
      · have hum : u ∈ T.componentFinset (e i) := (T.mem_componentFinset (e i) u).mpr hu
        simp [hu, hum]
      · have hum : u ∉ T.componentFinset (e i) := fun h => hu ((T.mem_componentFinset (e i) u).mp h)
        simp [hu, hum]
    rw [hsum1]
    change (if T.edgeGraph.connectedComponentMk u = e i then (1 : ℤ) else 0) -
        (T.componentSize (e i) : ℤ) * (if u = r i then 1 else 0) +
        (if u = r i then 1 else 0) * (T.componentSize (e i) : ℤ) =
      if T.edgeGraph.connectedComponentMk u = e i then 1 else 0
    ring
  have hres := det_gram_eq_of_unimodular_completion T.diffMatrixInt (T.componentMatrixInt e)
    R_int S_int A_col (fun i => T.componentSize (e i))
    (by simp [hG.card])
    (T.componentMatrixInt_transpose_mul_diffMatrixInt e)
    (T.componentMatrixInt_transpose_mul_self e)
    (fun i => T.componentSize_pos (e i))
    hYS hUZ
  dsimp only at hres
  rw [← T.diffMatrix_eq_map, ← T.componentMatrix_eq_map] at hres
  exact hres

theorem det_complementary_eq (T : TriangleSelection G) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (hrank : (projE G * T.diffMatrix).rank = 54)
    (e : Fin 45 ≃ T.edgeGraph.ConnectedComponent) :
    (T.diffMatrixᵀ * projE G * T.diffMatrix).det =
      ((T.componentMatrix e)ᵀ * ((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e).det := by
  have hPZ : ∃ L : Matrix (Fin 54) (Fin 45) ℚ,
      (projE G * T.diffMatrix) * L = projE G * T.componentMatrix e := by
    have hcol : ∀ i : Fin 45, ∃ v : Fin 54 → ℚ,
        (projE G * T.diffMatrix) *ᵥ v = (projE G * T.componentMatrix e).col i := by
      intro i
      have hmem : (projE G * T.componentMatrix e).col i ∈ eigenspaceE G := by
        rw [← range_projE_eq_eigenspaceE hG]
        refine ⟨(T.componentMatrix e).col i, ?_⟩
        ext u
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply]
      rw [← T.range_projE_mul_diffMatrix_eq_eigenspaceE hG hrank, LinearMap.mem_range] at hmem
      exact hmem
    choose L hL using hcol
    refine ⟨Matrix.of fun k i => L i k, ?_⟩
    ext u i
    have h := congrFun (hL i) u
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using h
  have hQB : ∃ K : Matrix (Fin 45) (Fin 54) ℚ,
      (((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e) * K =
        ((1 : Matrix V V ℚ) - projE G) * T.diffMatrix := by
    have hcol : ∀ k : Fin 54, ∃ v : Fin 45 → ℚ,
        (((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e) *ᵥ v =
          (((1 : Matrix V V ℚ) - projE G) * T.diffMatrix).col k := by
      intro k
      have hmem : (((1 : Matrix V V ℚ) - projE G) * T.diffMatrix).col k ∈ eigenspaceD G := by
        rw [← range_one_sub_projE_eq_eigenspaceD hG]
        refine ⟨T.diffMatrix.col k, ?_⟩
        ext u
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.col_apply]
      rw [← T.range_one_sub_projE_mul_componentMatrix_eq_eigenspaceD hG hrank e,
        LinearMap.mem_range] at hmem
      exact hmem
    choose K hK using hcol
    refine ⟨Matrix.of fun i k => K k i, ?_⟩
    ext u k
    have h := congrFun (hK k) u
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using h
  have hratio := det_complementary_ratio T.diffMatrix (T.componentMatrix e) (projE G)
    (T.componentMatrix_transpose_mul_diffMatrix e) hPZ hQB
  obtain ⟨hZdet, hBdet⟩ := T.det_gram_eq_prod_componentSize hG e
  have hprod_ne : (∏ i : Fin 45, (T.componentSize (e i) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (T.componentSize_pos (e i)).ne'
  rw [hZdet, hBdet] at hratio
  exact (mul_left_cancel₀ hprod_ne (by linarith)).symm

end TriangleSelection

theorem triangle_forest_classification [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (T : TriangleSelection G)
    (hrank : (projE G * T.diffMatrix).rank = 54) :
    T.edgeGraph.IsAcyclic ∧
    Nat.card T.edgeGraph.ConnectedComponent = 45 ∧
    (∀ c : T.edgeGraph.ConnectedComponent, Odd (T.componentSize c)) ∧
    ∀ e : Fin 45 ≃ T.edgeGraph.ConnectedComponent,
      LinearMap.range T.diffMatrix.mulVecLin = LinearMap.ker (T.componentMatrix e)ᵀ.mulVecLin ∧
      LinearIndependent ℚ (T.projectedComponentVec hG e) ∧
      Submodule.span ℚ (Set.range (T.projectedComponentVec hG e)) = ⊤ ∧
      (T.diffMatrixᵀ * T.diffMatrix).det = ∏ i : Fin 45, (T.componentSize (e i) : ℚ) ∧
      ((T.componentMatrix e)ᵀ * T.componentMatrix e).det =
        ∏ i : Fin 45, (T.componentSize (e i) : ℚ) ∧
      (T.diffMatrixᵀ * projE G * T.diffMatrix).det =
        ((T.componentMatrix e)ᵀ * ((1 : Matrix V V ℚ) - projE G) * T.componentMatrix e).det := by
  refine ⟨T.edgeGraph_isAcyclic hrank, T.card_connectedComponent hG hrank,
    T.componentSize_odd hrank, fun e => ?_⟩
  obtain ⟨hZdet, hBdet⟩ := T.det_gram_eq_prod_componentSize hG e
  have hspan : Submodule.span ℚ (Set.range (T.projectedComponentVec hG e)) = ⊤ := by
    let hb := T.projectedComponentBasis hG hrank e
    have hcoe : (hb : Fin 45 → eigenspaceD G) = T.projectedComponentVec hG e := by
      ext i v
      exact T.projectedComponentBasis_apply hG hrank e i |> fun h => congrFun h v
    rw [← hcoe]
    exact hb.span_eq
  exact ⟨T.range_diffMatrix_eq_ker_componentMatrix_transpose hG hrank e,
    T.projectedComponentVec_linearIndependent hG hrank e,
    hspan, hBdet, hZdet, T.det_complementary_eq hG hrank e⟩

end Conway99.TriangleForest
