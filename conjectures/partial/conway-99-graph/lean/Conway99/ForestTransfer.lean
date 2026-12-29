module

public import Conway99.ResponseBasis

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {W : Matrix V V ℤ} {x y z u v : V}

open TriangleForest

variable {c : Corners G} {U : Finset (Face G)}

variable (e : Fin 27 ≃ ↥U) (f : Fin 45 ≃ (c.selection e).edgeGraph.ConnectedComponent)

def Corners.outsideSpin (c : Corners G) (U s : Finset (Face G)) : Matrix V V ℤ :=
  ∑ L : Face G, if L ∈ U then 0 else if L ∈ s then -c.form L else c.form L

noncomputable def componentFlow (e : Fin 27 ≃ ↥U)
    (f : Fin 45 ≃ (c.selection e).edgeGraph.ConnectedComponent) (s : Finset (Face G)) :=
  (((c.selection e).componentMatrix f)ᵀ *
    (c.outsideSpin U s).map (Int.castRingHom ℚ)).mulVecLin.domRestrict (eigenspaceE G)

lemma component_direction {L : Face G} (hL : L ∈ U) :
    ((c.selection e).componentMatrix f)ᵀ * (c.directions L).map (Int.castRingHom ℚ) = 0 := by
  ext i j
  obtain ⟨k, hk⟩ := (faceColumn e).surjective (⟨L, hL⟩, j)
  have he := congrFun (congrFun
    ((c.selection e).componentMatrix_transpose_mul_diffMatrix f) i) k
  simpa only [Matrix.mul_apply, TriangleSelection.diffMatrix_eq_map, Matrix.map_apply,
    selection_entry, hk, Matrix.zero_apply] using he

lemma component_spin (s : Finset (Face G)) :
    ((c.selection e).componentMatrix f)ᵀ * (c.spin s).map (Int.castRingHom ℚ) =
    ((c.selection e).componentMatrix f)ᵀ * (c.outsideSpin U s).map (Int.castRingHom ℚ) := by
  rw [Corners.spin, Corners.outsideSpin, ← RingHom.mapMatrix_apply,
    ← RingHom.mapMatrix_apply, map_sum, map_sum, Matrix.mul_sum, Matrix.mul_sum]
  refine sum_congr rfl fun L _ => ?_
  by_cases hL : L ∈ U
  · have z : ((c.selection e).componentMatrix f)ᵀ *
        (Int.castRingHom ℚ).mapMatrix (c.form L) = 0 := by
      rw [Corners.form, pencil, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, component_direction e f hL, Matrix.zero_mul,
        Matrix.zero_mul]
    rw [ite_eq_left hL, map_zero, Matrix.mul_zero]
    split <;> simp only [map_neg, Matrix.mul_neg, z, neg_zero]
  · rw [ite_eq_right hL]

lemma component_transfer (s : Finset (Face G)) :
    ((c.selection e).componentMatrix f)ᵀ *
        (c.transferBlock U (fun _ => s)).map (Int.castRingHom ℚ) =
      (77 : ℚ) • (((c.selection e).componentMatrix f)ᵀ *
        (c.outsideSpin U s).map (Int.castRingHom ℚ) *
        (c.responseBlock U (fun _ => s)).map (Int.castRingHom ℚ)) := by
  rw [← component_spin e f s, Matrix.mul_assoc]
  ext i p
  have a : ((c.selection e).componentMatrix f)ᵀ *
        (c.transfer s p.1.val).map (Int.castRingHom ℚ) =
      (77 : ℚ) • (((c.selection e).componentMatrix f)ᵀ *
        ((c.spin s).map (Int.castRingHom ℚ) * (c.response s p.1.val).map (Int.castRingHom ℚ))) := by
    rw [Corners.transfer, Matrix.map_sub _ (map_sub _), cast_scale, cast_scale, Matrix.map_mul,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, component_direction e f p.1.property,
      smul_zero, sub_zero, eq_intCast]
    norm_num
  exact congrFun (congrFun a i) p.2

lemma component_faithful (h : G.IsSRGWith 99 14 1 2) (b : IsBinaryTriangleBasis c U)
    {w : V → ℚ} (hw : w ∈ eigenspaceD G)
    (hz : ((c.selection e).componentMatrix f)ᵀ.mulVecLin w = 0) : w = 0 := by
  let T := c.selection e
  have r : (projE G * T.diffMatrix).rank = 54 := (binary_basis_forest h b e).1
  have hwD : w ∈ LinearMap.ker (projE G).mulVecLin := by
    rw [ker_projE_eq_eigenspaceD h]
    exact hw
  have hwB : w ∈ LinearMap.range T.diffMatrix.mulVecLin := by
    rw [T.range_diffMatrix_eq_ker_componentMatrix_transpose h r f]
    exact hz
  obtain ⟨v, rfl⟩ := hwB
  have hv : v = 0 := by
    apply T.projE_mul_diffMatrix_mulVecLin_injective r
    rw [map_zero, mulVecLin_mul, LinearMap.comp_apply]
    exact hwD
  rw [hv, map_zero]

theorem component_range (h : G.IsSRGWith 99 14 1 2) (b : IsBinaryTriangleBasis c U)
    (s : Finset (Face G)) :
    Submodule.map ((c.selection e).componentMatrix f)ᵀ.mulVecLin
        (LinearMap.range ((c.transferBlock U (fun _ => s)).map (Int.castRingHom ℚ)).mulVecLin) =
      LinearMap.range (componentFlow e f s) := by
  rw [← LinearMap.range_comp, ← mulVecLin_mul, component_transfer e f s]
  let X := (c.responseBlock U (fun _ => s)).map (Int.castRingHom ℚ)
  let H := ((c.selection e).componentMatrix f)ᵀ * (c.outsideSpin U s).map (Int.castRingHom ℚ)
  have a : ((77 : ℚ) • (H * X)).mulVecLin = (77 : ℚ) • (H * X).mulVecLin := by
    apply LinearMap.ext
    intro v
    exact Matrix.smul_mulVec (77 : ℚ) (H * X) v
  rw [a, LinearMap.range_smul _ _ (by norm_num), mulVecLin_mul, LinearMap.range_comp]
  have hx : LinearMap.range X.mulVecLin = eigenspaceE G := (response_basis h b _).2
  rw [hx, componentFlow, LinearMap.range_domRestrict]

theorem transfer_membership (h : G.IsSRGWith 99 14 1 2) (b : IsBinaryTriangleBasis c U)
    (s : Finset (Face G)) (v : V → ℚ) :
    v ∈ LinearMap.range ((c.transferBlock U (fun _ => s)).map (Int.castRingHom ℚ)).mulVecLin ↔
      v ∈ eigenspaceF G ∧ ((c.selection e).componentMatrix f)ᵀ.mulVecLin v ∈
        LinearMap.range (componentFlow e f s) := by
  rw [← component_range e f h b s]
  constructor
  · intro hv
    exact ⟨transfer_range_le h c U _ hv, v, hv, rfl⟩
  rintro ⟨hv, w, hw, he⟩
  have z : w - v = 0 := component_faithful e f h b
    ((le_sup_right : eigenspaceF G ≤ eigenspaceD G)
      ((eigenspaceF G).sub_mem (transfer_range_le h c U _ hw) hv))
    (by rw [map_sub, he, sub_self])
  exact sub_eq_zero.mp z ▸ hw

theorem transfer_rank_identity (h : G.IsSRGWith 99 14 1 2) (b : IsBinaryTriangleBasis c U)
    (s : Finset (Face G)) :
    ((c.transferBlock U (fun _ => s)).map (Int.castRingHom ℚ)).rank =
      Module.finrank ℚ (LinearMap.range (componentFlow e f s)) := by
  let Y := LinearMap.range ((c.transferBlock U (fun _ => s)).map (Int.castRingHom ℚ)).mulVecLin
  let Z := ((c.selection e).componentMatrix f)ᵀ.mulVecLin
  have inj : Function.Injective (Z.domRestrict Y) := by
    intro v w he
    have q : Z v.val = Z w.val := he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply component_faithful e f h b
    · exact (le_sup_right : eigenspaceF G ≤ eigenspaceD G)
        (transfer_range_le h c U _ (Y.sub_mem v.property w.property))
    · change Z _ = 0
      rw [map_sub, q, sub_self]
  rw [← component_range e f h b s, ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj inj, finrank_range_mulVecLin]

theorem component_nullity (h : G.IsSRGWith 99 14 1 2) (b : IsBinaryTriangleBasis c U)
    (s : Finset (Face G)) :
    let k := Module.finrank ℚ (LinearMap.ker (componentFlow e f s))
    k + ((c.crossingBlock U (fun _ => s)).map (Int.castRingHom ℚ)).rank = 54 ∧
      10 ≤ k ∧ k ≤ 42 := by
  let Y := (c.transferBlock U (fun _ => s)).map (Int.castRingHom ℚ)
  have hlo : 12 ≤ Y.rank := c.transfer_rational_rank h U b.1.ge _
  have hhi : Y.rank ≤ 44 := by
    rw [← finrank_range_mulVecLin, ← finrank_eigenspaceF h]
    exact Submodule.finrank_mono (transfer_range_le h c U _)
  have he := (componentFlow e f s).finrank_range_add_finrank_ker
  rw [← transfer_rank_identity e f h b s, finrank_eigenspaceE h] at he
  rw [← finrank_range_mulVecLin, c.crossing_range_eq h, finrank_range_mulVecLin]
  dsimp only [Y] at *
  omega

lemma outsideSpin_eq {s t : Finset (Face G)} (hs : s \ U = t \ U) (c : Corners G) :
    c.outsideSpin U s = c.outsideSpin U t := by
  unfold Corners.outsideSpin
  refine sum_congr rfl fun L _ => ?_
  by_cases u : L ∈ U
  · simp [u]
  have eq : L ∈ s ↔ L ∈ t := by
    simpa [u] using (show L ∈ s \ U ↔ L ∈ t \ U by rw [hs])
  simp only [eq]

theorem transfer_invariance (h : G.IsSRGWith 99 14 1 2) (b : IsBinaryTriangleBasis c U)
    {s t : Finset (Face G)} (hs : s \ U = t \ U) :
    LinearMap.range ((c.transferBlock U (fun _ => s)).map (Int.castRingHom ℚ)).mulVecLin =
      LinearMap.range ((c.transferBlock U (fun _ => t)).map (Int.castRingHom ℚ)).mulVecLin := by
  let a : Fin 27 ≃ ↥U := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, b.1])
  obtain ⟨g⟩ : Nonempty (Fin 45 ≃ (c.selection a).edgeGraph.ConnectedComponent) :=
    (c.selection a).nonempty_equiv_connectedComponent h (binary_basis_forest h b a).1
  ext v
  rw [transfer_membership a g h b s, transfer_membership a g h b t,
    componentFlow, componentFlow, outsideSpin_eq hs c]

theorem crossing_invariance (h : G.IsSRGWith 99 14 1 2) (b : IsBinaryTriangleBasis c U)
    {s t : Finset (Face G)} (hs : s \ U = t \ U) :
    LinearMap.range ((c.crossingBlock U (fun _ => s)).map (Int.castRingHom ℚ)).mulVecLin =
      LinearMap.range ((c.crossingBlock U (fun _ => t)).map (Int.castRingHom ℚ)).mulVecLin := by
  rw [c.crossing_range_eq h, c.crossing_range_eq h, transfer_invariance h b hs]

end Conway99.Transport
