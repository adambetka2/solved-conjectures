module

public import Conway99.BalancedTarget
public import Conway99.ContactRange

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

lemma opposed_edge_test (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X)
    (e : G.Adj x y) :
    (X * boundary G (dartSkew x y)).trace = -4 * (X * G.adjMatrix ℚ) x y := by
  have a := p.shift_edge h e
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply, p.edge e, symm_adj p.symm] at a
  change (X * signProjection G (commutator G (dartSkew x y))).trace = _
  rw [trace_mul_comm, sign_test h p, commutator_apply, Matrix.sub_mul, trace_sub,
    trace_mul_cycle (G.adjMatrix ℚ), Matrix.mul_assoc (dartSkew x y),
    dartSkew, Matrix.mul_sub, trace_sub, Matrix.sub_mul, trace_sub,
    trace_mul_comm _ (Matrix.single x y _), trace_mul_comm _ (Matrix.single y x _)]
  simp only [trace_single_mul, one_smul, symm_adj p.symm]
  linarith

lemma zero_projection_equal (h : G.IsSRGWith 99 14 1 2) (p : X.IsSymm)
    (q : signProjection G X = 0) (e : circuit G x u y v) : X x y = X u v := by
  have t := congrArg (fun M => M x y) q
  rw [sign_circuit h _ e, p.apply x y, p.apply u v, Matrix.zero_apply] at t
  linarith

def reducedKernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  signs G ⊓ LinearMap.ker (reduced G)

lemma reduced_perp (h : G.IsSRGWith 99 14 1 2) :
    reducedKernel G ⊓ LinearMap.ker (pairing (outputs G)) ≤ balancedSpace G := by
  rintro X ⟨⟨(p : Opposed G X),r⟩,s⟩
  have b : pairing (outputs G) X = 0 := s
  have a (i j : V) (e : G.Adj i j) : (X * G.adjMatrix ℚ) i j = 0 := by
    have t : (X * boundary G (dartSkew i j)).trace = 0 :=
      LinearMap.congr_fun b ⟨_,⟨_,dart_mem e,rfl⟩⟩
    rw [opposed_edge_test h p e] at t
    linarith
  have u : loads V X = 0 := by
    funext i
    rw [← loads_ones X i i, p.balanced h a, Matrix.zero_apply, Pi.zero_apply]
  have v : reduced G X = 0 := r
  rw [reduced_centered h p u] at v
  exact ⟨p,fun _ _ => a _ _,fun _ _ _ _ => zero_projection_equal h (shift_symm p.symm) v⟩

theorem balanced_kernel (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (outputs G) =
      Module.finrank ℚ (reducedKernel G) := by
  have i : balancedSpace G ⊔ outputs G ≤ reducedKernel G := by
    apply sup_le
    · exact fun _ (p : Balanced G _) => ⟨p.toOpposed, balanced_reduced h p⟩
    rintro _ ⟨W,q,rfl⟩
    exact ⟨boundary_signs h W,reduced_boundary h q⟩
  have a := Submodule.finrank_mono i
  have b := Submodule.finrank_sup_add_finrank_inf_eq (balancedSpace G) (outputs G)
  rw [balanced_outputs h,finrank_bot] at b
  have c := restrict_rank (reducedKernel G) (pairing (outputs G))
  have d := ((reducedKernel G).map (pairing (outputs G))).finrank_le
  rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at d
  have f := Submodule.finrank_mono (reduced_perp h)
  omega

theorem balanced_partition (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (outputs G) +
      Module.finrank ℚ (LinearMap.range (reduced G)) = 2079 := by
  have e : LinearMap.range (reduced G) = (signs G).map (reduced G) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,rfl⟩
      exact ⟨_,(sign_proj h).map_mem X,reduced_factor h X⟩
    rintro _ ⟨X,_,rfl⟩
    exact ⟨X,rfl⟩
  rw [balanced_kernel h, e, add_comm, reducedKernel, restrict_rank, signs_dimension h]

def contactKernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  signs G ⊓ LinearMap.ker (contact G)

lemma contact_subkernel (h : G.IsSRGWith 99 14 1 2) :
    contactKernel G ≤ reducedKernel G := by
  rintro X ⟨(p : Opposed G X),r⟩
  refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
  have t := (reduced_signs h X).symm
  have e : reduced G X = -potential G (liftLoad G X) := by
    rw [reduced, LinearMap.sub_apply, LinearMap.comp_apply, show contact G X = 0 from r, zero_sub]
  apply eq_zero_of_trace_squares
  rw [t.eq]
  nth_rw 1 [e]
  rw [Matrix.neg_mul, trace_neg, potential_pair h (reduced_signs h X),reduced_center h p,
    dotProduct_zero,mul_zero,neg_zero]

omit [DecidableEq V] in
lemma unit_direction (h : G.IsSRGWith 99 14 1 2) : onesVec V ≠ 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by rw [h.card]; decide : 0 < Fintype.card V)
  intro w
  have := congrFun w i
  norm_num [onesVec] at this

lemma contact_potential_kernel (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.ker ((contact G).comp (potential G)) ≤ Submodule.span ℚ {onesVec V} := by
  let K := ((2/11 : ℚ) • projE G + (1/9 : ℚ) • projF G)
  let H := (7 : ℚ) • (1 : Matrix V V ℚ) - (1/2 : ℚ) • G.adjMatrix ℚ
  have a : K * H = 1 - projOne V := by
    unfold K H
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,
      Matrix.smul_mul,Matrix.smul_mul,projE_mul_adjMatrix h,projF_mul_adjMatrix h,
      ← projOne_add_projE_add_projF (G := G)]
    module
  have b : projOne V * H = 0 := by
    unfold H
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,projOne_mul_adjMatrix h]
    module
  rw [contact_potential h, ← range_projOne_eq_span_ones h]
  intro f t
  have e : potential G (halfLaplacian G f) = 0 := t
  have d : H *ᵥ H *ᵥ f = 0 := by
    change halfLaplacian G (halfLaplacian G f) = 0
    conv_lhs => lhs; rw [← load_potential h]
    rw [LinearMap.comp_apply,e,map_zero]
  have z := congrArg (fun x => K *ᵥ x) d
  rw [mulVec_mulVec _ K H,a,sub_mulVec,one_mulVec,mulVec_mulVec,b,zero_mulVec,
    sub_zero,mulVec_zero] at z
  have r := congrArg (fun x => K *ᵥ x) z
  rw [mulVec_mulVec,a,sub_mulVec,one_mulVec,mulVec_zero] at r
  exact ⟨f,(sub_eq_zero.mp r).symm⟩

theorem contact_gap (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (contactKernel G) + 98 ≤ Module.finrank ℚ (reducedKernel G) := by
  let t := (contact G).comp (potential G)
  have a : LinearMap.range t ≤ (reducedKernel G).map (contact G) := by
    rintro _ ⟨f,rfl⟩
    refine ⟨potential G f,⟨potential_signs h f,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    rw [← slope_boundary h, reduced_boundary h (slope_mem _ _)]
  have b : contactKernel G ≤ reducedKernel G ⊓ LinearMap.ker (contact G) :=
    le_inf (contact_subkernel h) inf_le_right
  have c := t.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, h.card] at c
  have d := Submodule.finrank_mono (contact_potential_kernel h)
  rw [finrank_span_singleton (unit_direction h)] at d
  have e := restrict_rank (reducedKernel G) (contact G)
  have f := Submodule.finrank_mono a
  have g := Submodule.finrank_mono b
  unfold t at *
  omega

theorem balanced_contact_identity (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (outputs G) =
      Module.finrank ℚ (contactKernel G) + 98 := by
  rw [balanced_kernel h]
  refine le_antisymm ?_ (contact_gap h)
  have a : (reducedKernel G).map (contact G) ≤ LinearMap.range (potential G) := by
    rintro _ ⟨X,p,rfl⟩
    have e : contact G X - potential G (liftLoad G X) = 0 := p.2
    exact ⟨_,(sub_eq_zero.mp e).symm⟩
  have b : reducedKernel G ⊓ LinearMap.ker (contact G) ≤ contactKernel G :=
    inf_le_inf inf_le_left le_rfl
  have e : onesVec V ∈ LinearMap.ker (potential G) := by
    rw [LinearMap.mem_ker, ← slope_boundary h, show slope G (onesVec V) = 0 by
      ext i j
      simp [slope,onesVec], map_zero]
  have i : Submodule.span ℚ {onesVec V} ≤ LinearMap.ker (potential G) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr e)
  have d := Submodule.finrank_mono i
  rw [finrank_span_singleton (unit_direction h)] at d
  have c := (potential G).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, h.card] at c
  have f := Submodule.finrank_mono a
  have g := Submodule.finrank_mono b
  have t := restrict_rank (reducedKernel G) (contact G)
  omega

end Conway99.Correspondence
