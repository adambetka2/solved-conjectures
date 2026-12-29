module

public import Conway99.BalancedDual
public import Conway99.SquareSplit

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

def circulating (G : _root_.SimpleGraph V) :=
  skewEdges G ⊓ LinearMap.ker (loads V)

def thinEdges (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  closeSpace G ⊓ (squareDual G).comap (shift G)

lemma circulating_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (circulating G) = 595 := by
  let v : (V → ℚ) →ₗ[ℚ] ℚ := ∑ i, LinearMap.proj i
  have a : (skewEdges G).map (loads V) ≤ LinearMap.ker v := by
    rintro _ ⟨W,p,rfl⟩
    rw [LinearMap.mem_ker,show v = ∑ i, LinearMap.proj i from rfl,LinearMap.sum_apply]
    have t : ∑ i, ∑ j, W i j = -∑ i, ∑ j, W i j := by
      conv_lhs =>
        rw [sum_comm (f := fun i j => W i j)]
        arg 2
        ext j
        arg 2
        ext i
        rw [skew_apply p j i]
      simp only [sum_neg_distrib]
    simp only [LinearMap.proj_apply,loads_apply]
    linarith
  have b : v ≠ 0 := by
    intro e
    have t := LinearMap.congr_fun e (onesVec V)
    simp [v,LinearMap.sum_apply,onesVec,h.card] at t
  have c := v.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,h.card] at c
  have d := Submodule.finrank_lt_finrank_of_lt
    (bot_lt_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp b))
  rw [finrank_bot] at d
  let f := (contact G).comp (potential G)
  have e : LinearMap.ker (halfLaplacian G) ≤ LinearMap.ker f := by
    unfold f
    rw [contact_potential h]
    intro x p
    rw [LinearMap.mem_ker,LinearMap.comp_apply,show halfLaplacian G x = 0 from p,map_zero]
  have s := Submodule.finrank_mono (e.trans (contact_potential_kernel h))
  rw [finrank_span_singleton (unit_direction h)] at s
  have r := (halfLaplacian G).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,h.card] at r
  have t : LinearMap.range (halfLaplacian G) ≤ (skewEdges G).map (loads V) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,slope_mem _ _,slope_load h x⟩
  have g := Submodule.finrank_mono t
  have k := Submodule.finrank_mono a
  have z := restrict_rank (skewEdges G) (loads V)
  rw [skew_dimension h] at z
  unfold circulating
  omega

lemma shift_dual (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) :
    shift G X ∈ squareDual G ↔ (∀ i, shift G X i i = 0) ∧
      (∀ ⦃i j⦄, G.Adj i j → shift G X i j = 0) ∧ signProjection G (shift G X) = 0 := by
  constructor
  · intro p
    obtain ⟨a,b,c,d,_⟩ := (dual_iff h).mp p
    refine ⟨b,c,?_⟩
    ext i j
    by_cases m : j ∈ Diagonal.across G i
    · obtain ⟨u,v,q⟩ := circuit_of_across h m
      rw [sign_circuit h _ q,a.apply i j,a.apply u v,d q,Matrix.zero_apply]
      ring
    rw [sign_apply,ite_eq_right m,Matrix.zero_apply]
  rintro ⟨d,e,q⟩
  refine ⟨shift_symm s,LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  rintro ⟨Y,p⟩
  change (shift G X * Y).trace = 0
  obtain ⟨N,l,R,r,rfl⟩ := Submodule.mem_sup.mp p
  obtain ⟨D,k,Z,z,rfl⟩ := Submodule.mem_sup.mp l
  rw [Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,vanishing_pair d e z,
    ← sign_test h (show Opposed G D from k),q,Matrix.zero_mul,trace_zero,shift_pairing,
    show shift G R = 0 from r.2,Matrix.mul_zero,trace_zero,add_zero,add_zero]

lemma contact_dual (h : G.IsSRGWith 99 14 1 2) (p : X ∈ signs G) :
    X ∈ contactKernel G ↔ shift G X ∈ squareDual G := by
  have s : Opposed G X := p
  rw [shift_dual h s.symm,contactKernel,Submodule.mem_inf,LinearMap.mem_ker,contact_apply,
    (sign_proj h).map_id _ p]
  exact ⟨fun q => ⟨s.shift_diag,fun _ _ => s.shift_edge h,q.2⟩,fun q => ⟨p,q.2.2⟩⟩

omit [DecidableEq V] in
lemma constant_total (h : G.IsSRGWith 99 14 1 2)
    (e : onesMatrix V * X = X * onesMatrix V) (t : (X * onesMatrix V).trace = 0) :
    X * onesMatrix V = 0 := by
  ext i j
  have a (k : V) : (X * onesMatrix V) k k = (X * onesMatrix V) i j := by
    rw [← e]
    change (onesMatrix V * X) i k = (onesMatrix V * X) i j
    rw [e]
    rfl
  simp only [Matrix.trace,diag_apply,a,sum_const,card_univ,h.card,nsmul_eq_mul] at t
  rw [Matrix.zero_apply]
  norm_num at t
  exact t

omit [DecidableEq V] in
lemma shift_commutator (X : Matrix V V ℚ) :
    commutator G (shift G X) = shift G (commutator G X) := by
  simp only [commutator_apply,shift_apply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc]
  abel

lemma dual_center (h : G.IsSRGWith 99 14 1 2) (p : shift G X ∈ squareDual G)
    (t : (X * onesMatrix V).trace = 0) : X * onesMatrix V = 0 := by
  have a := dual_commutes h p
  rw [shift_commutator,commutator_difference h,smul_eq_zero] at a
  exact constant_total h (sub_eq_zero.mp (a.resolve_left (by norm_num))) t

lemma thin_characterization (h : G.IsSRGWith 99 14 1 2) (p : X ∈ thinEdges G) :
    Thin G X := by
  have m : X ∈ closeSpace G := p.1
  have u : shift G X ∈ squareDual G := p.2
  obtain ⟨d,e,_⟩ := (shift_dual h m.1).mp u
  have t := shift_trace (G := G) X
  have a := shift_adj_trace h X
  rw [vanishing_adj e] at a
  rw [show (shift G X).trace = 0 by simp [Matrix.trace,d]] at t
  have v := dual_center h u (by linarith [close_total m])
  have z (i : V) : X i i = 0 ∧ ∑ j ∈ G.neighborFinset i, X i j = 0 := by
    have b := d i
    rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj m.1,
      _root_.SimpleGraph.mul_adjMatrix_apply] at b
    have c := congrArg (fun M => M i i) v
    rw [close_row m,_root_.SimpleGraph.mul_adjMatrix_apply,Matrix.zero_apply] at c
    constructor <;> linarith
  refine ⟨m,fun i => (z i).1,fun i => (z i).2,?_⟩
  intro i j k l b c
  have q := e l
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj m.1,close_common m (fun _ => (z j).1),
    close_common m (fun _ => (z i).1),triangle_common h l b c,triangle_common h l.symm c b,
    sum_singleton,sum_singleton] at q
  rw [Matrix.IsSymm.apply m.1 i k]
  linarith

lemma circulating_margin (h : G.IsSRGWith 99 14 1 2) :
    (circulating G).map (margin G) = thinEdges G := by
  apply le_antisymm
  · rintro _ ⟨W,⟨p,q⟩,rfl⟩
    have d : W * onesMatrix V = 0 := by
      ext i j
      rw [loads_ones,show loads V W = 0 from q,Pi.zero_apply,Matrix.zero_apply]
    have m : margin G W ∈ closeSpace G := boundary_close h p
    have t : shift G (margin G W) = -shift G (boundary G W) := by
      rw [margin_apply,map_sub,commutator_shift h p d,zero_sub]
    refine ⟨m, (shift_dual h m.1).mpr ⟨?_,?_,closed_shift h m⟩⟩
    · intro i
      rw [t,Matrix.neg_apply,(boundary_signs h W).shift_diag,neg_zero]
    intro i j e
    rw [t,Matrix.neg_apply,(boundary_signs h W).shift_edge h e,neg_zero]
  intro X p
  have t := thin_characterization h p
  refine ⟨_,⟨section_mem _,LinearMap.mem_ker.mpr ?_⟩,section_right h t⟩
  funext i
  rw [← loads_ones _ i i,section_rows h t,Matrix.zero_apply,Pi.zero_apply]

theorem thin_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (thinEdges G) = 364 := by
  have a : circulating G ⊓ LinearMap.ker (margin G) = turns G := by
    refine le_antisymm (fun _ p => ⟨p.1.1,p.2⟩) ?_
    intro W p
    have t := margin_rows h p.1 (fun i => by
      rw [show margin G W = 0 from p.2]
      simp)
    refine ⟨⟨p.1,LinearMap.mem_ker.mpr ?_⟩,p.2⟩
    funext i
    rw [← loads_ones W i i,t,Matrix.zero_apply,Pi.zero_apply]
  have e := restrict_rank (circulating G) (margin G)
  rw [a,turns_dimension h,circulating_margin h,circulating_rank h] at e
  omega

def nearPart (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) := LinearMap.id - signProjection G

lemma near_part_apply (X : Matrix V V ℚ) :
    nearPart G X = X - signProjection G X := rfl

theorem dual_square_identity (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareDual G) = Module.finrank ℚ (squareSpace G) + 67 := by
  let S := extendedSquares G ⊓ mixed G
  have a : S.map (nearPart G) = thinEdges G := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,p,rfl⟩
      have u : signProjection G X ∈ contactKernel G := restricted_contact h ⟨X,p,rfl⟩
      refine ⟨extended_restriction h p.1,Submodule.mem_comap.mpr ?_⟩
      rw [near_part_apply,map_sub,show shift G X = 0 from p.2.2,zero_sub]
      exact (squareDual G).neg_mem ((contact_dual h u.1).mp u)
    intro X p
    have t := thin_characterization h p
    let W := edgeSection G X
    have q : W ∈ skewEdges G := section_mem X
    have m : commutator G W ∈ extendedSquares G := by
      have f : boundary G W ∈ signs G := boundary_signs h W
      exact Submodule.mem_sup.mpr ⟨_,f,_,boundary_close h q,add_sub_cancel _ _⟩
    exact ⟨_,⟨m,commutator_symm q,commutator_shift h q (section_rows h t)⟩,section_right h t⟩
  have b : S ⊓ LinearMap.ker (nearPart G) = squareSpace G := by
    apply le_antisymm
    · rintro X ⟨p,q⟩
      have e : X = signProjection G X := sub_eq_zero.mp q
      exact ⟨e.symm ▸ (sign_proj h).map_mem X,p.2⟩
    intro X p
    refine ⟨⟨Submodule.mem_sup_left p.1,p.2⟩,LinearMap.mem_ker.mpr ?_⟩
    rw [near_part_apply,(sign_proj h).map_id _ p.1,sub_self]
  have e := restrict_rank S (nearPart G)
  rw [a,b,thin_rank h] at e
  unfold S at e
  rw [dual_dimension h] at e
  omega

end Conway99.Correspondence
