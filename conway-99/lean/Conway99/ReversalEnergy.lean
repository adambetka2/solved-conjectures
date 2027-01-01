module

public import Conway99.CubicRank
public import Conway99.BalancedPeriods

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest CornerForms

def ReversalBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → Module.finrank ℚ (balancedSpace G) ≤ 892

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X W : Matrix V V ℚ} {a b : G.Dart}

def oddSteps (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix G.Dart G.Dart ℚ :=
  Matrix.of fun a b => twoSteps G a b - twoSteps G a b.symm

lemma silent_transport (h : G.IsSRGWith 99 14 1 2) (u : W ∈ silent G) (a : G.Dart) :
    ((parallel G).adjMatrix ℚ *ᵥ onDarts G W) a =
      10 * onDarts G W a + onDarts G W (turn h a) + onDarts G W (turn h (turn h a)) := by
  have p : W ∈ skewEdges G := u.1
  have s : boundary G W = 0 := u.2
  have l := boundary_close h p
  rw [s] at l
  have o := centered_lift h p ((squareSpace G).zero_mem) l
  have ext_sum {i j k : V} (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k) :
      ∑ u ∈ exterior G i j k, W i u = -W i j - W i k := by
    have q := congrArg (fun M => M i i) o
    rw [← skew_row p, _root_.SimpleGraph.mul_adjMatrix_apply, Matrix.zero_apply] at q
    have m : j ∈ G.neighborFinset i := by simpa using ij
    have n : k ∈ (G.neighborFinset i).erase j := mem_erase.mpr ⟨jk.ne.symm, by simpa using ik⟩
    unfold exterior
    linarith [sum_erase_add _ (W i) m, sum_erase_add _ (W i) n]
  have f (b : G.Dart) (m : b ∈ (parallel G).neighborFinset a) :
      W b.fst b.snd = W a.fst a.snd + W a.fst b.fst - W a.snd b.snd := by
    have e := square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
    have r := boundary_apply h p e.1 (e.missing h)
    rw [s,commutator_apply, Matrix.sub_apply, skew_adj p, skew_common p, skew_common p,
      e.parents h, e.rot.rot.parents h, sum_pair e.2.1, sum_pair e.2.1.symm,
      skew_apply p b.fst b.snd, skew_apply p a.snd b.snd, Matrix.zero_apply] at r
    linarith
  obtain ⟨i,j⟩ := mate_adj h a.adj
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
  change (∑ b ∈ (parallel G).neighborFinset a, W b.fst b.snd) =
    10 * W a.fst a.snd + W a.snd (mate h a.fst a.snd) +
    W (turn h (turn h a)).fst (turn h (turn h a)).snd
  rw [turn_twice,sum_congr rfl f, sum_sub_distrib, sum_add_distrib, sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree, parallel_degree h, nsmul_eq_mul,
    parallel_sum (a := a) h i j, parallel_sum_snd (a := a) h i j,
    ext_sum a.adj i j, ext_sum a.adj.symm j i, skew_apply p a.fst a.snd]
  change _ = _ + W (mate h a.fst a.snd) a.fst
  rw [skew_apply p a.fst (mate h a.fst a.snd)]
  ring

lemma silent_one (h : G.IsSRGWith 99 14 1 2) (p : W ∈ silent G) :
    9 * (onDarts G W ⬝ᵥ onDarts G W) ≤
      onDarts G W ⬝ᵥ ((parallel G).adjMatrix ℚ *ᵥ onDarts G W) := by
  let w := onDarts G W
  let r := rotation h
  let v := (parallel G).adjMatrix ℚ *ᵥ w
  let f := fun a => w a * v a - 9 * (w a * w a)
  have s (a : G.Dart) : v a = 10 * w a + w (r a) + w (r (r a)) := silent_transport h p a
  have t (a : G.Dart) : 0 ≤ f a + f (r a) + f (r (r a)) := by
    simp only [f,s,show ∀ x, r (r (r x)) = x from turn_thrice h]
    nlinarith only [sq_nonneg (w a + w (r a) + w (r (r a)))]
  have l := sum_nonneg (s := univ) (fun a _ => t a)
  rw [rotation_sum] at l
  simp only [f,sum_sub_distrib,← mul_sum] at l
  change 9 * (w ⬝ᵥ w) ≤ w ⬝ᵥ v
  unfold dotProduct
  linarith

lemma silent_two (h : G.IsSRGWith 99 14 1 2) (p : W ∈ silent G) :
    138 * (onDarts G W ⬝ᵥ onDarts G W) ≤ onDarts G W ⬝ᵥ (oddSteps G *ᵥ onDarts G W) := by
  let w := onDarts G W
  let H := (parallel G).adjMatrix ℚ
  have t : Hᵀ = H := TriangleForest.adjMatrix_transpose
  have q : oddSteps G *ᵥ w = (2 : ℚ) • (twoSteps G *ᵥ w) := by
    funext a
    have r := reverse_sum (fun b => twoSteps G a b * w b)
    simp_rw [show ∀ b : G.Dart, w b.symm = -w b from fun b => skew_apply p.1 b.fst b.snd] at r
    simp only [mul_neg,sum_neg_distrib] at r
    simp only [oddSteps,mulVec,dotProduct,Matrix.of_apply,sub_mul,sum_sub_distrib,
      Pi.smul_apply,smul_eq_mul]
    linarith
  have d : 0 ≤ (H *ᵥ w - (9 : ℚ) • w) ⬝ᵥ (H *ᵥ w - (9 : ℚ) • w) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm (H *ᵥ w) w] at d
  change 138 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (oddSteps G *ᵥ w)
  rw [q,dotProduct_smul,smul_eq_mul,twoSteps,sub_mulVec,smul_mulVec,one_mulVec,
    ← mulVec_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  have e : w ⬝ᵥ (H *ᵥ (H *ᵥ w)) = (H *ᵥ w) ⬝ᵥ (H *ᵥ w) := by
    rw [dotProduct_mulVec,← mulVec_transpose,t]
  have s : 9 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (H *ᵥ w) := silent_one h p
  change _ ≤ 2 * (w ⬝ᵥ (H *ᵥ (H *ᵥ w)) - _)
  linarith

omit [DecidableEq V] in
lemma rayleigh_energy {U : Type*} [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
    (B : Matrix V V ℚ) (c : ℚ) (n : 0 ≤ c) (f : U →ₗ[ℚ] (V → ℚ)) (i : Function.Injective f)
    (e : ∀ u, c * (f u ⬝ᵥ f u) ≤ f u ⬝ᵥ (B *ᵥ f u)) :
    c^2 * (Module.finrank ℚ U : ℚ) ≤ ∑ a, ∑ b, (B a b)^2 := by
  let b := (Module.finBasis ℚ U).equivFun.symm
  let X := LinearMap.toMatrix' (f.comp b.toLinearMap)
  have ix : Function.Injective X.mulVecLin := by
    intro x y g
    simp only [X, mulVecLin_apply, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] at g
    exact b.injective (i g)
  have u : IsUnit (Xᵀ * X).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective (Xᵀ * X).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]
    exact LinearMap.ker_eq_bot.mpr ix
  let P := X * (Xᵀ * X)⁻¹ * Xᵀ
  have sp : Pᵀ = P := by
    simp only [P, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]
  have px : P * X = X := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u, Matrix.mul_one]
  have pp : P * P = P := by
    change P * (X * (Xᵀ * X)⁻¹ * Xᵀ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, px]
  have t : P.trace = (Module.finrank ℚ U : ℚ) := by
    unfold P
    rw [trace_mul_cycle, Matrix.mul_nonsing_inv _ u, trace_one, Fintype.card_fin]
  have p (a : V) : ∃ w, f w = fun j => P j a := by
    let y := fun j => ((Xᵀ * X)⁻¹ * Xᵀ) j a
    refine ⟨b y,?_⟩
    rw [show f (b y) = X *ᵥ y by simp [X]]
    funext j
    rw [show P = X * ((Xᵀ * X)⁻¹ * Xᵀ) from Matrix.mul_assoc _ _ _]
    rfl
  have d (a : V) : c * (Pᵀ * P) a a ≤ (Pᵀ * (B * P)) a a := by
    obtain ⟨w,r⟩ := p a
    have g := e w
    rw [r] at g
    exact g
  have l : c * (Pᵀ * P).trace ≤ (Pᵀ * (B * P)).trace := by
    rw [Matrix.trace,Matrix.trace,mul_sum]
    exact sum_le_sum fun a _ => d a
  rw [sp,pp,trace_mul_comm P (B * P),Matrix.mul_assoc B P P,pp,t] at l
  have y : (P * Bᵀ).trace = (B * P).trace := by
    rw [← trace_transpose (P * Bᵀ),transpose_mul,transpose_transpose,sp]
  have m := trace_squares_nonneg (B - c • P)
  rw [transpose_sub,transpose_smul,sp,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,pp,trace_sub,trace_sub,
    trace_sub,trace_smul,trace_smul,trace_smul,trace_smul,t,y,trace_squares] at m
  simp only [smul_eq_mul] at m
  linarith only [m,mul_le_mul_of_nonneg_left l n]

lemma silent_energy (h : G.IsSRGWith 99 14 1 2) :
    138 ^ 2 * (Module.finrank ℚ (silent G) : ℚ) ≤ ∑ a, ∑ b, (oddSteps G a b)^2 := by
  let f := (onDarts G).domRestrict (silent G)
  have i : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w e
    apply Subtype.ext
    ext x y
    by_cases q : G.Adj x y
    · exact congrFun e ⟨(x,y),q⟩
    exact w.property.1.2 q
  exact rayleigh_energy _ _ (by norm_num) f i (fun w => silent_two h w.property)

lemma reversal_cost (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    folded G a b * arrival a b + oddSteps G a b * twoSteps G a b ≤
        4 * twoSteps G a b - 2 * (twoSteps G a b * firstContact a b) -
        2 * (twoSteps G a b * firstContact a.symm b.symm) + 16 * (parallel G).adjMatrix ℚ a b := by
  have n := (steps_entries h a b).1
  have u := (steps_entries h a b.symm).1
  have z : 0 ≤ (parallel G).adjMatrix ℚ a b.symm := by
    rw [_root_.SimpleGraph.adjMatrix_apply]
    split <;> norm_num
  have r : oddSteps G a b = twoSteps G a b - twoSteps G a b.symm := rfl
  have t := folded_cost h a b
  rw [r]
  by_cases i : G.Adj a.fst b.fst
  · have g : firstContact a b = 1 := by simp [firstContact,i]
    have w : 0 ≤ firstContact a.symm b.symm := by
      rw [firstContact,_root_.SimpleGraph.adjMatrix_apply]
      split <;> norm_num
    rw [g] at t ⊢
    nlinarith only [t,mul_nonneg n w,mul_nonneg n u,near_bound h i,n]
  have g : firstContact a b = 0 := by simp [firstContact,i]
  rw [g] at t ⊢
  by_cases s : G.Adj a.snd b.snd
  · have v : firstContact a.symm b.symm = 1 := by
      change G.adjMatrix ℚ a.snd b.snd = 1
      simp [s]
    have w := near_bound h (a := a.symm) (b := b.symm) s
    rw [two_reverse] at w
    rw [v] at t ⊢
    nlinarith only [t,mul_nonneg n u,w,n]
  have v : firstContact a.symm b.symm = 0 := by
    change G.adjMatrix ℚ a.snd b.snd = 0
    simp [s]
  have x : (parallel G).adjMatrix ℚ a b = 0 := by
    have d : ¬ (parallel G).Adj a b := fun p => i (square_iff.mp p).2.2.2.2.2.symm
    simp [d]
  simp only [folded,Matrix.of_apply,arrival,x,v]
  nlinarith only [n,(steps_entries h a b).2,mul_nonneg n z]

theorem reversal_row (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : (∑ b, (folded G a b)^2) +
    (∑ b, (oddSteps G a b)^2) ≤ 1344 := by
  have t := sum_le_sum (s := univ) (fun b _ => reversal_cost h a b)
  have f : ∑ b, (parallel G).adjMatrix ℚ a b = 12 := by
    simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using
      (show ((parallel G).adjMatrix ℚ *ᵥ (1 : G.Dart → ℚ)) a = 12 by
        simp [_root_.SimpleGraph.adjMatrix_mulVec_apply, parallel_degree h])
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, two_first h, two_second h, steps_sum h,
    f] at t
  have q (b : G.Dart) : (folded G a b)^2 =
      folded G a b * arrival a b + folded G a b.symm * arrival a b.symm := by
    rw [folded_flip]
    change (arrival a b + arrival a b.symm)^2 = _
    rw [← mul_add, pow_two]
    rfl
  have r (b : G.Dart) : (oddSteps G a b)^2 =
      oddSteps G a b * twoSteps G a b + oddSteps G a b.symm * twoSteps G a b.symm := by
    simp only [oddSteps,Matrix.of_apply,_root_.SimpleGraph.Dart.symm_symm]
    ring
  simp_rw [q,r]
  rw [sum_add_distrib, sum_add_distrib,reverse_sum (fun b => folded G a b * arrival a b),
    reverse_sum (fun b => oddSteps G a b * twoSteps G a b)]
  linarith

set_option maxHeartbeats 600000 in
lemma even_energy (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b, (surplusRow h a b)^2) ≤ 5772 + 54 * ∑ b, (folded G a b)^2 := by
  let R := removeMean (rotation h) (folded G a)
  let S := starTurn h a
  let E := edgePulse h a
  have r : R ⬝ᵥ R ≤ 6 * ((∑ b, (folded G a b)^2) + 4 * cornerCount h a) := by
    simp only [dotProduct,← sq,R,removeMean_sq (rotation h) (turn_thrice h),
      show ∀ x, rotation h x = turn h x from fun _ => rfl]
    linarith [folded_turn h a]
  have s : S ⬝ᵥ S = 2064 := by
    simpa only [dotProduct,← sq,S] using star_turn_norm h a
  have v : R ⬝ᵥ S ≤ 3 * (-144 - 2 * cornerCount h a) := by
    unfold R S
    rw [removeMean_dot (rotation h) (turn_thrice h) _ _ (star_turn_cycle h a)]
    exact mul_le_mul_of_nonneg_left (folded_star h a) (by norm_num)
  have f : E ⬝ᵥ R = 0 := by
    have c (b : G.Dart) : R b + R (turn h b) + R (turn h (turn h b)) = 0 := by
      simp only [R,removeMean,show ∀ x, rotation h x = turn h x from fun _ => rfl,turn_thrice]
      ring
    rw [pulse_dot h a R c]
    unfold R
    rw [folded_diagonal h (Or.inl rfl),folded_diagonal h (Or.inr rfl)]
    norm_num
  have g : E ⬝ᵥ S = -24 := by
    rw [pulse_dot h a S (star_turn_cycle h a)]
    unfold S
    rw [star_diagonal h (Or.inl rfl),star_diagonal h (Or.inr rfl)]
    norm_num
  have j : E ⬝ᵥ E = 12 := by
    rw [pulse_dot h a E (pulse_cycle h a)]
    unfold E
    rw [pulse_start,pulse_reverse]
    norm_num
  change (∑ b, ((3 : ℚ) • R + S + (15 : ℚ) • E : G.Dart → ℚ) b ^ 2) ≤
    5772 + 54 * ∑ b, (folded G a b)^2
  conv_lhs => simp only [sq]
  change ((3 : ℚ) • R + S + (15 : ℚ) • E) ⬝ᵥ ((3 : ℚ) • R + S + (15 : ℚ) • E) ≤
    5772 + 54 * ∑ b, (folded G a b)^2
  simp only [dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm R E,dotProduct_comm S E,dotProduct_comm S R]
  have c : cornerCount h a ≤ 24 := bent_sum h a
  linarith only [c,r,s,v,f,g,j]

lemma joint_energy (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b, (surplusRow h a b)^2) + 54 * ∑ b, (oddSteps G a b)^2 ≤ 78348 := by
  linarith only [even_energy h a,reversal_row h a]

theorem joint_bound (h : G.IsSRGWith 99 14 1 2) :
    2844 ^ 2 * (Module.finrank ℚ (edgeKernel G) : ℚ) +
      54 * 138 ^ 2 * (Module.finrank ℚ (silent G) : ℚ) ≤ 1386 * 78348 := by
  let f := (onDarts G).domRestrict (edgeKernel G)
  have i : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w e
    apply Subtype.ext
    ext x y
    by_cases q : x = y
    · subst y
      exact (edge_diagonal h w.property x).1
    by_cases r : G.Adj x y
    · exact congrFun e ⟨(x,y),r⟩
    exact w.property.1.2 q r
  let B : Matrix G.Dart G.Dart ℚ := Matrix.of (surplusRow h)
  have u (w : edgeKernel G) : B *ᵥ f w = (2844 : ℚ) • f w := by
    have d (a : G.Dart) : f w a.symm = f w a :=
      Matrix.IsSymm.apply w.property.1.1 a.fst a.snd
    have e := folded_action (f w) d (edge_action h w.property)
    funext a
    have t : folded G a ⬝ᵥ f w = 306 * f w a := congrFun e a
    have s : starTurn h a ⬝ᵥ f w = 0 := star_turn_dot h w.property a
    change surplusRow h a ⬝ᵥ f w = 2844 * f w a
    rw [surplusRow,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
      removeMean_dot (rotation h) (turn_thrice h) (folded G a) (f w) (edge_turn h w.property),
      pulse_dot h a (f w) (edge_turn h w.property),t,s,d]
    simp only [smul_eq_mul]
    ring
  have e := multiplicity_bound B 2844 f i u
  have t := sum_le_sum (s := univ) (fun a _ => joint_energy h a)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,dart_count h,nsmul_eq_mul] at t
  change _ ≤ ∑ a, ∑ b, (surplusRow h a b)^2 at e
  norm_num at t
  linarith only [t,e,silent_energy h]

theorem silent_eleven (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (silent G) ≤ 11 := by
  have p := boundary_kernel h
  by_contra! e
  have a : (12 : ℚ) ≤ Module.finrank ℚ (silent G) := by exact_mod_cast e
  have b : (12 : ℚ) ≤ Module.finrank ℚ (edgeKernel G) := by
    exact_mod_cast (show 12 ≤ Module.finrank ℚ (edgeKernel G) from le_trans e p)
  linarith only [a,b,joint_bound h]

theorem balanced_reversal_bound (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) ≤ 892 := by
  have v := cubic_silent h
  have t := silent_eleven h
  omega

theorem reversal_bound_proof : ReversalBound := fun h => balanced_reversal_bound h

end Conway99.Correspondence
