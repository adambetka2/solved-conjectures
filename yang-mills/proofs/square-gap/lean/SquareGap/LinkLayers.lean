module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import SquareGap.PairCorrelation
public import SquareGap.LinkIntegral

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

namespace Results.YMSquareBound

def State (_S : Fun (Fin 4)) : Type := Fun (Fin 4)

namespace State

variable {S : Fun (Fin 4)}

def un (F : State S) : Fun (Fin 4) := F

instance : AddCommGroup (State S) := inferInstanceAs (AddCommGroup (Fun (Fin 4)))
instance : Module ℝ (State S) := inferInstanceAs (Module ℝ (Fun (Fin 4)))

lemma un_add (F G : State S) : (F + G).un = F.un + G.un := rfl
lemma un_smul (c : ℝ) (F : State S) : (c • F).un = c • F.un := rfl

lemma definite {F : Fun (Fin 4)} (h : form S F F = 0) : F = 0 := by
  have zero : ∫ U, F U * F U * gibbsWeight S U ∂piHaar (Fin 4) = 0 :=
    (mul_eq_zero.mp h).resolve_left (inv_ne_zero (gibbsPartition_pos (measurable S) (bounded S)).ne')
  have cont : Continuous fun U => F U * F U * gibbsWeight S U := (F.continuous.mul F.continuous).mul S.continuous.rexp
  have nonneg : ∀ U, 0 ≤ F U * F U * gibbsWeight S U := fun U => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  have : (piHaar (Fin 4)).IsOpenPosMeasure := WeakCoupling.LoopAction.isOpenPos
  have ae := (integral_eq_zero_iff_of_nonneg nonneg
    (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp zero
  have all := (cont.ae_eq_iff_eq (piHaar (Fin 4)) continuous_const).mp ae
  ext U
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp (congrFun all U)).resolve_right (Real.exp_pos _).ne')

variable (S)

@[instance_reducible]
def core : InnerProductSpace.Core ℝ (State S) where
  inner F G := form S F.un G.un
  conj_inner_symm F G := by simp only [RCLike.conj_to_real]; exact (heatBath S).symm G.un F.un
  re_inner_nonneg F := (heatBath S).nonneg F.un
  add_left F G H := by simp only [un_add, map_add, LinearMap.add_apply]
  smul_left F G c := by simp only [un_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, RCLike.conj_to_real]
  definite F hF := definite (F := F.un) hF

instance : NormedAddCommGroup (State S) := (core S).toNormedAddCommGroup

instance : InnerProductSpace ℝ (State S) := InnerProductSpace.ofCore (core S).toCore

lemma inner_eq (F G : State S) : ⟪F, G⟫ = form S F.un G.un := rfl

end State

abbrev Space (S : Fun (Fin 4)) : Type := UniformSpace.Completion (State S)

def liftMap (S : Fun (Fin 4)) : State S →ₗ[ℝ] Space S :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := State S)).toLinearMap

lemma liftMap_eq (S : Fun (Fin 4)) (F : State S) : liftMap S F = (F : Space S) := rfl

lemma inner_lift (S : Fun (Fin 4)) (F G : State S) : ⟪liftMap S F, liftMap S G⟫ = form S F.un G.un := by
  rw [liftMap_eq, liftMap_eq, UniformSpace.Completion.inner_coe, State.inner_eq]

def Free (F : Fun (Fin 4)) (e : Fin 4) : Prop := ∀ (U : Fin 4 → SU2) (u : SU2), F (Function.update U e u) = F U

def free (S : Fun (Fin 4)) (A : Finset (Fin 4)) : Submodule ℝ (State S) where
  carrier := {F | ∀ e ∉ A, Free F.un e}
  add_mem' {F G} hF hG e he U u := by
    rw [State.un_add, add_apply, add_apply, hF e he U u, hG e he U u]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c F hF e he U u := by
    rw [State.un_smul, smul_apply, smul_apply, hF e he U u]

lemma free_mono (S : Fun (Fin 4)) {A B : Finset (Fin 4)} (h : A ⊆ B) : free S A ≤ free S B :=
  fun _ hF e he => hF e fun hh => he (h hh)

lemma free_empty (S : Fun (Fin 4)) : free S ∅ = Submodule.span ℝ {(show State S from (1 : Fun (Fin 4)))} := by
  ext F
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hF
    refine ⟨F.un 1, ?_⟩
    refine ContinuousMap.ext (f := (F.un 1) • (1 : Fun (Fin 4))) (g := F.un) fun U => ?_
    rw [smul_apply, one_apply, smul_eq_mul, mul_one]
    exact constant_of_indep (G := F.un) (fun e U u => hF e (notMem_empty e) U u) 1 U
  · rintro ⟨c, rfl⟩ e _ U u
    rfl

def layers (S : Fun (Fin 4)) : Layers (Space S) where
  space A := ((free S A).map (liftMap S)).topologicalClosure
  proj A := by
    have : CompleteSpace ((free S A).map (liftMap S)).topologicalClosure :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    infer_instance
  mono h := Submodule.topologicalClosure_mono (Submodule.map_mono (free_mono S h))
  one := liftMap S (show State S from (1 : Fun (Fin 4)))
  norm_one := by
    have h : ‖liftMap S (show State S from (1 : Fun (Fin 4)))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_lift]; exact (heatBath S).form_one
    nlinarith [norm_nonneg (liftMap S (show State S from (1 : Fun (Fin 4))))]
  constants := by
    rw [free_empty, Submodule.map_span, Set.image_singleton]
    exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq

lemma lift_mem {S : Fun (Fin 4)} {A : Finset (Fin 4)} {F : State S} (h : F ∈ free S A) :
    liftMap S F ∈ (layers S).space A :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem h)

lemma proj_eq {S : Fun (Fin 4)} {A : Finset (Fin 4)} {F G : State S} (mem : G ∈ free S A)
    (orth : ∀ W ∈ free S A, form S (F - G).un W.un = 0) : (layers S).P A (liftMap S F) = liftMap S G := by
  have := (layers S).proj A
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (lift_mem mem) fun w hw => ?_
  have closed : IsClosed {w : Space S | ⟪liftMap S F - liftMap S G, w⟫ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  refine closure_minimal ?_ closed hw
  rintro _ ⟨W, hW, rfl⟩
  change ⟪liftMap S F - liftMap S G, liftMap S W⟫ = 0
  rw [← map_sub, inner_lift]
  exact orth W hW

lemma bound_of_dense {S : Fun (Fin 4)} {A : Finset (Fin 4)} {i j : Fin 4} {r : ℝ}
    (h : ∀ F ∈ free S (insert i A), ∀ G ∈ free S (insert j A),
      |⟪liftMap S F - (layers S).P A (liftMap S F), liftMap S G - (layers S).P A (liftMap S G)⟫| ≤
        r * ‖liftMap S F - (layers S).P A (liftMap S F)‖ * ‖liftMap S G - (layers S).P A (liftMap S G)‖) :
    (layers S).Bound A i j r := by
  set L := layers S
  have rest : Continuous fun u : Space S => u - L.P A u := continuous_id.sub (L.P A).continuous
  have first : ∀ G ∈ free S (insert j A), ∀ u ∈ L.space (insert i A),
      |⟪u - L.P A u, liftMap S G - L.P A (liftMap S G)⟫| ≤
        r * ‖u - L.P A u‖ * ‖liftMap S G - L.P A (liftMap S G)‖ := fun G hG u hu => by
    refine closure_minimal (t := {u : Space S | |⟪u - L.P A u, liftMap S G - L.P A (liftMap S G)⟫| ≤
      r * ‖u - L.P A u‖ * ‖liftMap S G - L.P A (liftMap S G)‖}) ?_ ?_ hu
    · rintro _ ⟨F, hF, rfl⟩; exact h F hF G hG
    · exact isClosed_le (rest.inner continuous_const).abs ((continuous_const.mul rest.norm).mul continuous_const)
  intro u hu v hv
  refine closure_minimal (t := {v : Space S | |⟪u - L.P A u, v - L.P A v⟫| ≤
    r * ‖u - L.P A u‖ * ‖v - L.P A v‖}) ?_ ?_ hv
  · rintro _ ⟨G, hG, rfl⟩; exact first G hG u hu
  · exact isClosed_le (continuous_const.inner rest).abs (continuous_const.mul rest.norm)

lemma avg_free {S F : Fun (Fin 4)} {i e : Fin 4} (hei : e ≠ i) (hS : Free S e) (hF : Free F e) :
    Free (avg S i F) e := fun U u => by
  change singleLinkCond S i F (Function.update U e u) = singleLinkCond S i F U
  unfold singleLinkCond singleLinkZ
  simp_rw [Function.update_comm hei]
  have h1 : ∀ x, S (Function.update (Function.update U i x) e u) = S (Function.update U i x) := fun x => hS _ _
  have h2 : ∀ x, F (Function.update (Function.update U i x) e u) = F (Function.update U i x) := fun x => hF _ _
  simp_rw [h1, h2]

section Pair

lemma pair_mean (s : Fun (Fin 2)) {m n : Fin 2} (hmn : m ≠ n) (f : Obs) (w : Fin 2 → SU2) :
    avg (marg s n) m (coord m f) w = gibbsExpect s fun w => f (w m) := by
  have two : ∀ e : Fin 2, e = m ∨ e = n := by omega
  have other : ∀ (U : Fin 2 → SU2) (u : SU2), avg (marg s n) m (coord m f) (Function.update U n u) =
      avg (marg s n) m (coord m f) U := fun U u => by
    change singleLinkCond (marg s n) m (coord m f) (Function.update U n u) = singleLinkCond (marg s n) m (coord m f) U
    unfold singleLinkCond singleLinkZ
    simp_rw [Function.update_comm hmn.symm]
    have h1 : ∀ x, marg s n (Function.update (Function.update U m x) n u) = marg s n (Function.update U m x) :=
      fun x => marg_update _ _ _ _
    have h2 : ∀ x, coord m f (Function.update (Function.update U m x) n u) = coord m f (Function.update U m x) :=
      fun x => coord_indep m n hmn f _ _
    simp_rw [h1, h2]
  have const : ∀ U V, avg (marg s n) m (coord m f) U = avg (marg s n) m (coord m f) V :=
    constant_of_indep fun e U u => by
      rcases two e with rfl | rfl
      · exact avg_update _ _ _ _ _
      · exact other U u
  have e1 : avg (marg s n) m (coord m f) w = gibbsExpect (marg s n) (avg (marg s n) m (coord m f)) := by
    have : (avg (marg s n) m (coord m f) : (Fin 2 → SU2) → ℝ) = fun _ => avg (marg s n) m (coord m f) w :=
      funext fun U => const U w
    rw [this, gibbsExpect_const (measurable _) (bounded _)]
  rw [e1]
  have e2 : gibbsExpect (marg s n) (avg (marg s n) m (coord m f)) = gibbsExpect (marg s n) (coord m f) :=
    gibbsExpect_singleLinkCond (measurable _) (bounded _) (measurable _) (bounded _) m
  rw [e2, expect_marg s n (F := coord m f) fun U u => coord_indep m n hmn f U u]
  rfl

lemma fibre_marg {I : Type*} [Fintype I] [DecidableEq I] (S : Fun (Fin 4)) (ι : I ↪ Fin 4) (V : Fin 4 → SU2) (n : I) :
    fibre (marg S (ι n)) ι V = marg (fibre S ι V) n := by
  ext w
  change Real.log (singleLinkZ S (ι n) (Function.extend ι w V)) = Real.log (singleLinkZ (fibre S ι V) n w)
  unfold singleLinkZ
  simp_rw [extend_update]
  rfl

lemma avg_fibre {I : Type*} [Fintype I] [DecidableEq I] (S F : Fun (Fin 4)) (ι : I ↪ Fin 4) (V : Fin 4 → SU2) (i : I)
    (w : I → SU2) : avg S (ι i) F (Function.extend ι w V) = avg (fibre S ι V) i (fibre F ι V) w := by
  have h := rest_fibre S F ι V i w
  rw [heatBath_rest, heatBath_rest] at h
  have e : fibre F ι V w = F (Function.extend ι w V) := rfl
  rw [e] at h
  change singleLinkCond S (ι i) F (Function.extend ι w V) = singleLinkCond (fibre S ι V) i (fibre F ι V) w
  linarith

def pairing (i j : Fin 4) (h : i ≠ j) : Fin 2 ↪ Fin 4 :=
  ⟨![i, j], fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · exact h hab
    · exact h hab.symm⟩

lemma extend_pair {i j : Fin 4} (h : i ≠ j) (w : Fin 2 → SU2) (V : Fin 4 → SU2) :
    Function.extend (pairing i j h) w V = Function.update (Function.update V i (w 0)) j (w 1) := by
  funext e
  by_cases he : ∃ m, pairing i j h m = e
  · obtain ⟨m, rfl⟩ := he
    rw [(pairing i j h).injective.extend_apply]
    fin_cases m
    · change w 0 = Function.update (Function.update V i (w 0)) j (w 1) i
      rw [Function.update_of_ne h, Function.update_self]
    · change w 1 = Function.update (Function.update V i (w 0)) j (w 1) j
      rw [Function.update_self]
  · have h1 : e ≠ j := fun hh => he ⟨1, hh.symm⟩
    have h0 : e ≠ i := fun hh => he ⟨0, hh.symm⟩
    rw [Function.extend_apply' _ _ _ he, Function.update_of_ne h1, Function.update_of_ne h0]

lemma scalar_form {a b p : ℝ} (hb : 0 ≤ b) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s t : ℝ, 0 ≤ r * (s ^ 2 * a + t ^ 2 * b) - 2 * (s * t) * p) : p ^ 2 ≤ r ^ 2 * (a * b) := by
  by_contra hneg
  push Not at hneg
  have p2 : 0 < p ^ 2 := by
    have h0 := h 1 0
    have h1 := h 1 0
    rcases hr.eq_or_lt with hr0 | hr0
    · rw [← hr0] at hneg; nlinarith
    · have ha : 0 ≤ a := by nlinarith
      have := mul_nonneg (sq_nonneg r) (mul_nonneg ha hb)
      linarith
  have k1 := h p (r * a)
  have k2 := h ((r * b + 1) / p) 1
  have hp : p ≠ 0 := fun hh => by rw [hh] at p2; simp at p2
  have e : 2 * ((r * b + 1) / p * 1) * p = 2 * (r * b + 1) := by field_simp
  rw [e] at k2
  have ha : 0 ≤ r * a := by have := h 1 0; nlinarith
  rcases ha.eq_or_lt with h0 | h0
  · have : r * (((r * b + 1) / p) ^ 2 * a + 1 ^ 2 * b) = (r * a) * ((r * b + 1) / p) ^ 2 + r * b := by ring
    rw [this, ← h0] at k2
    nlinarith [mul_nonneg hr hb]
  · have : r * (p ^ 2 * a + (r * a) ^ 2 * b) - 2 * (p * (r * a)) * p = (r * a) * (r ^ 2 * (a * b) - p ^ 2) := by ring
    rw [this] at k1
    nlinarith

lemma expect_quad {E : Type*} [Fintype E] [DecidableEq E] (S X Y : Fun E) (a b c : ℝ) :
    gibbsExpect S (a • (X * X) + b • (Y * Y) - c • (X * Y) : Fun E) =
      a * form S X X + b * form S Y Y - c * form S X Y := by
  have one : ∀ K : Fun E, gibbsExpect S K = form S 1 K := fun K =>
    congrArg (gibbsExpect S) (funext fun U => (one_mul _).symm)
  have mul : ∀ K M : Fun E, form S 1 (K * M) = form S K M := fun K M => (one (K * M)).symm
  rw [one]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, mul]

lemma scalar_young {r x y p : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : p ^ 2 ≤ r ^ 2 * (x * y)) (s t : ℝ) :
    0 ≤ r * s ^ 2 * x + r * t ^ 2 * y - 2 * (s * t) * p := by
  have h1 : |2 * (s * t) * p| ≤ r * (s ^ 2 * x + t ^ 2 * y) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h2 : (2 * (s * t) * p) ^ 2 ≤ 4 * (s * t) ^ 2 * (r ^ 2 * (x * y)) := by
      calc (2 * (s * t) * p) ^ 2 = 4 * (s * t) ^ 2 * p ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    refine h2.trans ?_
    have : (r * (s ^ 2 * x + t ^ 2 * y)) ^ 2 - 4 * (s * t) ^ 2 * (r ^ 2 * (x * y)) =
        r ^ 2 * (s ^ 2 * x - t ^ 2 * y) ^ 2 := by ring
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (s ^ 2 * x - t ^ 2 * y))]
  have := (abs_le.mp h1).2
  linarith

theorem pair_bound {T : Fun (Fin 4)} {i j : Fin 4} (hij : i ≠ j) {r : ℝ} (hr : 0 ≤ r)
    (link : ∀ V, Linked (fibre T (pairing i j hij) V) r) {F G : Fun (Fin 4)} (hF : Free F j) (hG : Free G i) :
    form T (F - avg (marg T j) i F) (G - avg (marg T i) j G) ^ 2 ≤
      r ^ 2 * (form T (F - avg (marg T j) i F) (F - avg (marg T j) i F) *
        form T (G - avg (marg T i) j G) (G - avg (marg T i) j G)) := by
  set X := F - avg (marg T j) i F
  set Y := G - avg (marg T i) j G
  set ι := pairing i j hij
  refine scalar_form ((heatBath T).nonneg Y) hr fun s t => ?_
  change 0 ≤ r * (s ^ 2 * form T X X + t ^ 2 * form T Y Y) - 2 * (s * t) * form T X Y
  set H : Fun (Fin 4) := (r * s ^ 2) • (X * X) + (r * t ^ 2) • (Y * Y) - (2 * (s * t)) • (X * Y) with hH
  have eH : gibbsExpect T H = r * (s ^ 2 * form T X X + t ^ 2 * form T Y Y) - 2 * (s * t) * form T X Y := by
    rw [hH, expect_quad]; ring
  rw [← eH]
  refine expect_nonneg_of_block T H (univ.map ι) fun V => ?_
  rw [block_integral ι V fun W => H W * Real.exp (T W)]
  set S := fibre T ι V
  let f : Obs := ⟨fun x => F (Function.update V i x), continuous_slice F i V⟩
  let g : Obs := ⟨fun y => G (Function.update V j y), continuous_slice G j V⟩
  have Ff : fibre F ι V = coord 0 f := by
    ext w
    change F (Function.extend ι w V) = F (Function.update V i (w 0))
    rw [extend_pair]; exact hF _ _
  have Gg : fibre G ι V = coord 1 g := by
    ext w
    change G (Function.extend ι w V) = G (Function.update V j (w 1))
    rw [extend_pair, Function.update_comm hij]; exact hG _ _
  have Xw : ∀ w, X (Function.extend ι w V) = f (w 0) - gibbsExpect S fun w => f (w 0) := fun w => by
    change F (Function.extend ι w V) - avg (marg T (ι 1)) (ι 0) F (Function.extend ι w V) = _
    rw [avg_fibre, fibre_marg, Ff, pair_mean S (by decide) f w]
    exact congrArg (· - _) (DFunLike.congr_fun Ff w)
  have Yw : ∀ w, Y (Function.extend ι w V) = g (w 1) - gibbsExpect S fun w => g (w 1) := fun w => by
    change G (Function.extend ι w V) - avg (marg T (ι 0)) (ι 1) G (Function.extend ι w V) = _
    rw [avg_fibre, fibre_marg, Gg, pair_mean S (by decide) g w]
    exact congrArg (· - _) (DFunLike.congr_fun Gg w)
  obtain ⟨-, -, xx, yy, xy⟩ := centered S f g
  set mf := gibbsExpect S fun w => f (w 0)
  set mg := gibbsExpect S fun w => g (w 1)
  set X' : Fun (Fin 2) := coord 0 f - mf • (1 : Fun (Fin 2))
  set Y' : Fun (Fin 2) := coord 1 g - mg • (1 : Fun (Fin 2))
  have lk := link V f g
  change (gibbsExpect S (fun w => f (w 0) * g (w 1)) - mf * mg) ^ 2 ≤
    r ^ 2 * ((gibbsExpect S (fun w => f (w 0) ^ 2) - mf ^ 2) * (gibbsExpect S (fun w => g (w 1) ^ 2) - mg ^ 2)) at lk
  rw [← xy, ← xx, ← yy] at lk
  have Hw : (fun w => H (Function.extend ι w V) * Real.exp (T (Function.extend ι w V))) =
      fun w => ((r * s ^ 2) • (X' * X') + (r * t ^ 2) • (Y' * Y') - (2 * (s * t)) • (X' * Y') : Fun (Fin 2)) w *
        gibbsWeight S w := funext fun w => by
    have hx : X (Function.extend ι w V) = X' w := (Xw w).trans (by change _ = f (w 0) - mf * 1; ring)
    have hy : Y (Function.extend ι w V) = Y' w := (Yw w).trans (by change _ = g (w 1) - mg * 1; ring)
    change (r * s ^ 2 * (X (Function.extend ι w V) * X (Function.extend ι w V)) +
      r * t ^ 2 * (Y (Function.extend ι w V) * Y (Function.extend ι w V)) -
      2 * (s * t) * (X (Function.extend ι w V) * Y (Function.extend ι w V))) * _ = _
    rw [hx, hy]; rfl
  rw [Hw]
  have z := gibbsPartition_pos (measurable S) (bounded S)
  have back : ∀ K : Fun (Fin 2), ∫ w, K w * gibbsWeight S w ∂piHaar (Fin 2) = gibbsPartition S * gibbsExpect S K :=
    fun K => by unfold gibbsExpect; rw [← mul_assoc, mul_inv_cancel₀ z.ne', one_mul]
  rw [back, expect_quad]
  exact mul_nonneg z.le (scalar_young hr ((heatBath S).nonneg X') ((heatBath S).nonneg Y') lk s t)

end Pair

section Transfer

variable {S T : Fun (Fin 4)} {A : Finset (Fin 4)} {i j : Fin 4}

lemma cond_proj (hij : i ≠ j) (hi : i ∉ A) (hj : j ∉ A)
    (same : ∀ F : Fun (Fin 4), (∀ e ∉ insert i (insert j A), Free F e) → gibbsExpect S F = gibbsExpect T F)
    (tfree : ∀ e ∉ insert i (insert j A), Free T e) {F : State S} (hF : F ∈ free S (insert i A)) :
    (layers S).P A (liftMap S F) = liftMap S (show State S from avg (marg T j) i F.un) := by
  have jF : Free F.un j := hF j fun h => by
    rcases mem_insert.mp h with h | h
    · exact hij h.symm
    · exact hj h
  have cF : ∀ e ∉ insert i (insert j A), Free F.un e := fun e he => hF e fun h => he (by
    rcases mem_insert.mp h with h | h
    · exact h ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_of_mem h))
  have mem : ∀ e ∉ A, Free (avg (marg T j) i F.un) e := fun e he => by
    by_cases hei : e = i
    · subst hei; exact avg_update _ _ _
    by_cases hej : e = j
    · subst hej; exact avg_free hei (marg_update T e) jF
    · have out : e ∉ insert i (insert j A) := by simp [hei, hej, he]
      exact avg_free hei (marg_free (fun h => hej h.symm) (tfree e out)) (cF e out)
  refine proj_eq (G := (show State S from avg (marg T j) i F.un)) mem fun W hW => ?_
  set M : Fun (Fin 4) := avg (marg T j) i F.un
  have wide : ∀ {K : Fun (Fin 4)}, (∀ e ∉ A, Free K e) → ∀ e ∉ insert i (insert j A), Free K e := fun hK e he =>
    hK e fun h => he (mem_insert_of_mem (mem_insert_of_mem h))
  have Rfree : ∀ e ∉ insert i (insert j A), Free ((F.un - M) * W.un) e := fun e he U u => by
    change (F.un (Function.update U e u) - M (Function.update U e u)) * W.un (Function.update U e u) =
      (F.un U - M U) * W.un U
    rw [cF e he U u, wide mem e he U u, wide hW e he U u]
  have Rj : Free ((F.un - M) * W.un) j := fun U u => by
    change (F.un (Function.update U j u) - M (Function.update U j u)) * W.un (Function.update U j u) =
      (F.un U - M U) * W.un U
    rw [jF U u, mem j hj U u, hW j hj U u]
  change gibbsExpect S ((F.un - M) * W.un : Fun (Fin 4)) = 0
  rw [same _ Rfree, ← expect_marg T j Rj]
  have zero : (heatBath (marg T j)).rest i W.un = 0 := by
    rw [HeatBath.rest_apply]
    exact sub_eq_zero.mpr (avg_of_indep _ (hW i hi)).symm
  change (heatBath (marg T j)).form ((heatBath (marg T j)).rest i F.un) W.un = 0
  rw [HeatBath.rest_symm, zero, map_zero]

theorem bound_of_linked (hij : i ≠ j) (hi : i ∉ A) (hj : j ∉ A) {r : ℝ} (hr : 0 ≤ r)
    (same : ∀ F : Fun (Fin 4), (∀ e ∉ insert i (insert j A), Free F e) → gibbsExpect S F = gibbsExpect T F)
    (tfree : ∀ e ∉ insert i (insert j A), Free T e) (link : ∀ V, Linked (fibre T (pairing i j hij) V) r) :
    (layers S).Bound A i j r := by
  refine bound_of_dense fun F hF G hG => ?_
  have comm : insert j (insert i A) = insert i (insert j A) := by ext x; simp only [mem_insert]; tauto
  rw [cond_proj hij hi hj same tfree hF, cond_proj hij.symm hj hi (by rwa [comm]) (by rwa [comm]) hG,
    ← map_sub, ← map_sub]
  set X : State S := F - (show State S from avg (marg T j) i F.un)
  set Y : State S := G - (show State S from avg (marg T i) j G.un)
  have jF : Free F.un j := hF j fun h => by
    rcases mem_insert.mp h with h | h
    · exact hij h.symm
    · exact hj h
  have iG : Free G.un i := hG i fun h => by
    rcases mem_insert.mp h with h | h
    · exact hij h
    · exact hi h
  have cF : ∀ e ∉ insert i (insert j A), Free F.un e := fun e he => hF e fun h => he (by
    rcases mem_insert.mp h with h | h
    · exact h ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_of_mem h))
  have cG : ∀ e ∉ insert i (insert j A), Free G.un e := fun e he => hG e fun h => he (mem_insert_of_mem h)
  have out : ∀ e ∉ insert i (insert j A), e ≠ i ∧ e ≠ j := fun e he =>
    ⟨fun h => he (h ▸ mem_insert_self _ _), fun h => he (h ▸ mem_insert_of_mem (mem_insert_self _ _))⟩
  have cX : ∀ e ∉ insert i (insert j A), Free X.un e := fun e he U u => by
    have h1 := cF e he U u
    have h2 := avg_free (out e he).1 (marg_free (fun h => (out e he).2 h.symm) (tfree e he)) (cF e he) U u
    change F.un (Function.update U e u) - avg (marg T j) i F.un (Function.update U e u) = F.un U - avg (marg T j) i F.un U
    rw [h1, h2]
  have cY : ∀ e ∉ insert i (insert j A), Free Y.un e := fun e he U u => by
    have h1 := cG e he U u
    have h2 := avg_free (out e he).2 (marg_free (fun h => (out e he).1 h.symm) (tfree e he)) (cG e he) U u
    change G.un (Function.update U e u) - avg (marg T i) j G.un (Function.update U e u) = G.un U - avg (marg T i) j G.un U
    rw [h1, h2]
  have move : ∀ K M : State S, (∀ e ∉ insert i (insert j A), Free K.un e) →
      (∀ e ∉ insert i (insert j A), Free M.un e) → form S K.un M.un = form T K.un M.un := fun K M hK hM =>
    same (K.un * M.un) fun e he U u => by
      change K.un (Function.update U e u) * M.un (Function.update U e u) = K.un U * M.un U
      rw [hK e he U u, hM e he U u]
  have main := pair_bound hij hr link jF iG
  change form T X.un Y.un ^ 2 ≤ r ^ 2 * (form T X.un X.un * form T Y.un Y.un) at main
  rw [← move X Y cX cY, ← move X X cX cX, ← move Y Y cY cY, ← inner_lift, ← inner_lift, ← inner_lift,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at main
  refine abs_le_of_sq_le_sq (main.trans (le_of_eq (by ring))) (by positivity)

end Transfer

end Results.YMSquareBound
