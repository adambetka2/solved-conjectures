module

public import FiniteGLR.SkewAverage

@[expose] public section

set_option autoImplicit false
noncomputable section

open Module

namespace FiniteGLR

variable {V G : Type} [Group G] {n : ℕ}

namespace SpinModule

section Algebra

variable [AddCommGroup V] [Module ℝ V]

def Preserves (U : Submodule ℝ V) (b : End ℝ V) : Prop :=
  ∀ x ∈ U, b x ∈ U

structure Stable (A : SpinModule G n V) (U : Submodule ℝ V) : Prop where
  act : ∀ g, Preserves U (A.act g)
  grading : Preserves U A.grading
  c : ∀ i, Preserves U (A.c i)

def restrict (A : SpinModule G n V) {U : Submodule ℝ V} (h : A.Stable U) :
    SpinModule G n U where
  act := A.act.subrepresentation U (fun g {_} hx => h.act g _ hx)
  grading := A.grading.restrict h.grading
  c := fun i => (A.c i).restrict (h.c i)
  grade_sq := fun v => Subtype.ext (A.grade_sq v)
  neg_sq := fun i v => Subtype.ext (A.neg_sq i v)
  skew := fun i j hij v => Subtype.ext (A.skew i j hij v)
  odd := fun i v => Subtype.ext (A.odd i v)
  act_grade := fun g v => Subtype.ext (A.act_grade g v)
  act_cliff := fun g i v => Subtype.ext (A.act_cliff g i v)

structure Central (A : SpinModule G n V) (J : End ℝ V) : Prop where
  act : ∀ g v, J (A.act g v) = A.act g (J v)
  grading : ∀ v, J (A.grading v) = A.grading (J v)
  c : ∀ i v, J (A.c i v) = A.c i (J v)

def HasComplexStructure (A : SpinModule G n V) : Prop :=
  ∃ J : End ℝ V, A.Central J ∧ ∀ v, J (J v) = -v

theorem hasComplexStructure_of_isCompl {A : SpinModule G n V} {P Q : Submodule ℝ V}
    (h : IsCompl P Q) (hp : A.Stable P) (hq : A.Stable Q)
    (hx : (A.restrict hp).HasComplexStructure) (hy : (A.restrict hq).HasComplexStructure) :
    A.HasComplexStructure := by
  obtain ⟨X,hX,hx⟩ := hx
  obtain ⟨Y,hY,hy⟩ := hy
  let e := P.prodEquivOfIsCompl Q h
  let J := e.conj (X.prodMap Y)
  have he (x : P) (y : Q) : e (x,y) = (x : V) + y := rfl
  have hj (x : P) (y : Q) : J (e (x,y)) = e (X x, Y y) := by
    rw [show J = _ from rfl, LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    rfl
  have comm (a : End ℝ V) (ha : Preserves P a) (hb : Preserves Q a)
      (hp' : ∀ x, X (a.restrict ha x) = a.restrict ha (X x))
      (hq' : ∀ y, Y (a.restrict hb y) = a.restrict hb (Y y)) (v : V) :
      J (a v) = a (J v) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective v
    have ha' (x : P) (y : Q) : a (e (x,y)) = e (a.restrict ha x, a.restrict hb y) := by
      rw [he, map_add]
      rfl
    rw [ha',hj,hj,ha',hp',hq']
  refine ⟨J, ⟨fun g => comm _ (hp.act g) (hq.act g) (hX.act g) (hY.act g),
    comm _ hp.grading hq.grading hX.grading hY.grading,
    fun i => comm _ (hp.c i) (hq.c i) (hX.c i) (hY.c i)⟩, ?_⟩
  intro v
  obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective v
  rw [hj,hj,hx,hy,← map_neg]
  rfl

theorem normalized {A : SpinModule G n V} {T : End ℝ V} (hc : A.Central T)
    {r : ℝ} (hr : r < 0) (hs : ∀ x, T (T x) = r • x) : A.HasComplexStructure := by
  let c := (Real.sqrt (-r))⁻¹
  have h : c * c * r = -1 := by
    rw [← sq, show c = (Real.sqrt (-r))⁻¹ from rfl, inv_pow, Real.sq_sqrt (by linarith),
      inv_neg, neg_mul, inv_mul_cancel₀ hr.ne]
  refine ⟨c • T, ?_, ?_⟩
  · constructor
    · intro g v
      rw [LinearMap.smul_apply, hc.act, LinearMap.smul_apply, map_smul]
    · intro v
      rw [LinearMap.smul_apply, hc.grading, LinearMap.smul_apply, map_smul]
    · intro i v
      rw [LinearMap.smul_apply, hc.c, LinearMap.smul_apply, map_smul]
  · intro v
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hs, smul_smul, smul_smul, h,
      neg_one_smul]

end Algebra

section Spectrum

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

theorem square_preserves {T b : End ℝ V} (hc : ∀ v, T (b v) = b (T v)) (r : ℝ) :
    Preserves ((T * T).eigenspace r) b := by
  intro v hv
  rw [End.mem_eigenspace_iff, mul_apply_eq_comp] at hv ⊢
  rw [hc, hc, hv, map_smul]

variable [FiniteDimensional ℝ V]

theorem orthogonal_preserves {P : Submodule ℝ V} {b : End ℝ V}
    (hp : Preserves P b) (hi : ∀ v w, ⟪b v, b w⟫ = ⟪v, w⟫) :
    Preserves Pᗮ b := by
  have hinj : Function.Injective b := by
    intro x y he
    have hz : b (x-y) = 0 := by rw [map_sub, he, sub_self]
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [← hi, hz, inner_zero_left]
  have hs : Function.Surjective (b.restrict hp) :=
    LinearMap.surjective_of_injective (fun {_ _} h =>
      Subtype.ext (hinj (congrArg Subtype.val h)))
  intro v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  obtain ⟨z,hz⟩ := hs ⟨u,hu⟩
  have e : b z = u := congrArg Subtype.val hz
  rw [← e, hi]
  exact hv z z.property

theorem negative_square_eigenvalue {T : End ℝ V} (hne : T ≠ 0)
    (hsk : ∀ v w, ⟪T v, w⟫ = -⟪v, T w⟫) :
    ∃ r : ℝ, r < 0 ∧ (T * T).eigenspace r ≠ ⊥ := by
  have hsym : (T * T).IsSymmetric := by
    intro v w
    simp only [mul_apply_eq_comp]
    rw [hsk, hsk v, neg_neg]
  let e := hsym.eigenvectorBasis rfl
  have hex : ∃ i, T (e i) ≠ 0 := by
    by_contra! h
    apply hne
    exact e.toBasis.ext fun i => by rw [OrthonormalBasis.coe_toBasis, h, LinearMap.zero_apply]
  obtain ⟨i,hi⟩ := hex
  let r := hsym.eigenvalues rfl i
  have he : T (T (e i)) = r • e i := hsym.apply_eigenvectorBasis rfl i
  have hz : e i ≠ 0 := fun h => hi (by rw [h, map_zero])
  have he' : e i ∈ (T * T).eigenspace r := End.mem_eigenspace_iff.mpr he
  refine ⟨r, ?_, (Submodule.ne_bot_iff _).mpr ⟨_,he',hz⟩⟩
  have hneg := hsk (e i) (T (e i))
  rw [he, real_inner_smul_right] at hneg
  by_contra! hr
  have hn := mul_nonneg hr (real_inner_self_nonneg (x := e i))
  linarith [real_inner_self_pos.mpr hi]

private theorem complex_step [Fintype G] [Nontrivial V] (A : SpinModule G 5 V)
    (hg : Odd (Nat.card G)) (hi : ∀ b, BiInvariant A.orbit b →
      ∀ v w, ⟪b v, b w⟫ = ⟪v, w⟫)
    (ih : ∀ (P : Submodule ℝ V) (hp : A.Stable P),
      P ≠ ⊤ → (A.restrict hp).HasComplexStructure) : A.HasComplexStructure := by
  have htrace : SquareTrace A.orbit ≤ 0 := by
    rw [A.five_square_trace hg]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by positivity)
  obtain ⟨x,y,hne⟩ := exists_skewAverage A.orbit_one htrace
  let T := skewAverage A.orbit x y
  have hc : A.Central T := ⟨fun g =>
    skewAverage_commute (A.orbit_act g) (hi _ (A.orbit_act g)) x y,
    skewAverage_commute A.orbit_grade (hi _ A.orbit_grade) x y, fun i =>
    skewAverage_commute (A.orbit_cliff i) (hi _ (A.orbit_cliff i)) x y⟩
  obtain ⟨r, hr, hP⟩ := negative_square_eigenvalue hne
    (fun v w => skewAverage_skew A.orbit x y w v)
  let P := (T * T).eigenspace r
  by_cases ht : P = ⊤
  · apply normalized hc hr
    intro v
    exact End.mem_eigenspace_iff.mp (show v ∈ P from ht.symm ▸ Submodule.mem_top)
  have hp : A.Stable P := ⟨fun g => square_preserves (hc.act g) r,
    square_preserves hc.grading r, fun i => square_preserves (hc.c i) r⟩
  have hq : A.Stable Pᗮ := ⟨fun g => orthogonal_preserves (hp.act g) (hi _ (A.orbit_act g)),
    orthogonal_preserves hp.grading (hi _ A.orbit_grade),
    fun i => orthogonal_preserves (hp.c i) (hi _ (A.orbit_cliff i))⟩
  exact hasComplexStructure_of_isCompl P.isCompl_orthogonal hp hq (ih P hp ht)
    (ih Pᗮ hq (mt P.orthogonal_eq_top_iff.mp hP))

end Spectrum

theorem five_complex [Finite G] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : SpinModule G 5 V) (hg : Odd (Nat.card G)) : A.HasComplexStructure := by
  let _ := Fintype.ofFinite G
  suffices ∀ d : ℕ, ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
      (B : SpinModule G 5 E), finrank ℝ E = d → B.HasComplexStructure from this _ V A rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro E _ _ _ B hdim
    rcases subsingleton_or_nontrivial E with h | h
    · exact ⟨0, ⟨fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
        fun _ _ => Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
    let m := orbitMetric B.orbit_one
    let _ : NormedAddCommGroup E := @InnerProductSpace.Core.toNormedAddCommGroup ℝ E _ _ _ m
    let _ : InnerProductSpace ℝ E := InnerProductSpace.ofCore m.toCore
    apply complex_step B hg (fun _ hb => orbitForm_invariant hb)
    intro P hp hP
    exact ih _ (by rw [← hdim]; exact Submodule.finrank_lt hP) P (B.restrict hp) rfl

end SpinModule
end FiniteGLR
end
