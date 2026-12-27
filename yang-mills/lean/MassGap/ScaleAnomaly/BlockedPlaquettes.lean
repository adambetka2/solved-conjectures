module

public import MassGap.ScaleAnomaly.DefectMoments

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Filter MeasureTheory Topology
open YMMassGap YMMassGap.Strings YMMassGap.PlaquetteDecay
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice YMMassGap.MultiscalePolymer

namespace YMMassGap.ScaleAnomaly

section Distance

def span (g : SU2) : ℝ := √(1 - SU2.normTrace g)

lemma one_sub_normTrace_nonneg (g : SU2) : 0 ≤ 1 - SU2.normTrace g := by
  linarith [(abs_le.mp (SU2.abs_normTrace_le_one g)).2]

lemma span_nonneg (g : SU2) : 0 ≤ span g := Real.sqrt_nonneg _

lemma span_sq (g : SU2) : span g ^ 2 = 1 - SU2.normTrace g := Real.sq_sqrt (one_sub_normTrace_nonneg g)

lemma span_inv (g : SU2) : span g⁻¹ = span g := by unfold span; rw [SU2.normTrace_inv]

lemma span_conj (a g : SU2) : span (a * g * a⁻¹) = span g := by unfold span; rw [SU2.normTrace_conj]

lemma span_mul_le (g h : SU2) : span (g * h) ≤ span g + span h := by
  have hg : g.1 0 ^ 2 + g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2 = 1 := g.2
  have hh : h.1 0 ^ 2 + h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2 = 1 := h.2
  have hmul : SU2.normTrace (g * h) = g.1 0 * h.1 0 - (g.1 1 * h.1 1 + g.1 2 * h.1 2 + g.1 3 * h.1 3) := by
    change SU2.qmul g.1 h.1 0 = _
    simp only [SU2.qmul]
    ring
  have ha := one_sub_normTrace_nonneg g
  have hb := one_sub_normTrace_nonneg h
  have ha2 := (abs_le.mp (SU2.abs_normTrace_le_one g)).1
  have hb2 := (abs_le.mp (SU2.abs_normTrace_le_one h)).1
  have hga := span_sq g
  have hhb := span_sq h
  have hpg := span_nonneg g
  have hph := span_nonneg h
  have hcs : (g.1 1 * h.1 1 + g.1 2 * h.1 2 + g.1 3 * h.1 3) ^ 2 ≤ (2 * (span g * span h)) ^ 2 := by
    have h1 : (g.1 1 * h.1 1 + g.1 2 * h.1 2 + g.1 3 * h.1 3) ^ 2 ≤
        (g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2) * (h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2) := by
      nlinarith [sq_nonneg (g.1 1 * h.1 2 - g.1 2 * h.1 1), sq_nonneg (g.1 1 * h.1 3 - g.1 3 * h.1 1),
        sq_nonneg (g.1 2 * h.1 3 - g.1 3 * h.1 2)]
    have h2 : g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2 = (1 - SU2.normTrace g) * (1 + SU2.normTrace g) := by
      unfold SU2.normTrace; linarith
    have h3 : h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2 = (1 - SU2.normTrace h) * (1 + SU2.normTrace h) := by
      unfold SU2.normTrace; linarith
    rw [h2, h3] at h1
    refine h1.trans ?_
    rw [mul_pow, mul_pow, hga, hhb]
    have h4 : (1 + SU2.normTrace g) * (1 + SU2.normTrace h) ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg ha hb)]
  have hcs2 := (abs_le_of_sq_le_sq' hcs (by positivity)).2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [hmul]
  have h5 : (span g + span h) ^ 2 = (1 - SU2.normTrace g) + (1 - SU2.normTrace h) + 2 * (span g * span h) := by
    rw [← hga, ← hhb]; ring
  rw [h5]
  have h6 : 0 ≤ (1 - SU2.normTrace g) * (1 - SU2.normTrace h) := mul_nonneg ha hb
  change 1 - (SU2.normTrace g * SU2.normTrace h - _) ≤ _
  nlinarith

lemma span_insert (a x b : SU2) : span (a * x * b) ≤ span x + span (a * b) := by
  have h := span_mul_le (a * x * a⁻¹) (a * b)
  rw [span_conj] at h
  rwa [show a * x * a⁻¹ * (a * b) = a * x * b by group] at h

lemma span_square_loop (a b c d e f g h p q r s : SU2) :
    span (a * b * (c * d) * (e * f)⁻¹ * (g * h)⁻¹) ≤
      span (a * r * p⁻¹ * g⁻¹) + span (b * c * q⁻¹ * r⁻¹) + span (p * s * e⁻¹ * h⁻¹) +
        span (q * d * f⁻¹ * s⁻¹) := by
  have h1 := span_insert a (b * c * q⁻¹ * r⁻¹) (r * q * d * f⁻¹ * e⁻¹ * h⁻¹ * g⁻¹)
  have h2 := span_insert (a * r) (q * d * f⁻¹ * s⁻¹) (s * e⁻¹ * h⁻¹ * g⁻¹)
  have h3 := span_insert (a * r * p⁻¹) (p * s * e⁻¹ * h⁻¹) g⁻¹
  rw [show a * (b * c * q⁻¹ * r⁻¹) * (r * q * d * f⁻¹ * e⁻¹ * h⁻¹ * g⁻¹) =
    a * b * (c * d) * (e * f)⁻¹ * (g * h)⁻¹ by group] at h1
  rw [show a * r * (q * d * f⁻¹ * s⁻¹) * (s * e⁻¹ * h⁻¹ * g⁻¹) =
    a * (r * q * d * f⁻¹ * e⁻¹ * h⁻¹ * g⁻¹) by group] at h2
  rw [show a * r * p⁻¹ * (p * s * e⁻¹ * h⁻¹) * g⁻¹ = a * r * (s * e⁻¹ * h⁻¹ * g⁻¹) by group] at h3
  linarith

lemma span_noisy_loop (V₁ V₂ V₃ V₄ B₁ B₂ B₃ B₄ : SU2) :
    span (V₁ * V₂ * V₃⁻¹ * V₄⁻¹) ≤ span (V₁⁻¹ * B₁) + span (V₂⁻¹ * B₂) + span (V₃⁻¹ * B₃) + span (V₄⁻¹ * B₄) +
      span (B₁ * B₂ * B₃⁻¹ * B₄⁻¹) := by
  have h1 := span_insert B₁ (V₁⁻¹ * B₁)⁻¹ (V₂ * V₃⁻¹ * V₄⁻¹)
  have h2 := span_insert (B₁ * B₂) (V₂⁻¹ * B₂)⁻¹ (V₃⁻¹ * V₄⁻¹)
  have h3 := span_insert (B₁ * B₂) (V₃⁻¹ * B₃) (B₃⁻¹ * V₄⁻¹)
  have h4 := span_insert (B₁ * B₂ * B₃⁻¹) (V₄⁻¹ * B₄) B₄⁻¹
  rw [span_inv, show B₁ * (V₁⁻¹ * B₁)⁻¹ * (V₂ * V₃⁻¹ * V₄⁻¹) = V₁ * V₂ * V₃⁻¹ * V₄⁻¹ by group] at h1
  rw [span_inv, show B₁ * B₂ * (V₂⁻¹ * B₂)⁻¹ * (V₃⁻¹ * V₄⁻¹) = B₁ * (V₂ * V₃⁻¹ * V₄⁻¹) by group] at h2
  rw [show B₁ * B₂ * (V₃⁻¹ * B₃) * (B₃⁻¹ * V₄⁻¹) = B₁ * B₂ * (V₃⁻¹ * V₄⁻¹) by group] at h3
  rw [show B₁ * B₂ * B₃⁻¹ * (V₄⁻¹ * B₄) * B₄⁻¹ = B₁ * B₂ * (B₃⁻¹ * V₄⁻¹) by group] at h4
  linarith

lemma sq_eight_le (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℝ) :
    (x₁ + x₂ + x₃ + x₄ + (y₁ + y₂ + y₃ + y₄)) ^ 2 ≤
      12 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) + 6 * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) := by
  have h : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d),
      sq_nonneg (c - d)]
  nlinarith [h x₁ x₂ x₃ x₄, h y₁ y₂ y₃ y₄, sq_nonneg (2 * (x₁ + x₂ + x₃ + x₄) - (y₁ + y₂ + y₃ + y₄))]

end Distance

section Geometry

variable {L T : ℕ} [NeZero L] [NeZero T]

def planeDirs (e : PlaneIdx) : Fin 4 × Fin 4 := Quot.out e.1

lemma planeDirs_mk (e : PlaneIdx) : s((planeDirs e).1, (planeDirs e).2) = e.1 := Quot.out_eq e.1

lemma planeDirs_ne (e : PlaneIdx) : (planeDirs e).1 ≠ (planeDirs e).2 := fun h =>
  e.2 (by rw [← planeDirs_mk e]; exact h)

lemma plane_planeDirs (e : PlaneIdx) : plane (planeDirs e).1 (planeDirs e).2 (planeDirs_ne e) = e :=
  Subtype.ext (planeDirs_mk e)

def stepIf (b : Bool) (x : Site4 L T) (μ : Fin 4) : Site4 L T := if b then stepSite4 x μ else x

def subPlaq (q : Plaq4 L T × Bool × Bool) : Plaq4 (2 * L) (2 * T) :=
  (stepIf q.2.2 (stepIf q.2.1 (liftCorner4 q.1.1) (planeDirs q.1.2).1) (planeDirs q.1.2).2, q.1.2)

lemma finSuccMod_double {n : ℕ} [NeZero n] (a : Fin n) :
    (finSuccMod (⟨2 * a.val, by have := a.isLt; omega⟩ : Fin (2 * n))).val = 2 * a.val + 1 := by
  have ha := a.isLt
  change (2 * a.val + 1) % (2 * n) = 2 * a.val + 1
  exact Nat.mod_eq_of_lt (by omega)

def coord (x : Site4 L T) : Fin 4 → ℕ := ![x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val]

omit [NeZero L] [NeZero T] in
lemma coord_injective : Function.Injective (coord (L := L) (T := T)) := fun _ _ h =>
  Prod.ext (Fin.ext (congrFun h 0)) (Prod.ext (Fin.ext (congrFun h 1))
    (Prod.ext (Fin.ext (congrFun h 2)) (Fin.ext (congrFun h 3))))

lemma coord_lift (x : Site4 L T) (ρ : Fin 4) : coord (liftCorner4 x) ρ = 2 * coord x ρ := by
  fin_cases ρ <;> rfl

lemma coord_step_other (z : Site4 L T) {μ ρ : Fin 4} (h : ρ ≠ μ) : coord (stepSite4 z μ) ρ = coord z ρ := by
  fin_cases μ <;> fin_cases ρ <;> first | rfl | exact absurd rfl h

lemma coord_step_even (z : Site4 (2 * L) (2 * T)) (μ : Fin 4) (h : coord z μ % 2 = 0) :
    coord (stepSite4 z μ) μ = coord z μ + 1 := by
  obtain ⟨z0, z1, z2, z3⟩ := z
  have b0 := z0.isLt; have b1 := z1.isLt; have b2 := z2.isLt; have b3 := z3.isLt
  fin_cases μ
  · change z0.val % 2 = 0 at h
    change (z0.val + 1) % (2 * L) = z0.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  · change z1.val % 2 = 0 at h
    change (z1.val + 1) % (2 * L) = z1.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  · change z2.val % 2 = 0 at h
    change (z2.val + 1) % (2 * L) = z2.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  · change z3.val % 2 = 0 at h
    change (z3.val + 1) % (2 * T) = z3.val + 1
    exact Nat.mod_eq_of_lt (by omega)

lemma coord_stepIf {μ ν : Fin 4} (h : μ ≠ ν) (x : Site4 L T) (i j : Bool) (ρ : Fin 4) :
    coord (stepIf j (stepIf i (liftCorner4 x) μ) ν) ρ =
      2 * coord x ρ + (if ρ = μ then i.toNat else 0) + (if ρ = ν then j.toNat else 0) := by
  have h1 : ∀ σ, coord (stepIf i (liftCorner4 x) μ) σ = 2 * coord x σ + if σ = μ then i.toNat else 0 := by
    intro σ
    cases i
    · simp [stepIf, coord_lift]
    · by_cases hσ : σ = μ
      · subst hσ
        have h2 := coord_step_even (liftCorner4 x) σ (by rw [coord_lift]; omega)
        rw [coord_lift] at h2
        simp [stepIf, h2]
      · simp [stepIf, coord_step_other _ hσ, coord_lift, hσ]
  cases j
  · simp [stepIf, ← h1]
  · by_cases hρ : ρ = ν
    · subst hρ
      have h2 := h1 ρ
      rw [ite_eq_right h.symm, add_zero] at h2
      simp only [stepIf, ↓reduceIte] at h2 ⊢
      rw [coord_step_even _ _ (by rw [h2]; omega), h2, ite_eq_right h.symm]
      rfl
    · have h2 := h1 ρ
      simp only [stepIf, ↓reduceIte] at h2 ⊢
      rw [coord_step_other _ hρ, h2, ite_eq_right hρ, add_zero]

lemma stepIf_lift_injective {μ ν : Fin 4} (h : μ ≠ ν) {x y : Site4 L T} {i j i' j' : Bool}
    (he : stepIf j (stepIf i (liftCorner4 x) μ) ν = stepIf j' (stepIf i' (liftCorner4 y) μ) ν) :
    x = y ∧ i = i' ∧ j = j' := by
  have hc : ∀ ρ, 2 * coord x ρ + (if ρ = μ then i.toNat else 0) + (if ρ = ν then j.toNat else 0) =
      2 * coord y ρ + (if ρ = μ then i'.toNat else 0) + (if ρ = ν then j'.toNat else 0) := fun ρ => by
    rw [← coord_stepIf h, ← coord_stepIf h, he]
  have hb : ∀ b : Bool, b.toNat ≤ 1 := Bool.toNat_le
  have hi : i = i' := by
    have h1 := hc μ
    simp only [↓reduceIte, h, add_zero] at h1
    cases i <;> cases i' <;> simp_all <;> omega
  have hj : j = j' := by
    have h1 := hc ν
    simp only [↓reduceIte, h.symm, add_zero] at h1
    cases j <;> cases j' <;> simp_all <;> omega
  subst hi hj
  refine ⟨coord_injective (funext fun ρ => ?_), rfl, rfl⟩
  have := hc ρ
  omega

lemma subPlaq_injective : Function.Injective (subPlaq (L := L) (T := T)) := by
  rintro ⟨⟨x, e⟩, i, j⟩ ⟨⟨y, e'⟩, i', j'⟩ h
  obtain rfl : e = e' := congrArg Prod.snd h
  obtain ⟨rfl, rfl, rfl⟩ := stepIf_lift_injective (planeDirs_ne e) (congrArg Prod.fst h)
  rfl

lemma coarse_loop_span (U : Config4 (2 * L) (2 * T)) (x : Site4 L T) (μ ν : Fin 4) :
    span (plaquetteHol4 (coarseStraightMap4 U) x μ ν) ≤
      span (plaquetteHol4 U (liftCorner4 x) μ ν) +
      span (plaquetteHol4 U (stepSite4 (liftCorner4 x) μ) μ ν) +
      span (plaquetteHol4 U (stepSite4 (liftCorner4 x) ν) μ ν) +
      span (plaquetteHol4 U (stepSite4 (stepSite4 (liftCorner4 x) μ) ν) μ ν) := by
  set z := liftCorner4 x
  have h := span_square_loop (U (z, μ)) (U (stepSite4 z μ, μ)) (U (stepSite4 (stepSite4 z μ) μ, ν))
    (U (stepSite4 (stepSite4 (stepSite4 z μ) μ) ν, ν)) (U (stepSite4 (stepSite4 z ν) ν, μ))
    (U (stepSite4 (stepSite4 (stepSite4 z ν) ν) μ, μ)) (U (z, ν)) (U (stepSite4 z ν, ν))
    (U (stepSite4 z ν, μ)) (U (stepSite4 (stepSite4 z ν) μ, μ)) (U (stepSite4 z μ, ν))
    (U (stepSite4 (stepSite4 z μ) ν, ν))
  have e1 : plaquetteHol4 (coarseStraightMap4 U) x μ ν =
      U (z, μ) * U (stepSite4 z μ, μ) * (U (stepSite4 (stepSite4 z μ) μ, ν) *
        U (stepSite4 (stepSite4 (stepSite4 z μ) μ) ν, ν)) * (U (stepSite4 (stepSite4 z ν) ν, μ) *
        U (stepSite4 (stepSite4 (stepSite4 z ν) ν) μ, μ))⁻¹ * (U (z, ν) * U (stepSite4 z ν, ν))⁻¹ := by
    unfold plaquetteHol4 coarseStraightMap4
    dsimp only
    rw [← stepSite4_twice_liftCorner4, ← stepSite4_twice_liftCorner4]
  rw [e1]
  refine h.trans (le_of_eq ?_)
  have c1 : stepSite4 (stepSite4 z ν) μ = stepSite4 (stepSite4 z μ) ν := stepSite4_comm z ν μ
  have c2 : stepSite4 (stepSite4 (stepSite4 z μ) ν) μ = stepSite4 (stepSite4 (stepSite4 z μ) μ) ν :=
    stepSite4_comm (stepSite4 z μ) ν μ
  have c3 : stepSite4 (stepSite4 (stepSite4 z ν) ν) μ = stepSite4 (stepSite4 (stepSite4 z μ) ν) ν := by
    rw [stepSite4_comm (stepSite4 z ν) ν μ, c1]
  unfold plaquetteHol4
  rw [c1, c2, c3]

lemma mem_plaqEdges {x : Site4 L T} {μ ν : Fin 4} (h : μ ≠ ν) :
    (x, μ) ∈ plaqEdges (x, plane μ ν h) ∧ (stepSite4 x μ, ν) ∈ plaqEdges (x, plane μ ν h) ∧
      (stepSite4 x ν, μ) ∈ plaqEdges (x, plane μ ν h) ∧ (x, ν) ∈ plaqEdges (x, plane μ ν h) := by
  obtain ⟨k, hk⟩ := exists_otherDir h
  obtain ⟨k', hk'⟩ := exists_otherDir h.symm
  have e1 : ∀ (hn : μ ≠ otherDir μ k), plane μ (otherDir μ k) hn = plane μ ν h := fun _ =>
    Subtype.ext (by change s(μ, otherDir μ k) = s(μ, ν); rw [hk])
  have e2 : ∀ (hn : ν ≠ otherDir ν k'), plane ν (otherDir ν k') hn = plane μ ν h := fun _ =>
    Subtype.ext (by change s(ν, otherDir ν k') = s(μ, ν); rw [hk']; exact Sym2.eq_swap)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (false, k), ?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (true, k'), ?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (true, k), ?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (false, k'), ?_⟩⟩
  · exact Prod.ext rfl (e1 (otherDir_ne μ k))
  · refine Prod.ext ?_ (e2 (otherDir_ne ν k'))
    change backSite4 (stepSite4 x μ) (otherDir ν k') = x
    rw [hk']; exact backSite4_stepSite4 x μ
  · refine Prod.ext ?_ (e1 (otherDir_ne μ k))
    change backSite4 (stepSite4 x ν) (otherDir μ k) = x
    rw [hk]; exact backSite4_stepSite4 x ν
  · exact Prod.ext rfl (e2 (otherDir_ne ν k'))

lemma sum_plaqEdges_ge (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {μ ν : Fin 4} (h : μ ≠ ν)
    {f : Link4 L T → ℝ} (hf : ∀ c, 0 ≤ f c) :
    f (x, μ) + f (stepSite4 x μ, ν) + f (stepSite4 x ν, μ) + f (x, ν) ≤
      ∑ c ∈ plaqEdges (x, plane μ ν h), f c := by
  have hmem := mem_plaqEdges (x := x) h
  have hsub : ({(x, μ), (stepSite4 x μ, ν), (stepSite4 x ν, μ), (x, ν)} : Finset (Link4 L T)) ⊆
      plaqEdges (x, plane μ ν h) := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    exacts [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hf c)
  have n1 : stepSite4 x μ ≠ x := stepSite4_ne_self hL hT x μ
  have n2 : stepSite4 x ν ≠ x := stepSite4_ne_self hL hT x ν
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [h]
  · simp [h.symm, n1]
  · simp [h, n2.symm]

lemma defect_coarse_le (hL : 2 ≤ L) (hT : 2 ≤ T) (U : Config4 (2 * L) (2 * T)) (V : Config4 L T)
    (P : Plaq4 L T) :
    1 - plaqTrace P V ≤ 12 * ∑ c ∈ plaqEdges P, (1 - SU2.normTrace ((V c)⁻¹ * coarseStraightMap4 U c)) +
      6 * ∑ i : Bool × Bool, (1 - plaqTrace (subPlaq (P, i)) U) := by
  obtain ⟨x, e⟩ := P
  have h := planeDirs_ne e
  have he := plane_planeDirs e
  set μ := (planeDirs e).1
  set ν := (planeDirs e).2
  let B := coarseStraightMap4 U
  have h1 := span_noisy_loop (V (x, μ)) (V (stepSite4 x μ, ν)) (V (stepSite4 x ν, μ)) (V (x, ν))
    (B (x, μ)) (B (stepSite4 x μ, ν)) (B (stepSite4 x ν, μ)) (B (x, ν))
  have h2 := coarse_loop_span U x μ ν
  have h3 := sq_eight_le (span ((V (x, μ))⁻¹ * B (x, μ))) (span ((V (stepSite4 x μ, ν))⁻¹ * B (stepSite4 x μ, ν)))
    (span ((V (stepSite4 x ν, μ))⁻¹ * B (stepSite4 x ν, μ))) (span ((V (x, ν))⁻¹ * B (x, ν)))
    (span (plaquetteHol4 U (liftCorner4 x) μ ν)) (span (plaquetteHol4 U (stepSite4 (liftCorner4 x) μ) μ ν))
    (span (plaquetteHol4 U (stepSite4 (liftCorner4 x) ν) μ ν))
    (span (plaquetteHol4 U (stepSite4 (stepSite4 (liftCorner4 x) μ) ν) μ ν))
  have h4 : 1 - plaqTrace (x, e) V = span (plaquetteHol4 V x μ ν) ^ 2 := by
    rw [span_sq, ← plaqTrace_plane x h V, he]
  have h5 : ∀ z : Site4 (2 * L) (2 * T), span (plaquetteHol4 U z μ ν) ^ 2 = 1 - plaqTrace (z, e) U := fun z => by
    rw [span_sq, ← plaqTrace_plane z h U, he]
  have h6 := pow_le_pow_left₀ (span_nonneg _) (h1.trans (add_le_add_right h2 _)) 2
  have h7 := sum_plaqEdges_ge hL hT x h (f := fun c => 1 - SU2.normTrace ((V c)⁻¹ * B c))
    fun c => one_sub_normTrace_nonneg _
  rw [he] at h7
  rw [h4]
  refine h6.trans (h3.trans ?_)
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [h5, span_sq]
  simp only [subPlaq, stepIf, Bool.false_eq_true, ↓reduceIte]
  linarith

end Geometry

section Blocked

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma continuous_straightKernel (lam : ℝ) : Continuous fun p : Config4 (2 * L) (2 * T) × Config4 L T =>
    softBlockKernel4 lam coarseStraightMap4 p.1 p.2 :=
  blockKernel_continuous su2Haar (su2VonMisesKernel_continuous lam)
    (coarseStraightMap4_continuous_and_gauge_covariant L T).1

lemma straightKernel_nonneg (lam : ℝ) (U : Config4 (2 * L) (2 * T)) (V : Config4 L T) :
    0 ≤ softBlockKernel4 lam coarseStraightMap4 U V :=
  (blockKernel_pos su2Haar (su2VonMisesKernel_continuous lam) (su2VonMisesKernel_pos lam) _ U V).le

def blockedField (lam : ℝ) (μ : Measure (Config4 (2 * L) (2 * T))) : Measure (Config4 L T) :=
  (configHaar4 L T).withDensity fun V =>
    ENNReal.ofReal (∫ U, softBlockKernel4 lam coarseStraightMap4 U V ∂μ)

lemma continuous_blockedDensity (lam : ℝ) (μ : Measure (Config4 (2 * L) (2 * T))) [IsProbabilityMeasure μ] :
    Continuous fun V : Config4 L T => ∫ U, softBlockKernel4 lam coarseStraightMap4 U V ∂μ := by
  have hc : Continuous fun p : Config4 L T × Config4 (2 * L) (2 * T) =>
      softBlockKernel4 lam coarseStraightMap4 p.2 p.1 :=
    Continuous.comp (g := fun p : Config4 (2 * L) (2 * T) × Config4 L T =>
      softBlockKernel4 lam coarseStraightMap4 p.1 p.2) (f := Prod.swap) (continuous_straightKernel lam) continuous_swap
  exact continuous_integral_right (F := fun (V : Config4 L T) (U : Config4 (2 * L) (2 * T)) =>
    softBlockKernel4 lam coarseStraightMap4 U V) hc

theorem integral_blockedField (lam : ℝ) (μ : Measure (Config4 (2 * L) (2 * T))) [IsProbabilityMeasure μ]
    {F : Config4 L T → ℝ} (hF : Continuous F) :
    ∫ V, F V ∂blockedField lam μ =
      ∫ U, ∫ V, softBlockKernel4 lam coarseStraightMap4 U V * F V ∂configHaar4 L T ∂μ := by
  unfold blockedField
  rw [integral_withDensity_eq_integral_toReal_smul (continuous_blockedDensity lam μ).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∀ V : Config4 L T, (ENNReal.ofReal (∫ U, softBlockKernel4 lam coarseStraightMap4 U V ∂μ)).toReal • F V =
      ∫ U, softBlockKernel4 lam coarseStraightMap4 U V * F V ∂μ := fun V => by
    rw [ENNReal.toReal_ofReal (integral_nonneg fun U => straightKernel_nonneg lam U V), smul_eq_mul,
      integral_mul_const]
  simp_rw [h1]
  have hc : Continuous (Function.uncurry fun (U : Config4 (2 * L) (2 * T)) (V : Config4 L T) =>
      softBlockKernel4 lam coarseStraightMap4 U V * F V) :=
    (continuous_straightKernel lam).mul (hF.comp continuous_snd)
  exact (integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)).symm

instance (lam : ℝ) (μ : Measure (Config4 (2 * L) (2 * T))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (blockedField lam μ) := by
  have h := integral_blockedField lam μ (F := fun _ => 1) continuous_const
  simp only [mul_one] at h
  have hk : ∀ U : Config4 (2 * L) (2 * T), ∫ V, softBlockKernel4 lam coarseStraightMap4 U V ∂configHaar4 L T = 1 :=
    fun U => blockKernel_integral_eq_one su2Haar (su2VonMisesKernel_continuous lam)
      (su2VonMisesKernel_pos lam) (su2VonMisesKernel_inv lam) _ U
  simp only [hk, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  refine ⟨?_⟩
  have h2 : (blockedField lam μ).real Set.univ = 1 := h
  rw [Measure.real, ENNReal.toReal_eq_one_iff] at h2
  exact h2

theorem blockedField_wilson (β lam : ℝ) :
    blockedField lam (wilsonMeasure4 (2 * L) (2 * T) β) = (configHaar4 L T).withDensity fun V =>
      ENNReal.ofReal (coarseWilsonDensity4 β lam coarseStraightMap4 V) := by
  unfold blockedField
  congr 1; funext V; congr 1
  rw [integral_wilsonMeasure4]
  unfold wilsonExpect4 coarseWilsonDensity4 condWilsonPartition4
  rw [div_eq_inv_mul]

def DefectMoments (μ : Measure (Config4 L T)) (b G : ℝ) : Prop :=
  ∀ A : Finset (Plaq4 L T), ∫ U, Real.exp (b * ∑ a ∈ A, (1 - plaqTrace a U)) ∂μ ≤ G ^ A.card

lemma su2VMNorm_eq_c0 (lam : ℝ) : su2VMNorm lam = c0 lam := rfl

lemma noise_integral (lam s : ℝ) (B : SU2) :
    ∫ v : SU2, Real.exp (s * (1 - SU2.normTrace (v⁻¹ * B))) *
        (su2VonMisesKernel lam (v⁻¹ * B) / singleLinkNorm su2Haar (su2VonMisesKernel lam)) ∂su2Haar =
      Real.exp s * c0 (lam - s) / c0 lam := by
  have h := integral_kernel_shift su2Haar (su2VonMisesKernel_inv (lam - s)) B
  change _ = c0 (lam - s) at h
  rw [← h, ← integral_const_mul, ← integral_div]
  congr 1; funext v
  change _ * (_ / c0 lam) = _
  rw [← mul_div_assoc]
  congr 1
  unfold su2VonMisesKernel
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma noise_pow_le {b lam : ℝ} (hb : 0 ≤ b) (hlam : 0 < lam) (h : 144 * b ≤ lam) {m : ℕ} (hm : m ≤ 6) :
    (Real.exp (12 * b * m) * c0 (lam - 12 * b * m) / c0 lam) ^ 4 ≤ 2 ^ m := by
  set s : ℝ := 12 * b * m
  have hm' : (m : ℝ) ≤ 6 := by exact_mod_cast hm
  have hs0 : 0 ≤ s := by positivity
  have hr : lam * (12 - m) / 12 ≤ lam - s := by
    simp only [s]
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) m)]
  have hr0 : 0 < lam * (12 - m) / 12 := by
    have : (0 : ℝ) < 12 - m := by linarith
    positivity
  have hpos : 0 < lam - s := lt_of_lt_of_le hr0 hr
  have h1 := c0_scaling hpos (by linarith : lam - s ≤ lam)
  have h2 : Real.exp s * c0 (lam - s) / c0 lam ≤ lam * √lam / ((lam - s) * √(lam - s)) := by
    rw [div_le_div_iff₀ (c0_pos _) (by positivity)]
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (lam - s))
    calc Real.exp s * c0 (lam - s) * ((lam - s) * √(lam - s)) * Real.exp (lam - s)
        = c0 (lam - s) * ((lam - s) * √(lam - s)) * (Real.exp s * Real.exp (lam - s)) := by ring
      _ = c0 (lam - s) * ((lam - s) * √(lam - s)) * Real.exp lam := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ c0 lam * (lam * √lam) * Real.exp (lam - s) := h1
      _ = _ := by ring
  have h3 := pow_le_pow_left₀ (div_nonneg (mul_nonneg (Real.exp_pos _).le (c0_pos _).le) (c0_pos _).le) h2 4
  refine h3.trans ?_
  have h4 : (lam * √lam / ((lam - s) * √(lam - s))) ^ 4 = (lam / (lam - s)) ^ 6 := by
    have e1 : √lam ^ 4 = lam ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hlam.le]
    have e2 : √(lam - s) ^ 4 = (lam - s) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hpos.le]
    rw [div_pow, mul_pow, mul_pow, e1, e2, div_pow]
    ring_nf
  rw [h4]
  have h5 : lam / (lam - s) ≤ 12 / (12 - m) := by
    have : (0 : ℝ) < 12 - m := by linarith
    rw [div_le_div_iff₀ hpos this]
    linarith
  refine (pow_le_pow_left₀ (by positivity) h5 6).trans ?_
  interval_cases m <;> norm_num

lemma card_linkPlaqs_le (A : Finset (Plaq4 L T)) (c : Link4 L T) :
    (A.filter fun P => c ∈ plaqEdges P).card ≤ 6 := by
  have h : A.filter (fun P => c ∈ plaqEdges P) ⊆ Finset.univ.image (coplaq c) := fun P hP => by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).2).2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp [Finset.card_univ]))

lemma sum_plaqEdges_swap (A : Finset (Plaq4 L T)) (f : Link4 L T → ℝ) :
    ∑ P ∈ A, ∑ c ∈ plaqEdges P, f c = ∑ c, ((A.filter fun P => c ∈ plaqEdges P).card : ℝ) * f c := by
  have h : ∀ P : Plaq4 L T, ∑ c ∈ plaqEdges P, f c = ∑ c, if c ∈ plaqEdges P then f c else 0 := fun P => by
    rw [← Finset.sum_filter]; congr 1; ext c; simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma sum_card_linkPlaqs_le (A : Finset (Plaq4 L T)) :
    ∑ c : Link4 L T, (A.filter fun P => c ∈ plaqEdges P).card ≤ 4 * A.card := by
  have h := sum_plaqEdges_swap A fun _ => 1
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  have h1 : ((∑ c : Link4 L T, (A.filter fun P => c ∈ plaqEdges P).card : ℕ) : ℝ) =
      ((∑ P ∈ A, (plaqEdges P).card : ℕ) : ℝ) := by push_cast; exact h.symm
  rw [Nat.cast_injective h1, mul_comm]
  exact Finset.sum_le_card_nsmul _ _ _ fun P _ => card_plaqEdges_le P

end Blocked

section OneStep

variable {L T : ℕ} [NeZero L] [NeZero T]

def subPlaqs (A : Finset (Plaq4 L T)) : Finset (Plaq4 (2 * L) (2 * T)) :=
  (A ×ˢ (Finset.univ : Finset (Bool × Bool))).image subPlaq

lemma card_subPlaqs (A : Finset (Plaq4 L T)) : (subPlaqs A).card = 4 * A.card := by
  unfold subPlaqs
  rw [Finset.card_image_of_injective _ subPlaq_injective, Finset.card_product, mul_comm]
  rfl

lemma sum_subPlaqs (A : Finset (Plaq4 L T)) (f : Plaq4 (2 * L) (2 * T) → ℝ) :
    ∑ p ∈ subPlaqs A, f p = ∑ P ∈ A, ∑ i : Bool × Bool, f (subPlaq (P, i)) := by
  unfold subPlaqs
  rw [Finset.sum_image fun _ _ _ _ h => subPlaq_injective h, Finset.sum_product]

lemma continuous_defectSum (b : ℝ) (A : Finset (Plaq4 L T)) :
    Continuous fun U : Config4 L T => Real.exp (b * ∑ a ∈ A, (1 - plaqTrace a U)) :=
  Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun a _ => continuous_const.sub (continuous_plaqTrace a)))

lemma block_integral_le (hL : 2 ≤ L) (hT : 2 ≤ T) {b lam : ℝ} (hb : 0 ≤ b) (hlam : 0 < lam)
    (h : 144 * b ≤ lam) (A : Finset (Plaq4 L T)) (U : Config4 (2 * L) (2 * T)) :
    ∫ V, softBlockKernel4 lam coarseStraightMap4 U V * Real.exp (b * ∑ P ∈ A, (1 - plaqTrace P V))
        ∂configHaar4 L T ≤
      2 ^ A.card * Real.exp (6 * b * ∑ p ∈ subPlaqs A, (1 - plaqTrace p U)) := by
  let m : Link4 L T → ℕ := fun c => (A.filter fun P => c ∈ plaqEdges P).card
  let g : Link4 L T → SU2 → ℝ := fun c v =>
    Real.exp (12 * b * m c * (1 - SU2.normTrace (v⁻¹ * coarseStraightMap4 U c))) *
      (su2VonMisesKernel lam (v⁻¹ * coarseStraightMap4 U c) / singleLinkNorm su2Haar (su2VonMisesKernel lam))
  have hsum : ∀ V : Config4 L T, b * ∑ P ∈ A, (1 - plaqTrace P V) ≤
      (∑ c, 12 * b * m c * (1 - SU2.normTrace ((V c)⁻¹ * coarseStraightMap4 U c))) +
        6 * b * ∑ p ∈ subPlaqs A, (1 - plaqTrace p U) := fun V => by
    have h1 := Finset.sum_le_sum fun P (_ : P ∈ A) => defect_coarse_le hL hT U V P
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_plaqEdges_swap, ← sum_subPlaqs A
      fun p => 1 - plaqTrace p U] at h1
    refine (mul_le_mul_of_nonneg_left h1 hb).trans (le_of_eq ?_)
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun c _ => by simp only [m]; ring
    · ring
  have hpt : ∀ V : Config4 L T,
      softBlockKernel4 lam coarseStraightMap4 U V * Real.exp (b * ∑ P ∈ A, (1 - plaqTrace P V)) ≤
        Real.exp (6 * b * ∑ p ∈ subPlaqs A, (1 - plaqTrace p U)) * ∏ c, g c (V c) := fun V => by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsum V)) (straightKernel_nonneg lam U V)).trans
      (le_of_eq ?_)
    rw [Real.exp_add, Real.exp_sum]
    simp only [g, Finset.prod_mul_distrib]
    change (∏ c, _) * _ = _
    ring
  have hc1 : Continuous fun V : Config4 L T =>
      softBlockKernel4 lam coarseStraightMap4 U V * Real.exp (b * ∑ P ∈ A, (1 - plaqTrace P V)) :=
    ((continuous_straightKernel lam).comp (continuous_const.prodMk continuous_id)).mul (continuous_defectSum b A)
  have hc2 : Continuous fun V : Config4 L T => ∏ c, g c (V c) :=
    continuous_finsetProd _ fun c _ => by
      have hv : Continuous fun V : Config4 L T => (V c)⁻¹ * coarseStraightMap4 U c :=
        (continuous_apply c).inv.mul continuous_const
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
        (SU2.continuous_normTrace.comp hv)))).mul (((su2VonMisesKernel_continuous lam).comp hv).div_const _)
  have : IsProbabilityMeasure (configHaar4 L T) := by unfold configHaar4; infer_instance
  refine (integral_mono (integrable_of_continuous hc1) ((integrable_of_continuous hc2).const_mul _) hpt).trans ?_
  rw [integral_const_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hprod : ∫ V, ∏ c, g c (V c) ∂configHaar4 L T =
      ∏ c, (Real.exp (12 * b * m c) * c0 (lam - 12 * b * m c) / c0 lam) := by
    refine (integral_piHaar_prod g).trans (Finset.prod_congr rfl fun c _ => ?_)
    exact noise_integral lam (12 * b * m c) (coarseStraightMap4 U c)
  rw [hprod]
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [← Finset.prod_pow, ← pow_mul]
  refine (prod_le_prod_real Finset.univ _ (fun c => (2 : ℝ) ^ m c) (fun c _ => pow_nonneg (div_nonneg
    (mul_nonneg (Real.exp_pos _).le (c0_pos _).le) (c0_pos _).le) _)
    fun c _ => noise_pow_le hb hlam h (card_linkPlaqs_le A c)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum, mul_comm]
  exact pow_le_pow_right₀ (by norm_num) (sum_card_linkPlaqs_le A)

theorem blocked_defectMoments (hL : 2 ≤ L) (hT : 2 ≤ T) {μ : Measure (Config4 (2 * L) (2 * T))}
    [IsProbabilityMeasure μ] {b lam G : ℝ} (hb : 0 ≤ b) (hlam : 0 < lam) (h : 144 * b ≤ lam)
    (hμ : DefectMoments μ (6 * b) G) : DefectMoments (blockedField lam μ) b (2 * G ^ 4) := by
  intro A
  rw [integral_blockedField lam μ (continuous_defectSum b A)]
  have hc : Continuous fun U => ∫ V, softBlockKernel4 lam coarseStraightMap4 U V *
      Real.exp (b * ∑ P ∈ A, (1 - plaqTrace P V)) ∂configHaar4 L T :=
    continuous_integral_right ((continuous_straightKernel lam).mul ((continuous_defectSum b A).comp continuous_snd))
  refine (integral_mono (integrable_of_continuous hc) ((integrable_of_continuous
    (continuous_defectSum (6 * b) (subPlaqs A))).const_mul (2 ^ A.card))
    fun U => block_integral_le hL hT hb hlam h A U).trans ?_
  rw [integral_const_mul, mul_pow, ← pow_mul]
  refine mul_le_mul_of_nonneg_left ((hμ (subPlaqs A)).trans_eq ?_) (by positivity)
  rw [card_subPlaqs]

theorem rare_of_defectMoments {μ : Measure (Config4 L T)} [IsProbabilityMeasure μ] {b G : ℝ} (hb : 0 ≤ b)
    (h : DefectMoments μ b G) (η : ℝ) (A : Finset (Plaq4 L T)) :
    μ.real (⋂ a ∈ A, roughSet η a) ≤ (G * Real.exp (-(b * η))) ^ A.card := by
  have hset : MeasurableSet (⋂ a ∈ A, roughSet (L := L) (T := T) η a) :=
    Finset.measurableSet_biInter A fun a _ => measurableSet_roughSet η a
  have hpt : ∀ U, (⋂ a ∈ A, roughSet η a).indicator (fun _ => (1 : ℝ)) U ≤
      Real.exp (-(b * η)) ^ A.card * Real.exp (b * ∑ a ∈ A, (1 - plaqTrace a U)) := fun U => by
    by_cases hU : U ∈ ⋂ a ∈ A, roughSet η a
    · rw [Set.indicator_of_mem hU, ← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have h1 : (A.card : ℝ) * η ≤ ∑ a ∈ A, (1 - plaqTrace a U) := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun a ha => Set.mem_iInter₂.mp hU a ha
      nlinarith [mul_le_mul_of_nonneg_left h1 hb]
    · rw [Set.indicator_of_notMem hU]; positivity
  have h2 := integral_mono (μ := μ) ((integrable_const (1 : ℝ)).indicator hset)
    ((integrable_of_continuous (continuous_defectSum b A)).const_mul _) hpt
  rw [integral_indicator hset, integral_const_mul] at h2
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left (h A) (by positivity)).trans_eq ?_)
  rw [mul_pow, mul_comm]

end OneStep

end YMMassGap.ScaleAnomaly
