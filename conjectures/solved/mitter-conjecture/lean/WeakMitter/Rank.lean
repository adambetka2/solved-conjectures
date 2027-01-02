module

public import WeakMitter.Coordinates
public import WeakMitter.LinearRadical

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


theorem quad_laplacian (s : Block n) (x : Point n) :
    laplacian (quad s) x = s.card := by
  have he (i : Fin n) : partialDeriv i (partialDeriv i (quad s)) x =
      if i ∈ s then 1 else 0 := by
    rw [show partialDeriv i (quad s) = fun y => part s y i from funext (deriv_quad s i)]
    by_cases h : i ∈ s
    · simp only [part_mem s h, partialDeriv_coord, h, ↓reduceIte]
    · simp only [part_notMem s h, partialDeriv_const, h, ↓reduceIte]
  simp [laplacian, he]

theorem Axes.radial_laplacian (U : Axes n) (s : Block n) (v x : Point n) :
    laplacian (U.radial s v) x = s.card := by
  have h := U.change_laplacian v (U.radial_smooth s v) (U.back v x)
  rw [U.change_radial, U.change_back, quad_laplacian] at h
  exact h.symm

theorem laplacian_add {g k : Field n} (hg : Smooth g) (hk : Smooth k) (x : Point n) :
    laplacian (g + k) x = laplacian g x + laplacian k x := by
  simp only [laplacian, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show partialDeriv i (g + k) = partialDeriv i g + partialDeriv i k
    from funext (partialDeriv_add i hg hk)]
  exact partialDeriv_add i (contDiff_partialDeriv i hg) (contDiff_partialDeriv i hk) x

theorem Axes.radial_idempotent (U : Axes n) (d b : Point n) (c : ℝ)
    (hg : pairing (U.diag d b c) (U.diag d b c) = (2 : ℝ) • U.diag d b c) :
    U.diag d b c = U.radial (Finset.univ.filter fun i => d i = 1) b := by
  rw [U.pair_diag] at hg
  have hzero (i : Fin n) (hi : d i ≠ 1) (x : Point n) : U.slope d b i x = 0 := by
    have H := congrArg (fun g : Field n => dirDeriv (U.axis i) g x) hg
    change dirDeriv _ (U.modes d b (fun _ => 1)) x =
      dirDeriv _ (fun y => 2 * U.diag d b c y) x at H
    rw [U.dir_modes, dirDeriv_smul _ _ (U.diag_smooth d b c), U.dir_diag] at H
    have he : (d i - 1) * U.slope d b i x = 0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hi)
  funext x
  have H := congrFun hg x
  rw [Pi.smul_apply, smul_eq_mul] at H
  have he : U.modes d b (fun _ => 1) x =
      ∑ i ∈ Finset.univ.filter (fun i => d i = 1), (U.view x i + b i)^2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : d i = 1
    · simp [slope, hi]
    · simp [hi, hzero i hi]
  unfold radial
  rw [← he, H]
  ring

namespace Model

variable (S : Model n m) {s : Block n}

def MaxProjection (s : Block n) : Prop :=
  ∀ (U : Axes n) (u : Block n) (v : Point n), S.Contains (U.radial u v) → u.card ≤ s.card

theorem rank_bound (hS : S.finite) (hmax : S.MaxProjection s)
    {g : Field n} (hg : S.Contains g) (hp : pairing g g = (2 : ℝ) • g) (x : Point n) :
    laplacian g x ≤ s.card := by
  obtain ⟨U, d, b, c, rfl⟩ := S.diagonalize hS hg
  rw [U.radial_idempotent d b c hp] at hg ⊢
  rw [U.radial_laplacian]
  exact_mod_cast hmax _ _ _ hg

theorem transform_affine (U : Axes n) (v : Point n) (ho : ∀ j, IsAffine (S.h j)) :
    ∀ j, IsAffine ((S.transform U v).h j) := by
  intro j
  obtain ⟨a, b, he⟩ := ho j
  refine ⟨U.view a, b - dot Finset.univ (U.view a) v, fun x => ?_⟩
  change S.h j (U.push (x - v)) = _
  rw [he, ← U.view_dot a, U.view_push]
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, dot]
  ring

theorem maximum_projection (hS : S.finite) (ho : ∀ j, IsAffine (S.h j))
    (hs : s.Nonempty) (hg : S.Contains (quad s)) :
    ∃ (T : Model n m) (u : Block n), T.finite ∧ (∀ j, IsAffine (T.h j)) ∧
        T.MaxProjection u ∧ Nonempty (Dilation T u) := by
  classical
  let I := Finset.univ.filter (fun u : Block n =>
    u.Nonempty ∧ ∃ T : Model n m, T.finite ∧ (∀ j, IsAffine (T.h j)) ∧ T.Contains (quad u))
  have hi : s ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, S, hS, ho, hg⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image I Finset.card ⟨_, hi⟩
  obtain ⟨_, hn, T, ht, ht', hq⟩ := Finset.mem_filter.mp hu
  refine ⟨T, u, ht, ht', ?_, T.has_dilation ht hn hq⟩
  intro U r v hr
  rcases r.eq_empty_or_nonempty with h | h
  · simp [h]
  exact hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, T.transform U v,
    T.transform_finite U v ht, T.transform_affine U v ht', T.transform_radial U v hr⟩)

def Independent (s : Block n) (g : Field n) : Prop :=
  S.Contains g ∧ ∀ i ∈ s, partialDeriv i g = 0

theorem independent_closed (s : Block n) : Closed (S.Independent s) where
  add := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨S.closed.add ha hb, ?_⟩
    intro i hi
    funext x
    rw [partialDeriv_add _ ha.choose hb.choose, ha' i hi, hb' i hi]
    exact zero_add 0
  smul := by
    rintro t a ⟨ha, ha'⟩
    refine ⟨S.closed.smul _ ha, ?_⟩
    intro i hi
    funext x
    rw [partialDeriv_smul i t ha.choose, ha' i hi, Pi.zero_apply, mul_zero]
  pair := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨S.closed.pair ha hb, ?_⟩
    intro i hi
    funext x
    change partialDeriv i (fun y => ∑ j, partialDeriv j a y * partialDeriv j b y) x = 0
    rw [partialDeriv_sum Finset.univ i (fun j y => partialDeriv j a y * partialDeriv j b y)
      (fun j _ => (contDiff_partialDeriv j ha.choose).mul (contDiff_partialDeriv j hb.choose))]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [partialDeriv_mul _ (contDiff_partialDeriv j ha.choose)
        (contDiff_partialDeriv j hb.choose),
      partialDeriv_comm i j ha.choose, partialDeriv_comm i j hb.choose,
      ha' i hi, hb' i hi]
    simp [partialDeriv]

theorem independent_affine (hS : S.finite) (hmax : S.MaxProjection s)
    (hq : S.Contains (quad s)) {g : Field n} (hg : S.Independent s g) : IsAffine g := by
  by_contra hn
  obtain ⟨U, u, v, hu, hr, h₀⟩ :=
    S.radial_of_nonaffine hS (S.independent_closed s) hg.1 hg hn
  let k := U.radial u v
  have hk : Smooth k := U.radial_smooth u v
  have hp : pairing (quad s + k) (quad s + k) = (2 : ℝ) • (quad s + k) := by
    rw [smul_add, ← quad_pair s, ← show pairing k k = (2 : ℝ) • k from U.radial_pair u v]
    funext x
    simp only [Pi.add_apply, pairing, ← Finset.sum_add_distrib,
      partialDeriv_add _ (quad_smooth s) hk, deriv_quad]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s
    · rw [show partialDeriv i k = 0 from h₀ i hi, Pi.zero_apply]
      ring
    · rw [part_notMem s hi]
      ring
  have H := S.rank_bound hS hmax (S.closed.add hq hr) hp 0
  rw [laplacian_add (quad_smooth s) hk, quad_laplacian, U.radial_laplacian] at H
  have hh : (0 : ℝ) < u.card := by exact_mod_cast hu.card_pos
  linarith

end Model

end WeakMitter
