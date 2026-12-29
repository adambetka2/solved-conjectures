module

public import Fusion.Geometry.Readout

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

theorem Window.vertices_subset {w : Window} (hw : w.possible) :
    w.vertices ⊆ Icc w.left w.right := by
  rintro x (rfl | rfl | hx)
  · exact ⟨le_rfl,hw⟩
  · exact ⟨le_max_left _ _,max_le hw (min_le_left _ _)⟩
  · rw [mem_singleton_iff.mp hx]
    exact ⟨hw,le_rfl⟩

namespace Section

variable {i j : ℕ} {S : Section} {X : Bank i} {Y : Bank j}
  {m k A A' Z Z' z δ : ℝ}

theorem dominant_vertex (S : Section) (X : Bank i) (m k : ℝ) (w : Window)
    (hu : δ ∈ Icc w.left w.right) :
    ∃ t ∈ w.vertices, S.contrast X m k δ ≤ S.contrast X m k t := by
  let c := max w.left (min w.right 0)
  have hc : c ∈ w.vertices := Or.inr (Or.inl rfl)
  have hl : w.left ∈ w.vertices := Or.inl rfl
  have hr : w.right ∈ w.vertices := Or.inr (Or.inr rfl)
  rcases le_total 0 δ with hp | hp
  · rcases le_total |m-k| (m+k) with hs | hs
    · refine ⟨_,hr,?_⟩
      unfold contrast
      rw [abs_of_nonneg hp,abs_of_nonneg (hp.trans hu.2)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu.2)]
    · have h₀ : 0 ≤ c := le_max_of_le_right (le_min (hp.trans hu.2) le_rfl)
      have hd : c ≤ δ := max_le hu.1 (min_le_of_right_le hp)
      refine ⟨_,hc,?_⟩
      unfold contrast
      rw [abs_of_nonneg hp,abs_of_nonneg h₀]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hd)]
  · rcases le_total (m+k+|m-k|) 0 with hs | hs
    · refine ⟨_,hl,?_⟩
      unfold contrast
      rw [abs_of_nonpos hp,abs_of_nonpos (hu.1.trans hp)]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hu.1)]
    · have h₀ : c ≤ 0 := max_le (hu.1.trans hp) (min_le_right _ _)
      have hd : δ ≤ c := le_max_of_le_right (le_min hu.2 hp)
      refine ⟨_,hc,?_⟩
      unfold contrast
      rw [abs_of_nonpos hp,abs_of_nonpos h₀]
      nlinarith only [mul_nonneg hs (sub_nonneg.mpr hd)]

theorem contrast_bound (hA : A - A' ≤ (X.interval .normal S.F m k).right)
    (hZ : |Z| ≤ S.T) (hZ' : |Z'| ≤ S.T) :
    S.demand m A Z - S.demand k A' Z' ≤ S.contrast X m k (Z-Z') := by
  have hz : |Z + Z'| ≤ 2 * S.T - |Z - Z'| := by
    rw [abs_le] at hZ hZ' ⊢
    rcases le_total 0 (Z-Z') with h | h
    · rw [abs_of_nonneg h]
      constructor <;> linarith
    · rw [abs_of_nonpos h]
      constructor <;> linarith
  have hmk : (m-k) * (Z+Z') ≤ |m-k| * (2*S.T - |Z-Z'|) :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left hz (abs_nonneg _)))
  unfold demand contrast
  linarith

theorem paired_bound (hp : S.paired X Y m k z) :
    S.feasible X Y m k ∧ ∃ δ ∈ (Y.interval .tangent S.T m k).vertices,
      z ≤ S.contrast X m k δ := by
  obtain ⟨v,A,Z,A',Z',⟨⟨_,ha,hz⟩,hx,hy⟩,⟨⟨_,ha',hz'⟩,hx',hy'⟩,hle⟩ := hp
  obtain ⟨hxo,hxw⟩ := (X.calibrated_difference .normal ha ha').mp ⟨_,hx,hx'⟩
  obtain ⟨hyo,hyw⟩ := (Y.calibrated_difference .tangent hz hz').mp ⟨_,hy,hy'⟩
  obtain ⟨δ,hd,hv⟩ := S.dominant_vertex X m k _ hyw
  exact ⟨⟨hxo,hyo,hxw.1.trans hxw.2,hyw.1.trans hyw.2⟩,δ,hd,
    hle.trans ((contrast_bound hxw.2 hz hz').trans hv)⟩

theorem tilt_offsets (S : Section) (m k : ℝ) (hd : |δ| ≤ 2 * S.T) :
    ∃ Z Z', |Z| ≤ S.T ∧ |Z'| ≤ S.T ∧ Z - Z' = δ ∧
      m * Z - k * Z' = S.T * |m - k| + ((m + k) * δ - |m - k| * |δ|) / 2 := by
  let c := if 0 ≤ m - k then 2 * S.T - |δ| else -(2 * S.T - |δ|)
  have hh : |c| ≤ 2 * S.T - |δ| := by
    have := sub_nonneg.mpr hd
    unfold c
    split
    · exact (abs_of_nonneg this).le
    · rw [abs_neg,abs_of_nonneg this]
  have hc : (m - k) * c = |m - k| * (2 * S.T - |δ|) := by
    unfold c
    split
    · rename_i h
      rw [abs_of_nonneg h]
    · rename_i h
      rw [abs_of_neg (not_le.mp h),neg_mul,mul_neg]
  refine ⟨(c+δ)/2,(c-δ)/2,?_,?_,by ring,by linarith⟩
  · rw [abs_le] at hh ⊢
    constructor <;> linarith [le_abs_self δ,neg_le_abs δ]
  · rw [abs_le] at hh ⊢
    constructor <;> linarith [le_abs_self δ,neg_le_abs δ]

theorem realize_contrast (hm : |m| ≤ S.M) (hk : |k| ≤ S.M)
    (hf : S.feasible X Y m k) (hδ : δ ∈ (Y.interval .tangent S.T m k).vertices) :
    S.paired X Y m k (S.contrast X m k δ) := by
  obtain ⟨hx,hy,hx',hy'⟩ := hf
  let a := (X.interval .normal S.F m k).right
  have ha : a ∈ Icc (X.interval .normal S.F m k).left (X.interval .normal S.F m k).right :=
    ⟨hx',le_rfl⟩
  have haz : |a| ≤ 2 * S.F := X.interval_range .normal ha
  have hap : |a / 2| ≤ S.F := by
    rw [abs_le] at haz ⊢
    constructor <;> linarith
  have ham : |-(a/2)| ≤ S.F := by simpa using hap
  have hz := Window.vertices_subset hy' hδ
  obtain ⟨Z,Z',hp,hn,hz',he⟩ := S.tilt_offsets m k (Y.interval_range .tangent hz)
  obtain ⟨v,hv,hv'⟩ := (X.calibrated_difference (m := m) (k := k) .normal hap ham).mpr
    ⟨hx, by rw [show a/2 - -(a/2) = a by ring]; exact ha⟩
  obtain ⟨w,hw,hw'⟩ := (Y.calibrated_difference (m := m) (k := k) .tangent hp hn).mpr
    ⟨hy, by rw [hz']; exact hz⟩
  refine ⟨(v,w), a/2,Z,-(a/2),Z',⟨⟨hm,hap,hp⟩,hv,hw⟩,⟨⟨hk,ham,hn⟩,hv',hw'⟩,?_⟩
  unfold contrast demand a
  linarith

end Section

theorem magnetic_conflict : ConflictTarget := by
  intro i j S X Y m k z hm hk
  refine ⟨Section.paired_bound, ?_⟩
  rintro ⟨hf,δ,hd,hz⟩
  obtain ⟨v,A,Z,A',Z',hs,hs',hb⟩ := Section.realize_contrast hm hk hf hd
  exact ⟨v,A,Z,A',Z',hs,hs',hz.trans hb⟩

end Fusion.Geometry
