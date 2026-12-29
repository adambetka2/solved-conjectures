module

public import Fusion.Geometry.ReadbackWidth

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Mount

open Set Real Transport Island

variable {A : Mount} {j J K r a b x y z u v t h s : ℝ}

theorem clip_mem (hab : a ≤ b) (x : ℝ) : clip a b x ∈ Icc a b :=
  ⟨le_min hab (le_max_left _ _),min_le_left _ _⟩

theorem clip_low (hab : a ≤ b) (hx : x ≤ a) : clip a b x = a := by
  rw [clip,max_eq_left hx,min_eq_right hab]

theorem clip_high (hx : b ≤ x) : clip a b x = b :=
  min_eq_left (hx.trans (le_max_right _ _))

theorem clip_inside (hx : x ∈ Icc a b) : clip a b x = x := by
  rw [clip,max_eq_right hx.1,min_eq_right hx.2]

theorem closest (hu : u ∈ Icc a b) (x : ℝ) :
    |clip a b (-x)+x| ≤ |u+x| := by
  rcases le_total (-x) a with h|h
  · rw [clip_low (hu.1.trans hu.2) h,abs_of_nonneg (by linarith : 0 ≤ a+x)]
    exact (add_le_add_left hu.1 _).trans (le_abs_self _)
  rcases le_total b (-x) with h'|h'
  · rw [clip_high h',abs_of_nonpos (by linarith : b+x ≤ 0)]
    exact (neg_le_neg (add_le_add_left hu.2 _)).trans (neg_le_abs _)
  rw [clip_inside ⟨h,h'⟩,neg_add_cancel,abs_zero]
  exact abs_nonneg _

theorem max_motion (A : Mount) (r J : ℝ) :
    IsGreatest (A.brightest r J '' A.raw) (A.upper r J) := by
  have hc : Continuous (A.brightest r J) := by unfold brightest mark arc clip; fun_prop
  obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_isMaxOn (show A.raw.Nonempty from
    ⟨0,A.center_mem⟩) hc.continuousOn
  have hh : IsGreatest (A.brightest r J '' A.raw) (A.brightest r J x) :=
    ⟨mem_image_of_mem _ hx,by
      rintro _ ⟨y,hy,rfl⟩
      exact isMaxOn_iff.mp he y hy⟩
  rwa [upper,hh.csSup_eq]

theorem no_brighter (hu : u ∈ settings J r) (hx : x ∈ A.raw) :
    A.mark u x ≤ A.upper r J := by
  refine le_trans ?_ ((A.max_motion r J).2 (mem_image_of_mem _ hx))
  have hh := pow_le_pow_left₀ (abs_nonneg _) (closest hu (A.n*x)) 2
  rw [sq_abs,sq_abs] at hh
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right hh (by norm_num))

theorem high_exists (A : Mount) (hr : 0 ≤ r) (J : ℝ) :
    ∃ x ∈ A.raw, ∃ u ∈ settings J r, A.mark u x = A.upper r J := by
  obtain ⟨x,hx,he⟩ := (A.max_motion r J).1
  exact ⟨x,hx,_,clip_mem (by linarith only [hr]) _,he⟩

def darkest (A : Mount) (r J x : ℝ) := A.arc x-(|J+A.n*x|+r)^2/4

theorem no_darker (A : Mount) (hu : u ∈ settings J r) (x : ℝ) :
    A.darkest r J x ≤ A.mark u x := by
  have hh : |u+A.n*x| ≤ |J+A.n*x|+r := by
    rw [show u+A.n*x=J+A.n*x+(u-J) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_le.mpr
      ⟨by linarith only [hu.1],by linarith only [hu.2]⟩))
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at he
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right he (by norm_num))

theorem dark_exists (A : Mount) (hr : 0 ≤ r) (J x : ℝ) :
    ∃ u ∈ settings J r, A.mark u x = A.darkest r J x := by
  rcases le_total 0 (J+A.n*x) with h|h
  · refine ⟨_,last_setting hr J,?_⟩
    rw [darkest,abs_of_nonneg h,mark]
    ring
  refine ⟨_,first_setting hr J,?_⟩
  rw [darkest,abs_of_nonpos h,mark]
  ring

theorem dark_corners (A : Mount) (r J : ℝ) :
    A.lower r J = min (A.darkest r J (-A.W)) (A.darkest r J A.W) := by
  rw [lower,darkest,darkest,L,mul_neg,sub_eq_add_neg J]

theorem floor_mem (hu : u ∈ settings J r) (hx : x ∈ A.raw) :
    A.lower r J ≤ A.mark u x := by
  rw [dark_corners]
  exact (min_le_min (A.no_darker hu _) (A.no_darker hu _)).trans (corners hx u)

theorem low_exists (A : Mount) (hr : 0 ≤ r) (J : ℝ) :
    ∃ x ∈ A.raw, ∃ u ∈ settings J r, A.mark u x = A.lower r J := by
  rw [dark_corners]
  rcases min_choice (A.darkest r J (-A.W)) (A.darkest r J A.W) with h|h
  · rw [h]
    exact ⟨_,A.start_mem,A.dark_exists hr J _⟩
  rw [h]
  exact ⟨_,A.end_mem,A.dark_exists hr J _⟩

theorem width_witness (hu : u ∈ settings J r) (hx : x ∈ A.raw)
    (hv : v ∈ settings J r) (hy : y ∈ A.raw) :
    A.mark u x-A.mark v y ≤ A.fixedWidth r J :=
  sub_le_sub (no_brighter hu hx) (floor_mem hv hy)

theorem shared (A : Mount) (hr : 0 ≤ r) (J h : ℝ) :
    A.fixedCover r J h ↔ A.fixedWidth r J ≤ 2*h := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨x,hx,u,hu,he⟩ := A.high_exists hr J
    obtain ⟨y,hy,v,hv,hg⟩ := A.low_exists hr J
    unfold fixedWidth
    linarith only [he,hg,(abs_le.mp (ht u hu x hx)).2,(abs_le.mp (ht v hv y hy)).1]
  intro hw
  refine ⟨A.upper r J-h,fun u hu x hx => abs_le.mpr ⟨?_,?_⟩⟩
  · unfold fixedWidth at hw
    linarith only [hw,floor_mem hu hx]
  linarith only [no_brighter hu hx]

theorem shared_ge (A : Mount) (hr : 0 ≤ r) (J : ℝ) :
    A.readWidth r J ≤ A.fixedWidth r J := by
  let h := A.fixedWidth r J/2
  obtain ⟨t,ht⟩ := (A.shared hr J h).mpr (by unfold h; linarith)
  have he := (A.reading hr J h).mp (fun j hj => ⟨t,ht j hj⟩)
  unfold h at he
  linarith

end Fusion.Geometry.Mount
