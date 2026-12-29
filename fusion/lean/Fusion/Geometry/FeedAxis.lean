module

public import Fusion.Geometry.Alignment

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Mount

open Set Real Transport Island

variable {A : Mount} {j J K r a b x y z u v t h s : ℝ}

theorem width_pos (A : Mount) : 0 < A.W := add_pos_of_nonneg_of_pos A.c.thickness A.c.width

theorem pitch_pos (A : Mount) : 0 < A.n := add_pos one_pos A.slope

theorem span_pos (A : Mount) : 0 < A.L := mul_pos A.pitch_pos A.width_pos

theorem start_mem (A : Mount) : -A.W ∈ A.raw := left_mem_Icc.mpr (neg_le_self A.width_pos.le)

theorem end_mem (A : Mount) : A.W ∈ A.raw := right_mem_Icc.mpr (neg_le_self A.width_pos.le)

theorem center_mem (A : Mount) : 0 ∈ A.raw := ⟨neg_nonpos.mpr A.width_pos.le,A.width_pos.le⟩

theorem scale_mem (hx : x ∈ A.raw) : -A.L ≤ A.n*x ∧ A.n*x ≤ A.L := by
  unfold L
  rw [← mul_neg]
  exact ⟨mul_le_mul_of_nonneg_left hx.1 A.pitch_pos.le,mul_le_mul_of_nonneg_left hx.2 A.pitch_pos.le⟩

theorem has_orientation (A : Mount) : ∃ s : ℝ, |s| = 1 ∧ s*(A.c.d+A.c.c) = A.P := by
  rcases le_total 0 (A.c.d+A.c.c) with h|h
  · exact ⟨1,abs_one,by rw [P,abs_of_nonneg h,one_mul]⟩
  exact ⟨-1,by norm_num,by rw [P,abs_of_nonpos h,neg_one_mul]⟩

theorem diagonal_form {c : Cell} (hm : c.m = A.c.m) (hs : |s| = 1)
    (hp : s*(c.d+c.c) = A.P) (x : ℝ) :
    sampleLabel c A.k (c.d+s*x) = A.mark (s*(c.d-c.c)) x := by
  rw [sample_product,Cell.sourceY,hm,mark,arc,← hp,n]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl|rfl
  · rw [show c.d+1*x+(c.c-A.c.m*(c.d+1*x-c.d)) =
        1*(c.d+c.c)+(1-A.c.m)*x by ring]
    ring
  rw [show A.k*(c.d+ -1*x+(c.c-A.c.m*(c.d+ -1*x-c.d))) =
      -(A.k*(-1*(c.d+c.c)+(1-A.c.m)*x)) by ring,sin_neg]
  ring

theorem physical_match (A : Mount) : A.matched := by
  intro D S a z u v s c h₁ h₂ hs hp
  obtain ⟨_,_,_,_,hb,hw,hd,hc,hm⟩ := h₁
  obtain ⟨_,_,_,_,hb',hw',hd',hc',hm'⟩ := h₂
  have hh : c.m = A.c.m := hm'.trans hm.symm
  have hu : c.d+c.c = A.c.d+A.c.c := by rw [hd',hc',hd,hc]; ring
  have hv : c.d-c.c = A.c.d-A.c.c-2*(v-u) := by rw [hd',hc',hd,hc]; ring
  have he : s*(c.d+c.c) = A.P := by
    rw [hu,← abs_of_nonneg hp,abs_mul,hs,one_mul,P]
  refine ⟨by rw [W,hw',hb',hw,hb],hh,?_⟩
  intro x
  rw [diagonal_form hh hs he,hv]

def rate (A : Mount) (j x : ℝ) :=
  (1-A.c.m)*sin (2*A.k*(A.P+(1-A.c.m)*x))/(4*A.k)-A.n*(j+A.n*x)/2

theorem oriented_rate (hs : |s| = 1) (hp : s*(A.c.d+A.c.c) = A.P) (x : ℝ) :
    s*deriv (sampleLabel A.c A.k) (A.c.d+s*x) = A.rate (s*(A.c.d-A.c.c)) x := by
  rw [(sample_first _ A.bend _).deriv,Cell.sourceY,rate,← hp,n]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl|rfl
  · rw [show A.c.d+1*x+(A.c.c-A.c.m*(A.c.d+1*x-A.c.d)) =
        1*(A.c.d+A.c.c)+(1-A.c.m)*x by ring]
    ring
  rw [show 2*A.k*(A.c.d+ -1*x+(A.c.c-A.c.m*(A.c.d+ -1*x-A.c.d))) =
      -(2*A.k*(-1*(A.c.d+A.c.c)+(1-A.c.m)*x)) by ring,sin_neg]
  ring

theorem curve (A : Mount) (j x y : ℝ) :
    A.rate j x*(y-x)-(y-x)^2 ≤ A.mark j y-A.mark j x ∧
    A.mark j y-A.mark j x ≤ A.rate j x*(y-x)-A.c.m*(y-x)^2 := by
  obtain ⟨s,hs,hp⟩ := A.has_orientation
  have ht := label_quadratic A.bend A.slope A.tilt (A.c.d+s*x) (A.c.d+s*y)
  have he : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  rw [diagonal_form (A := A) rfl hs hp,diagonal_form (A := A) rfl hs hp,
    add_sub_add_left_eq_sub,← mul_sub,mul_pow,he,one_mul,← mul_assoc,
    mul_comm _ s,oriented_rate hs hp] at ht
  simp only [mark,rate] at ht ⊢
  constructor <;> linarith only [ht.1,ht.2]

theorem cap (A : Mount) (j x y : ℝ) :
    A.mark j y-A.mark j x ≤ A.rate j x*(y-x) := by
  linarith only [(A.curve j x y).2,mul_nonneg A.slope.le (sq_nonneg (y-x))]

theorem corners (hx : x ∈ A.raw) (j : ℝ) :
    min (A.mark j (-A.W)) (A.mark j A.W) ≤ A.mark j x := by
  rcases le_total 0 (A.rate j x) with h|h
  · exact (min_le_left _ _).trans (sub_nonpos.mp ((A.cap j x (-A.W)).trans
      (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr hx.1))))
  exact (min_le_right _ _).trans (sub_nonpos.mp ((A.cap j x A.W).trans
    (mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hx.2))))

end Fusion.Geometry.Mount
