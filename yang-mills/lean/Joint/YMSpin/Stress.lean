import Local

noncomputable section
set_option autoImplicit false
namespace YM.Stress

def w (i j k : ℝ) := (j+k)/2-i

theorem leading :
    w 1 (-1) (-1) = -2 ∧ w (-1) 1 (-1) = 1 ∧
    w (4/3) (-2/3) (-2/3) = -2 ∧ w (-2/3) (4/3) (-2/3) = 1 := by
  norm_num [w]

theorem electric (r s e E : ℝ) (h : E ≠ 0) :
    (6*(r+s)+(E-12)*e)/(3*E)-(r+s)/6 =
        (12-E)*(r+s-2*e)/(6*E) := by
  field_simp
  ring

def u (E : ℝ) := (12-E)/(36*E)
def v (E : ℝ) := (12-E)/(6*E*(E-6))

theorem common_link :
    u 9/4+3*u 13/4 = 1/1404 ∧ v 9/4+3*v 13/4 = 8/2457 ∧
    (1/1404:ℝ)-8/2457 = -25/9828 := by
  norm_num [u,v]

theorem sum_links (r neighbors shared : ℝ) (hs : shared = 12*r) :
    (12*r-neighbors)/1404+8/2457*(12*r+neighbors-2*shared) =
    -25/9828*(12*r-neighbors) := by
  rw [hs]
  ring

theorem eigenvector (x y z : ℝ) :
    (-(y+z)-(x+y)/2-(x+z)/2+4/3*(x+y+z))/12 = (x-(x+y+z)/3)/24 := by
  ring

def amplitude (x y z : ℝ) := (x-(x+y+z)/3)/24-(y+z)/8

theorem cancellation (x y z : ℝ) :
    -2*amplitude x y z + amplitude y x z + amplitude z x y = (y+z-2*x)/6 := by
  unfold amplitude
  ring

theorem trace_ratio (a h : ℝ) (hn : a-h/3 ≠ 0) :
    (-2*a-h/3)/(a-h/3)+2 = -h/(a-h/3) := by
  apply (mul_left_inj' hn).mp
  rw [add_mul,div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn]
  ring

theorem trace_correction :
    -(4*(-25/9828:ℝ))/(1/6) = 50/819 := by norm_num

def poly (r x : ℝ) := x^2+3*r*x+15*r^2/4
def total (r : ℝ) := 2+3*r+15*r^2/4
def tail (r x : ℝ) := x^2+(2+3*r)*x+total r

theorem longitudinal (r x : ℝ) :
    1/2*x^2+2*r*x*(3/4)+r^2*(15/8) = poly r x/2 := by
  unfold poly
  ring

theorem positive (r x : ℝ) : 0 ≤ poly r x ∧ 0 < total r := by
  unfold poly total
  constructor
  · linarith only [sq_nonneg (2*x+3*r),sq_nonneg r]
  · linarith only [sq_nonneg (5*r+2)]

theorem density_decreases {r : ℝ} (hr : r ≤ -1) (x : ℝ) :
    2*x+3*r < poly r x := by
  unfold poly
  nlinarith [sq_nonneg (x+3*r/2-1),sq_nonneg (r+1)]

theorem integrated (r x : ℝ) :
    tail r x - (2*x+(2+3*r)) = poly r x ∧ tail r 0 = total r := by
  unfold tail total poly
  constructor <;> ring

theorem shear (x : ℝ) :
    total (-2) = 11 ∧ poly (-2) x = x^2-6*x+15 ∧ tail (-2) x = x^2-4*x+11 := by
  unfold tail total poly
  norm_num
  constructor <;> ring

theorem nongaus (r : ℝ) :
    ¬ (tail r 1/total r = 1 ∧ tail r 2/total r = 1) := by
  have ht := (positive r 0).2
  rw [div_eq_iff ht.ne',div_eq_iff ht.ne']
  unfold tail
  rintro ⟨h1,h2⟩
  linarith

theorem characteristic (y : ℝ) :
    (2-4*y+y^2)-6*(1-y)+15 = y^2+2*y+11 := by ring

theorem speed :
    2*(6:ℝ)*(2/63) = 8/21 := by norm_num

theorem calibration {a d K m : ℝ} (hd : 0 < d) (ha : 0 < a)
    (h : K = a*d) (unit : 2*m*d = 1) : a/(2*K) = m := by
  rw [h,div_eq_iff (by positivity)]
  linarith only [congrArg (fun x => a*x) unit]

end YM.Stress

#print axioms YM.Stress.leading
#print axioms YM.Stress.electric
#print axioms YM.Stress.common_link
#print axioms YM.Stress.sum_links
#print axioms YM.Stress.eigenvector
#print axioms YM.Stress.cancellation
#print axioms YM.Stress.trace_ratio
#print axioms YM.Stress.trace_correction
#print axioms YM.Stress.longitudinal
#print axioms YM.Stress.positive
#print axioms YM.Stress.density_decreases
#print axioms YM.Stress.integrated
#print axioms YM.Stress.shear
#print axioms YM.Stress.nongaus
#print axioms YM.Stress.characteristic
#print axioms YM.Stress.speed
#print axioms YM.Stress.calibration
