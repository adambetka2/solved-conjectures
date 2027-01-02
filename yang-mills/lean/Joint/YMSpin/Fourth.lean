import Remainder

noncomputable section
set_option autoImplicit false
namespace YM.Fourth

def pairs (n z : ℝ) (k : ℕ) :=
  n/(z-16)^k + 4*(n*(n-1)/2-6*n)/(z-12)^k +
    24*n*((1/4)/(z-9)^k + (3/4)/(z-13)^k)

def vacuum2 (n : ℝ) := -n/6
def vacuum4 (n : ℝ) := pairs n 0 1/36+n^2/216
def sym2 (n : ℝ) := (n^2/6+pairs n 6 1)/n
def norm2 (n : ℝ) := (n^2/36+pairs n 6 2)/n

theorem pair_energy (n : ℝ) (hp : n ≠ 0) :
    vacuum4 n = 11*n/7488 ∧ sym2 n-vacuum2 n = -71/210 ∧
    norm2 n = n/12+14191/44100 := by
  unfold sym2 vacuum4 vacuum2 norm2 pairs
  norm_num
  constructor
  · ring
  constructor <;> field_simp <;> ring

def c (h k : ℝ) := (-1+h/21-8*k/21)^2/(6-(18+h-4*k))
def t0 := c 0 0
def t1 := (3*c 1 0+c 1 1)/4
def t2 := (9*c 2 0+6*c 2 1+c 2 2)/16
def t3 := (6*c 3 0+9*c 3 1+c 3 3)/16
def book := ((10/7:ℝ)^2/(-9)+(6/7)^2/(-15))/2
def cube := (2/3:ℝ)*(6*c 2 2/16+4*c 3 3/16)
def repeated (n : ℝ) :=
  let a := (1/10:ℝ)+2/7
  let d := (8/21:ℝ)
  (-1/2400)+(n-13)*(13/30)^2/(-16) +
    12*((a^2/3+2*a*d/4+d^2*3/16)/(-12)+(2*a^2/3)/(-18))
def distinct (n : ℝ) :=
  ((n-1)*(n-2)/6-(6*n-124)-46-8/3-4)*t0+
    (6*n-124)*t1+46*t2+8/3*t3+4*book

theorem counts {n h0 h1 h2 h3 h4 : ℝ}
    (corners : h3 = 8/3) (books : h4 = 4)
    (wedges : h2+3*(h3+h4) = 12*11/2)
    (links : h1+2*h2+3*(h3+h4) = 6*(n-2))
    (all : h0+h1+h2+h3+h4 = (n-1)*(n-2)/6) :
    h2 = 46 ∧ h1 = 6*n-124 ∧ h0*t0+h1*t1+h2*t2+h3*t3+h4*book = distinct n := by
  have two : h2 = 46 := by linarith
  have one : h1 = 6*n-124 := by linarith
  have zero : h0 = (n-1)*(n-2)/6-(6*n-124)-46-8/3-4 := by linarith
  exact ⟨two,one,by rw [zero,one,two,corners,books]; rfl⟩

theorem local_costs :
    t0 = -1/12 ∧ t1 = -5248/51597 ∧ t2 = -22933/185220 ∧
    t3 = -208/1155 ∧ book = -304/2205 ∧ cube = -73/216 := by
  norm_num [t0,t1,t2,t3,book,cube,c]

def sym4 (n : ℝ) := repeated n + distinct n + cube - sym2 n * norm2 n
def m4 := (-12097402853/31783752000 : ℝ)

theorem cancellation (n : ℝ) (hp : n ≠ 0) :
    sym4 n - vacuum4 n = m4 := by
  obtain ⟨hv,hs,hn⟩ := pair_energy n hp
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := local_costs
  unfold sym4 distinct
  rw [hv,sub_eq_iff_eq_add.mp hs,hn,ha,hb,hc,hd,he,hf]
  unfold repeated vacuum2 m4
  ring

theorem lift {n b u v rem : ℝ} (hp : n ≠ 0)
    (h : |u-v-6-(sym2 n-vacuum2 n)*b^2-(sym4 n-vacuum4 n)*b^4| ≤ rem) :
    |u-v-(6-71/210*b^2+m4*b^4)| ≤ rem := by
  rw [(pair_energy n hp).2.1,cancellation n hp] at h
  convert h using 2
  ring

end YM.Fourth

#print axioms YM.Fourth.pair_energy
#print axioms YM.Fourth.counts
#print axioms YM.Fourth.local_costs
#print axioms YM.Fourth.cancellation
#print axioms YM.Fourth.lift
