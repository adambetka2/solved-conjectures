import Sixth

noncomputable section
set_option autoImplicit false
namespace YM.Stencil
open Fourth

def noneCost : ℝ := -1/108
def pairCost : ℝ := -11/882
def isolateCost : ℝ := -10/1053
def mixedCost : ℝ := -2/189
def tailCost : ℝ := -71/5488
def centerCost : ℝ := -152/9261
def endEnd : ℝ := -1009/82320
def endCenter : ℝ := -44/3087

def baseDiag (n : ℝ) :=
  -1/2400-(n-13)*89/14400-12*4943/529200 +
  (n-1)*(n-2)/2*noneCost + 12*(n-2)*(pairCost-noneCost) +
  (6*n-12)*(isolateCost-noneCost)

def extraDiag :=
  46*(centerCost-2*pairCost+noneCost)+
  92*(tailCost-pairCost-isolateCost+noneCost)+
  8*(-1486/72765-2*pairCost-isolateCost+2*noneCost)+
  12*(-314/19845-2*pairCost-isolateCost+2*noneCost)

def baseOff (n d : ℝ) :=
  -(1-d)/180-d*23/2646+(n-2)*noneCost+
  d*(n-2)*(pairCost-noneCost)+(24-2*d)*(mixedCost-noneCost)

def wedge := endCenter-pairCost-mixedCost+noneCost
def arms := endEnd-2*mixedCost+noneCost
def tri (z : ℝ) := z-pairCost-2*mixedCost+2*noneCost
def nearExtra (c : ℝ) :=
  2*(11-(2+c))*wedge + 2*tri (-299/19845)+c*tri (-131/6615)

def opposite : ℝ := -4/108-2/216
def crossed : ℝ := -2/108-2/288-2/384

def counter (n i d s : ℝ) :=
  let a := n/36+1/100+9/49-1/18
  let c := (3/196:ℝ)
  let b := -n/6-11/210
  let e := (-1/42:ℝ)
  (a*b+11*n/7488)*i+(c*b+a*e)*d+c*e*s+(b+12*e)/18

def center : ℝ := -653690573/31783752000
def two : ℝ := 1/82320
def flat : ℝ := 2039/793800
def bent : ℝ := -1552961/44452800

theorem diagonal (n : ℝ) :
    baseDiag n+extraDiag-counter n 1 0 12 = center+12*two := by
  unfold baseDiag extraDiag noneCost pairCost isolateCost tailCost centerCost counter center two
  ring

theorem far (n s : ℝ) :
    baseOff n 0+s*arms-counter n 0 0 s = s*two := by
  unfold baseOff arms endEnd pairCost noneCost mixedCost counter two
  ring

theorem neighbors (n : ℝ) :
    baseOff n 1+nearExtra 0-counter n 0 1 2 = flat+2*two ∧
    baseOff n 1+nearExtra 2+crossed-counter n 0 1 4 = bent+4*two := by
  unfold baseOff nearExtra tri wedge endCenter pairCost noneCost mixedCost counter
    flat two bent crossed
  constructor <;> ring

theorem scalar :
    center+144*two+4*flat+8*bent+2*opposite = m4 ∧ opposite = -5/108 := by
  norm_num [center,two,flat,bent,opposite,m4]

theorem norm :
    |center+12*two|+4*|flat+2*two|+8*|bent+4*two|+
      2*|opposite+4*two|+(144-12-8-32-8)*|two| ≤ 41/100 := by
  norm_num [center,two,flat,bent,opposite]

def diffusion4 : ℝ := 2441857/66679200

theorem curvature :
    -(1/42:ℝ)*(-4/3) = 2/63 ∧
    two*(2*12)*(-4/3)+flat*(-2/3)+bent*(-2/3)+opposite*(-1/3) = diffusion4 := by
  norm_num [diffusion4,two,flat,bent,opposite]

end YM.Stencil

#print axioms YM.Stencil.diagonal
#print axioms YM.Stencil.far
#print axioms YM.Stencil.neighbors
#print axioms YM.Stencil.scalar
#print axioms YM.Stencil.norm
#print axioms YM.Stencil.curvature
