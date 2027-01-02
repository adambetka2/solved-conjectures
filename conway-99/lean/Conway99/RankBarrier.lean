module

public import Conway99.EdgeCeiling

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Conway99.Correspondence

def rankScore (P D J C L f g l p u z : ℚ) : ℚ :=
  2*z*(20790*f + 2079*g + 44*l + 54*p + u*(3976 - 4/99*P)) -
    ((D+199584)*f^2 + (49896+2*J)*f*g + (27027+3*P)*g^2 +
    (1056+2*(-8008/5-P/315))*f*l + 792*g*l + 44*l^2 +
    2*p*(f*(945/2+3/308*P+648)+297*g) + 54*p^2 + 2*u*f*C + u^2*L)

def ringScore (P M f g l p u z : ℚ) : ℚ :=
  rankScore P (228690+3*P) (-12474) (31584-116/99*P+101/594*M)
    (46984-76/297*P-4/81*M) f g l p u z

def coreScore (P f g l p z : ℚ) : ℚ :=
  rankScore P (222453+3*P) (-12474) 0 0 f g l p 0 z

private theorem lowLeft (f g l p u z : ℚ) :
    ringScore 0 0 f g l p u z ≤ 1364*z^2 := by
  rw [← sub_nonneg]
  have e : 1364*z^2 - ringScore 0 0 f g l p u z =
      (44) * ((-122/5)*f + (9)*g + (1)*l + (-1)*z)^2 +
      (54) * ((83/4)*f + (11/2)*g + (1)*p + (-1)*z)^2 +
      (43659/2) * ((461/630)*f + (1)*g + (-4/63)*z)^2 +
      (46984) * ((564/839)*f + (1)*u + (-71/839)*z)^2 +
      (29021635407/83900) * ((1)*f + (-477002770/9673878469)*z)^2 +
      (5070226333/9673878469) * ((1)*z)^2 := by
    unfold ringScore rankScore
    ring
  rw [e]
  positivity

private theorem highLeft (f g l p u z : ℚ) :
    ringScore 0 6237 f g l p u z ≤ 1364*z^2 := by
  rw [← sub_nonneg]
  have e : 1364*z^2 - ringScore 0 6237 f g l p u z =
      (44) * ((-122/5)*f + (9)*g + (1)*l + (-1)*z)^2 +
      (54) * ((83/4)*f + (11/2)*g + (1)*p + (-1)*z)^2 +
      (43659/2) * ((461/630)*f + (1)*g + (-4/63)*z)^2 +
      (46676) * ((9327/13336)*f + (1)*u + (-142/1667)*z)^2 +
      (229584609309/666800) * ((1)*f + (-342455240/6957109373)*z)^2 +
      (35208143190/6957109373) * ((1)*z)^2 := by
    unfold ringScore rankScore
    ring
  rw [e]
  positivity

private theorem coreLeft (f g l p z : ℚ) :
    coreScore 0 f g l p z ≤ 1265*z^2 := by
  rw [← sub_nonneg]
  have e : 1265*z^2 - coreScore 0 f g l p z =
      (44) * ((-122/5)*f + (9)*g + (1)*l + (-1)*z)^2 +
      (54) * ((83/4)*f + (11/2)*g + (1)*p + (-1)*z)^2 +
      (43659/2) * ((461/630)*f + (1)*g + (-4/63)*z)^2 +
      (36090213/100) * ((1)*f + (-657630/12030071)*z)^2 +
      (6130102/12030071) * ((1)*z)^2 := by
    unfold coreScore rankScore
    ring
  rw [e]
  positivity

private theorem lowRight (f g l p u z : ℚ) :
    ringScore 849 0 f g l p u z ≤ 1364*z^2 := by
  rw [← sub_nonneg]
  have e : 1364*z^2 - ringScore 849 0 f g l p u z =
      (44) * ((-113011/4620)*f + (9)*g + (1)*l + (-1)*z)^2 +
      (54) * ((38629/1848)*f + (11/2)*g + (1)*p + (-1)*z)^2 +
      (48753/2) * ((212699/325020)*f + (1)*g + (-308/5417)*z)^2 +
      (4629908/99) * ((757083/1157477)*f + (1)*u + (-97557/1157477)*z)^2 +
      (3350076880943804753957/9559322665061400) * ((1)*f + (-164920450405366251750/3350076880943804753957)*z)^2 +
      (417174810378590132871875/73701691380763704587054) * ((1)*z)^2 := by
    unfold ringScore rankScore
    ring
  rw [e]
  positivity

private theorem highRight (f g l p u z : ℚ) :
    ringScore 849 6237 f g l p u z ≤ 1364*z^2 := by
  rw [← sub_nonneg]
  have e : 1364*z^2 - ringScore 849 6237 f g l p u z =
      (44) * ((-113011/4620)*f + (9)*g + (1)*l + (-1)*z)^2 +
      (54) * ((38629/1848)*f + (11/2)*g + (1)*p + (-1)*z)^2 +
      (48753/2) * ((212699/325020)*f + (1)*g + (-308/5417)*z)^2 +
      (4599416/99) * ((6266643/9198832)*f + (1)*u + (-97557/1149854)*z)^2 +
      (6626524983599622667303/18992732302605600) * ((1)*f + (-325635093240297918000/6626524983599622667303)*z)^2 +
      (745851550298094547304408/72891774819595849340333) * ((1)*z)^2 := by
    unfold ringScore rankScore
    ring
  rw [e]
  positivity

private theorem coreRight (f g l p z : ℚ) :
    coreScore 849 f g l p z ≤ 1265*z^2 := by
  rw [← sub_nonneg]
  have e : 1265*z^2 - coreScore 849 f g l p z =
      (44) * ((-113011/4620)*f + (9)*g + (1)*l + (-1)*z)^2 +
      (54) * ((38629/1848)*f + (11/2)*g + (1)*p + (-1)*z)^2 +
      (48753/2) * ((212699/325020)*f + (1)*g + (-308/5417)*z)^2 +
      (3008022134223241/8258758200) * ((1)*f + (-163775322214350/3008022134223241)*z)^2 +
      (51134074778356471/6016044268446482) * ((1)*z)^2 := by
    unfold coreScore rankScore
    ring
  rw [e]
  positivity

variable {P M D J C L f g l p u z : ℚ}

theorem ring_limit (a : 0 ≤ P) (b : P ≤ 849) (c : 0 ≤ M) (d : M ≤ 6237)
    (e : 228690+3*P ≤ D) (j : -12474 ≤ J)
    (h : C = 31584-116/99*P+101/594*M) (i : L = 46984-76/297*P-4/81*M)
    (x : 0 ≤ f) (y : 0 ≤ g) :
    rankScore P D J C L f g l p u z ≤ 1364*z^2 := by
  have left := mul_le_mul_of_nonneg_left (lowLeft f g l p u z) (sub_nonneg.mpr d)
  have right := mul_le_mul_of_nonneg_left (highLeft f g l p u z) c
  have low := mul_le_mul_of_nonneg_left (lowRight f g l p u z) (sub_nonneg.mpr d)
  have high := mul_le_mul_of_nonneg_left (highRight f g l p u z) c
  have w := mul_le_mul_of_nonneg_left (add_le_add left right) (sub_nonneg.mpr b)
  have v := mul_le_mul_of_nonneg_left (add_le_add low high) a
  subst C L
  unfold ringScore rankScore at w v
  unfold rankScore
  linarith only [w,v,mul_le_mul_of_nonneg_right e (sq_nonneg f),
    mul_le_mul_of_nonneg_right j (mul_nonneg x y)]

theorem ring_threshold :
    1363*10000^2 < ringScore 0 0 493 274 19564 (-1739) 515 10000 := by
  norm_num [ringScore,rankScore]

theorem core_limit (a : 0 ≤ P) (b : P ≤ 849)
    (e : 222453+3*P ≤ D) (j : -12474 ≤ J)
    (c : 0 ≤ C) (r : (3976-4/99*P)^2 ≤ 364*L)
    (x : 0 ≤ f) (y : 0 ≤ g) (t : 0 ≤ u) :
    rankScore P D J C L f g l p u z ≤ 1629*z^2 := by
  have w := mul_le_mul_of_nonneg_left (coreLeft f g l p z) (sub_nonneg.mpr b)
  have v := mul_le_mul_of_nonneg_left (coreRight f g l p z) a
  unfold coreScore rankScore at w v
  unfold rankScore
  linarith only [w,v,mul_le_mul_of_nonneg_right e (sq_nonneg f),
    mul_le_mul_of_nonneg_right j (mul_nonneg x y),mul_nonneg (mul_nonneg t x) c,
    mul_le_mul_of_nonneg_right r (sq_nonneg u),sq_nonneg (364*z-u*(3976-4/99*P))]

end Conway99.Correspondence

#print axioms Conway99.Correspondence.ring_limit
#print axioms Conway99.Correspondence.ring_threshold
#print axioms Conway99.Correspondence.core_limit
