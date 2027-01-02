module

public import Conway99.BentReturns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

theorem mixed_barrier (a b y : ℚ) :
    716 < mixedBound a b y 0 5200 38400 16632 := by
  unfold mixedBound
  have t : (0 : ℚ) < 4842134934664744/61588504310593753 := by norm_num
  linear_combination
    12458395/8 * sq_nonneg (y + 3332024/12458395 * (y * a) + 4457296/12458395 * (y * b) - 67452/2491679) +
    33354080973568/12458395 * sq_nonneg ((y * a) + 301230335303/521157515212 * (y * b) - 4603722585/1042315030424) +
    985416068969500048/130289378803 * sq_nonneg ((y * b) - 94497375427455/123177008621187506) +
    t

theorem bent_barrier (b g d p : ℚ) :
    46 * (4840 - 11 * b + g + 22 * d + 49/3 * p)^2 * 8 <
      bentBound b g d p 0 20800 703656 := by
  unfold bentBound stepBound crossBound
  have t : (0 : ℚ) < 4865360110673749074086400/3833539831392733 := by norm_num
  linear_combination
    155056 * sq_nonneg (b - 143/1762 * g + 4266/9691 * d + 560/2643 * p - 534620/9691) +
    13428828/881 * sq_nonneg (g - 2948/17577 * d - 11692/53289 * p + 134793560/373023) +
    112015348960/193347 * sq_nonneg (d + 618361821/3500479655 * p - 29620016136/700095931) +
    184009911906851184/668591614105 * sq_nonneg (p - 80426651791997040/3833539831392733) +
    t

theorem joint_barrier :
    ∃ M K D B U W : ℚ, 0 ≤ M ∧ M ≤ 5544 ∧ 0 ≤ K ∧ K ≤ 33264 + M ∧
      K + 2 * M ≤ 49896 ∧ 16632 ≤ D ∧ B = 4 * M ∧ 3 * B ≤ 66528 ∧
      0 ≤ W ∧ 0 ≤ U ∧ U ≤ 693000 + 5/6 * B ∧ U ≤ 515592 + B/4 + W ∧
      46 * 6095^2 * 8 ≤ 98260492176/5 - 431259/2 * B ∧
      23 * 4944^2 * 8 ≤ 3901468032 + 7680 * W ∧
      (∀ a b y : ℚ, 716 < mixedBound a b y 0 M K D) ∧
      ∀ b g d p : ℚ, 46 * (4840 - 11 * b + g + 22 * d + 49/3 * p)^2 * 8 <
        bentBound b g d p 0 B U := by
  refine ⟨5200,38400,16632,20800,703656,205920,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,mixed_barrier,bent_barrier⟩ <;> norm_num

end Conway99.Correspondence
