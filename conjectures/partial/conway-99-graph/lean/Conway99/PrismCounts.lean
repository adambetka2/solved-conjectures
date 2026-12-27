module

public import Conway99.CountExtension

@[expose] public section
set_option autoImplicit false

namespace Conway99

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem countEq0 (hG : IsConway99 G) :
    cnt G 1 [0] =
      99 * cnt G 0 [] := by
  have h := ext_zero hG 0 [] 99
      [(0, [0], [0], [0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq1 (hG : IsConway99 G) :
    cnt G 2 [0, 0] + (cnt G 2 [0, 1]) =
      98 * cnt G 1 [0] := by
  have h := ext_zero hG 1 [0] 98
      [(0, [0, 0], [1, 0], [1, 0]),
      (1, [0, 1], [1, 0], [1, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq2 (hG : IsConway99 G) :
    cnt G 2 [0, 1] =
      14 * cnt G 1 [0] := by
  have h := ext_one hG 1 [0] 0 14
      [(1, [0, 1], [1, 0], [1, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq3 (hG : IsConway99 G) :
    cnt G 3 [0, 0, 2] + (cnt G 3 [0, 0, 3]) =
      14 * cnt G 2 [0, 0] := by
  have h := ext_one hG 2 [0, 0] 0 14
      [(1, [0, 0, 2], [1, 2, 0], [2, 0, 1]),
      (3, [0, 0, 3], [1, 0, 2], [1, 0, 2])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq4 (hG : IsConway99 G) :
    cnt G 3 [0, 0, 3] =
      2 * cnt G 2 [0, 0] := by
  have h := ext_two hG 2 [0, 0] 0 1 2
      [(3, [0, 0, 3], [1, 0, 2], [1, 0, 2])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq5 (hG : IsConway99 G) :
    cnt G 4 [0, 0, 1, 6] + (cnt G 4 [0, 0, 2, 7]) =
      2 * cnt G 3 [0, 0, 2] := by
  have h := ext_two hG 3 [0, 0, 2] 0 1 2
      [(3, [0, 0, 1, 6], [2, 0, 1, 3], [1, 2, 0, 3]),
      (7, [0, 0, 2, 7], [0, 2, 1, 3], [0, 2, 1, 3])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq6 (hG : IsConway99 G) :
    cnt G 4 [0, 1, 1, 6] =
      1 * cnt G 3 [0, 0, 3] := by
  have h := ext_two hG 3 [0, 0, 3] 0 1 1
      [(3, [0, 1, 1, 6], [1, 3, 2, 0], [3, 0, 2, 1])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq7 (hG : IsConway99 G) :
    cnt G 4 [0, 0, 2, 7] =
      1 * cnt G 3 [0, 0, 3] := by
  have h := ext_two hG 3 [0, 0, 3] 0 2 1
      [(5, [0, 0, 2, 7], [1, 3, 0, 2], [2, 0, 3, 1])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq8 (hG : IsConway99 G) :
    cnt G 4 [0, 0, 0, 7] + (cnt G 4 [0, 0, 2, 7] + (cnt G 4 [0, 0, 2, 7])) =
      12 * cnt G 3 [0, 0, 3] := by
  have h := ext_one hG 3 [0, 0, 3] 2 12
      [(4, [0, 0, 0, 7], [3, 1, 0, 2], [2, 1, 3, 0]),
      (5, [0, 0, 2, 7], [1, 3, 0, 2], [2, 0, 3, 1]),
      (6, [0, 0, 2, 7], [0, 3, 1, 2], [0, 2, 3, 1])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq9 (hG : IsConway99 G) :
    cnt G 5 [0, 1, 1, 2, 12] + (cnt G 5 [0, 0, 2, 3, 13] + (cnt G 5 [0, 0, 2, 3, 13])) =
      2 * cnt G 4 [0, 0, 1, 6] := by
  have h := ext_two hG 4 [0, 0, 1, 6] 0 1 2
      [(3, [0, 1, 1, 2, 12], [3, 1, 2, 4, 0], [4, 1, 2, 0, 3]),
      (7, [0, 0, 2, 3, 13], [0, 3, 1, 2, 4], [0, 2, 3, 1, 4]),
      (11, [0, 0, 2, 3, 13], [1, 2, 0, 3, 4], [2, 0, 1, 3, 4])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq10 (hG : IsConway99 G) :
    cnt G 5 [0, 0, 0, 4, 15] =
      1 * cnt G 4 [0, 0, 0, 7] := by
  have h := ext_two hG 4 [0, 0, 0, 7] 0 3 1
      [(9, [0, 0, 0, 4, 15], [2, 1, 4, 0, 3], [3, 1, 0, 4, 2])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq11 (hG : IsConway99 G) :
    cnt G 5 [0, 0, 0, 0, 15] + (cnt G 5 [0, 0, 0, 4, 15] + (cnt G 5 [0, 0, 0, 4, 15] + (cnt G 5 [0, 0, 0, 4, 15]))) =
      11 * cnt G 4 [0, 0, 0, 7] := by
  have h := ext_one hG 4 [0, 0, 0, 7] 3 11
      [(8, [0, 0, 0, 0, 15], [4, 2, 1, 0, 3], [3, 2, 1, 4, 0]),
      (9, [0, 0, 0, 4, 15], [2, 1, 4, 0, 3], [3, 1, 0, 4, 2]),
      (10, [0, 0, 0, 4, 15], [2, 0, 4, 1, 3], [1, 3, 0, 4, 2]),
      (12, [0, 0, 0, 4, 15], [1, 0, 4, 2, 3], [1, 0, 3, 4, 2])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq12 (hG : IsConway99 G) :
    cnt G 5 [0, 0, 2, 3, 13] =
      1 * cnt G 4 [0, 1, 1, 6] := by
  have h := ext_two hG 4 [0, 1, 1, 6] 0 1 1
      [(3, [0, 0, 2, 3, 13], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq13 (hG : IsConway99 G) :
    cnt G 5 [0, 1, 0, 4, 15] =
      1 * cnt G 4 [0, 0, 2, 7] := by
  have h := ext_two hG 4 [0, 0, 2, 7] 0 3 1
      [(9, [0, 1, 0, 4, 15], [2, 1, 4, 0, 3], [3, 1, 0, 4, 2])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq14 (hG : IsConway99 G) :
    cnt G 6 [0, 0, 0, 4, 4, 27] =
      1 * cnt G 5 [0, 0, 0, 0, 15] := by
  have h := ext_two hG 5 [0, 0, 0, 0, 15] 0 1 1
      [(3, [0, 0, 0, 4, 4, 27], [3, 2, 5, 1, 0, 4], [4, 3, 1, 0, 5, 2])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq15 (hG : IsConway99 G) :
    cnt G 6 [0, 0, 0, 6, 3, 21] + (cnt G 6 [0, 0, 0, 5, 14, 7]) =
      1 * cnt G 5 [0, 1, 1, 2, 12] := by
  have h := ext_two hG 5 [0, 1, 1, 2, 12] 0 2 1
      [(5, [0, 0, 0, 6, 3, 21], [5, 4, 1, 3, 2, 0], [5, 2, 4, 3, 1, 0]),
      (13, [0, 0, 0, 5, 14, 7], [4, 1, 5, 2, 0, 3], [4, 1, 3, 5, 0, 2])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq16 (hG : IsConway99 G) :
    cnt G 6 [0, 0, 0, 4, 7, 11] + (cnt G 6 [0, 0, 0, 5, 14, 7] + (cnt G 6 [0, 0, 0, 5, 14, 7])) =
      1 * cnt G 5 [0, 1, 1, 2, 12] := by
  have h := ext_two hG 5 [0, 1, 1, 2, 12] 2 3 1
      [(12, [0, 0, 0, 4, 7, 11], [5, 4, 1, 0, 3, 2], [3, 2, 5, 4, 1, 0]),
      (13, [0, 0, 0, 5, 14, 7], [4, 1, 5, 2, 0, 3], [4, 1, 3, 5, 0, 2]),
      (14, [0, 0, 0, 5, 14, 7], [4, 0, 5, 3, 1, 2], [1, 4, 5, 3, 0, 2])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq17 (hG : IsConway99 G) :
    cnt G 6 [0, 0, 2, 0, 10, 29] =
      1 * cnt G 5 [0, 0, 0, 4, 15] := by
  have h := ext_two hG 5 [0, 0, 0, 4, 15] 0 2 1
      [(5, [0, 0, 2, 0, 10, 29], [1, 5, 0, 3, 2, 4], [2, 0, 4, 3, 5, 1])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq18 (hG : IsConway99 G) :
    cnt G 6 [0, 0, 2, 0, 8, 31] =
      1 * cnt G 5 [0, 0, 0, 4, 15] := by
  have h := ext_two hG 5 [0, 0, 0, 4, 15] 0 4 1
      [(17, [0, 0, 2, 0, 8, 31], [1, 3, 2, 5, 0, 4], [4, 0, 2, 1, 5, 3])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq19 (hG : IsConway99 G) :
    cnt G 6 [0, 0, 0, 3, 5, 30] =
      1 * cnt G 5 [0, 1, 0, 4, 15] := by
  have h := ext_two hG 5 [0, 1, 0, 4, 15] 0 2 1
      [(5, [0, 0, 0, 3, 5, 30], [5, 3, 1, 2, 0, 4], [4, 2, 3, 1, 5, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq20 (hG : IsConway99 G) :
    cnt G 6 [0, 0, 0, 5, 14, 7] + (cnt G 6 [0, 1, 3, 1, 10, 28]) =
      1 * cnt G 5 [0, 0, 2, 3, 13] := by
  have h := ext_two hG 5 [0, 0, 2, 3, 13] 0 1 1
      [(3, [0, 0, 0, 5, 14, 7], [5, 2, 3, 0, 4, 1], [3, 5, 1, 2, 4, 0]),
      (7, [0, 1, 3, 1, 10, 28], [0, 3, 4, 5, 1, 2], [0, 4, 5, 1, 2, 3])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq21 (hG : IsConway99 G) :
    cnt G 6 [0, 0, 1, 5, 6, 26] + (cnt G 6 [0, 1, 3, 1, 10, 28]) =
      1 * cnt G 5 [0, 0, 2, 3, 13] := by
  have h := ext_two hG 5 [0, 0, 2, 3, 13] 1 2 1
      [(6, [0, 0, 1, 5, 6, 26], [0, 5, 4, 3, 2, 1], [0, 5, 4, 3, 2, 1]),
      (7, [0, 1, 3, 1, 10, 28], [0, 3, 4, 5, 1, 2], [0, 4, 5, 1, 2, 3])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq22 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 1, 1, 2, 2, 60] + (cnt G 7 [0, 0, 0, 0, 3, 28, 15]) =
      1 * cnt G 6 [0, 0, 0, 4, 4, 27] := by
  have h := ext_two hG 6 [0, 0, 0, 4, 4, 27] 0 1 1
      [(3, [0, 0, 1, 1, 2, 2, 60], [2, 6, 4, 3, 1, 0, 5], [5, 4, 0, 3, 2, 6, 1]),
      (7, [0, 0, 0, 0, 3, 28, 15], [4, 3, 1, 0, 2, 6, 5], [3, 2, 4, 1, 0, 6, 5])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq23 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 2, 0, 9, 26, 13] + (cnt G 7 [0, 0, 0, 4, 14, 7, 11] + (cnt G 7 [0, 0, 2, 2, 12, 7, 25])) =
      1 * cnt G 6 [0, 0, 0, 6, 3, 21] := by
  have h := ext_two hG 6 [0, 0, 0, 6, 3, 21] 0 1 1
      [(3, [0, 0, 2, 0, 9, 26, 13], [6, 2, 3, 4, 0, 5, 1], [4, 6, 1, 2, 3, 5, 0]),
      (7, [0, 0, 0, 4, 14, 7, 11], [3, 6, 5, 4, 0, 2, 1], [4, 6, 5, 0, 3, 2, 1]),
      (11, [0, 0, 2, 2, 12, 7, 25], [2, 1, 6, 4, 0, 3, 5], [4, 1, 0, 5, 3, 6, 2])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq24 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 0, 0, 3, 28, 15] + (cnt G 7 [0, 0, 1, 6, 4, 24, 51] + (cnt G 7 [0, 0, 1, 6, 4, 24, 51])) =
      1 * cnt G 6 [0, 0, 0, 4, 7, 11] := by
  have h := ext_two hG 6 [0, 0, 0, 4, 7, 11] 2 5 1
      [(36, [0, 0, 0, 0, 3, 28, 15], [6, 3, 1, 0, 2, 4, 5], [3, 2, 4, 1, 5, 6, 0]),
      (37, [0, 0, 1, 6, 4, 24, 51], [3, 1, 2, 4, 6, 0, 5], [5, 1, 2, 0, 3, 6, 4]),
      (38, [0, 0, 1, 6, 4, 24, 51], [3, 0, 2, 4, 6, 1, 5], [1, 5, 2, 0, 3, 6, 4])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq25 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 1, 2, 1, 18, 60] + (cnt G 7 [0, 0, 1, 6, 4, 24, 51]) =
      1 * cnt G 6 [0, 0, 2, 0, 10, 29] := by
  have h := ext_two hG 6 [0, 0, 2, 0, 10, 29] 0 3 1
      [(9, [0, 0, 1, 2, 1, 18, 60], [6, 1, 0, 2, 3, 4, 5], [2, 1, 3, 4, 5, 6, 0]),
      (11, [0, 0, 1, 6, 4, 24, 51], [2, 0, 1, 6, 4, 3, 5], [1, 2, 0, 5, 4, 6, 3])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq26 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 0, 0, 6, 10, 61] =
      1 * cnt G 6 [0, 0, 2, 0, 8, 31] := by
  have h := ext_two hG 6 [0, 0, 2, 0, 8, 31] 1 3 1
      [(10, [0, 0, 0, 0, 6, 10, 61], [0, 6, 4, 2, 3, 1, 5], [0, 5, 3, 4, 2, 6, 1])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq27 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 2, 2, 12, 7, 25] =
      2 * cnt G 6 [0, 0, 1, 5, 6, 26] := by
  have h := ext_two hG 6 [0, 0, 1, 5, 6, 26] 0 1 2
      [(3, [0, 0, 2, 2, 12, 7, 25], [6, 5, 4, 3, 2, 1, 0], [6, 5, 4, 3, 2, 1, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq28 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 0, 2, 12, 11, 53] =
      1 * cnt G 6 [0, 0, 1, 5, 6, 26] := by
  have h := ext_two hG 6 [0, 0, 1, 5, 6, 26] 2 4 1
      [(20, [0, 0, 0, 2, 12, 11, 53], [6, 1, 0, 5, 3, 4, 2], [2, 1, 6, 4, 5, 3, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq29 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 1, 4, 9, 6, 58] + (cnt G 7 [0, 1, 1, 6, 1, 18, 60] + (cnt G 7 [0, 0, 2, 2, 12, 7, 57])) =
      1 * cnt G 6 [0, 0, 0, 3, 5, 30] := by
  have h := ext_two hG 6 [0, 0, 0, 3, 5, 30] 0 1 1
      [(3, [0, 0, 1, 4, 9, 6, 58], [6, 2, 0, 3, 1, 4, 5], [2, 4, 1, 3, 5, 6, 0]),
      (7, [0, 1, 1, 6, 1, 18, 60], [0, 6, 4, 2, 3, 1, 5], [0, 5, 3, 4, 2, 6, 1]),
      (19, [0, 0, 2, 2, 12, 7, 57], [2, 1, 3, 6, 0, 5, 4], [4, 1, 0, 2, 6, 5, 3])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq30 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 1, 6, 1, 18, 60] + (cnt G 7 [0, 1, 1, 6, 1, 18, 60]) =
      1 * cnt G 6 [0, 0, 0, 3, 5, 30] := by
  have h := ext_two hG 6 [0, 0, 0, 3, 5, 30] 1 2 1
      [(6, [0, 0, 1, 6, 1, 18, 60], [0, 6, 4, 2, 3, 1, 5], [0, 5, 3, 4, 2, 6, 1]),
      (7, [0, 1, 1, 6, 1, 18, 60], [0, 6, 4, 2, 3, 1, 5], [0, 5, 3, 4, 2, 6, 1])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq31 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 0, 4, 14, 7, 11] + (cnt G 7 [0, 1, 1, 6, 1, 18, 60] + (cnt G 7 [0, 1, 1, 6, 1, 18, 60])) =
      1 * cnt G 6 [0, 0, 0, 5, 14, 7] := by
  have h := ext_two hG 6 [0, 0, 0, 5, 14, 7] 0 1 1
      [(3, [0, 0, 0, 4, 14, 7, 11], [6, 5, 4, 3, 2, 1, 0], [6, 5, 4, 3, 2, 1, 0]),
      (11, [0, 1, 1, 6, 1, 18, 60], [1, 5, 4, 2, 6, 0, 3], [5, 0, 3, 6, 2, 1, 4]),
      (19, [0, 1, 1, 6, 1, 18, 60], [0, 5, 3, 2, 6, 1, 4], [0, 5, 3, 2, 6, 1, 4])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq32 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 1, 6, 4, 24, 51] + (cnt G 7 [0, 1, 1, 6, 1, 18, 60]) =
      1 * cnt G 6 [0, 0, 0, 5, 14, 7] := by
  have h := ext_two hG 6 [0, 0, 0, 5, 14, 7] 0 4 1
      [(17, [0, 0, 1, 6, 4, 24, 51], [6, 1, 0, 5, 3, 2, 4], [2, 1, 5, 4, 6, 3, 0]),
      (19, [0, 1, 1, 6, 1, 18, 60], [0, 5, 3, 2, 6, 1, 4], [0, 5, 3, 2, 6, 1, 4])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq33 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 2, 2, 12, 6, 57] + (cnt G 7 [0, 0, 2, 2, 12, 7, 57]) =
      11 * cnt G 6 [0, 1, 3, 1, 10, 28] := by
  have h := ext_one hG 6 [0, 1, 3, 1, 10, 28] 5 11
      [(32, [0, 0, 2, 2, 12, 6, 57], [6, 1, 0, 4, 3, 2, 5], [2, 1, 5, 4, 3, 6, 0]),
      (36, [0, 0, 2, 2, 12, 7, 57], [6, 4, 3, 1, 0, 5, 2], [4, 3, 6, 2, 1, 5, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq34 (hG : IsConway99 G) :
    cnt G 7 [0, 0, 2, 2, 12, 7, 57] =
      1 * cnt G 6 [0, 1, 3, 1, 10, 28] := by
  have h := ext_two hG 6 [0, 1, 3, 1, 10, 28] 2 5 1
      [(36, [0, 0, 2, 2, 12, 7, 57], [6, 4, 3, 1, 0, 5, 2], [4, 3, 6, 2, 1, 5, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq35 (hG : IsConway99 G) :
    cnt G 8 [0, 0, 0, 0, 0, 7, 25, 30] + (cnt G 8 [0, 0, 0, 3, 8, 20, 48, 71] + (cnt G 8 [0, 0, 0, 3, 8, 20, 48, 71] + (cnt G 8 [0, 0, 0, 3, 8, 20, 48, 71] + (cnt G 8 [0, 0, 0, 0, 5, 10, 60, 15] + (cnt G 8 [0, 0, 0, 0, 5, 10, 60, 15] + (cnt G 8 [0, 0, 0, 3, 8, 20, 48, 71] + (cnt G 8 [0, 0, 0, 0, 5, 10, 60, 15] + (cnt G 8 [0, 0, 0, 0, 5, 10, 60, 15])))))))) =
      2 * cnt G 7 [0, 0, 1, 1, 2, 2, 60] := by
  have h := ext_two hG 7 [0, 0, 1, 1, 2, 2, 60] 0 1 2
      [(3, [0, 0, 0, 0, 0, 7, 25, 30], [7, 5, 4, 3, 2, 1, 0, 6], [6, 5, 4, 3, 2, 1, 7, 0]),
      (7, [0, 0, 0, 3, 8, 20, 48, 71], [5, 4, 3, 1, 7, 0, 2, 6], [5, 3, 6, 2, 1, 0, 7, 4]),
      (11, [0, 0, 0, 3, 8, 20, 48, 71], [5, 4, 2, 1, 7, 0, 3, 6], [5, 3, 2, 6, 1, 0, 7, 4]),
      (19, [0, 0, 0, 3, 8, 20, 48, 71], [3, 2, 5, 0, 7, 1, 4, 6], [3, 5, 1, 0, 6, 2, 7, 4]),
      (23, [0, 0, 0, 0, 5, 10, 60, 15], [5, 3, 4, 2, 1, 0, 7, 6], [5, 4, 3, 1, 2, 0, 7, 6]),
      (27, [0, 0, 0, 0, 5, 10, 60, 15], [5, 2, 4, 3, 1, 0, 7, 6], [5, 4, 1, 3, 2, 0, 7, 6]),
      (35, [0, 0, 0, 3, 8, 20, 48, 71], [3, 2, 4, 0, 7, 1, 5, 6], [3, 5, 1, 0, 2, 6, 7, 4]),
      (39, [0, 0, 0, 0, 5, 10, 60, 15], [4, 3, 5, 2, 1, 0, 7, 6], [5, 4, 3, 1, 0, 2, 7, 6]),
      (43, [0, 0, 0, 0, 5, 10, 60, 15], [4, 2, 5, 3, 1, 0, 7, 6], [5, 4, 1, 3, 0, 2, 7, 6])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq36 (hG : IsConway99 G) :
    cnt G 8 [0, 0, 0, 3, 5, 8, 48, 102] + (cnt G 8 [0, 0, 2, 5, 6, 2, 40, 113] + (cnt G 8 [0, 0, 2, 5, 6, 2, 40, 113] + (cnt G 8 [0, 0, 0, 4, 5, 10, 51, 15] + (cnt G 8 [0, 0, 0, 0, 5, 14, 28, 75] + (cnt G 8 [0, 0, 2, 2, 1, 22, 56, 77] + (cnt G 8 [0, 0, 0, 0, 5, 14, 28, 75] + (cnt G 8 [0, 0, 2, 2, 1, 22, 56, 77]))))))) =
      2 * cnt G 7 [0, 0, 1, 2, 1, 18, 60] := by
  have h := ext_two hG 7 [0, 0, 1, 2, 1, 18, 60] 0 1 2
      [(3, [0, 0, 0, 3, 5, 8, 48, 102], [7, 3, 2, 1, 0, 5, 4, 6], [4, 3, 2, 1, 6, 5, 7, 0]),
      (7, [0, 0, 2, 5, 6, 2, 40, 113], [3, 0, 7, 1, 2, 4, 5, 6], [1, 3, 4, 0, 5, 6, 7, 2]),
      (11, [0, 0, 2, 5, 6, 2, 40, 113], [2, 1, 7, 0, 3, 5, 4, 6], [3, 1, 0, 4, 6, 5, 7, 2]),
      (15, [0, 0, 0, 4, 5, 10, 51, 15], [3, 2, 5, 4, 1, 0, 7, 6], [5, 4, 1, 0, 3, 2, 7, 6]),
      (19, [0, 0, 0, 0, 5, 14, 28, 75], [2, 3, 7, 5, 0, 1, 4, 6], [4, 5, 0, 1, 6, 3, 7, 2]),
      (27, [0, 0, 2, 2, 1, 22, 56, 77], [2, 1, 3, 5, 0, 7, 4, 6], [4, 1, 0, 2, 6, 3, 7, 5]),
      (35, [0, 0, 0, 0, 5, 14, 28, 75], [3, 2, 7, 4, 1, 0, 5, 6], [5, 4, 1, 0, 3, 6, 7, 2]),
      (39, [0, 0, 2, 2, 1, 22, 56, 77], [3, 0, 2, 4, 1, 7, 5, 6], [1, 4, 2, 0, 3, 6, 7, 5])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq37 (hG : IsConway99 G) :
    cnt G 8 [0, 0, 0, 3, 8, 20, 48, 71] + (cnt G 8 [0, 0, 2, 5, 6, 2, 40, 113] + (cnt G 8 [0, 0, 0, 0, 5, 14, 28, 75] + (cnt G 8 [0, 0, 0, 0, 5, 10, 60, 15] + (cnt G 8 [0, 0, 2, 2, 1, 22, 56, 77])))) =
      1 * cnt G 7 [0, 0, 2, 0, 9, 26, 13] := by
  have h := ext_two hG 7 [0, 0, 2, 0, 9, 26, 13] 1 6 1
      [(66, [0, 0, 0, 3, 8, 20, 48, 71], [7, 2, 0, 1, 5, 4, 3, 6], [2, 3, 1, 6, 5, 4, 7, 0]),
      (67, [0, 0, 2, 5, 6, 2, 40, 113], [2, 4, 5, 1, 3, 0, 7, 6], [5, 3, 0, 4, 1, 2, 7, 6]),
      (74, [0, 0, 0, 0, 5, 14, 28, 75], [0, 2, 5, 7, 4, 1, 3, 6], [0, 5, 1, 6, 4, 2, 7, 3]),
      (98, [0, 0, 0, 0, 5, 10, 60, 15], [2, 0, 7, 3, 1, 4, 5, 6], [1, 4, 0, 3, 5, 6, 7, 2]),
      (99, [0, 0, 2, 2, 1, 22, 56, 77], [2, 4, 3, 0, 1, 5, 7, 6], [3, 4, 0, 2, 1, 5, 7, 6])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq38 (hG : IsConway99 G) :
    cnt G 8 [0, 0, 0, 0, 2, 24, 22, 109] + (cnt G 8 [0, 0, 0, 1, 8, 20, 26, 103] + (cnt G 8 [0, 0, 0, 4, 4, 24, 14, 115])) =
      1 * cnt G 7 [0, 0, 0, 0, 6, 10, 61] := by
  have h := ext_two hG 7 [0, 0, 0, 0, 6, 10, 61] 1 5 1
      [(34, [0, 0, 0, 0, 2, 24, 22, 109], [0, 7, 3, 2, 1, 4, 5, 6], [0, 4, 3, 2, 5, 6, 7, 1]),
      (35, [0, 0, 0, 1, 8, 20, 26, 103], [0, 3, 2, 7, 1, 4, 5, 6], [0, 4, 2, 1, 5, 6, 7, 3]),
      (38, [0, 0, 0, 4, 4, 24, 14, 115], [0, 3, 7, 1, 2, 4, 5, 6], [0, 3, 4, 1, 5, 6, 7, 2])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq39 (hG : IsConway99 G) :
    cnt G 8 [0, 0, 0, 2, 4, 24, 51, 45] + (cnt G 8 [0, 0, 2, 2, 1, 22, 56, 77] + (cnt G 8 [0, 0, 2, 2, 1, 22, 56, 77] + (cnt G 8 [0, 1, 0, 4, 5, 22, 25, 106]))) =
      1 * cnt G 7 [0, 0, 1, 6, 1, 18, 60] := by
  have h := ext_two hG 7 [0, 0, 1, 6, 1, 18, 60] 3 4 1
      [(24, [0, 0, 0, 2, 4, 24, 51, 45], [7, 1, 0, 5, 2, 6, 3, 4], [2, 1, 4, 6, 7, 3, 5, 0]),
      (25, [0, 0, 2, 2, 1, 22, 56, 77], [1, 0, 7, 2, 5, 4, 6, 3], [1, 0, 3, 7, 5, 4, 6, 2]),
      (26, [0, 0, 2, 2, 1, 22, 56, 77], [0, 1, 7, 5, 2, 3, 6, 4], [0, 1, 4, 5, 7, 3, 6, 2]),
      (27, [0, 1, 0, 4, 5, 22, 25, 106], [5, 1, 2, 0, 6, 3, 4, 7], [3, 1, 2, 5, 6, 0, 4, 7])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq40 (hG : IsConway99 G) :
    cnt G 8 [0, 0, 0, 0, 5, 10, 60, 15] + (cnt G 8 [0, 0, 0, 4, 5, 10, 51, 15] + (cnt G 8 [0, 0, 2, 2, 1, 22, 56, 77])) =
      1 * cnt G 7 [0, 0, 1, 4, 9, 6, 58] := by
  have h := ext_two hG 7 [0, 0, 1, 4, 9, 6, 58] 1 2 1
      [(6, [0, 0, 0, 0, 5, 10, 60, 15], [7, 0, 5, 3, 1, 4, 6, 2], [1, 4, 7, 3, 5, 2, 6, 0]),
      (7, [0, 0, 0, 4, 5, 10, 51, 15], [5, 3, 7, 0, 1, 4, 6, 2], [3, 4, 7, 1, 5, 0, 6, 2]),
      (14, [0, 0, 2, 2, 1, 22, 56, 77], [0, 1, 5, 7, 4, 6, 3, 2], [0, 1, 7, 6, 4, 2, 5, 3])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq41 (hG : IsConway99 G) :
    cnt G 8 [0, 0, 0, 0, 5, 14, 28, 75] + (cnt G 8 [0, 0, 2, 2, 4, 25, 11, 85]) =
      1 * cnt G 7 [0, 0, 1, 4, 9, 6, 58] := by
  have h := ext_two hG 7 [0, 0, 1, 4, 9, 6, 58] 1 4 1
      [(18, [0, 0, 0, 0, 5, 14, 28, 75], [7, 0, 5, 3, 1, 2, 6, 4], [1, 4, 5, 3, 7, 2, 6, 0]),
      (19, [0, 0, 2, 2, 4, 25, 11, 85], [3, 7, 1, 0, 5, 2, 4, 6], [3, 2, 5, 0, 6, 4, 7, 1])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq42 (hG : IsConway99 G) :
    cnt G 8 [0, 0, 2, 5, 6, 2, 40, 113] + (cnt G 8 [0, 0, 2, 2, 4, 25, 11, 85] + (cnt G 8 [0, 0, 0, 4, 5, 10, 51, 15])) =
      1 * cnt G 7 [0, 0, 2, 2, 12, 7, 25] := by
  have h := ext_two hG 7 [0, 0, 2, 2, 12, 7, 25] 0 1 1
      [(3, [0, 0, 2, 5, 6, 2, 40, 113], [7, 4, 6, 0, 3, 2, 5, 1], [3, 7, 5, 4, 1, 6, 2, 0]),
      (11, [0, 0, 2, 2, 4, 25, 11, 85], [7, 4, 2, 6, 5, 0, 3, 1], [5, 7, 2, 6, 1, 4, 3, 0]),
      (67, [0, 0, 0, 4, 5, 10, 51, 15], [7, 3, 5, 2, 0, 4, 6, 1], [4, 7, 3, 1, 5, 2, 6, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq43 (hG : IsConway99 G) :
    cnt G 8 [0, 0, 0, 1, 8, 20, 26, 103] =
      1 * cnt G 7 [0, 0, 0, 2, 12, 11, 53] := by
  have h := ext_two hG 7 [0, 0, 0, 2, 12, 11, 53] 1 6 1
      [(66, [0, 0, 0, 1, 8, 20, 26, 103], [7, 0, 2, 1, 3, 4, 5, 6], [1, 3, 2, 4, 5, 6, 7, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq44 (hG : IsConway99 G) :
    cnt G 8 [0, 0, 0, 4, 4, 24, 14, 115] =
      1 * cnt G 7 [0, 0, 2, 2, 12, 6, 57] := by
  have h := ext_two hG 7 [0, 0, 2, 2, 12, 6, 57] 5 6 1
      [(96, [0, 0, 0, 4, 4, 24, 14, 115], [0, 7, 2, 1, 4, 3, 5, 6], [0, 3, 2, 5, 4, 6, 7, 1])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq45 (hG : IsConway99 G) :
    cnt G 8 [0, 0, 0, 4, 10, 14, 35, 85] =
      1 * cnt G 7 [0, 1, 1, 6, 1, 18, 60] := by
  have h := ext_two hG 7 [0, 1, 1, 6, 1, 18, 60] 0 4 1
      [(17, [0, 0, 0, 4, 10, 14, 35, 85], [7, 5, 2, 3, 1, 6, 4, 0], [7, 4, 2, 3, 6, 1, 5, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq46 (hG : IsConway99 G) :
    cnt G 8 [0, 0, 2, 2, 1, 22, 56, 77] + (cnt G 8 [0, 1, 0, 4, 5, 22, 25, 106]) =
      1 * cnt G 7 [0, 0, 2, 2, 12, 7, 57] := by
  have h := ext_two hG 7 [0, 0, 2, 2, 12, 7, 57] 0 1 1
      [(3, [0, 0, 2, 2, 1, 22, 56, 77], [7, 4, 3, 2, 0, 6, 5, 1], [4, 7, 3, 2, 1, 6, 5, 0]),
      (11, [0, 1, 0, 4, 5, 22, 25, 106], [4, 2, 7, 0, 3, 1, 6, 5], [3, 5, 1, 4, 0, 7, 6, 2])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq47 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 0, 0, 0, 30, 39, 57] + (cnt G 9 [0, 0, 0, 0, 0, 16, 60, 23, 43] + (cnt G 9 [0, 0, 0, 0, 0, 16, 60, 23, 43] + (cnt G 9 [0, 0, 0, 0, 0, 16, 60, 23, 43] + (cnt G 9 [0, 0, 0, 0, 0, 24, 43, 53, 30] + (cnt G 9 [0, 0, 0, 0, 0, 24, 43, 53, 30] + (cnt G 9 [0, 0, 0, 0, 0, 16, 60, 23, 43] + (cnt G 9 [0, 0, 0, 0, 0, 24, 43, 53, 30] + (cnt G 9 [0, 0, 0, 0, 0, 24, 43, 53, 30])))))))) =
      1 * cnt G 8 [0, 0, 0, 0, 0, 7, 25, 30] := by
  have h := ext_two hG 8 [0, 0, 0, 0, 0, 7, 25, 30] 5 6 1
      [(96, [0, 0, 0, 0, 0, 0, 30, 39, 57], [8, 4, 3, 2, 1, 0, 7, 6, 5], [5, 4, 3, 2, 1, 8, 7, 6, 0]),
      (98, [0, 0, 0, 0, 0, 16, 60, 23, 43], [4, 3, 2, 0, 1, 8, 5, 7, 6], [3, 4, 2, 1, 0, 6, 8, 7, 5]),
      (100, [0, 0, 0, 0, 0, 16, 60, 23, 43], [4, 3, 1, 0, 2, 8, 5, 7, 6], [3, 2, 4, 1, 0, 6, 8, 7, 5]),
      (104, [0, 0, 0, 0, 0, 16, 60, 23, 43], [2, 1, 4, 0, 3, 8, 6, 7, 5], [3, 1, 0, 4, 2, 8, 6, 7, 5]),
      (106, [0, 0, 0, 0, 0, 24, 43, 53, 30], [0, 4, 2, 3, 1, 8, 6, 5, 7], [0, 4, 2, 3, 1, 7, 6, 8, 5]),
      (108, [0, 0, 0, 0, 0, 24, 43, 53, 30], [0, 4, 1, 3, 2, 8, 6, 5, 7], [0, 2, 4, 3, 1, 7, 6, 8, 5]),
      (112, [0, 0, 0, 0, 0, 16, 60, 23, 43], [2, 1, 3, 0, 4, 8, 6, 7, 5], [3, 1, 0, 2, 4, 8, 6, 7, 5]),
      (114, [0, 0, 0, 0, 0, 24, 43, 53, 30], [0, 3, 2, 4, 1, 8, 6, 5, 7], [0, 4, 2, 1, 3, 7, 6, 8, 5]),
      (116, [0, 0, 0, 0, 0, 24, 43, 53, 30], [0, 3, 1, 4, 2, 8, 6, 5, 7], [0, 2, 4, 1, 3, 7, 6, 8, 5])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq48 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 0, 0, 16, 60, 23, 43] + (cnt G 9 [0, 0, 0, 0, 4, 8, 29, 46, 51] + (cnt G 9 [0, 0, 0, 0, 4, 8, 29, 46, 51] + (cnt G 9 [0, 0, 0, 0, 8, 6, 30, 43, 53] + (cnt G 9 [0, 0, 0, 0, 0, 24, 43, 53, 30] + (cnt G 9 [0, 0, 0, 0, 4, 24, 29, 46, 51] + (cnt G 9 [0, 0, 0, 0, 0, 24, 43, 53, 30] + (cnt G 9 [0, 0, 0, 0, 4, 24, 29, 46, 51]))))))) =
      1 * cnt G 8 [0, 0, 0, 3, 5, 8, 48, 102] := by
  have h := ext_two hG 8 [0, 0, 0, 3, 5, 8, 48, 102] 3 4 1
      [(24, [0, 0, 0, 0, 0, 16, 60, 23, 43], [8, 0, 2, 1, 6, 5, 7, 4, 3], [1, 3, 2, 8, 7, 5, 4, 6, 0]),
      (26, [0, 0, 0, 0, 4, 8, 29, 46, 51], [2, 0, 5, 1, 6, 8, 7, 3, 4], [1, 3, 0, 7, 8, 2, 4, 6, 5]),
      (28, [0, 0, 0, 0, 4, 8, 29, 46, 51], [1, 0, 6, 2, 5, 8, 7, 4, 3], [1, 0, 3, 8, 7, 4, 2, 6, 5]),
      (30, [0, 0, 0, 0, 8, 6, 30, 43, 53], [0, 2, 1, 6, 5, 8, 7, 4, 3], [0, 2, 1, 8, 7, 4, 3, 6, 5]),
      (56, [0, 0, 0, 0, 0, 24, 43, 53, 30], [1, 2, 0, 6, 8, 5, 7, 3, 4], [2, 0, 1, 7, 8, 5, 3, 6, 4]),
      (60, [0, 0, 0, 0, 4, 24, 29, 46, 51], [1, 0, 6, 2, 5, 8, 7, 4, 3], [1, 0, 3, 8, 7, 4, 2, 6, 5]),
      (88, [0, 0, 0, 0, 0, 24, 43, 53, 30], [2, 1, 0, 5, 8, 6, 7, 4, 3], [2, 1, 0, 8, 7, 3, 5, 6, 4]),
      (90, [0, 0, 0, 0, 4, 24, 29, 46, 51], [2, 0, 5, 1, 6, 8, 7, 3, 4], [1, 3, 0, 7, 8, 2, 4, 6, 5])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq49 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 0, 0, 6, 42, 52, 217] + (cnt G 9 [0, 0, 0, 0, 8, 17, 35, 52, 206] + (cnt G 9 [0, 0, 0, 0, 8, 10, 44, 50, 213])) =
      1 * cnt G 8 [0, 0, 0, 0, 2, 24, 22, 109] := by
  have h := ext_two hG 8 [0, 0, 0, 0, 2, 24, 22, 109] 4 5 1
      [(48, [0, 0, 0, 0, 0, 6, 42, 52, 217], [0, 8, 1, 3, 2, 4, 5, 6, 7], [0, 2, 4, 3, 5, 6, 7, 8, 1]),
      (49, [0, 0, 0, 0, 8, 17, 35, 52, 206], [1, 2, 3, 0, 8, 4, 6, 5, 7], [3, 0, 1, 2, 5, 7, 6, 8, 4]),
      (52, [0, 0, 0, 0, 8, 10, 44, 50, 213], [0, 1, 3, 8, 2, 4, 5, 6, 7], [0, 1, 4, 2, 5, 6, 7, 8, 3])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq50 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 0, 4, 8, 29, 46, 51] + (cnt G 9 [0, 0, 2, 1, 0, 16, 30, 51, 45] + (cnt G 9 [0, 0, 0, 0, 8, 6, 60, 43, 23] + (cnt G 9 [0, 0, 0, 4, 1, 18, 60, 23, 43] + (cnt G 9 [0, 0, 0, 0, 8, 6, 30, 43, 53])))) =
      1 * cnt G 8 [0, 0, 2, 5, 6, 2, 40, 113] := by
  have h := ext_two hG 8 [0, 0, 2, 5, 6, 2, 40, 113] 1 3 1
      [(10, [0, 0, 0, 0, 4, 8, 29, 46, 51], [8, 0, 4, 5, 2, 6, 1, 7, 3], [1, 6, 4, 8, 2, 3, 5, 7, 0]),
      (11, [0, 0, 2, 1, 0, 16, 30, 51, 45], [6, 2, 4, 5, 8, 0, 1, 3, 7], [5, 6, 1, 7, 2, 3, 0, 8, 4]),
      (42, [0, 0, 0, 0, 8, 6, 60, 43, 23], [0, 6, 8, 4, 2, 5, 1, 7, 3], [0, 6, 4, 8, 3, 5, 1, 7, 2]),
      (43, [0, 0, 0, 4, 1, 18, 60, 23, 43], [6, 0, 4, 2, 5, 8, 1, 7, 3], [1, 6, 3, 8, 2, 4, 0, 7, 5]),
      (74, [0, 0, 0, 0, 8, 6, 30, 43, 53], [0, 8, 5, 2, 4, 6, 1, 3, 7], [0, 6, 3, 7, 4, 2, 5, 8, 1])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq51 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 0, 8, 17, 35, 52, 206] + (cnt G 9 [0, 0, 0, 0, 12, 12, 37, 42, 211] + (cnt G 9 [0, 0, 2, 0, 8, 12, 41, 52, 211])) =
      1 * cnt G 8 [0, 0, 0, 1, 8, 20, 26, 103] := by
  have h := ext_two hG 8 [0, 0, 0, 1, 8, 20, 26, 103] 4 5 1
      [(48, [0, 0, 0, 0, 8, 17, 35, 52, 206], [8, 2, 1, 0, 3, 4, 5, 6, 7], [3, 2, 1, 4, 5, 6, 7, 8, 0]),
      (49, [0, 0, 0, 0, 12, 12, 37, 42, 211], [2, 1, 8, 3, 0, 4, 5, 6, 7], [4, 1, 0, 3, 5, 6, 7, 8, 2]),
      (50, [0, 0, 2, 0, 8, 12, 41, 52, 211], [2, 0, 3, 8, 1, 4, 5, 6, 7], [1, 4, 0, 2, 5, 6, 7, 8, 3])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq52 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 0, 0, 24, 43, 53, 30] + (cnt G 9 [0, 0, 0, 0, 8, 6, 60, 43, 23] + (cnt G 9 [0, 0, 0, 0, 8, 6, 60, 43, 23] + (cnt G 9 [0, 0, 0, 0, 5, 22, 25, 106, 15]))) =
      1 * cnt G 8 [0, 0, 0, 0, 5, 10, 60, 15] := by
  have h := ext_two hG 8 [0, 0, 0, 0, 5, 10, 60, 15] 4 5 1
      [(48, [0, 0, 0, 0, 0, 24, 43, 53, 30], [8, 1, 0, 3, 2, 6, 5, 4, 7], [2, 1, 4, 3, 7, 6, 5, 8, 0]),
      (49, [0, 0, 0, 0, 8, 6, 60, 43, 23], [1, 3, 2, 8, 0, 6, 4, 5, 7], [4, 0, 2, 1, 6, 7, 5, 8, 3]),
      (50, [0, 0, 0, 0, 8, 6, 60, 43, 23], [0, 2, 3, 8, 1, 6, 5, 4, 7], [0, 4, 1, 2, 7, 6, 5, 8, 3]),
      (51, [0, 0, 0, 0, 5, 22, 25, 106, 15], [2, 1, 3, 0, 6, 5, 4, 8, 7], [3, 1, 0, 2, 6, 5, 4, 8, 7])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq53 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 0, 0, 21, 22, 89, 58] + (cnt G 9 [0, 0, 0, 4, 0, 22, 57, 21, 154] + (cnt G 9 [0, 0, 0, 4, 0, 28, 21, 90, 51] + (cnt G 9 [0, 0, 0, 4, 0, 28, 21, 90, 51] + (cnt G 9 [0, 0, 0, 0, 10, 12, 54, 43, 29])))) =
      1 * cnt G 8 [0, 0, 0, 2, 4, 24, 51, 45] := by
  have h := ext_two hG 8 [0, 0, 0, 2, 4, 24, 51, 45] 3 4 1
      [(24, [0, 0, 0, 0, 0, 21, 22, 89, 58], [2, 1, 8, 0, 5, 4, 3, 7, 6], [3, 1, 0, 6, 5, 4, 8, 7, 2]),
      (25, [0, 0, 0, 4, 0, 22, 57, 21, 154], [2, 1, 0, 8, 5, 6, 4, 7, 3], [2, 1, 0, 8, 6, 4, 5, 7, 3]),
      (26, [0, 0, 0, 4, 0, 28, 21, 90, 51], [2, 0, 8, 1, 5, 3, 4, 6, 7], [1, 3, 0, 5, 6, 4, 7, 8, 2]),
      (28, [0, 0, 0, 4, 0, 28, 21, 90, 51], [1, 0, 8, 2, 5, 4, 3, 7, 6], [1, 0, 3, 6, 5, 4, 8, 7, 2]),
      (30, [0, 0, 0, 0, 10, 12, 54, 43, 29], [0, 2, 1, 5, 4, 3, 8, 7, 6], [0, 2, 1, 5, 4, 3, 8, 7, 6])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq54 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 0, 8, 10, 44, 50, 213] + (cnt G 9 [0, 0, 2, 0, 8, 12, 41, 52, 211] + (cnt G 9 [0, 0, 0, 2, 4, 6, 50, 44, 217])) =
      1 * cnt G 8 [0, 0, 0, 4, 4, 24, 14, 115] := by
  have h := ext_two hG 8 [0, 0, 0, 4, 4, 24, 14, 115] 2 4 1
      [(20, [0, 0, 0, 0, 8, 10, 44, 50, 213], [0, 8, 1, 3, 5, 2, 6, 4, 7], [0, 2, 5, 3, 7, 4, 6, 8, 1]),
      (21, [0, 0, 2, 0, 8, 12, 41, 52, 211], [1, 0, 8, 3, 5, 2, 6, 4, 7], [1, 0, 5, 3, 7, 4, 6, 8, 2]),
      (22, [0, 0, 0, 2, 4, 6, 50, 44, 217], [0, 8, 3, 1, 5, 2, 4, 6, 7], [0, 3, 5, 2, 6, 4, 7, 8, 1])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq55 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 0, 8, 6, 30, 43, 53] + (cnt G 9 [0, 0, 0, 0, 5, 10, 60, 27, 39] + (cnt G 9 [0, 0, 0, 0, 5, 10, 60, 27, 39])) =
      1 * cnt G 8 [0, 0, 0, 4, 5, 10, 51, 15] := by
  have h := ext_two hG 8 [0, 0, 0, 4, 5, 10, 51, 15] 4 5 1
      [(48, [0, 0, 0, 0, 8, 6, 30, 43, 53], [8, 1, 0, 3, 2, 6, 7, 5, 4], [2, 1, 4, 3, 8, 7, 5, 6, 0]),
      (52, [0, 0, 0, 0, 5, 10, 60, 27, 39], [3, 1, 8, 0, 2, 6, 4, 7, 5], [3, 1, 4, 0, 6, 8, 5, 7, 2]),
      (56, [0, 0, 0, 0, 5, 10, 60, 27, 39], [2, 0, 8, 1, 3, 6, 5, 7, 4], [1, 3, 0, 4, 8, 6, 5, 7, 2])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq56 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 4, 3, 14, 34, 84, 201] + (cnt G 9 [0, 0, 0, 6, 2, 20, 19, 101, 57] + (cnt G 9 [0, 1, 0, 4, 0, 19, 21, 90, 60] + (cnt G 9 [0, 0, 0, 4, 5, 22, 25, 106, 15]))) =
      1 * cnt G 8 [0, 0, 2, 2, 1, 22, 56, 77] := by
  have h := ext_two hG 8 [0, 0, 2, 2, 1, 22, 56, 77] 0 3 1
      [(9, [0, 0, 0, 4, 3, 14, 34, 84, 201], [8, 4, 2, 1, 0, 5, 6, 7, 3], [4, 3, 2, 8, 1, 5, 6, 7, 0]),
      (11, [0, 0, 0, 6, 2, 20, 19, 101, 57], [2, 8, 4, 0, 3, 6, 1, 5, 7], [3, 6, 0, 4, 2, 7, 5, 8, 1]),
      (25, [0, 1, 0, 4, 0, 19, 21, 90, 60], [1, 2, 8, 0, 6, 5, 3, 7, 4], [3, 0, 1, 6, 8, 5, 4, 7, 2]),
      (27, [0, 0, 0, 4, 5, 22, 25, 106, 15], [0, 2, 6, 3, 4, 5, 8, 1, 7], [0, 7, 1, 3, 4, 5, 2, 8, 6])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq57 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 0, 4, 24, 29, 46, 51] + (cnt G 9 [0, 0, 0, 4, 1, 18, 60, 23, 43] + (cnt G 9 [0, 0, 0, 0, 10, 12, 54, 43, 29] + (cnt G 9 [0, 0, 0, 4, 5, 22, 25, 106, 15]))) =
      1 * cnt G 8 [0, 0, 2, 2, 1, 22, 56, 77] := by
  have h := ext_two hG 8 [0, 0, 2, 2, 1, 22, 56, 77] 1 4 1
      [(18, [0, 0, 0, 0, 4, 24, 29, 46, 51], [8, 0, 2, 3, 5, 6, 1, 7, 4], [1, 6, 2, 3, 8, 4, 5, 7, 0]),
      (19, [0, 0, 0, 4, 1, 18, 60, 23, 43], [3, 2, 0, 8, 6, 5, 4, 7, 1], [2, 8, 1, 0, 6, 5, 4, 7, 3]),
      (26, [0, 0, 0, 0, 10, 12, 54, 43, 29], [0, 8, 2, 6, 3, 5, 1, 4, 7], [0, 6, 2, 4, 7, 5, 3, 8, 1]),
      (27, [0, 0, 0, 4, 5, 22, 25, 106, 15], [0, 2, 6, 3, 4, 5, 8, 1, 7], [0, 7, 1, 3, 4, 5, 2, 8, 6])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq58 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 2, 0, 8, 12, 41, 52, 211] =
      1 * cnt G 8 [0, 0, 2, 2, 1, 22, 56, 77] := by
  have h := ext_two hG 8 [0, 0, 2, 2, 1, 22, 56, 77] 2 7 1
      [(132, [0, 0, 2, 0, 8, 12, 41, 52, 211], [8, 0, 4, 1, 3, 5, 2, 6, 7], [1, 3, 6, 4, 2, 5, 7, 8, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq59 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 4, 0, 28, 21, 90, 51] + (cnt G 9 [0, 1, 0, 4, 0, 19, 21, 90, 60] + (cnt G 9 [0, 0, 0, 0, 10, 12, 54, 43, 29] + (cnt G 9 [0, 0, 0, 4, 5, 22, 25, 106, 15]))) =
      1 * cnt G 8 [0, 0, 2, 2, 1, 22, 56, 77] := by
  have h := ext_two hG 8 [0, 0, 2, 2, 1, 22, 56, 77] 3 4 1
      [(24, [0, 0, 0, 4, 0, 28, 21, 90, 51], [8, 0, 1, 2, 6, 5, 3, 7, 4], [1, 2, 3, 6, 8, 5, 4, 7, 0]),
      (25, [0, 1, 0, 4, 0, 19, 21, 90, 60], [1, 2, 8, 0, 6, 5, 3, 7, 4], [3, 0, 1, 6, 8, 5, 4, 7, 2]),
      (26, [0, 0, 0, 0, 10, 12, 54, 43, 29], [0, 8, 2, 6, 3, 5, 1, 4, 7], [0, 6, 2, 4, 7, 5, 3, 8, 1]),
      (27, [0, 0, 0, 4, 5, 22, 25, 106, 15], [0, 2, 6, 3, 4, 5, 8, 1, 7], [0, 7, 1, 3, 4, 5, 2, 8, 6])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq60 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 0, 8, 6, 60, 43, 23] + (cnt G 9 [0, 0, 0, 4, 1, 18, 60, 23, 43] + (cnt G 9 [0, 0, 0, 0, 5, 22, 25, 106, 15] + (cnt G 9 [0, 0, 0, 4, 5, 22, 25, 106, 15] + (cnt G 9 [0, 0, 0, 0, 5, 10, 60, 27, 39])))) =
      1 * cnt G 8 [0, 0, 2, 2, 4, 25, 11, 85] := by
  have h := ext_two hG 8 [0, 0, 2, 2, 4, 25, 11, 85] 1 5 1
      [(34, [0, 0, 0, 0, 8, 6, 60, 43, 23], [8, 3, 0, 2, 4, 6, 7, 1, 5], [2, 7, 3, 1, 4, 8, 5, 6, 0]),
      (35, [0, 0, 0, 4, 1, 18, 60, 23, 43], [8, 3, 4, 2, 0, 6, 7, 5, 1], [4, 8, 3, 1, 2, 7, 5, 6, 0]),
      (38, [0, 0, 0, 0, 5, 22, 25, 106, 15], [4, 3, 8, 0, 2, 1, 7, 6, 5], [3, 5, 4, 1, 0, 8, 7, 6, 2]),
      (39, [0, 0, 0, 4, 5, 22, 25, 106, 15], [4, 3, 0, 8, 7, 6, 2, 1, 5], [2, 7, 6, 1, 0, 8, 5, 4, 3]),
      (50, [0, 0, 0, 0, 5, 10, 60, 27, 39], [8, 3, 2, 0, 4, 6, 7, 5, 1], [3, 8, 2, 1, 4, 7, 5, 6, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq61 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 0, 12, 12, 37, 42, 211] =
      1 * cnt G 8 [0, 0, 0, 4, 10, 14, 35, 85] := by
  have h := ext_two hG 8 [0, 0, 0, 4, 10, 14, 35, 85] 2 7 1
      [(132, [0, 0, 0, 0, 12, 12, 37, 42, 211], [8, 0, 3, 1, 4, 5, 2, 6, 7], [1, 3, 6, 2, 4, 5, 7, 8, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem countEq62 (hG : IsConway99 G) :
    cnt G 9 [0, 0, 0, 2, 4, 6, 50, 44, 217] =
      10 * cnt G 8 [0, 1, 0, 4, 5, 22, 25, 106] := by
  have h := ext_one hG 8 [0, 1, 0, 4, 5, 22, 25, 106] 4 10
      [(16, [0, 0, 0, 2, 4, 6, 50, 44, 217], [8, 3, 1, 2, 0, 7, 6, 5, 4], [4, 2, 3, 1, 8, 7, 6, 5, 0])]
      (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] using h

theorem prism_count_identity (hG : IsConway99 G) :
    104 * cnt G 6 [0, 1, 3, 1, 10, 28] +
      43 * cnt G 7 [0, 1, 1, 6, 1, 18, 60] +
      18 * cnt G 8 [0, 0, 0, 4, 5, 10, 51, 15] +
      36 * cnt G 8 [0, 0, 2, 2, 4, 25, 11, 85] +
      1 * cnt G 9 [0, 0, 0, 0, 0, 0, 30, 39, 57] +
      1 * cnt G 9 [0, 0, 0, 0, 0, 6, 42, 52, 217] +
      8 * cnt G 9 [0, 0, 0, 0, 0, 21, 22, 89, 58] +
      8 * cnt G 9 [0, 0, 2, 1, 0, 16, 30, 51, 45] +
      16 * cnt G 9 [0, 0, 0, 4, 3, 14, 34, 84, 201] +
      8 * cnt G 9 [0, 0, 0, 4, 0, 22, 57, 21, 154] +
      6 * cnt G 9 [0, 0, 0, 0, 8, 6, 30, 43, 53] +
      12 * cnt G 9 [0, 0, 0, 0, 8, 6, 60, 43, 23] +
      12 * cnt G 9 [0, 0, 0, 4, 1, 18, 60, 23, 43] +
      16 * cnt G 9 [0, 0, 0, 6, 2, 20, 19, 101, 57] +
      4 * cnt G 9 [0, 0, 0, 4, 5, 22, 25, 106, 15] =
      1064448 := by
  linear_combination (10752 : ℤ) * countEq0 hG +
    (128 : ℤ) * countEq1 hG +
    (-128 : ℤ) * countEq2 hG +
    (-24 : ℤ) * countEq3 hG +
    (232 : ℤ) * countEq4 hG +
    (-12 : ℤ) * countEq5 hG +
    (82 : ℤ) * countEq6 hG +
    (18 : ℤ) * countEq7 hG +
    (9 : ℤ) * countEq8 hG +
    (-6 : ℤ) * countEq9 hG +
    (-13 : ℤ) * countEq10 hG +
    (2 : ℤ) * countEq11 hG +
    (82 : ℤ) * countEq12 hG +
    (24 : ℤ) * countEq13 hG +
    (2 : ℤ) * countEq14 hG +
    (-4 : ℤ) * countEq15 hG +
    (-2 : ℤ) * countEq16 hG +
    (-8 : ℤ) * countEq17 hG +
    (1 : ℤ) * countEq18 hG +
    (24 : ℤ) * countEq19 hG +
    (24 : ℤ) * countEq20 hG +
    (46 : ℤ) * countEq21 hG +
    (2 : ℤ) * countEq22 hG +
    (-4 : ℤ) * countEq23 hG +
    (-2 : ℤ) * countEq24 hG +
    (-8 : ℤ) * countEq25 hG +
    (1 : ℤ) * countEq26 hG +
    (24 : ℤ) * countEq27 hG +
    (-2 : ℤ) * countEq28 hG +
    (16 : ℤ) * countEq29 hG +
    (8 : ℤ) * countEq30 hG +
    (4 : ℤ) * countEq31 hG +
    (12 : ℤ) * countEq32 hG +
    (-2 : ℤ) * countEq33 hG +
    (-12 : ℤ) * countEq34 hG +
    (1 : ℤ) * countEq35 hG +
    (-4 : ℤ) * countEq36 hG +
    (-4 : ℤ) * countEq37 hG +
    (1 : ℤ) * countEq38 hG +
    (8 : ℤ) * countEq39 hG +
    (4 : ℤ) * countEq40 hG +
    (12 : ℤ) * countEq41 hG +
    (20 : ℤ) * countEq42 hG +
    (-2 : ℤ) * countEq43 hG +
    (-2 : ℤ) * countEq44 hG +
    (1 : ℤ) * countEq45 hG +
    (2 : ℤ) * countEq46 hG +
    (1 : ℤ) * countEq47 hG +
    (-4 : ℤ) * countEq48 hG +
    (1 : ℤ) * countEq49 hG +
    (8 : ℤ) * countEq50 hG +
    (-1 : ℤ) * countEq51 hG +
    (4 : ℤ) * countEq52 hG +
    (8 : ℤ) * countEq53 hG +
    (-1 : ℤ) * countEq54 hG +
    (2 : ℤ) * countEq55 hG +
    (16 : ℤ) * countEq56 hG +
    (8 : ℤ) * countEq57 hG +
    (2 : ℤ) * countEq58 hG +
    (-16 : ℤ) * countEq59 hG +
    (-4 : ℤ) * countEq60 hG +
    (1 : ℤ) * countEq61 hG +
    (1 : ℤ) * countEq62 hG +
    (1064448 : ℤ) * cnt_zero G []

theorem cnt_prism_le (hG : IsConway99 G) : cnt G 6 [0, 1, 3, 1, 10, 28] ≤ 10235 := by
  have h := prism_count_identity hG
  have h1 := cnt_nonneg G 7 [0, 1, 1, 6, 1, 18, 60]
  have h2 := cnt_nonneg G 8 [0, 0, 0, 4, 5, 10, 51, 15]
  have h3 := cnt_nonneg G 8 [0, 0, 2, 2, 4, 25, 11, 85]
  have h4 := cnt_nonneg G 9 [0, 0, 0, 0, 0, 0, 30, 39, 57]
  have h5 := cnt_nonneg G 9 [0, 0, 0, 0, 0, 6, 42, 52, 217]
  have h6 := cnt_nonneg G 9 [0, 0, 0, 0, 0, 21, 22, 89, 58]
  have h7 := cnt_nonneg G 9 [0, 0, 2, 1, 0, 16, 30, 51, 45]
  have h8 := cnt_nonneg G 9 [0, 0, 0, 4, 3, 14, 34, 84, 201]
  have h9 := cnt_nonneg G 9 [0, 0, 0, 4, 0, 22, 57, 21, 154]
  have h10 := cnt_nonneg G 9 [0, 0, 0, 0, 8, 6, 30, 43, 53]
  have h11 := cnt_nonneg G 9 [0, 0, 0, 0, 8, 6, 60, 43, 23]
  have h12 := cnt_nonneg G 9 [0, 0, 0, 4, 1, 18, 60, 23, 43]
  have h13 := cnt_nonneg G 9 [0, 0, 0, 6, 2, 20, 19, 101, 57]
  have h14 := cnt_nonneg G 9 [0, 0, 0, 4, 5, 22, 25, 106, 15]
  omega

end Conway99
