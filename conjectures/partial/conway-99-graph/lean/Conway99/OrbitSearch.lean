module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace OrbitSearch

def tab3 : List (List (List ℕ)) :=
[
  [[0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [1, 256, 65536], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [257, 65537, 65792], [], [2, 512, 131072], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [], [65793], [], [258, 513, 65538, 66048, 131073, 131328], [], [], [], [3, 768, 196608], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [65794, 66049, 131329], [], [514, 131074, 131584], [], [259, 769, 65539, 66304, 196609, 196864], [], [], [], [], [], [4, 1024, 262144], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [66050, 131330, 131585], [], [65795, 66305, 196865], [], [515, 770, 131075, 131840, 196610, 197120], [], [], [], [260, 1025, 65540, 66560, 262145, 262400], [], [], [], [], [], [], [], [5, 1280, 327680], [], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [131586], [], [66051, 66306, 131331, 131841, 196866, 197121], [], [], [], [771, 65796, 66561, 196611, 197376, 262401], [], [516, 1026, 131076, 132096, 262146, 262656], [], [], [], [], [], [261, 1281, 65541, 66816, 327681, 327936], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [131587, 131842, 197122], [], [66307, 196867, 197377], [], [66052, 66562, 131332, 132097, 262402, 262657], [], [], [], [772, 1027, 196612, 197632, 262147, 262912], [], [65797, 66817, 327937], [], [517, 1282, 131077, 132352, 327682, 328192], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [131843, 197123, 197378], [], [131588, 132098, 262658], [], [66308, 66563, 196868, 197633, 262403, 262913], [], [], [], [66053, 66818, 131333, 132353, 327938, 328193], [], [1028, 262148, 263168], [], [773, 1283, 196613, 197888, 327683, 328448]],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [197379], [], [131844, 132099, 197124, 197634, 262659, 262914], [], [], [], [66564, 131589, 132354, 262404, 263169, 328194], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [197380, 197635, 262915]],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

def look3 (s q : ℕ) : List ℕ := (tab3.getD s []).getD q []

def genPiece (g : ℕ → ℕ → List ℕ) (s q v : ℕ) : List ℕ :=
  bif Nat.ble v s && Nat.ble (v * v) q then (g (s - v) (q - v * v)).map fun t => v + 256 * t else []

def gen : ℕ → ℕ → ℕ → List ℕ
  | 0, s, q => look3 s q
  | k + 1, s, q =>
    genPiece (gen k) s q 0 ++ (genPiece (gen k) s q 1 ++ (genPiece (gen k) s q 2 ++
      (genPiece (gen k) s q 3 ++ (genPiece (gen k) s q 4 ++ genPiece (gen k) s q 5))))

def digit (n k : ℕ) : ℕ := n / 256 ^ k % 256

def diag (x : ℕ) : ℕ := bif Nat.beq x 0 then 2 else bif Nat.blt x 5 then 0 else 2

def preOf (x : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => digit r.1 x + 256 * preOf x rs

def preSum (x : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => digit r.1 x + preSum x rs

def preSq (x : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => digit r.1 x * digit r.1 x + preSq x rs

def rev9 (r : ℕ) : ℕ :=
  digit r 8 + 256 * (digit r 7 + 256 * (digit r 6 + 256 * (digit r 5 + 256 * (digit r 4 +
    256 * (digit r 3 + 256 * (digit r 2 + 256 * (digit r 1 + 256 * digit r 0)))))))

def okRow (x r : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | ry :: rs => Nat.beq (r * ry.2 / 256 ^ 8 % 256 + digit ry.1 x) 22 && okRow x r rs

def cands (x : ℕ) (rows : List (ℕ × ℕ)) : List ℕ :=
  bif Nat.ble (preSum x rows + diag x) 14 &&
      Nat.ble (preSq x rows + diag x * diag x + diag x) 34 then
    ((gen (5 - x) (14 - (preSum x rows + diag x))
        (34 - (preSq x rows + diag x * diag x + diag x))).map fun t =>
      preOf x rows + diag x * 256 ^ x + 256 ^ (x + 1) * t).filter fun r => okRow x r rows
  else []

def dfs : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _ => true
  | f + 1, x, rows => (cands x rows).any fun r => dfs f (x + 1) (rows ++ [(r, rev9 r)])

def sorted0 (r : ℕ) : Bool :=
  Nat.ble (digit r 1) (digit r 2) && Nat.ble (digit r 2) (digit r 3) &&
  Nat.ble (digit r 3) (digit r 4) && Nat.ble (digit r 5) (digit r 6) &&
  Nat.ble (digit r 6) (digit r 7) && Nat.ble (digit r 7) (digit r 8)

def cands0 : List ℕ := (cands 0 []).filter sorted0

def search : Bool := cands0.any fun r => dfs 5 1 [(r, rev9 r)]

set_option maxRecDepth 1000000 in
theorem cands0_eq : cands0 = [55556970156530860034, 55556969061314199554, 55484911471571238914, 55556687586354266114, 55484629996611305474, 37037885922918531074, 73931655536690921474, 55556967961802637314, 73931374066009178114, 55484910372059676674, 37037885927180009474, 55556686486842703874, 73859316471988027394, 55484628897099743234, 36965828333158858754, 37037884823406968834, 55412571303061880834, 18519084259449372674, 36965827229369106434, 73931654437179293954, 73931372966497550594, 37037884827668381954, 55556405011865993474, 73859315372476399874, 55484347422123032834, 36965827233647231234, 37037603348430258434, 55412289828085170434, 18519083159937745154, 36965545754392396034, 18518801680682844674] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case0 : dfs 5 1 [(55556970156530860034, rev9 55556970156530860034)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case1 : dfs 5 1 [(55556969061314199554, rev9 55556969061314199554)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case2 : dfs 5 1 [(55484911471571238914, rev9 55484911471571238914)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case3 : dfs 5 1 [(55556687586354266114, rev9 55556687586354266114)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case4 : dfs 5 1 [(55484629996611305474, rev9 55484629996611305474)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case5 : dfs 5 1 [(37037885922918531074, rev9 37037885922918531074)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case6 : dfs 5 1 [(73931655536690921474, rev9 73931655536690921474)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case7 : dfs 5 1 [(55556967961802637314, rev9 55556967961802637314)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case8 : dfs 5 1 [(73931374066009178114, rev9 73931374066009178114)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case9 : dfs 5 1 [(55484910372059676674, rev9 55484910372059676674)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case10 : dfs 5 1 [(37037885927180009474, rev9 37037885927180009474)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case11 : dfs 5 1 [(55556686486842703874, rev9 55556686486842703874)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case12 : dfs 5 1 [(73859316471988027394, rev9 73859316471988027394)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case13 : dfs 5 1 [(55484628897099743234, rev9 55484628897099743234)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case14 : dfs 5 1 [(36965828333158858754, rev9 36965828333158858754)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case15 : dfs 5 1 [(37037884823406968834, rev9 37037884823406968834)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case16 : dfs 5 1 [(55412571303061880834, rev9 55412571303061880834)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case17 : dfs 5 1 [(18519084259449372674, rev9 18519084259449372674)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case18 : dfs 5 1 [(36965827229369106434, rev9 36965827229369106434)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case19 : dfs 5 1 [(73931654437179293954, rev9 73931654437179293954)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case20 : dfs 5 1 [(73931372966497550594, rev9 73931372966497550594)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case21 : dfs 5 1 [(37037884827668381954, rev9 37037884827668381954)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case22 : dfs 5 1 [(55556405011865993474, rev9 55556405011865993474)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case23 : dfs 5 1 [(73859315372476399874, rev9 73859315372476399874)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case24 : dfs 5 1 [(55484347422123032834, rev9 55484347422123032834)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case25 : dfs 5 1 [(36965827233647231234, rev9 36965827233647231234)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case26 : dfs 5 1 [(37037603348430258434, rev9 37037603348430258434)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case27 : dfs 5 1 [(55412289828085170434, rev9 55412289828085170434)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case28 : dfs 5 1 [(18519083159937745154, rev9 18519083159937745154)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case29 : dfs 5 1 [(36965545754392396034, rev9 36965545754392396034)] = false := by decide +kernel

set_option maxRecDepth 1000000 in
theorem dfs_case30 : dfs 5 1 [(18518801680682844674, rev9 18518801680682844674)] = false := by decide +kernel

theorem search_eq_false : search = false := by
  unfold search
  rw [cands0_eq]
  simp only [List.any_cons, List.any_nil, dfs_case0, dfs_case1, dfs_case2, dfs_case3, dfs_case4, dfs_case5, dfs_case6, dfs_case7, dfs_case8, dfs_case9, dfs_case10, dfs_case11, dfs_case12, dfs_case13, dfs_case14, dfs_case15, dfs_case16, dfs_case17, dfs_case18, dfs_case19, dfs_case20, dfs_case21, dfs_case22, dfs_case23, dfs_case24, dfs_case25, dfs_case26, dfs_case27, dfs_case28, dfs_case29, dfs_case30, Bool.or_self]

end OrbitSearch

end Conway99
