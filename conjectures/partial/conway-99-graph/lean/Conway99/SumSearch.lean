module

public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace SumSearch

def tT (a : ℕ) : ℕ := bif Nat.blt a 1 then 2 else bif Nat.blt a 6 then 1 else 0

def isU (a : ℕ) : Bool := Nat.blt a 1

def isX (a : ℕ) : Bool := Nat.ble 1 a && Nat.blt a 6

def tS (a : ℕ) : ℕ := 14 - tT a

def tU (a : ℕ) : ℕ := bif Nat.blt a 1 then 2 else bif Nat.blt a 6 then 0 else 1

def tX (a : ℕ) : ℕ := bif Nat.blt a 1 then 0 else bif Nat.blt a 6 then 5 else 4

def tq (a b : ℕ) : ℕ := (bif Nat.beq a b then 24 else 12) - 2 * (tT a * tT b)

def uadd (c v : ℕ) : ℕ := bif isU c then v else 0

def xadd (c v : ℕ) : ℕ := bif isX c then v else 0

def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nth xs i

def dot : List ℕ → List ℕ → ℕ
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

def sq : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * x + sq xs

def lsum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + lsum xs

def usum (l : List ℕ) : ℕ := lsum (l.take 1)

def xsum (l : List ℕ) : ℕ := lsum ((l.drop 1).take 5)

def maxl : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (maxl xs)

def sufmax : List ℕ → List ℕ
  | [] => []
  | _ :: xs => maxl xs :: sufmax xs

def col (rows : List (List ℕ)) (c : ℕ) : List ℕ := rows.map fun r => nth r c

def sameCol : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | r :: rs, c => Nat.beq (nth r (c - 1)) (nth r c) && sameCol rs c

def lexActive (a c : ℕ) : Bool :=
  (Nat.blt a 2 && Nat.ble 3 c && Nat.blt c 6) || (Nat.blt a 6 && Nat.ble 7 c)

def colStats (rows : List (List ℕ)) (a : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × Bool)
  | 0, _ => []
  | f + 1, c =>
    (lsum (col rows c), usum (col rows c), xsum (col rows c), sq (col rows c),
      lexActive a c && sameCol rows c) :: colStats rows a f (c + 1)

def pairsInit (a : ℕ) : List (List ℕ) → ℕ → List (ℕ × List ℕ × List ℕ)
  | [], _ => []
  | r :: rs, b => (tq a b - nth r a, r, sufmax r) :: pairsInit a rs (b + 1)

def pairsOK (v need : ℕ) : List (ℕ × List ℕ × List ℕ) → Bool
  | [] => true
  | p :: ps =>
    Nat.ble (v * p.2.1.headD 0) p.1 &&
      Nat.ble (p.1 - v * p.2.1.headD 0) (need * p.2.2.headD 0) && pairsOK v need ps

def pairsUpd (v : ℕ) : List (ℕ × List ℕ × List ℕ) → List (ℕ × List ℕ × List ℕ)
  | [] => []
  | p :: ps => (p.1 - v * p.2.1.headD 0, p.2.1.tail, p.2.2.tail) :: pairsUpd v ps

def okF (a c s us xs q dg prev : ℕ) (pairs : List (ℕ × List ℕ × List ℕ))
    (cst : ℕ × ℕ × ℕ × ℕ × Bool) (v : ℕ) : Bool :=
  Nat.ble (s + v) (tS a) && Nat.ble (us + uadd c v) (tU a) && Nat.ble (xs + xadd c v) (tX a) &&
    Nat.ble (q + v * v + (bif Nat.beq c a then v else dg)) (tq a a) &&
    Nat.ble (tS a - (s + v)) (4 * (15 - c)) &&
    Nat.ble ((2 * ((tS a - (s + v)) / (15 - c)) + 1) * (tS a - (s + v)) + (q + v * v) +
      (bif Nat.beq c a then v else dg))
      (tq a a + (15 - c) * (((tS a - (s + v)) / (15 - c)) * ((tS a - (s + v)) / (15 - c) + 1))) &&
    (!(Nat.beq c a) || Nat.beq v (tT a) || Nat.beq v (tT a + 2)) &&
    Nat.ble (cst.1 + v) (tS c) && Nat.ble (cst.2.1 + uadd a v) (tU c) &&
    Nat.ble (cst.2.2.1 + xadd a v) (tX c) && Nat.ble (cst.2.2.2.1 + v * v) (tq c c) &&
    (!cst.2.2.2.2 || Nat.ble v prev) &&
    pairsOK v (tS a - (s + v)) pairs

def finalPair (r : List ℕ) (a : ℕ) : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | rb :: rs, b => Nat.beq (dot r rb + nth r b) (tq a b) && finalPair r a rs (b + 1)

def finalOK (rows : List (List ℕ)) (a : ℕ) (r : List ℕ) : Bool :=
  Nat.beq (lsum r) (tS a) && Nat.beq (usum r) (tU a) && Nat.beq (xsum r) (tX a) &&
    Nat.beq (sq r + nth r a) (tq a a) && finalPair r a rows 0

def genF (rows : List (List ℕ)) (a : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    List (ℕ × List ℕ × List ℕ) → List (ℕ × ℕ × ℕ × ℕ × Bool) → List (List ℕ)
  | 0, _, pre, _, _, _, _, _, _, _, _ => bif finalOK rows a pre then [pre] else []
  | f + 1, c, pre, s, us, xs, q, dg, prev, pairs, cols =>
    [0, 1, 2, 3, 4].flatMap fun v =>
      bif okF a c s us xs q dg prev pairs (cols.headD (0, 0, 0, 0, false)) v then
        genF rows a f (c + 1) (pre ++ [v]) (s + v) (us + uadd c v) (xs + xadd c v) (q + v * v)
          (bif Nat.beq c a then v else dg) v (pairsUpd v pairs) cols.tail
      else []

def preF (rows : List (List ℕ)) (a : ℕ) : List (List ℕ) → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    List (ℕ × List ℕ × List ℕ) → List (ℕ × ℕ × ℕ × ℕ × Bool) → List (List ℕ)
  | [], c, pre, s, us, xs, q, dg, prev, pairs, cols =>
    genF rows a (16 - c) c pre s us xs q dg prev pairs cols
  | r :: rs, c, pre, s, us, xs, q, dg, prev, pairs, cols =>
    bif okF a c s us xs q dg prev pairs (cols.headD (0, 0, 0, 0, false)) (nth r a) then
      preF rows a rs (c + 1) (pre ++ [nth r a]) (s + nth r a) (us + uadd c (nth r a))
        (xs + xadd c (nth r a)) (q + nth r a * nth r a) (bif Nat.beq c a then nth r a else dg)
        (nth r a) (pairsUpd (nth r a) pairs) cols.tail
    else []

def step (rows : List (List ℕ)) : List (List ℕ) :=
  preF rows rows.length rows 0 [] 0 0 0 0 0 0 (pairsInit rows.length rows 0)
    (colStats rows rows.length 16 0)

def dfs : ℕ → List (List ℕ) → Bool
  | 0, _ => true
  | f + 1, rows => (step rows).any fun r => dfs f (rows ++ [r])

end SumSearch

end Conway99
