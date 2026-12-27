module

public import Conway99.GramRank
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace GramSearch

structure Spec where
  n : ℕ
  typ : ℕ → ℕ
  nrm : ℕ → ℤ
  val : ℕ → ℕ → List ℤ
  cls : ℕ → ℤ
  m : ℤ
  lastC : ℕ
  wt : ℕ → ℕ → ℤ → ℕ

inductive Kind where
  | basis : Kind
  | dep : ℤ → List ℤ → Kind
deriving DecidableEq, Repr

structure State where
  rows : List (List ℤ)
  kinds : List Kind
  basis : List ℕ
  Q : List (List ℤ)
  D : ℤ
  key : ℕ
  slack : List ℤ
  cacc : List ℤ
  sacc : List ℤ
deriving DecidableEq, Repr

def dot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def ent (rows : List (List ℤ)) (a b : ℕ) : ℤ :=
  if b ≤ a then (rows.getD a []).getD b 0 else (rows.getD b []).getD a 0

def prod : List (List ℤ) → List (List ℤ)
  | [] => [[]]
  | vs :: rest => vs.flatMap fun v => (prod rest).map fun g => v :: g

def buildRow (S : Spec) (τ : ℕ) : List Kind → ℕ → List ℤ → List ℤ → Option (List ℤ)
  | [], _, _, _ => some []
  | Kind.basis :: ks, t, gv :: grest, g => (buildRow S τ ks (t + 1) grest g).map (gv :: ·)
  | Kind.basis :: _, _, [], _ => none
  | Kind.dep Dt xt :: ks, t, grest, g =>
      if dot xt g % Dt = 0 ∧ dot xt g / Dt ∈ S.val τ (S.typ t) then
        (buildRow S τ ks (t + 1) grest g).map (dot xt g / Dt :: ·)
      else none

def extendQ (Q : List (List ℤ)) (x : List ℤ) (D res : ℤ) : List (List ℤ) :=
  (List.zipWith
    (fun qrow xi => (List.zipWith (fun q xj => (res * q + xi * xj) / D) qrow x) ++ [-xi]) Q x) ++
    [x.map (fun v => -v) ++ [D]]

def qent (Q : List (List ℤ)) (i j : ℕ) : ℤ := (Q.getD i []).getD j 0

def checkInv (rows : List (List ℤ)) (basis : List ℕ) (Q : List (List ℤ)) (D : ℤ) : Bool :=
  decide (D ≠ 0) && (List.range 4).all fun i => (List.range 4).all fun j =>
    decide (dot ((List.range 4).map fun l => ent rows (basis.getD i 0) (basis.getD l 0))
      ((List.range 4).map fun l => qent Q l j) = if i = j then D else 0)

def keyOf (S : Spec) (τ : ℕ) : List ℤ → ℕ → ℕ
  | [], _ => 0
  | v :: vs, t => S.wt τ (S.typ t) v + keyOf S τ vs (t + 1)

def cdot (S : Spec) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | v :: vs, t => S.cls (S.typ t) * v + cdot S vs (t + 1)

def formG (rows : List (List ℤ)) (idx : List ℕ) (coef : List ℤ) : ℤ :=
  dot coef (idx.map fun a => dot coef (idx.map fun b => ent rows a b))

def sqsum : List ℤ → ℤ
  | [] => 0
  | v :: vs => v * v + sqsum vs

def allowed (S : Spec) (st : State) (s : ℕ) : List (List ℤ) :=
  if s = S.lastC then st.basis.map fun b => [-(S.cls (S.typ s) * st.cacc.getD b 0)]
  else if s + 1 = S.n then st.basis.map fun b => [-(st.sacc.getD b 0)]
  else st.basis.map fun b =>
    (S.val (S.typ s) (S.typ b)).filter fun v => v * v ≤ S.nrm (S.typ s) * S.nrm (S.typ b)

def xOf (Q : List (List ℤ)) (g : List ℤ) : List ℤ :=
  (List.range g.length).map fun j => dot g ((List.range g.length).map fun i => qent Q i j)

def cands4 (Q : List (List ℤ)) (target : ℤ) (A0 A1 A2 A3 : List ℤ) : List (List ℤ) :=
  A0.foldr (fun a acc0 =>
    (fun s1 lb lc ld =>
      A1.foldr (fun b acc1 =>
        (fun s2 lc2 ld2 =>
          A2.foldr (fun c acc2 =>
            (fun s3 ld3 =>
              A3.foldr (fun d acc3 =>
                if s3 + d * (ld3 + qent Q 3 3 * d) = target then [a, b, c, d] :: acc3 else acc3)
                acc2)
            (s2 + c * (lc2 + qent Q 2 2 * c)) (ld2 + (qent Q 2 3 + qent Q 3 2) * c)) acc1)
        (s1 + b * (lb + qent Q 1 1 * b)) (lc + (qent Q 1 2 + qent Q 2 1) * b)
        (ld + (qent Q 1 3 + qent Q 3 1) * b)) acc0)
    (qent Q 0 0 * a * a) ((qent Q 0 1 + qent Q 1 0) * a) ((qent Q 0 2 + qent Q 2 0) * a)
    ((qent Q 0 3 + qent Q 3 0) * a)) []

def candList (S : Spec) (st : State) (s : ℕ) : List (List ℤ) :=
  if st.basis.length = 4 then
    cands4 st.Q (S.nrm (S.typ s) * st.D) ((allowed S st s).getD 0 []) ((allowed S st s).getD 1 [])
      ((allowed S st s).getD 2 []) ((allowed S st s).getD 3 [])
  else prod (allowed S st s)

def mkState (S : Spec) (st : State) (s : ℕ) (row : List ℤ) (kind : Kind) (basis : List ℕ)
    (Q : List (List ℤ)) (D : ℤ) : State :=
  { rows := st.rows ++ [row ++ [S.nrm (S.typ s)]]
    kinds := st.kinds ++ [kind]
    basis := basis
    Q := Q
    D := D
    key := keyOf S (S.typ s) row 0
    slack := List.zipWith (fun a v => a - v * v) st.slack row ++
      [S.m * S.nrm (S.typ s) - S.nrm (S.typ s) * S.nrm (S.typ s) - sqsum row]
    cacc := List.zipWith (fun a v => a + S.cls (S.typ s) * v) st.cacc row ++
      [cdot S row 0 + S.cls (S.typ s) * S.nrm (S.typ s)]
    sacc := List.zipWith (fun a v => a + v) st.sacc row ++ [row.sum + S.nrm (S.typ s)] }

def okKey (S : Spec) (st : State) (s : ℕ) (row : List ℤ) : Bool :=
  !(decide (s ≠ 0 ∧ S.typ (s - 1) = S.typ s ∧ keyOf S (S.typ s) row 0 < st.key))

def okTF (S : Spec) (s : ℕ) (row : List ℤ) : Bool :=
  !(decide (S.m * S.nrm (S.typ s) < sqsum row + S.nrm (S.typ s) * S.nrm (S.typ s)))

def okSlack (st : State) (row : List ℤ) : Bool :=
  !((List.zipWith (fun a v => a - v * v) st.slack row).any fun v => decide (v < 0))

def okC (S : Spec) (st : State) (s : ℕ) (row : List ℤ) : Bool :=
  !(decide (s = S.lastC) &&
    (((List.zipWith (fun a v => a + S.cls (S.typ s) * v) st.cacc row).any fun v => decide (v ≠ 0)) ||
      decide (cdot S row 0 + S.cls (S.typ s) * S.nrm (S.typ s) ≠ 0)))

def okC2 (S : Spec) (s : ℕ) (row : List ℤ) : Bool :=
  !(decide (S.lastC < s ∧ cdot S row 0 ≠ 0))

def okSum (S : Spec) (st : State) (s : ℕ) (row : List ℤ) : Bool :=
  !(decide (s + 1 = S.n) &&
    (((List.zipWith (fun a v => a + v) st.sacc row).any fun v => decide (v ≠ 0)) ||
      decide (row.sum + S.nrm (S.typ s) ≠ 0)))

def rowOK (S : Spec) (st : State) (s : ℕ) (row : List ℤ) : Bool :=
  okKey S st s row && okTF S s row && okSlack st row && okC S st s row && okC2 S s row &&
    okSum S st s row

def stepOne (S : Spec) (st : State) (s : ℕ) (g : List ℤ) : Option (Option State) :=
  if st.basis.length = 4 ∧ S.nrm (S.typ s) * st.D - dot (xOf st.Q g) g ≠ 0 then none
  else
  match buildRow S (S.typ s) st.kinds 0 g g with
  | none => none
  | some row =>
    if rowOK S st s row = false then none else
    if st.basis.length = 4 then
      some (some (mkState S st s row (Kind.dep st.D (xOf st.Q g)) st.basis st.Q st.D))
    else
      if formG (st.rows ++ [row ++ [S.nrm (S.typ s)]]) (st.basis ++ [s])
          (xOf st.Q g ++ [-st.D]) < 0 then none else
      if formG (st.rows ++ [row ++ [S.nrm (S.typ s)]]) (st.basis ++ [s])
          (xOf st.Q g ++ [-st.D]) = 0 then
        if st.D = 0 then some none else
        some (some (mkState S st s row (Kind.dep st.D (xOf st.Q g)) st.basis st.Q st.D))
      else
        if st.basis.length = 3 ∧ checkInv (st.rows ++ [row ++ [S.nrm (S.typ s)]]) (st.basis ++ [s])
            (extendQ st.Q (xOf st.Q g) st.D (S.nrm (S.typ s) * st.D - dot (xOf st.Q g) g))
            (S.nrm (S.typ s) * st.D - dot (xOf st.Q g) g) = false then some none
        else
        some (some (mkState S st s row Kind.basis (st.basis ++ [s])
          (extendQ st.Q (xOf st.Q g) st.D (S.nrm (S.typ s) * st.D - dot (xOf st.Q g) g))
          (S.nrm (S.typ s) * st.D - dot (xOf st.Q g) g)))

def succ (S : Spec) (st : State) (s : ℕ) : List (Option State) :=
  (candList S st s).filterMap (stepOne S st s)

def dfs (S : Spec) : ℕ → ℕ → State → Bool
  | 0, _, _ => true
  | f + 1, s, st => (succ S st s).any fun o =>
      match o with
      | none => true
      | some st' => dfs S f (s + 1) st'

def init : State :=
  { rows := [], kinds := [], basis := [], Q := [], D := 1, key := 0, slack := [], cacc := [],
    sacc := [] }

def dfsOpt (S : Spec) (f s : ℕ) (o : Option State) : Bool :=
  match o with
  | none => true
  | some st => dfs S f s st

end GramSearch

end Conway99
