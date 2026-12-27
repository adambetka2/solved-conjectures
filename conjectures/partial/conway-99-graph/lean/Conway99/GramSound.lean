module

public import Conway99.GramSearch

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace GramSearch

theorem dot_nil_right (l : List ℤ) : dot l [] = 0 := by
  cases l <;> rfl

theorem dot_append (x y x' y' : List ℤ) (h : x.length = y.length) :
    dot (x ++ x') (y ++ y') = dot x y + dot x' y' := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [dot]
    | cons b bs => simp at h
  | cons a as ih =>
    cases y with
    | nil => simp at h
    | cons b bs =>
      simp only [List.cons_append, dot]
      rw [ih bs (by simpa using h)]
      ring

theorem dot_append_of_le (x l l' : List ℤ) (h : x.length ≤ l.length) :
    dot x (l ++ l') = dot x l := by
  induction x generalizing l with
  | nil => rfl
  | cons a as ih =>
    cases l with
    | nil => simp at h
    | cons b bs =>
      simp only [List.cons_append, dot]
      rw [ih bs (by simpa using h)]

theorem sqsum_append (l l' : List ℤ) : sqsum (l ++ l') = sqsum l + sqsum l' := by
  induction l with
  | nil => simp [sqsum]
  | cons a as ih =>
    simp only [List.cons_append, sqsum, ih]
    ring

theorem sqsum_nonneg (l : List ℤ) : 0 ≤ sqsum l := by
  induction l with
  | nil => simp [sqsum]
  | cons a as ih =>
    simp only [sqsum]
    nlinarith [mul_self_nonneg a]

theorem sqsum_range_succ (f : ℕ → ℤ) (k : ℕ) :
    sqsum ((List.range (k + 1)).map f) = sqsum ((List.range k).map f) + f k * f k := by
  rw [List.range_succ, List.map_append, sqsum_append]
  simp [sqsum]

theorem sqsum_range_mono (f : ℕ → ℤ) (k n : ℕ) (h : k ≤ n) :
    sqsum ((List.range k).map f) ≤ sqsum ((List.range n).map f) := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this
    exact le_refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with h1 | h1
    · subst h1
      exact le_refl _
    · have := ih (by omega)
      rw [sqsum_range_succ]
      nlinarith [mul_self_nonneg (f n)]

theorem dot_range_succ (c f : ℕ → ℤ) (k : ℕ) :
    dot ((List.range (k + 1)).map c) ((List.range (k + 1)).map f) =
      dot ((List.range k).map c) ((List.range k).map f) + c k * f k := by
  rw [List.range_succ, List.map_append, List.map_append, dot_append _ _ _ _ (by simp)]
  simp [dot]

theorem dot_range_tail (c f : ℕ → ℤ) (k n : ℕ) (h : k ≤ n) (hc : ∀ u, k ≤ u → u < n → c u = 0) :
    dot ((List.range n).map c) ((List.range n).map f) =
      dot ((List.range k).map c) ((List.range k).map f) := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with h1 | h1
    · subst h1
      rfl
    · rw [dot_range_succ, ih (by omega) (fun u hu hn => hc u hu (by omega)),
        hc n (by omega) (by omega)]
      ring

theorem sum_range_succ' (f : ℕ → ℤ) (k : ℕ) :
    ((List.range (k + 1)).map f).sum = ((List.range k).map f).sum + f k := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem zipWith_map_range (h : ℤ → ℤ → ℤ) (A B : ℕ → ℤ) (k : ℕ) :
    List.zipWith h ((List.range k).map A) ((List.range k).map B) =
      (List.range k).map fun t => h (A t) (B t) := by
  rw [List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]

theorem cdot_eq_dot (S : Spec) (f : ℕ → ℤ) (t len : ℕ) :
    cdot S ((List.range' t len).map f) t =
      dot ((List.range' t len).map fun u => S.cls (S.typ u)) ((List.range' t len).map f) := by
  induction len generalizing t with
  | zero => rfl
  | succ len ih =>
    simp only [List.range'_succ, List.map_cons, cdot, dot]
    rw [ih (t + 1)]

structure Model (S : Spec) (G : ℕ → ℕ → ℤ) : Prop where
  symm : ∀ a b, G a b = G b a
  diag : ∀ a, a < S.n → G a a = S.nrm (S.typ a)
  vals : ∀ a b, a < S.n → b < S.n → a ≠ b → G a b ∈ S.val (S.typ a) (S.typ b)
  cs : ∀ a b, a < S.n → b < S.n → G a b * G a b ≤ G a a * G b b
  psd : ∀ (idx : List ℕ) (coef : List ℤ), (∀ a ∈ idx, a < S.n) →
    0 ≤ dot coef (idx.map fun a => dot coef (idx.map fun b => G a b))
  iso : ∀ (idx : List ℕ) (coef : List ℤ), (∀ a ∈ idx, a < S.n) →
    dot coef (idx.map fun a => dot coef (idx.map fun b => G a b)) = 0 →
    ∀ u, u < S.n → dot coef (idx.map fun a => G u a) = 0
  rank : ∀ (b0 b1 b2 b3 : ℕ) (Q : List (List ℤ)) (D : ℤ), b0 < S.n → b1 < S.n → b2 < S.n →
    b3 < S.n → D ≠ 0 →
    (∀ i j, i < 4 → j < 4 →
      dot ((List.range 4).map fun l => G ([b0, b1, b2, b3].getD i 0) ([b0, b1, b2, b3].getD l 0))
        ((List.range 4).map fun l => qent Q l j) = if i = j then D else 0) →
    ∀ s u, s < S.n → u < S.n →
      D * G s u = dot (xOf Q [G s b0, G s b1, G s b2, G s b3]) [G u b0, G u b1, G u b2, G u b3]
  tf : ∀ a, a < S.n → sqsum ((List.range S.n).map fun u => G a u) = S.m * G a a
  sum0 : ∀ a, a < S.n → ((List.range S.n).map fun u => G u a).sum = 0
  csum : ∀ a, a < S.n →
    dot ((List.range S.n).map fun u => S.cls (S.typ u)) ((List.range S.n).map fun u => G u a) = 0
  clsTail : ∀ u, u < S.n → S.lastC < u → S.cls (S.typ u) = 0
  clsLast : S.lastC < S.n → S.cls (S.typ S.lastC) * S.cls (S.typ S.lastC) = 1
  keys : ∀ a, 0 < a → a < S.n → S.typ (a - 1) = S.typ a →
    keyOf S (S.typ (a - 1)) ((List.range (a - 1)).map (G (a - 1))) 0 ≤
      keyOf S (S.typ a) ((List.range a).map (G a)) 0

def bidx : List Kind → ℕ → List ℕ
  | [], _ => []
  | Kind.basis :: ks, t => t :: bidx ks (t + 1)
  | Kind.dep _ _ :: ks, t => bidx ks (t + 1)

structure Inv (S : Spec) (G : ℕ → ℕ → ℤ) (s : ℕ) (st : State) : Prop where
  rows : st.rows = (List.range s).map fun a => (List.range (a + 1)).map (G a)
  klen : st.kinds.length = s
  basis : st.basis = bidx st.kinds 0
  blen : st.basis.length ≤ 4
  deps : ∀ t Dt xt, st.kinds[t]? = some (Kind.dep Dt xt) →
    Dt ≠ 0 ∧ xt.length ≤ st.basis.length ∧
      ∀ u, u < S.n → Dt * G u t = dot xt (st.basis.map (G u))
  qfact : st.basis.length = 4 → st.D ≠ 0 ∧ ∀ i j, i < 4 → j < 4 →
    dot ((List.range 4).map fun l => G (st.basis.getD i 0) (st.basis.getD l 0))
      ((List.range 4).map fun l => qent st.Q l j) = if i = j then st.D else 0
  key : 0 < s → st.key = keyOf S (S.typ (s - 1)) ((List.range (s - 1)).map (G (s - 1))) 0
  slack : st.slack = (List.range s).map fun t =>
    S.m * G t t - sqsum ((List.range s).map (G t))
  cacc : st.cacc = (List.range s).map fun t =>
    dot ((List.range s).map fun u => S.cls (S.typ u)) ((List.range s).map fun u => G u t)
  sacc : st.sacc = (List.range s).map fun t => ((List.range s).map fun u => G u t).sum
  bmem : ∀ b ∈ st.basis, b < s

theorem buildRow_true (S : Spec) (G : ℕ → ℕ → ℤ) (s : ℕ) (g : List ℤ) (ks : List Kind) (t : ℕ)
    (hdep : ∀ j Dt xt, ks[j]? = some (Kind.dep Dt xt) →
      Dt ≠ 0 ∧ Dt * G s (t + j) = dot xt g ∧ G s (t + j) ∈ S.val (S.typ s) (S.typ (t + j))) :
    buildRow S (S.typ s) ks t ((bidx ks t).map (G s)) g =
      some ((List.range' t ks.length).map (G s)) := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    have hrec := ih (t + 1) (fun j Dt xt hj => by
      have := hdep (j + 1) Dt xt (by simpa using hj)
      rw [show t + (j + 1) = t + 1 + j by omega] at this
      exact this)
    cases k with
    | basis =>
      simp only [bidx, List.map_cons, buildRow, hrec, Option.map_some, List.length_cons,
        List.range'_succ]
    | dep Dt xt =>
      obtain ⟨hD, hrel, hmem⟩ := hdep 0 Dt xt (by simp)
      rw [Nat.add_zero] at hrel hmem
      have h1 : dot xt g % Dt = 0 := by
        rw [← hrel]
        exact Int.mul_emod_right Dt _
      have h2 : dot xt g / Dt = G s t := by
        rw [← hrel]
        exact Int.mul_ediv_cancel_left _ hD
      simp only [bidx, buildRow, h1, h2, hmem, and_self, ↓reduceIte, hrec, Option.map_some,
        List.length_cons, List.range'_succ, List.map_cons]

theorem bidx_append_basis (ks : List Kind) (t : ℕ) :
    bidx (ks ++ [Kind.basis]) t = bidx ks t ++ [t + ks.length] := by
  induction ks generalizing t with
  | nil => simp [bidx]
  | cons k ks ih =>
    cases k with
    | basis =>
      simp only [List.cons_append, bidx, ih, List.length_cons]
      rw [show t + 1 + ks.length = t + (ks.length + 1) by omega]
    | dep D x =>
      simp only [List.cons_append, bidx, ih, List.length_cons]
      rw [show t + 1 + ks.length = t + (ks.length + 1) by omega]

theorem bidx_append_dep (ks : List Kind) (t : ℕ) (D : ℤ) (x : List ℤ) :
    bidx (ks ++ [Kind.dep D x]) t = bidx ks t := by
  induction ks generalizing t with
  | nil => simp [bidx]
  | cons k ks ih =>
    cases k with
    | basis => simp only [List.cons_append, bidx, ih]
    | dep D' x' => simp only [List.cons_append, bidx, ih]

section Step

variable {S : Spec} {G : ℕ → ℕ → ℤ} {s : ℕ} {st : State}

theorem trueRow_build (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) :
    buildRow S (S.typ s) st.kinds 0 (st.basis.map (G s)) (st.basis.map (G s)) =
      some ((List.range s).map (G s)) := by
  have h := buildRow_true S G s (st.basis.map (G s)) st.kinds 0 (fun j Dt xt hj => by
    obtain ⟨hD, _, hrel⟩ := hI.deps j Dt xt hj
    have hjs : j < s := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      rw [hI.klen] at this
      exact this
    rw [Nat.zero_add]
    exact ⟨hD, hrel s hs, hM.vals s j hs (by omega) (by omega)⟩)
  rw [← hI.basis, hI.klen, ← List.range_eq_range'] at h
  exact h

theorem okKey_true (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) :
    okKey S st s ((List.range s).map (G s)) = true := by
  simp only [okKey, Bool.not_eq_true', decide_eq_false_iff_not]
  rintro ⟨h0, ht, hlt⟩
  have hpos : 0 < s := Nat.pos_of_ne_zero h0
  have hk := hI.key hpos
  have hle := hM.keys s hpos hs ht
  rw [hk] at hlt
  exact absurd hlt (not_lt.mpr hle)

theorem okTF_true (hM : Model S G) (hs : s < S.n) :
    okTF S s ((List.range s).map (G s)) = true := by
  simp only [okTF, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  have tf := hM.tf s hs
  have mono := sqsum_range_mono (G s) (s + 1) S.n (by omega)
  rw [sqsum_range_succ] at mono
  rw [← hM.diag s hs]
  linarith

theorem okSlack_true (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) :
    okSlack st ((List.range s).map (G s)) = true := by
  simp only [okSlack, Bool.not_eq_true']
  rw [hI.slack, zipWith_map_range, List.any_eq_false]
  intro v hv
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  simp only [decide_eq_true_eq, not_lt]
  have tf := hM.tf t (by omega)
  have mono := sqsum_range_mono (G t) (s + 1) S.n (by omega)
  rw [sqsum_range_succ] at mono
  rw [hM.symm s t]
  linarith

theorem cdot_trueRow (S : Spec) (G : ℕ → ℕ → ℤ) (s : ℕ) :
    cdot S ((List.range s).map (G s)) 0 =
      dot ((List.range s).map fun u => S.cls (S.typ u)) ((List.range s).map (G s)) := by
  have h := cdot_eq_dot S (G s) 0 s
  rw [← List.range_eq_range'] at h
  exact h

theorem map_symm_row (hM : Model S G) (k : ℕ) :
    (List.range k).map (fun u => G u s) = (List.range k).map (G s) :=
  List.map_congr_left fun u _ => hM.symm u s

theorem okC_true (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) :
    okC S st s ((List.range s).map (G s)) = true := by
  by_cases hl : s = S.lastC
  · have htail : ∀ u, s + 1 ≤ u → u < S.n → S.cls (S.typ u) = 0 :=
      fun u hu hn => hM.clsTail u hn (by omega)
    have hcol : ∀ t, t < S.n →
        dot ((List.range s).map fun u => S.cls (S.typ u)) ((List.range s).map fun u => G u t) +
          S.cls (S.typ s) * G s t = 0 := by
      intro t ht
      have h := hM.csum t ht
      rw [dot_range_tail (fun u => S.cls (S.typ u)) (fun u => G u t) (s + 1) S.n (by omega) htail,
        dot_range_succ] at h
      exact h
    simp only [okC, hl, decide_true, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not, not_not]
    rw [← hl]
    constructor
    · rw [hI.cacc, zipWith_map_range, List.any_eq_false]
      intro v hv
      simp only [List.mem_map, List.mem_range] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      simp only [decide_eq_true_eq, not_not]
      exact hcol t (by omega)
    · rw [cdot_trueRow, ← hM.diag s hs, ← map_symm_row hM s]
      exact hcol s hs
  · simp [okC, hl]

theorem okC2_true (hM : Model S G) (hs : s < S.n) :
    okC2 S s ((List.range s).map (G s)) = true := by
  simp only [okC2, Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_not]
  intro hl
  have h := hM.csum s hs
  rw [dot_range_tail (fun u => S.cls (S.typ u)) (fun u => G u s) s S.n (by omega)
    (fun u hu hn => hM.clsTail u hn (by omega)), map_symm_row hM s] at h
  rw [cdot_trueRow]
  exact h

theorem okSum_true (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) :
    okSum S st s ((List.range s).map (G s)) = true := by
  by_cases hl : s + 1 = S.n
  · have hcol : ∀ t, t < S.n → ((List.range s).map fun u => G u t).sum + G s t = 0 := by
      intro t ht
      have h := hM.sum0 t ht
      rw [← hl, sum_range_succ'] at h
      exact h
    simp only [okSum, hl, decide_true, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not, not_not]
    constructor
    · rw [hI.sacc, zipWith_map_range, List.any_eq_false]
      intro v hv
      simp only [List.mem_map, List.mem_range] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      simp only [decide_eq_true_eq, not_not]
      exact hcol t (by omega)
    · rw [← hM.diag s hs, ← map_symm_row hM s]
      exact hcol s hs
  · simp [okSum, hl]

theorem rowOK_true (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) :
    rowOK S st s ((List.range s).map (G s)) = true := by
  simp only [rowOK, okKey_true hM hI hs, okTF_true hM hs, okSlack_true hM hI hs,
    okC_true hM hI hs, okC2_true hM hs, okSum_true hM hI hs, Bool.and_self]

theorem map_range_succ {α : Type} (F : ℕ → α) (k : ℕ) :
    (List.range (k + 1)).map F = (List.range k).map F ++ [F k] := by
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem getD_map_range {α : Type} (F : ℕ → α) (k b : ℕ) (d : α) (hb : b < k) :
    ((List.range k).map F).getD b d = F b := by
  simp [List.getD_eq_getElem?_getD, hb]

theorem ent_true (hM : Model S G) (k a b : ℕ) (ha : a < k) (hb : b < k) :
    ent ((List.range k).map fun a => (List.range (a + 1)).map (G a)) a b = G a b := by
  unfold ent
  by_cases hba : b ≤ a
  · simp only [hba, ↓reduceIte]
    rw [getD_map_range _ k a [] ha, getD_map_range _ (a + 1) b 0 (by omega)]
  · simp only [hba, ↓reduceIte]
    rw [getD_map_range _ k b [] hb, getD_map_range _ (b + 1) a 0 (by omega)]
    exact hM.symm b a

theorem rows_succ (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) :
    st.rows ++ [(List.range s).map (G s) ++ [S.nrm (S.typ s)]] =
      (List.range (s + 1)).map fun a => (List.range (a + 1)).map (G a) := by
  rw [map_range_succ (fun a => (List.range (a + 1)).map (G a)) s, map_range_succ (G s) s,
    hM.diag s hs, hI.rows]

theorem mkState_inv (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) (kind : Kind)
    (basis' : List ℕ) (Q' : List (List ℤ)) (D' : ℤ)
    (hb : basis' = bidx (st.kinds ++ [kind]) 0) (hbl : basis'.length ≤ 4)
    (hdeps : ∀ t Dt xt, (st.kinds ++ [kind])[t]? = some (Kind.dep Dt xt) →
      Dt ≠ 0 ∧ xt.length ≤ basis'.length ∧
        ∀ u, u < S.n → Dt * G u t = dot xt (basis'.map (G u)))
    (hq : basis'.length = 4 → D' ≠ 0 ∧ ∀ i j, i < 4 → j < 4 →
      dot ((List.range 4).map fun l => G (basis'.getD i 0) (basis'.getD l 0))
        ((List.range 4).map fun l => qent Q' l j) = if i = j then D' else 0)
    (hbm : ∀ b ∈ basis', b < s + 1) :
    Inv S G (s + 1) (mkState S st s ((List.range s).map (G s)) kind basis' Q' D') where
  rows := rows_succ hM hI hs
  klen := by simp [mkState, hI.klen]
  basis := hb
  blen := hbl
  deps := hdeps
  qfact := hq
  key := fun _ => by simp [mkState]
  slack := by
    simp only [mkState]
    rw [hI.slack, zipWith_map_range,
      map_range_succ (fun t => S.m * G t t - sqsum ((List.range (s + 1)).map (G t))) s]
    congr 1
    · refine List.map_congr_left fun t _ => ?_
      rw [sqsum_range_succ, hM.symm s t]
      ring
    · rw [sqsum_range_succ, hM.diag s hs]
      ring_nf
  cacc := by
    simp only [mkState]
    rw [hI.cacc, zipWith_map_range,
      map_range_succ (fun t => dot ((List.range (s + 1)).map fun u => S.cls (S.typ u))
        ((List.range (s + 1)).map fun u => G u t)) s]
    congr 1
    · refine List.map_congr_left fun t _ => ?_
      rw [dot_range_succ]
    · rw [dot_range_succ, cdot_trueRow, map_symm_row hM s, hM.diag s hs]
  sacc := by
    simp only [mkState]
    rw [hI.sacc, zipWith_map_range,
      map_range_succ (fun t => ((List.range (s + 1)).map fun u => G u t).sum) s]
    congr 1
    · refine List.map_congr_left fun t _ => ?_
      rw [sum_range_succ']
    · rw [sum_range_succ', map_symm_row hM s, hM.diag s hs]
  bmem := hbm

theorem list_four {α : Type} (l : List α) (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

theorem rel4 (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) (h4 : st.basis.length = 4) :
    st.D ≠ 0 ∧ ∀ v u, v < S.n → u < S.n →
      st.D * G v u = dot (xOf st.Q (st.basis.map (G v))) (st.basis.map (G u)) := by
  obtain ⟨b0, b1, b2, b3, hb⟩ := list_four st.basis h4
  obtain ⟨hD, hQ⟩ := hI.qfact h4
  have hbm := hI.bmem
  rw [hb] at hQ hbm ⊢
  refine ⟨hD, fun v u hv hu => ?_⟩
  have h0 := hbm b0 (by simp)
  have h1 := hbm b1 (by simp)
  have h2 := hbm b2 (by simp)
  have h3 := hbm b3 (by simp)
  exact hM.rank b0 b1 b2 b3 st.Q st.D (by omega) (by omega) (by omega) (by omega) hD hQ v u hv hu

theorem xOf_length (Q : List (List ℤ)) (g : List ℤ) : (xOf Q g).length = g.length := by
  simp [xOf]

theorem formG_true (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) (coef : List ℤ) :
    formG (st.rows ++ [(List.range s).map (G s) ++ [S.nrm (S.typ s)]]) (st.basis ++ [s]) coef =
      dot coef ((st.basis ++ [s]).map fun a =>
        dot coef ((st.basis ++ [s]).map fun b => G a b)) := by
  rw [rows_succ hM hI hs]
  unfold formG
  have hmem : ∀ a ∈ st.basis ++ [s], a < s + 1 := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · have := hI.bmem a h
      omega
    · simp at h
      omega
  congr 1
  refine List.map_congr_left fun a ha => ?_
  congr 1
  refine List.map_congr_left fun b hb => ?_
  exact ent_true hM (s + 1) a b (hmem a ha) (hmem b hb)

theorem rel_of_form_zero (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) (x : List ℤ)
    (hx : x.length = st.basis.length)
    (h0 : dot (x ++ [-st.D]) ((st.basis ++ [s]).map fun a =>
      dot (x ++ [-st.D]) ((st.basis ++ [s]).map fun b => G a b)) = 0) :
    ∀ u, u < S.n → st.D * G u s = dot x (st.basis.map (G u)) := by
  intro u hu
  have hmem : ∀ a ∈ st.basis ++ [s], a < S.n := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · have := hI.bmem a h
      omega
    · simp at h
      omega
  have h := hM.iso (st.basis ++ [s]) (x ++ [-st.D]) hmem h0 u hu
  rw [List.map_append, dot_append _ _ _ _ (by simp [hx])] at h
  simp only [List.map_cons, List.map_nil, dot] at h
  linarith

theorem checkInv_true (rows : List (List ℤ)) (basis : List ℕ) (Q : List (List ℤ)) (D : ℤ)
    (h : checkInv rows basis Q D = true) :
    D ≠ 0 ∧ ∀ i j, i < 4 → j < 4 →
      dot ((List.range 4).map fun l => ent rows (basis.getD i 0) (basis.getD l 0))
        ((List.range 4).map fun l => qent Q l j) = if i = j then D else 0 := by
  simp only [checkInv, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun i j hi hj => h.2 i hi j hj⟩

theorem getD_lt (l : List ℕ) (k i : ℕ) (hk : 0 < k) (h : ∀ b ∈ l, b < k) : l.getD i 0 < k := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : l[i]? with
  | none => simpa using hk
  | some b =>
    have := List.mem_of_getElem? hget
    simpa using h b this

theorem stepOne_true (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) :
    ∃ o, stepOne S st s (st.basis.map (G s)) = some o ∧
      (o = none ∨ ∃ st', o = some st' ∧ Inv S G (s + 1) st') := by
  have hxl : (xOf st.Q (st.basis.map (G s))).length = st.basis.length := by
    rw [xOf_length, List.length_map]
  have holdmem : ∀ b ∈ st.basis, b < s + 1 := fun b hb => by
    have := hI.bmem b hb
    omega
  by_cases h4 : st.basis.length = 4
  · obtain ⟨hD, hrel⟩ := rel4 hM hI hs h4
    have hres : S.nrm (S.typ s) * st.D - dot (xOf st.Q (st.basis.map (G s))) (st.basis.map (G s)) = 0 := by
      have := hrel s s hs hs
      rw [hM.diag s hs] at this
      linarith
    refine ⟨_, ?_, Or.inr ⟨_, rfl, mkState_inv hM hI hs (Kind.dep st.D (xOf st.Q (st.basis.map (G s))))
      st.basis st.Q st.D ?_ hI.blen ?_ hI.qfact holdmem⟩⟩
    · simp only [stepOne, h4, hres, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        trueRow_build hM hI hs, rowOK_true hM hI hs, Bool.true_eq_false]
    · rw [bidx_append_dep]
      exact hI.basis
    · intro t Dt xt ht
      by_cases hts : t < st.kinds.length
      · rw [List.getElem?_append_left hts] at ht
        exact hI.deps t Dt xt ht
      · have hlen := (List.getElem?_eq_some_iff.mp ht).1
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hteq : t = st.kinds.length := by omega
        subst hteq
        rw [List.getElem?_concat_length] at ht
        injection ht with ht
        injection ht with h1 h2
        subst h1 h2
        refine ⟨hD, le_of_eq hxl, fun u hu => ?_⟩
        rw [hI.klen, hM.symm u s]
        exact hrel s u hs hu
  · have hlt : st.basis.length < 4 := lt_of_le_of_ne hI.blen h4
    have hF := formG_true hM hI hs (xOf st.Q (st.basis.map (G s)) ++ [-st.D])
    have hpsd : 0 ≤ formG (st.rows ++ [(List.range s).map (G s) ++ [S.nrm (S.typ s)]])
        (st.basis ++ [s]) (xOf st.Q (st.basis.map (G s)) ++ [-st.D]) := by
      rw [hF]
      refine hM.psd _ _ fun a ha => ?_
      rcases List.mem_append.mp ha with h | h
      · have := hI.bmem a h
        omega
      · simp at h
        omega
    by_cases hz : formG (st.rows ++ [(List.range s).map (G s) ++ [S.nrm (S.typ s)]])
        (st.basis ++ [s]) (xOf st.Q (st.basis.map (G s)) ++ [-st.D]) = 0
    · by_cases hD0 : st.D = 0
      · refine ⟨none, ?_, Or.inl rfl⟩
        simp only [stepOne, h4, false_and, ↓reduceIte, trueRow_build hM hI hs,
          rowOK_true hM hI hs, Bool.true_eq_false, hz, lt_self_iff_false]
        simp only [hD0, ↓reduceIte]
      · have hrel := rel_of_form_zero hM hI hs _ hxl (by rw [← hF]; exact hz)
        refine ⟨_, ?_, Or.inr ⟨_, rfl, mkState_inv hM hI hs
          (Kind.dep st.D (xOf st.Q (st.basis.map (G s)))) st.basis st.Q st.D ?_ hI.blen ?_
          (fun h => absurd h h4) holdmem⟩⟩
        · simp only [stepOne, h4, false_and, ↓reduceIte, trueRow_build hM hI hs,
            rowOK_true hM hI hs, Bool.true_eq_false, hz, lt_self_iff_false]
          simp only [hD0, ↓reduceIte]
        · rw [bidx_append_dep]
          exact hI.basis
        · intro t Dt xt ht
          by_cases hts : t < st.kinds.length
          · rw [List.getElem?_append_left hts] at ht
            exact hI.deps t Dt xt ht
          · have hlen := (List.getElem?_eq_some_iff.mp ht).1
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            have hteq : t = st.kinds.length := by omega
            subst hteq
            rw [List.getElem?_concat_length] at ht
            injection ht with ht
            injection ht with h1 h2
            subst h1 h2
            refine ⟨hD0, le_of_eq hxl, fun u hu => ?_⟩
            rw [hI.klen]
            exact hrel u hu
    · have hpos : ¬ formG (st.rows ++ [(List.range s).map (G s) ++ [S.nrm (S.typ s)]])
          (st.basis ++ [s]) (xOf st.Q (st.basis.map (G s)) ++ [-st.D]) < 0 := not_lt.mpr hpsd
      by_cases hchk : st.basis.length = 3 ∧
          checkInv (st.rows ++ [(List.range s).map (G s) ++ [S.nrm (S.typ s)]]) (st.basis ++ [s])
            (extendQ st.Q (xOf st.Q (st.basis.map (G s))) st.D
              (S.nrm (S.typ s) * st.D - dot (xOf st.Q (st.basis.map (G s))) (st.basis.map (G s))))
            (S.nrm (S.typ s) * st.D - dot (xOf st.Q (st.basis.map (G s))) (st.basis.map (G s))) =
              false
      · refine ⟨none, ?_, Or.inl rfl⟩
        simp only [stepOne, h4, false_and, ↓reduceIte, trueRow_build hM hI hs,
          rowOK_true hM hI hs, Bool.true_eq_false, hz, hpos]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hchk)]
      · refine ⟨_, ?_, Or.inr ⟨_, rfl, mkState_inv hM hI hs Kind.basis (st.basis ++ [s])
          (extendQ st.Q (xOf st.Q (st.basis.map (G s))) st.D
            (S.nrm (S.typ s) * st.D - dot (xOf st.Q (st.basis.map (G s))) (st.basis.map (G s))))
          (S.nrm (S.typ s) * st.D - dot (xOf st.Q (st.basis.map (G s))) (st.basis.map (G s)))
          ?_ ?_ ?_ ?_ ?_⟩⟩
        · simp only [stepOne, h4, false_and, ↓reduceIte, trueRow_build hM hI hs,
            rowOK_true hM hI hs, Bool.true_eq_false, hz, hpos]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hchk)]
        · rw [bidx_append_basis, hI.klen, Nat.zero_add, ← hI.basis]
        · simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        · intro t Dt xt ht
          by_cases hts : t < st.kinds.length
          · rw [List.getElem?_append_left hts] at ht
            obtain ⟨h1, h2, h3⟩ := hI.deps t Dt xt ht
            refine ⟨h1, ?_, fun u hu => ?_⟩
            · simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            · rw [List.map_append, dot_append_of_le _ _ _ (by simpa using h2)]
              exact h3 u hu
          · have hlen := (List.getElem?_eq_some_iff.mp ht).1
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            have hteq : t = st.kinds.length := by omega
            subst hteq
            rw [List.getElem?_concat_length] at ht
            injection ht with ht
            cases ht
        · intro hlen4
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen4
          have h3 : st.basis.length = 3 := by omega
          have hck : checkInv (st.rows ++ [(List.range s).map (G s) ++ [S.nrm (S.typ s)]])
              (st.basis ++ [s])
              (extendQ st.Q (xOf st.Q (st.basis.map (G s))) st.D
                (S.nrm (S.typ s) * st.D - dot (xOf st.Q (st.basis.map (G s))) (st.basis.map (G s))))
              (S.nrm (S.typ s) * st.D - dot (xOf st.Q (st.basis.map (G s))) (st.basis.map (G s))) =
                true := by
            by_contra hne
            exact hchk ⟨h3, by simpa using hne⟩
          obtain ⟨hD', hQ'⟩ := checkInv_true _ _ _ _ hck
          refine ⟨hD', fun i j hi hj => ?_⟩
          have hbd : ∀ k, (st.basis ++ [s]).getD k 0 < s + 1 := fun k =>
            getD_lt _ (s + 1) k (by omega) (fun b hb => by
              rcases List.mem_append.mp hb with h | h
              · exact holdmem b h
              · simp at h
                omega)
          have := hQ' i j hi hj
          rw [rows_succ hM hI hs] at this
          rw [← this]
          congr 1
          refine List.map_congr_left fun l _ => ?_
          exact (ent_true hM (s + 1) _ _ (hbd i) (hbd l)).symm
        · intro b hb
          rcases List.mem_append.mp hb with h | h
          · exact holdmem b h
          · simp at h
            omega

def allowedAt (S : Spec) (st : State) (s b : ℕ) : List ℤ :=
  if s = S.lastC then [-(S.cls (S.typ s) * st.cacc.getD b 0)]
  else if s + 1 = S.n then [-(st.sacc.getD b 0)]
  else (S.val (S.typ s) (S.typ b)).filter fun v => v * v ≤ S.nrm (S.typ s) * S.nrm (S.typ b)

theorem allowed_eq (S : Spec) (st : State) (s : ℕ) :
    allowed S st s = st.basis.map (allowedAt S st s) := by
  unfold allowed allowedAt
  split_ifs <;> rfl

theorem true_mem_allowedAt (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) (b : ℕ)
    (hb : b ∈ st.basis) : G s b ∈ allowedAt S st s b := by
  have hbs : b < s := hI.bmem b hb
  unfold allowedAt
  by_cases hl : s = S.lastC
  · simp only [hl, ↓reduceIte, List.mem_singleton]
    rw [← hl]
    have htail : ∀ u, s + 1 ≤ u → u < S.n → S.cls (S.typ u) = 0 :=
      fun u hu hn => hM.clsTail u hn (by omega)
    have h := hM.csum b (by omega)
    rw [dot_range_tail (fun u => S.cls (S.typ u)) (fun u => G u b) (s + 1) S.n (by omega) htail,
      dot_range_succ] at h
    have hcc := hM.clsLast (by omega)
    rw [← hl] at hcc
    rw [hI.cacc, getD_map_range _ s b 0 hbs]
    linear_combination (S.cls (S.typ s)) * h - (G s b) * hcc
  · by_cases hn : s + 1 = S.n
    · simp only [hl, hn, ↓reduceIte, List.mem_singleton]
      have h := hM.sum0 b (by omega)
      rw [← hn, sum_range_succ'] at h
      rw [hI.sacc, getD_map_range _ s b 0 hbs]
      linarith
    · simp only [hl, hn, ↓reduceIte, List.mem_filter, decide_eq_true_eq]
      refine ⟨hM.vals s b hs (by omega) (by omega), ?_⟩
      have := hM.cs s b hs (by omega)
      rw [hM.diag s hs, hM.diag b (by omega)] at this
      exact this

theorem mem_prod (ls : List (List ℤ)) (g : List ℤ)
    (h : List.Forall₂ (fun v l => v ∈ l) g ls) : g ∈ prod ls := by
  induction h with
  | nil => simp [prod]
  | cons hv _ ih =>
    simp only [prod, List.mem_flatMap, List.mem_map]
    exact ⟨_, hv, _, ih, rfl⟩

theorem forall₂_map_map {α : Type} (l : List α) (f : α → ℤ) (A : α → List ℤ)
    (h : ∀ b ∈ l, f b ∈ A b) : List.Forall₂ (fun v l => v ∈ l) (l.map f) (l.map A) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons b bs ih =>
    exact List.Forall₂.cons (h b (by simp)) (ih fun c hc => h c (by simp [hc]))

theorem mem_foldr_mono {α β : Type} (h : α → List β → List β)
    (hmono : ∀ y acc z, z ∈ acc → z ∈ h y acc) (l : List α) (init : List β) (z : β)
    (hz : z ∈ init) : z ∈ l.foldr h init := by
  induction l with
  | nil => exact hz
  | cons y ys ih => exact hmono y _ z ih

theorem mem_foldr_of_mem {α β : Type} (h : α → List β → List β)
    (hmono : ∀ y acc z, z ∈ acc → z ∈ h y acc) (l : List α) (init : List β) (y : α) (hy : y ∈ l)
    (x : β) (hx : ∀ acc, x ∈ h y acc) : x ∈ l.foldr h init := by
  induction l with
  | nil => simp at hy
  | cons y' ys ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx _
    · exact hmono y' _ x (ih hy')

theorem mem_cands4 (Q : List (List ℤ)) (target : ℤ) (A0 A1 A2 A3 : List ℤ) (a b c d : ℤ)
    (ha : a ∈ A0) (hb : b ∈ A1) (hc : c ∈ A2) (hd : d ∈ A3)
    (h : dot (xOf Q [a, b, c, d]) [a, b, c, d] = target) :
    [a, b, c, d] ∈ cands4 Q target A0 A1 A2 A3 := by
  unfold cands4
  refine mem_foldr_of_mem _ ?_ A0 [] a ha _ ?_
  · intro y acc z hz
    refine mem_foldr_mono _ ?_ A1 acc z hz
    intro y1 acc1 z1 hz1
    refine mem_foldr_mono _ ?_ A2 acc1 z1 hz1
    intro y2 acc2 z2 hz2
    refine mem_foldr_mono _ ?_ A3 acc2 z2 hz2
    intro y3 acc3 z3 hz3
    split_ifs <;> first | exact List.mem_cons_of_mem _ hz3 | exact hz3
  · intro acc
    refine mem_foldr_of_mem _ ?_ A1 acc b hb _ ?_
    · intro y1 acc1 z1 hz1
      refine mem_foldr_mono _ ?_ A2 acc1 z1 hz1
      intro y2 acc2 z2 hz2
      refine mem_foldr_mono _ ?_ A3 acc2 z2 hz2
      intro y3 acc3 z3 hz3
      split_ifs <;> first | exact List.mem_cons_of_mem _ hz3 | exact hz3
    · intro acc1
      refine mem_foldr_of_mem _ ?_ A2 acc1 c hc _ ?_
      · intro y2 acc2 z2 hz2
        refine mem_foldr_mono _ ?_ A3 acc2 z2 hz2
        intro y3 acc3 z3 hz3
        split_ifs <;> first | exact List.mem_cons_of_mem _ hz3 | exact hz3
      · intro acc2
        refine mem_foldr_of_mem _ ?_ A3 acc2 d hd _ ?_
        · intro y3 acc3 z3 hz3
          split_ifs <;> first | exact List.mem_cons_of_mem _ hz3 | exact hz3
        · intro acc3
          have hP : qent Q 0 0 * a * a + b * ((qent Q 0 1 + qent Q 1 0) * a + qent Q 1 1 * b) +
              c * ((qent Q 0 2 + qent Q 2 0) * a + (qent Q 1 2 + qent Q 2 1) * b + qent Q 2 2 * c) +
              d * ((qent Q 0 3 + qent Q 3 0) * a + (qent Q 1 3 + qent Q 3 1) * b +
                (qent Q 2 3 + qent Q 3 2) * c + qent Q 3 3 * d) = target := by
            rw [← h]
            simp only [xOf, dot, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
              List.nil_append, List.cons_append, List.map_cons, List.map_nil]
            ring
          simp only [hP, ↓reduceIte]
          exact List.mem_cons_self

theorem true_mem_candList (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) :
    st.basis.map (G s) ∈ candList S st s := by
  have hall : List.Forall₂ (fun v l => v ∈ l) (st.basis.map (G s)) (allowed S st s) := by
    rw [allowed_eq]
    exact forall₂_map_map _ _ _ fun b hb => true_mem_allowedAt hM hI hs b hb
  unfold candList
  by_cases h4 : st.basis.length = 4
  · obtain ⟨_, hrel⟩ := rel4 hM hI hs h4
    have hres := hrel s s hs hs
    rw [hM.diag s hs] at hres
    obtain ⟨b0, b1, b2, b3, hb⟩ := list_four st.basis h4
    have hmem : ∀ b ∈ st.basis, G s b ∈ allowedAt S st s b :=
      fun b hb => true_mem_allowedAt hM hI hs b hb
    simp only [h4, ↓reduceIte]
    rw [allowed_eq]
    rw [hb] at hres hmem ⊢
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    refine mem_cands4 _ _ _ _ _ _ _ _ _ _ (hmem b0 (by simp)) (hmem b1 (by simp))
      (hmem b2 (by simp)) (hmem b3 (by simp)) ?_
    simp only [List.map_cons, List.map_nil] at hres
    linarith
  · simp only [h4, ↓reduceIte]
    exact mem_prod _ _ hall

theorem succ_true (hM : Model S G) (hI : Inv S G s st) (hs : s < S.n) :
    none ∈ succ S st s ∨ ∃ st', some st' ∈ succ S st s ∧ Inv S G (s + 1) st' := by
  obtain ⟨o, ho, hcase⟩ := stepOne_true hM hI hs
  have hmem : o ∈ succ S st s :=
    List.mem_filterMap.mpr ⟨_, true_mem_candList hM hI hs, ho⟩
  rcases hcase with rfl | ⟨st', rfl, hI'⟩
  · exact Or.inl hmem
  · exact Or.inr ⟨st', hmem, hI'⟩

end Step

theorem inv_init (S : Spec) (G : ℕ → ℕ → ℤ) : Inv S G 0 init where
  rows := rfl
  klen := rfl
  basis := rfl
  blen := by simp [init]
  deps := fun t Dt xt h => by simp [init] at h
  qfact := fun h => by simp [init] at h
  key := fun h => absurd h (lt_irrefl 0)
  slack := rfl
  cacc := rfl
  sacc := rfl
  bmem := fun b hb => by simp [init] at hb

theorem dfs_true {S : Spec} {G : ℕ → ℕ → ℤ} (hM : Model S G) :
    ∀ (f s : ℕ) (st : State), s + f = S.n → Inv S G s st → dfs S f s st = true
  | 0, _, _, _, _ => rfl
  | f + 1, s, st, hsf, hI => by
    have hs : s < S.n := by omega
    rcases succ_true hM hI hs with h | ⟨st', hmem, hI'⟩
    · simp only [dfs, List.any_eq_true]
      exact ⟨none, h, rfl⟩
    · simp only [dfs, List.any_eq_true]
      exact ⟨some st', hmem, dfs_true hM f (s + 1) st' (by omega) hI'⟩

theorem not_model (S : Spec) (h : dfs S S.n 0 init = false) (G : ℕ → ℕ → ℤ) : ¬ Model S G := by
  intro hM
  have := dfs_true hM S.n 0 init (by omega) (inv_init S G)
  rw [h] at this
  exact Bool.false_ne_true this

theorem dfs_succ (S : Spec) (f s : ℕ) (st : State) :
    dfs S (f + 1) s st = (succ S st s).any (dfsOpt S f (s + 1)) := by
  simp only [dfs]
  rfl

def expand (S : Spec) (d : ℕ) (o : Option State) : List (Option State) :=
  match o with
  | none => [none]
  | some st => succ S st d

theorem dfsOpt_succ (S : Spec) (f d : ℕ) (o : Option State) :
    dfsOpt S (f + 1) d o = (expand S d o).any (dfsOpt S f (d + 1)) := by
  cases o with
  | none => rfl
  | some st => exact dfs_succ S f d st

def walk (S : Spec) : ℕ → Option State → List ℕ → Option State
  | _, o, [] => o
  | s, o, j :: p => walk S (s + 1) ((expand S s o).getD j none) p

def nodeAt (S : Spec) (p : List ℕ) : Option State := walk S 0 (some init) p

theorem walk_append (S : Spec) (s : ℕ) (o : Option State) (p : List ℕ) (j : ℕ) :
    walk S s o (p ++ [j]) = (expand S (s + p.length) (walk S s o p)).getD j none := by
  induction p generalizing s o with
  | nil => simp [walk]
  | cons i p ih =>
    simp only [List.cons_append, walk, List.length_cons]
    rw [ih, show s + 1 + p.length = s + (p.length + 1) by omega]

theorem nodeAt_append (S : Spec) (p : List ℕ) (j : ℕ) :
    nodeAt S (p ++ [j]) = (expand S p.length (nodeAt S p)).getD j none := by
  unfold nodeAt
  rw [walk_append, Nat.zero_add]

theorem any_take_one {α : Type} (l : List α) (q : α → Bool) (j : ℕ) (d : α)
    (h : q (l.getD j d) = false) : ((l.drop j).take 1).any q = false := by
  by_cases hj : j < l.length
  · rw [List.drop_eq_getElem_cons hj]
    simp only [List.take_succ_cons, List.take_zero, List.any_cons, List.any_nil, Bool.or_false]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h
    exact h
  · rw [List.drop_eq_nil_of_le (not_lt.mp hj)]
    rfl

theorem heavy_step (S : Spec) (p : List ℕ) (j f : ℕ)
    (h : dfsOpt S f (p.length + 1) (nodeAt S (p ++ [j])) = false) :
    (((expand S p.length (nodeAt S p)).drop j).take 1).any (dfsOpt S f (p.length + 1)) = false :=
  any_take_one _ _ j none (by rw [← nodeAt_append]; exact h)

theorem node_of_kids (S : Spec) (p : List ℕ) (f : ℕ)
    (h : ((expand S p.length (nodeAt S p)).drop 0).any (dfsOpt S f (p.length + 1)) = false) :
    dfsOpt S (f + 1) p.length (nodeAt S p) = false :=
  (dfsOpt_succ S f p.length _).trans h

theorem dfs_of_root (S : Spec) (f : ℕ) (h : dfsOpt S f 0 (nodeAt S []) = false) :
    dfs S f 0 init = false := h

theorem any_drop_split {α : Type} (l : List α) (p : α → Bool) (a n : ℕ)
    (h1 : ((l.drop a).take n).any p = false) (h2 : (l.drop (a + n)).any p = false) :
    (l.drop a).any p = false := by
  rw [← List.take_append_drop n (l.drop a), List.any_append, h1, List.drop_drop, h2]
  rfl

end GramSearch

end Conway99
