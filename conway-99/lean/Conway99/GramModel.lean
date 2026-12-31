module

public import Conway99.GramSearch

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace GramSearch

open Matrix

def ext {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (a b : ℕ) : ℤ :=
  if h : a < n ∧ b < n then G ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

theorem ext_of_lt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) {a b : ℕ} (ha : a < n)
    (hb : b < n) : ext G a b = G ⟨a, ha⟩ ⟨b, hb⟩ :=
  dite_eq_left ⟨ha, hb⟩

theorem ext_coe {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    ext G (i : ℕ) (j : ℕ) = G i j :=
  ext_of_lt G i.2 j.2

theorem ext_symm {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hsymm : G.IsSymm) (a b : ℕ) :
    ext G a b = ext G b a := by
  by_cases h : a < n ∧ b < n
  · rw [ext_of_lt G h.1 h.2, ext_of_lt G h.2 h.1]
    exact (hsymm.apply _ _).symm
  · unfold ext
    rw [dite_eq_right h, dite_eq_right fun h' => h ⟨h'.2, h'.1⟩]

private theorem dot_nil (l : List ℤ) : dot [] l = 0 := by
  cases l <;> rfl

private theorem dot_cons_nil (c : ℤ) (cs : List ℤ) : dot (c :: cs) [] = 0 :=
  rfl

private theorem dot_cons (c d : ℤ) (cs ds : List ℤ) :
    dot (c :: cs) (d :: ds) = c * d + dot cs ds :=
  rfl

private theorem sqsum_cons (v : ℤ) (vs : List ℤ) : sqsum (v :: vs) = v * v + sqsum vs :=
  rfl

private def coefVec (n : ℕ) (idx : List ℕ) (coef : List ℤ) (u : Fin n) : ℤ :=
  dot coef (idx.map fun a => if a = (u : ℕ) then 1 else 0)

private theorem coefVec_cons (n a : ℕ) (as : List ℕ) (c : ℤ) (cs : List ℤ) (u : Fin n) :
    coefVec n (a :: as) (c :: cs) u = c * (if a = (u : ℕ) then 1 else 0) + coefVec n as cs u :=
  rfl

private theorem sum_ite_mul {n : ℕ} (f : ℕ → ℤ) (a : ℕ) (ha : a < n) :
    ∑ u : Fin n, (if a = (u : ℕ) then 1 else 0) * f u = f a := by
  rw [Fintype.sum_eq_single (⟨a, ha⟩ : Fin n)]
  · rw [ite_eq_left rfl, one_mul]
  · intro x hx
    rw [ite_eq_right fun h => hx (Fin.ext h.symm), zero_mul]

private theorem dot_map_eq_sum {n : ℕ} (f : ℕ → ℤ) (coef : List ℤ) (idx : List ℕ)
    (hidx : ∀ a ∈ idx, a < n) :
    dot coef (idx.map f) = ∑ u : Fin n, coefVec n idx coef u * f u := by
  induction coef generalizing idx with
  | nil => simp only [coefVec, dot_nil, zero_mul, Finset.sum_const_zero]
  | cons c cs ih =>
    cases idx with
    | nil => simp only [coefVec, List.map_nil, dot_cons_nil, zero_mul, Finset.sum_const_zero]
    | cons a as =>
      have ha : a < n := hidx a List.mem_cons_self
      have has : ∀ b ∈ as, b < n := fun b hb => hidx b (List.mem_cons_of_mem a hb)
      rw [List.map_cons, dot_cons, ih as has]
      simp only [coefVec_cons, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [sum_ite_mul f a ha]

private theorem dot_row_eq_mulVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (idx : List ℕ)
    (coef : List ℤ) (hidx : ∀ a ∈ idx, a < n) (u : Fin n) :
    dot coef (idx.map fun b => ext G u b) = (G *ᵥ coefVec n idx coef) u := by
  rw [dot_map_eq_sum (fun b => ext G u b) coef idx hidx, Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ext_coe G u v, mul_comm]

private theorem form_eq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (idx : List ℕ) (coef : List ℤ)
    (hidx : ∀ a ∈ idx, a < n) :
    dot coef (idx.map fun a => dot coef (idx.map fun b => ext G a b)) =
      coefVec n idx coef ⬝ᵥ (G *ᵥ coefVec n idx coef) := by
  rw [dot_map_eq_sum (fun a => dot coef (idx.map fun b => ext G a b)) coef idx hidx]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [dot_row_eq_mulVec G idx coef hidx u]

private theorem mulVec_dot_self {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} {m : ℤ}
    (hsymm : G.IsSymm) (hGG : G * G = m • G) (x : Fin n → ℤ) :
    (G *ᵥ x) ⬝ᵥ (G *ᵥ x) = m * (x ⬝ᵥ (G *ᵥ x)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, Matrix.mulVec_mulVec, hGG,
    Matrix.smul_mulVec, smul_dotProduct, dotProduct_comm, smul_eq_mul]

theorem model_psd {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} {m : ℤ} (hm : 0 < m)
    (hsymm : G.IsSymm) (hGG : G * G = m • G) (idx : List ℕ) (coef : List ℤ)
    (hidx : ∀ a ∈ idx, a < n) :
    0 ≤ dot coef (idx.map fun a => dot coef (idx.map fun b => ext G a b)) := by
  rw [form_eq G idx coef hidx]
  have hnn : 0 ≤ (G *ᵥ coefVec n idx coef) ⬝ᵥ (G *ᵥ coefVec n idx coef) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [mulVec_dot_self hsymm hGG] at hnn
  exact (mul_nonneg_iff_of_pos_left hm).mp hnn

theorem model_iso {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} {m : ℤ} (hm : 0 < m)
    (hsymm : G.IsSymm) (hGG : G * G = m • G) (idx : List ℕ) (coef : List ℤ)
    (hidx : ∀ a ∈ idx, a < n)
    (h0 : dot coef (idx.map fun a => dot coef (idx.map fun b => ext G a b)) = 0) (u : ℕ)
    (hu : u < n) : dot coef (idx.map fun a => ext G u a) = 0 := by
  rw [form_eq G idx coef hidx] at h0
  have h := mulVec_eq_zero_of_form_eq_zero G m hm hsymm hGG (coefVec n idx coef) h0
  exact (dot_row_eq_mulVec G idx coef hidx ⟨u, hu⟩).trans (congrFun h ⟨u, hu⟩)

theorem model_cs {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} {m : ℤ} (hm : 0 < m)
    (hsymm : G.IsSymm) (hGG : G * G = m • G) (a b : ℕ) (ha : a < n) (hb : b < n) :
    ext G a b * ext G a b ≤ ext G a a * ext G b b := by
  have hb1 : ∀ s ∈ [b], s < n := by
    intro s hs
    rw [List.mem_singleton.mp hs]
    exact hb
  have hab : ∀ s ∈ [a, b], s < n := by
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · rw [h]
      exact ha
    · rw [List.mem_singleton.mp h]
      exact hb
  have hy : 0 ≤ ext G b b := by
    have h := model_psd hm hsymm hGG [b] [1] hb1
    simp only [List.map_cons, List.map_nil, dot_cons, dot_nil] at h
    linarith
  have hform := model_psd hm hsymm hGG [a, b] [ext G b b, -ext G a b] hab
  simp only [List.map_cons, List.map_nil, dot_cons, dot_nil] at hform
  rw [ext_symm hsymm b a] at hform
  have hform' : 0 ≤ ext G b b * (ext G a a * ext G b b - ext G a b * ext G a b) :=
    hform.trans_eq (by ring)
  rcases lt_or_eq_of_le hy with hpos | hzero
  · have hq := (mul_nonneg_iff_of_pos_left hpos).mp hform'
    linarith
  · have h0 : dot [1] ([b].map fun s => dot [1] ([b].map fun t => ext G s t)) = 0 := by
      simp only [List.map_cons, List.map_nil, dot_cons, dot_nil]
      linarith
    have hz := model_iso hm hsymm hGG [b] [1] hb1 h0 a ha
    simp only [List.map_cons, List.map_nil, dot_cons, dot_nil] at hz
    have hz' : ext G a b = 0 := by linarith
    have e1 : ext G a b * ext G a b = 0 := by rw [hz', mul_zero]
    have e2 : ext G a a * ext G b b = 0 := by rw [← hzero, mul_zero]
    exact le_of_eq (e1.trans e2.symm)

private theorem sum_map_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  have h : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp
    | succ k ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]
  exact h.trans (Finset.sum_range f)

private theorem dot_map_map (c g : ℕ → ℤ) (l : List ℕ) :
    dot (l.map c) (l.map g) = (l.map fun i => c i * g i).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, dot_cons, ih, List.map_cons, List.sum_cons]

private theorem sqsum_map (f : ℕ → ℤ) (l : List ℕ) :
    sqsum (l.map f) = (l.map fun i => f i * f i).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, sqsum_cons, ih, List.map_cons, List.sum_cons]

theorem model_tf {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} {m : ℤ} (hsymm : G.IsSymm)
    (hGG : G * G = m • G) (a : ℕ) (ha : a < n) :
    sqsum ((List.range n).map fun u => ext G a u) = m * ext G a a := by
  have h := congrFun (congrFun hGG ⟨a, ha⟩) ⟨a, ha⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [sqsum_map, sum_map_range, ext_of_lt G ha ha, ← h]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : ext G a u = G ⟨a, ha⟩ u := ext_of_lt G ha u.2
  rw [e, hsymm.apply u ⟨a, ha⟩]

theorem model_sum {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hsum : ∀ j : Fin n, ∑ i : Fin n, G i j = 0) (a : ℕ) (ha : a < n) :
    ((List.range n).map fun u => ext G u a).sum = 0 := by
  have e : ∀ i : Fin n, ext G i a = G i ⟨a, ha⟩ := fun i => ext_of_lt G i.2 ha
  rw [sum_map_range]
  simp only [e]
  exact hsum ⟨a, ha⟩

theorem model_csum {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (c : ℕ → ℤ)
    (hc : ∀ j : Fin n, ∑ i : Fin n, c i * G i j = 0) (a : ℕ) (ha : a < n) :
    dot ((List.range n).map c) ((List.range n).map fun u => ext G u a) = 0 := by
  have e : ∀ i : Fin n, ext G i a = G i ⟨a, ha⟩ := fun i => ext_of_lt G i.2 ha
  rw [dot_map_map, sum_map_range]
  simp only [e]
  exact hc ⟨a, ha⟩

theorem model_rank {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} {m : ℤ} (hm : m ≠ 0)
    (hsymm : G.IsSymm) (hGG : G * G = m • G) (htr : G.trace = 4 * m) (b0 b1 b2 b3 : ℕ)
    (Q : List (List ℤ)) (D : ℤ) (h0 : b0 < n) (h1 : b1 < n) (h2 : b2 < n) (h3 : b3 < n)
    (hD : D ≠ 0)
    (hQ : ∀ i j, i < 4 → j < 4 →
      dot ((List.range 4).map fun l =>
          ext G ([b0, b1, b2, b3].getD i 0) ([b0, b1, b2, b3].getD l 0))
        ((List.range 4).map fun l => qent Q l j) = if i = j then D else 0)
    (s u : ℕ) (hs : s < n) (hu : u < n) :
    D * ext G s u = dot (xOf Q [ext G s b0, ext G s b1, ext G s b2, ext G s b3])
      [ext G u b0, ext G u b1, ext G u b2, ext G u b3] := by
  have hb : ∀ i : Fin 4, [b0, b1, b2, b3].getD (i : ℕ) 0 < n := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨b, hbval⟩ : ∃ b : Fin 4 → Fin n,
      ∀ i : Fin 4, ((b i : Fin n) : ℕ) = [b0, b1, b2, b3].getD (i : ℕ) 0 :=
    ⟨fun i => ⟨[b0, b1, b2, b3].getD (i : ℕ) 0, hb i⟩, fun _ => rfl⟩
  have hbb : ∀ i l : Fin 4,
      ext G ([b0, b1, b2, b3].getD (i : ℕ) 0) ([b0, b1, b2, b3].getD (l : ℕ) 0) =
        G (b i) (b l) := by
    intro i l
    rw [← hbval i, ← hbval l]
    exact ext_coe G (b i) (b l)
  have hgs : ∀ i : Fin 4, G ⟨s, hs⟩ (b i) = ext G s ([b0, b1, b2, b3].getD (i : ℕ) 0) := by
    intro i
    rw [← hbval i]
    exact (ext_of_lt G hs (b i).2).symm
  have hgu : ∀ j : Fin 4, G (b j) ⟨u, hu⟩ = ext G u ([b0, b1, b2, b3].getD (j : ℕ) 0) := by
    intro j
    rw [← hbval j, ext_of_lt G hu (b j).2]
    exact hsymm.apply ⟨u, hu⟩ (b j)
  have htr' : G.trace = ((4 : ℕ) : ℤ) * m := by
    rw [htr, Nat.cast_ofNat]
  have hQ' : G.submatrix b b * (Matrix.of fun i j : Fin 4 => qent Q i j) =
      D • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext i j
    have h := hQ i j i.2 j.2
    rw [dot_map_map, sum_map_range] at h
    simp only [hbb] at h
    have hij : (if i = j then D else 0) = if (i : ℕ) = (j : ℕ) then D else 0 := by
      by_cases hc : i = j
      · rw [ite_eq_left hc, ite_eq_left (congrArg Fin.val hc)]
      · rw [ite_eq_right hc, ite_eq_right fun h' => hc (Fin.ext h')]
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, hij]
    exact h
  have key := entry_eq_of_trace G m hm hGG htr' b (Matrix.of fun i j : Fin 4 => qent Q i j) D hD
    hQ' ⟨s, hs⟩ ⟨u, hu⟩
  have hx : xOf Q [ext G s b0, ext G s b1, ext G s b2, ext G s b3] =
      (List.range 4).map fun j =>
        dot ((List.range 4).map fun i => ext G s ([b0, b1, b2, b3].getD i 0))
          ((List.range 4).map fun i => qent Q i j) :=
    rfl
  have ht : [ext G u b0, ext G u b1, ext G u b2, ext G u b3] =
      (List.range 4).map fun j => ext G u ([b0, b1, b2, b3].getD j 0) :=
    rfl
  rw [ext_of_lt G hs hu, key, hx, ht, dot_map_map, sum_map_range, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dot_map_map, sum_map_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgs i, hgu j, Matrix.of_apply]

end GramSearch

end Conway99
