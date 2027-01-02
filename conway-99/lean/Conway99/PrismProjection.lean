module

public import Conway99.PrismSupport

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

namespace PrismSupport

private def Fits (m k P c : ℕ) : Prop :=
  ∃ K F : ℚ, PrismWeights m k P c K 0 F ∧ K + 2 * c + 12 * P = 49896

private theorem segment {m k P c : ℕ} {a b x y L A d e z w R B : ℚ} (r : ℚ)
    (l : PrismWeights a b x y L 0 A) (u : PrismWeights d e z w R 0 B)
    (ml : (m : ℚ) ≤ a) (kl : (k : ℚ) ≤ b) (mu : (m : ℚ) ≤ d) (ku : (k : ℚ) ≤ e)
    (lo : 0 ≤ r) (hi : 0 ≤ 1 - r)
    (p : (1 - r) * x + r * z = (P : ℚ)) (q : (1 - r) * y + r * w = (c : ℚ))
    (t : (1 - r) * L + r * R + 2 * c + 12 * P = 49896) : Fits m k P c := by
  have v := (l.reduce ml kl).interpolate (u.reduce mu ku) lo hi
  rw [p,q,mul_zero,mul_zero,add_zero] at v
  exact ⟨_,_,v,t⟩

private theorem supply {m k P c : ℕ} (g u : ℕ)
    (w : Fits m k P c) (r : 298 ≤ m + k) (s : g ≤ gridAllowance (m + k - 298))
    (a : 6 * g ≤ P) (b : 3 * P ≤ 2079 + 9 * g) (d : 2079 + 9 * g ≤ 3 * P + u)
    (e : 27 * P + 36 * g + u ≤ 24948) (f : 1956 * P + 16 * u ≤ 1641420 + 396 * g)
    (i : c + 24 * P ≤ 16632 + 72 * g) (j : c ≤ 4 * u) (l : 12 * P + 16 * u ≤ 16632 + 3 * c) :
    PrismCompatible m P := by
  obtain ⟨K,F,t,h⟩ := w
  obtain ⟨gr,re⟩ := (grid_allowance_iff _ _).mp s
  refine ⟨k,m+k-298,g,u,c,K,0,F,by omega,gr,re,a,⟨b,d⟩,e,f,i,j,?_,t⟩
  have v : 12 * (P : ℚ) + 16 * u ≤ 16632 + 3 * (c : ℚ) := by exact_mod_cast l
  linarith only [v,h]

private theorem initial {m P : ℕ} (a : 290 ≤ m) (b : m ≤ 716) (h : P ≤ 451) :
    PrismCompatible m P := by
  let c := 5544 - 4 * P
  have cc : (c : ℚ) + 4 * P = 5544 := by exact_mod_cast (show c + 4 * P = 5544 by unfold c; omega)
  have w : Fits m 8 P c := by
    have e : (m : ℚ) ≤ 716 := by exact_mod_cast b
    have f : (P : ℚ) ≤ 451 := by exact_mod_cast h
    have n : (0 : ℚ) ≤ P := Nat.cast_nonneg _
    apply segment (P / 451) free top <;> first | linarith | norm_num
  apply supply 0 (2079 - 2 * P) w <;> unfold c at * <;> omega

private theorem lower {m P : ℕ} (a : 290 ≤ m) (b : m ≤ 715) (l : 451 ≤ P) (h : P ≤ 571) :
    PrismCompatible m P := by
  have w : Fits m 8 P 2928 := by
    have e : (m : ℚ) ≤ 715 := by exact_mod_cast b
    have f : (P : ℚ) ≤ 571 := by exact_mod_cast h
    have n : (451 : ℚ) ≤ P := by exact_mod_cast l
    apply segment (((P : ℚ) - 451) / 120) join low <;> first | linarith | norm_num
  apply supply 0 (2079 - 2 * P) w <;> omega

private theorem middle {m P : ℕ} (a : 291 ≤ m) (b : m ≤ 715) (l : 571 ≤ P) (h : P ≤ 693) :
    PrismCompatible m P := by
  let c := 24 * (693 - P)
  have cc : (c : ℚ) + 24 * P = 16632 := by exact_mod_cast (show c + 24 * P = 16632 by unfold c; omega)
  have w : Fits m 7 P c := by
    have e : (m : ℚ) ≤ 715 := by exact_mod_cast b
    have f : (P : ℚ) ≤ 693 := by exact_mod_cast h
    have n : (571 : ℚ) ≤ P := by exact_mod_cast l
    apply segment (((P : ℚ) - 571) / 122) low base <;> first | linarith | norm_num
  apply supply 0 (6 * (693 - P)) w <;> unfold c at * <;> omega

private theorem narrow {m P : ℕ} (a : 291 ≤ m) (b : m ≤ 293) (l : 693 ≤ P)
    (h : P ≤ 693 + 2 * gridAllowance (m - 291)) : PrismCompatible m P := by
  let g := gridAllowance (m - 291)
  have gr : g ≤ 3 := by unfold g gridAllowance; split <;> omega
  have r : P ≤ 699 := by unfold g at gr; omega
  let c := 12 * (P - 693)
  have cc : (c : ℚ) + 8316 = 12 * (P : ℚ) := by
    exact_mod_cast (show c + 8316 = 12 * P by unfold c; omega)
  have w : Fits m 7 P c := by
    have e : (m : ℚ) ≤ 293 := by exact_mod_cast b
    have f : (P : ℚ) ≤ 699 := by exact_mod_cast r
    have n : (693 : ℚ) ≤ P := by exact_mod_cast l
    apply segment (((P : ℚ) - 693) / 6) base small <;> first | linarith | norm_num
  have eq : m + 7 - 298 = m - 291 := by omega
  change P ≤ 693 + 2 * g at h
  apply supply g (9 * g) w
  · omega
  · rw [eq]
  all_goals
    unfold c at *
    omega

private theorem upper {P : ℕ} (l : 693 ≤ P) (h : P ≤ 819) : PrismCompatible 715 P := by
  let c := 9 * (P - 693)
  have cc : (c : ℚ) + 6237 = 9 * (P : ℚ) := by
    exact_mod_cast (show c + 6237 = 9 * P by unfold c; omega)
  have w : Fits 715 6 P c := by
    have f : (P : ℚ) ≤ 819 := by exact_mod_cast h
    have n : (693 : ℚ) ≤ P := by exact_mod_cast l
    apply segment (((P : ℚ) - 693) / 126) base high <;> first | linarith | norm_num
  have gr : gridAllowance (715 + 6 - 298) = 423 := by norm_num [gridAllowance]
  apply supply ((P - 692) / 2) (3 * (P - 693) + 3) w <;> unfold c at * <;> omega

private theorem broad {m P : ℕ} (a : 294 ≤ m) (b : m ≤ 714) (l : 693 ≤ P)
    (h : P ≤ min 849 (693 + 3 * gridAllowance (m - 292))) : PrismCompatible m P := by
  obtain ⟨r,s⟩ := le_min_iff.mp h
  have w : Fits m 6 P 0 := by
    have e : (m : ℚ) ≤ 714 := by exact_mod_cast b
    have f : (P : ℚ) ≤ 849 := by exact_mod_cast r
    have n : (693 : ℚ) ≤ P := by exact_mod_cast l
    apply segment (((P : ℚ) - 693) / 156) base cap <;> first | linarith | norm_num
  let g := (P - 691) / 3
  have eq : m + 6 - 298 = m - 292 := by omega
  apply supply g (2079 + 9 * g - 3 * P) w
  · omega
  · rw [eq]
    unfold g
    omega
  all_goals
    unfold g at *
    omega

end PrismSupport

theorem prism_projection (m P : ℕ) :
    PrismCompatible m P ↔ 290 ≤ m ∧ m ≤ 716 ∧ P ≤ prismCeiling m := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,t⟩
    exact t.profile
  rintro ⟨a,b,c⟩
  by_cases h : P ≤ 451
  · exact PrismSupport.initial a b h
  unfold prismCeiling at c
  have i : m ≤ 715 := by split_ifs at c <;> omega
  by_cases j : P ≤ 571
  · exact PrismSupport.lower a i (by omega) j
  have d : 291 ≤ m := by split_ifs at c <;> omega
  by_cases e : P ≤ 693
  · exact PrismSupport.middle d i (by omega) e
  rw [ite_eq_right (by omega : m ≠ 290)] at c
  split at c
  · exact PrismSupport.narrow d (by omega) (by omega) c
  rw [ite_eq_right (by omega : m ≠ 716)] at c
  split at c
  · subst m
    exact PrismSupport.upper (by omega) c
  exact PrismSupport.broad (by omega) (by omega) (by omega) c

def prismMinRank (P : ℕ) : ℕ :=
  if P ≤ 571 then 290
  else if P ≤ 693 then 291
  else if P ≤ 695 then 292
  else if P ≤ 699 then 293
  else
    let g := (P - 691) / 3
    292 + (g - if g % 4 = 3 then 1 else 0)

def prismMaxRank (P : ℕ) : ℕ := if P ≤ 451 then 716 else if P ≤ 819 then 715 else 714

theorem prism_inverse (m P : ℕ) :
    PrismCompatible m P ↔ P ≤ 849 ∧ prismMinRank P ≤ m ∧ m ≤ prismMaxRank P := by
  rw [prism_projection]
  have adj : 294 ≤ m →
      (292 + ((P - 691) / 3 - if (P - 691) / 3 % 4 = 3 then 1 else 0) ≤ m ↔
        P ≤ 693 + 3 * gridAllowance (m - 292)) := by
    unfold gridAllowance
    split_ifs <;> omega
  unfold prismCeiling prismMaxRank prismMinRank
  dsimp only
  by_cases z : m ≤ 293
  · unfold gridAllowance
    split_ifs <;> omega
  have u := adj (by omega)
  have f : 2 ≤ gridAllowance (m - 292) := by unfold gridAllowance; split <;> omega
  have e : 715 ≤ m → 849 ≤ 693 + 3 * gridAllowance (m - 292) := by
    unfold gridAllowance
    split <;> omega
  split_ifs at u ⊢ <;> omega

theorem prism_ranks {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2) :
    prismMinRank (Diagonal.prismPairs G).card ≤ Module.finrank ℚ (squareSpace G) ∧
      Module.finrank ℚ (squareSpace G) ≤ prismMaxRank (Diagonal.prismPairs G).card := by
  exact ((prism_inverse _ _).mp ((prism_projection _ _).mpr (prism_profile h))).2

theorem crossing_window (m P : ℕ) (l : 838 ≤ P) (r : P ≤ 840) :
    PrismCompatible m P ↔ 341 ≤ m ∧ m ≤ 714 := by
  rw [prism_inverse]
  have g : (P - 691) / 3 = 49 := by omega
  simp [prismMinRank,prismMaxRank,g,show P ≤ 849 by omega,show ¬ P ≤ 819 by omega,
    show ¬ P ≤ 699 by omega,show ¬ P ≤ 695 by omega,show ¬ P ≤ 693 by omega,
    show ¬ P ≤ 571 by omega,show ¬ P ≤ 451 by omega]

theorem prism_plateau (m : ℕ) :
    PrismCompatible m 849 ↔ 344 ≤ m ∧ m ≤ 714 := by
  rw [prism_inverse]
  norm_num [prismMinRank,prismMaxRank]

theorem prism_rectangle (m : ℕ) :
    (∀ P : ℕ, PrismCompatible m P ↔ P ≤ 849) ↔ 344 ≤ m ∧ m ≤ 714 := by
  rw [← prism_plateau]
  constructor
  · intro h
    exact (h 849).mpr le_rfl
  · intro h P
    refine ⟨fun t => ((prism_inverse _ _).mp t).1,fun t => ?_⟩
    obtain ⟨a,b,c⟩ := (prism_projection _ _).mp h
    exact (prism_projection _ _).mpr ⟨a,b,t.trans c⟩

end Conway99.Correspondence
