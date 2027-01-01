module

public import Conway99.CoincidenceCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b k s t r w : V} {X Y K : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "M" => edgeHalf G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def faceMean (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  edgeHalf G - trim G

local notation "τ" => faceMean G

lemma face_apply (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    τ X x y = (M X x y + M X y z + M X x z) / 3 := by
  change M X x y - Q X x y = _
  rw [trim_apply h X e a b]
  ring

lemma face_symm (X : Matrix V V ℚ) : (τ X).IsSymm := (half_symm X).sub (trim_symm X)

lemma face_off (X : Matrix V V ℚ) (e : ¬ G.Adj i j) : τ X i j = 0 := by
  change M X i j - Q X i j = 0
  rw [half_off _ e,trim_off _ e,sub_zero]

lemma half_face (X : Matrix V V ℚ) : M (τ X) = τ X :=
  half_fixed (face_symm X) fun _ _ e => face_off X e

lemma opposite_off (X : Matrix V V ℚ) (e : ¬ G.Adj i j) : O X i j = 0 := by
  rw [← opposite_half,half_off _ e]

lemma opposite_total (R : Module.End ℚ (Matrix V V ℚ)) (m : ∀ X, M (R X) = R X) :
    tr (O ∘ₗ R) = aroundSum G (fun i a b j => R (Matrix.single i j 1) a b) := by
  have t (i j : V) : (O ∘ₗ R) (Matrix.single i j 1) i j = ∑ a, ∑ b,
      if circuit G i a b j then R (Matrix.single i j 1) a b else 0 := by
    change O (R (Matrix.single i j 1)) i j = _
    by_cases e : G.Adj i j
    · rw [opposite_apply _ e,m]
    · rw [opposite_off _ e]
      symm
      exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_right fun q => e q.2.2.2.2.2.symm
  rw [trace_entries]
  simp only [t,aroundSum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

lemma half_single_nonneg (i j a b : V) : 0 ≤ M (Matrix.single i j (1 : ℚ)) a b := by
  by_cases e : G.Adj a b
  · rw [half_edge _ e]
    have n (p q : V) : (0 : ℚ) ≤ Matrix.single i j (1 : ℚ) p q := by
      rw [Matrix.single_apply]; split <;> norm_num
    linarith only [n a b,n b a]
  · rw [half_off _ e]

lemma opposite_lower (i j a b : V) : 0 ≤ O (Matrix.single i j (1 : ℚ)) a b := by
  by_cases e : G.Adj a b
  · rw [opposite_apply _ e]
    exact sum_nonneg fun p _ => sum_nonneg fun q _ => by
      split
      · exact half_single_nonneg _ _ _ _
      · exact le_rfl
  · rw [opposite_off _ e]

lemma opposite_back (w : circuit G i a b j) : 1/2 ≤ O (Matrix.single i j (1 : ℚ)) a b := by
  have q : circuit G a i j b := w.rot.rot.rot.rev.rot.rot.rot |>.rot.rot.rot |> fun _ =>
    ⟨w.2.1,w.1,w.2.2.1.symm,w.2.2.2.2.2.symm,w.2.2.2.2.1.symm,w.2.2.2.1.symm⟩
  have e : M (Matrix.single i j (1 : ℚ)) i j = 1/2 := by
    rw [half_edge _ w.2.2.2.2.2.symm]
    simp [Matrix.single_apply,w.2.2.2.2.2.ne]
  rw [opposite_apply _ w.2.2.2.1]
  have n (p q : V) : 0 ≤ (if circuit G a p q b then M (Matrix.single i j (1 : ℚ)) p q else 0) := by
    split
    · exact half_single_nonneg _ _ _ _
    · exact le_rfl
  calc
    (1/2 : ℚ) = if circuit G a i j b then M (Matrix.single i j (1 : ℚ)) i j else 0 := by
      rw [ite_eq_left q,e]
    _ ≤ ∑ c, if circuit G a i c b then M (Matrix.single i j (1 : ℚ)) i c else 0 :=
      single_le_sum (f := fun c => if circuit G a i c b then M (Matrix.single i j (1 : ℚ)) i c
        else 0) (fun c _ => n i c) (mem_univ j)
    _ ≤ _ := single_le_sum (f := fun p => ∑ c, if circuit G a p c b then
        M (Matrix.single i j (1 : ℚ)) p c else 0) (fun p _ => sum_nonneg fun c _ => n p c)
          (mem_univ i)

lemma face_first (h : G.IsSRGWith 99 14 1 2) : 2772 ≤ tr (O ∘ₗ τ ∘ₗ O) := by
  rw [opposite_total (τ ∘ₗ O) fun X => half_face _]
  have t := around_mono (G := G) (F := fun _ _ _ _ => 1/6 * 1)
    (H := fun i a b j => (τ ∘ₗ O) (Matrix.single i j 1) a b) fun i a b j w => by
      obtain ⟨c,ac,bc⟩ := Diagonal.triangle h w.2.2.2.1
      change _ ≤ τ (O (Matrix.single i j 1)) a b
      rw [face_apply h _ w.2.2.2.1 ac bc,opposite_half]
      linarith only [opposite_back w,opposite_lower (G := G) i j b c,opposite_lower (G := G) i j a
          c]
  rw [around_scale (1/6) fun _ _ _ _ => 1,around_count h] at t
  linarith only [t]

lemma face_single (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z)
    (f : G.Adj s t) : τ (Matrix.single i j (1 : ℚ)) s t ≤ 1/6 ∧
      (¬ ((s = i ∨ s = j ∨ s = z) ∧ (t = i ∨ t = j ∨ t = z)) →
        τ (Matrix.single i j (1 : ℚ)) s t = 0) := by
  obtain ⟨r,sr,tr'⟩ := Diagonal.triangle h f
  have m {p q : V} (g : G.Adj p q) : M (Matrix.single i j (1 : ℚ)) p q =
      if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then 1/2 else 0 := by
    rw [half_edge _ g,Matrix.single_apply,Matrix.single_apply]
    by_cases c1 : p = i ∧ q = j
    · obtain ⟨rfl,rfl⟩ := c1
      simp [e.ne]
    by_cases c2 : p = j ∧ q = i
    · obtain ⟨rfl,rfl⟩ := c2
      simp [e.ne]
    rw [ite_eq_right fun g => c1 ⟨g.1.symm,g.2.symm⟩,ite_eq_right fun g => c2 ⟨g.2.symm,g.1.symm⟩,
      ite_eq_right fun g => g.elim c1 c2]
    norm_num
  rw [face_apply h _ f sr tr',m f,m tr',m sr]
  have st := f.ne
  have nsr := sr.ne
  have ntr := tr'.ne
  have ij := e.ne
  constructor
  · have x12 : ((s = i ∧ t = j) ∨ (s = j ∧ t = i)) → ((t = i ∧ r = j) ∨ (t = j ∧ r = i)) → False
      := by
      rintro (⟨p,q⟩|⟨p,q⟩) (⟨p',q'⟩|⟨p',q'⟩)
      · exact ij (p'.symm.trans q)
      · exact nsr (p.trans q'.symm)
      · exact nsr (p.trans q'.symm)
      · exact ij (q.symm.trans p')
    have x13 : ((s = i ∧ t = j) ∨ (s = j ∧ t = i)) → ((s = i ∧ r = j) ∨ (s = j ∧ r = i)) → False
        := by
      rintro (⟨p,q⟩|⟨p,q⟩) (⟨p',q'⟩|⟨p',q'⟩)
      · exact ntr (q.trans q'.symm)
      · exact ij (p.symm.trans p')
      · exact ij (p'.symm.trans p)
      · exact ntr (q.trans q'.symm)
    have x23 : ((t = i ∧ r = j) ∨ (t = j ∧ r = i)) → ((s = i ∧ r = j) ∨ (s = j ∧ r = i)) → False
        := by
      rintro (⟨p,q⟩|⟨p,q⟩) (⟨p',q'⟩|⟨p',q'⟩)
      · exact st (p'.trans p.symm)
      · exact ij (q'.symm.trans q)
      · exact ij (q.symm.trans q')
      · exact st (p'.trans p.symm)
    by_cases c1 : (s = i ∧ t = j) ∨ (s = j ∧ t = i)
    · rw [ite_eq_left c1,ite_eq_right (x12 c1),ite_eq_right (x13 c1)]; norm_num
    by_cases c2 : (t = i ∧ r = j) ∨ (t = j ∧ r = i)
    · rw [ite_eq_right c1,ite_eq_left c2,ite_eq_right (x23 c2)]; norm_num
    rw [ite_eq_right c1,ite_eq_right c2]
    split <;> norm_num
  · intro n
    have c1 : ¬ ((s = i ∧ t = j) ∨ (s = j ∧ t = i)) := by
      rintro (⟨p,q⟩|⟨p,q⟩)
      · exact n ⟨Or.inl p,Or.inr (Or.inl q)⟩
      · exact n ⟨Or.inr (Or.inl p),Or.inl q⟩
    have c2 : ¬ ((t = i ∧ r = j) ∨ (t = j ∧ r = i)) := by
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact n ⟨Or.inr (Or.inr (Diagonal.unique h e f.symm sr.symm iz jz)),Or.inl rfl⟩
      · exact n ⟨Or.inr (Or.inr (Diagonal.unique h e sr.symm f.symm iz jz)),Or.inr (Or.inl rfl)⟩
    have c3 : ¬ ((s = i ∧ r = j) ∨ (s = j ∧ r = i)) := by
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact n ⟨Or.inl rfl,Or.inr (Or.inr (Diagonal.unique h e f tr'.symm iz jz))⟩
      · exact n ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr (Diagonal.unique h e tr'.symm f iz jz))⟩
    rw [ite_eq_right c1,ite_eq_right c2,ite_eq_right c3]
    norm_num

lemma face_opposite (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z)
    (f : G.Adj a b) (s' t' : V)
    (only : ∀ s t, circuit G a s t b → (s = i ∨ s = j ∨ s = z) → (t = i ∨ t = j ∨ t = z) →
      s = s' ∧ t = t') :
    O (τ (Matrix.single i j (1 : ℚ))) a b ≤ if circuit G a s' t' b then 1/6 else 0 := by
  rw [opposite_apply _ f,half_face]
  have z0 (s t : V) (n : ¬ (s = s' ∧ t = t')) :
      (if circuit G a s t b then τ (Matrix.single i j (1 : ℚ)) s t else 0) = 0 := by
    split
    · next q =>
      exact (face_single h e iz jz q.2.2.2.1).2 fun m => n (only s t q m.1 m.2)
    · rfl
  rw [sum_eq_single s' (fun s _ n => sum_eq_zero fun t _ => z0 s t fun m => n m.1) (by simp),
    sum_eq_single t' (fun t _ n => z0 s' t fun m => n m.2) (by simp)]
  split
  · next q => exact (face_single h e iz jz q.2.2.2.1).1
  · exact le_rfl

lemma face_second (h : G.IsSRGWith 99 14 1 2) :
    tr (O ∘ₗ τ ∘ₗ O ∘ₗ τ) ≤ 924 + 4/3 * ((prismPairs G).card : ℚ) := by
  rw [opposite_total (τ ∘ₗ O ∘ₗ τ) fun X => half_face _]
  have t := around_mono (G := G) (F := fun i a b j => (τ ∘ₗ O ∘ₗ τ) (Matrix.single i j 1) a b)
    (H := fun i a b j => 1/18 * 1 + 1/9 * prismWalk G i a b j) fun i a b j w => by
      have ⟨ib,aj,ia,ab,bj,ji⟩ := w
      obtain ⟨c,ac,bc⟩ := Diagonal.triangle h ab
      obtain ⟨z,jz,iz⟩ := Diagonal.triangle h ji
      have naj : ¬ G.Adj a j := w.rot.missing h
      have nib : ¬ G.Adj i b := w.missing h
      have naz : ¬ G.Adj a z := fun g => aj (Diagonal.unique h iz ia g.symm ji.symm jz.symm)
      have nbz : ¬ G.Adj b z := fun g => ib (Diagonal.unique h jz ji iz.symm bj.symm g.symm)
      have nci : ¬ G.Adj c i := fun g => ib (Diagonal.unique h ac ia.symm g ab bc.symm)
      have ncj : ¬ G.Adj c j := fun g => aj (Diagonal.unique h bc ab.symm ac.symm bj g)
      have near {s t : V} (q : circuit G a s t b) (m : s = i ∨ s = j ∨ s = z)
          (n : t = i ∨ t = j ∨ t = z) : s = i ∧ t = j := by
        have as := q.2.2.1
        have tb := q.2.2.2.2.1
        refine ⟨m.elim id fun m => m.elim (fun e => (naj (e ▸ as)).elim) fun e => (naz (e ▸
            as)).elim,
          n.elim (fun e => (nib (e ▸ tb)).elim) fun n => n.elim id fun e => (nbz (e ▸
              tb.symm)).elim⟩
      have o1 := face_opposite h ji.symm iz jz ab i j fun s t q m n => near q m n
      have o2 := face_opposite h ji.symm iz jz bc j z fun s t q m n => by
        have bs := q.2.2.1
        have tc := q.2.2.2.2.1
        have sj : s = j := m.elim (fun e => (nib (e ▸ bs.symm)).elim) fun m => m.elim id fun e =>
          (nbz (e ▸ bs)).elim
        exact ⟨sj,n.elim (fun e => (nci (e ▸ tc.symm)).elim) fun n => n.elim
          (fun e => (ncj (e ▸ tc.symm)).elim) id⟩
      have o3 := face_opposite h ji.symm iz jz ac i z fun s t q m n => by
        have as := q.2.2.1
        have tc := q.2.2.2.2.1
        have si : s = i := m.elim id fun m => m.elim (fun e => (naj (e ▸ as)).elim) fun e =>
          (naz (e ▸ as)).elim
        exact ⟨si,n.elim (fun e => (nci (e ▸ tc.symm)).elim) fun n => n.elim
          (fun e => (ncj (e ▸ tc.symm)).elim) id⟩
      have c1 : (if circuit G a i j b then (1/6 : ℚ) else 0) ≤ 1/6 := by split <;> norm_num
      have c2 : (if circuit G b j z c then (1/6 : ℚ) else 0) ≤ A z c / 6 := by
        split
        · next q => rw [show A z c = 1 by simp [q.2.2.2.2.1]]
        · exact div_nonneg (adj_nonneg_rat _ _) (by norm_num)
      have c3 : (if circuit G a i z c then (1/6 : ℚ) else 0) ≤ A z c / 6 := by
        split
        · next q => rw [show A z c = 1 by simp [q.2.2.2.2.1]]
        · exact div_nonneg (adj_nonneg_rat _ _) (by norm_num)
      change τ (O (τ (Matrix.single i j 1))) a b ≤ _
      rw [face_apply h _ ab ac bc,opposite_half,prism_walk h w ac bc iz jz]
      linarith only [o1,o2,o3,c1,c2,c3]
  rw [around_add,around_scale (1/18) fun _ _ _ _ => 1,around_scale (1/9) (prismWalk G),
    around_count h,prism_around h] at t
  linarith only [t]

end Conway99.Correspondence
