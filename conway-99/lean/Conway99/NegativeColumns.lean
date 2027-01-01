module

public import Conway99.PairCutTips

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {H : Submodule ℚ (V → ℚ)} {S : Submodule ℚ (Matrix V V ℚ)} {i j : V}

def NegativeColumnBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ H : Submodule ℚ (V → ℚ), H ≤ eigenspaceF G →
    ∀ S : Submodule ℚ (Matrix V V ℚ),
      (∀ X ∈ S, X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ i j, G.Adj i j → X i j = 0) ∧
        ∀ j, X.col j ∈ H) →
      finrank ℚ S ≤ (finrank ℚ H - 2).choose 2

lemma negative_center_bound (h : G.IsSRGWith 99 14 1 2) (x : V → ℚ)
    (z : ∑ i, x i = 0) : x ⬝ᵥ (G.adjMatrix ℚ *ᵥ x) ≤ 3 * (x ⬝ᵥ x) := by
  have a : TriangleForest.onesMatrix V *ᵥ x = 0 := by
    funext i
    simpa [mulVec_apply,dotProduct,TriangleForest.onesMatrix] using z
  have p := TriangleForest.dotProduct_self_nonneg (projF G *ᵥ x)
  have e : (projF G *ᵥ x) ⬝ᵥ (projF G *ᵥ x) = x ⬝ᵥ (projF G *ᵥ x) := by
    conv => rhs; rw [← projF_mul_self h,← mulVec_mulVec,dotProduct_mulVec,
      ← Matrix.mulVec_transpose,projF_transpose]
  rw [e,projF,smul_mulVec,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,a,
    smul_zero,add_zero,dotProduct_smul,dotProduct_sub,dotProduct_smul] at p
  simp only [smul_eq_mul] at p
  linarith

lemma negative_cut (h : G.IsSRGWith 99 14 1 2)
    (u v : V → ℚ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (pu : 0 < u i) (pv : 0 < v j)
    (sep : ∀ a b, u a ≠ 0 → v b ≠ 0 → a ≠ b ∧ ¬ G.Adj a b)
    (eu : ∀ a, u a ≠ 0 → 4 * u a ≤ (G.adjMatrix ℚ *ᵥ u) a)
    (ev : ∀ a, v a ≠ 0 → 4 * v a ≤ (G.adjMatrix ℚ *ᵥ v) a) : False := by
  let r := ∑ a, u a
  let s := ∑ a, v a
  have pr : 0 < r := sum_pos' (fun a _ => hu a) ⟨i,mem_univ _,pu⟩
  have ps : 0 < s := sum_pos' (fun a _ => hv a) ⟨j,mem_univ _,pv⟩
  let x := s • u - r • v
  have z : ∑ a, x a = 0 := by
    simp only [x,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
    exact sub_eq_zero.mpr (mul_comm s r)
  have x0 : x ≠ 0 := by
    have vi : v i = 0 := by
      by_contra e
      exact (sep i i pu.ne' e).1 rfl
    intro e
    have f := congrFun e i
    simp [x,vi,ps.ne',pu.ne'] at f
  have lo : 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℚ *ᵥ x) := by
    rw [dotProduct,dotProduct,mul_sum]
    refine sum_le_sum fun a _ => ?_
    dsimp only [x]
    rw [mulVec_sub,mulVec_smul,mulVec_smul]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases ua : u a = 0
    · by_cases va : v a = 0
      · simp [ua,va]
      have e : (G.adjMatrix ℚ *ᵥ u) a = 0 := by
        rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
        exact sum_eq_zero fun b hb => by
          by_contra ne
          exact (sep b a ne va).2 (show G.Adj a b by simpa using hb).symm
      rw [ua,e]
      nlinarith only [mul_le_mul_of_nonneg_left (ev a va) (mul_nonneg (sq_nonneg r) (hv a))]
    · have va : v a = 0 := by
        by_contra e
        exact (sep a a ua e).1 rfl
      have e : (G.adjMatrix ℚ *ᵥ v) a = 0 := by
        rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
        exact sum_eq_zero fun b hb => by
          by_contra ne
          exact (sep a b ua ne).2 (show G.Adj a b by simpa using hb)
      rw [va,e]
      nlinarith only [mul_le_mul_of_nonneg_left (eu a ua) (mul_nonneg (sq_nonneg s) (hu a))]
  linarith [negative_center_bound h x z,TriangleForest.dotProduct_self_pos x0]

def columnActive (H : Submodule ℚ (V → ℚ)) (i : V) : Prop := ∃ x ∈ H, x i ≠ 0

lemma negative_component (h : G.IsSRGWith 99 14 1 2) (w : H ≤ eigenspaceF G)
    (P : V → Prop) (hi : columnActive H i) (hj : columnActive H j)
    (step : ∀ a b, columnActive H a → columnActive H b → G.Adj a b → P a → P b)
    (pi : P i) : P j := by
  classical
  by_contra pj
  obtain ⟨f,hf,fi⟩ := hi
  obtain ⟨g,hg,gj⟩ := hj
  let u (a : V) := if P a then |f a| else 0
  let v (a : V) := if P a then 0 else |g a|
  have au (a) (ha : u a ≠ 0) : columnActive H a ∧ P a := by
    have e : P a := by by_contra n; simp [u,n] at ha
    exact ⟨⟨f,hf,by simpa [u,e] using ha⟩,e⟩
  have av (a) (ha : v a ≠ 0) : columnActive H a ∧ ¬ P a := by
    have e : ¬ P a := by intro n; simp [v,n] at ha
    exact ⟨⟨g,hg,by simpa [v,e] using ha⟩,e⟩
  have expansion (y : V → ℚ) (hy : y ∈ H) (a : V) :
      4 * |y a| ≤ ∑ b ∈ G.neighborFinset a, |y b| := by
    have e := congrFun ((mem_eigenspaceF_iff y).mp (w hy)) a
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at e
    have k := abs_sum_le_sum_abs y (G.neighborFinset a)
    rw [e,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℚ) < 4)] at k
    exact k
  refine negative_cut (i := i) (j := j) h u v (fun a => by unfold u; split <;> simp)
    (fun a => by unfold v; split <;> simp) (by simpa [u,pi] using fi)
    (by simpa [v,pj] using gj) ?_ ?_ ?_
  · intro a b ha hb
    obtain ⟨ca,pa⟩ := au a ha
    obtain ⟨cb,pb⟩ := av b hb
    exact ⟨fun e => pb (e ▸ pa),fun e => pb (step a b ca cb e pa)⟩
  · intro a ha
    obtain ⟨ca,pa⟩ := au a ha
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,show u a = |f a| from ite_eq_left pa]
    refine (expansion f hf a).trans (sum_le_sum fun b hb => ?_)
    by_cases n : f b = 0
    · simp [u,n]
    simp [u,step a b ca ⟨f,hf,n⟩ (show G.Adj a b by simpa using hb) pa]
  · intro a ha
    obtain ⟨ca,pa⟩ := av a ha
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,show v a = |g a| from ite_eq_right pa]
    refine (expansion g hg a).trans (sum_le_sum fun b hb => ?_)
    by_cases n : g b = 0
    · simp [v,n]
    have pb : ¬ P b := fun t => pa (step b a ⟨g,hg,n⟩ ca
      (show G.Adj a b by simpa using hb).symm t)
    simp [v,pb]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma negative_image_step
    (p : ∀ X ∈ S, X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ i j, G.Adj i j → X i j = 0) ∧
        ∀ j, X.col j ∈ H)
    (hi : columnActive H i) (hj : columnActive H j) (e : G.Adj i j)
    (big : finrank ℚ H ≤ finrank ℚ (S.map (pairCutColumn j)) + 2) :
    S.map (pairCutColumn i) ≤ S.map (pairCutColumn j) := by
  let U := H ⊓ LinearMap.ker (LinearMap.proj i)
  let W := U ⊓ LinearMap.ker (LinearMap.proj j)
  have a : U < H := by
    obtain ⟨f,hf,fi⟩ := hi
    exact lt_of_le_not_ge inf_le_left (fun l => fi (l hf).2)
  by_cases z : ∃ f ∈ H, f i = 0 ∧ f j ≠ 0
  · obtain ⟨f,hf,fi,fj⟩ := z
    have d : W < U := lt_of_le_not_ge inf_le_left (fun l => fj (l (show f ∈ U from ⟨hf,fi⟩)).2)
    have l : S.map (pairCutColumn j) ≤ W := by
      rintro _ ⟨X,hX,rfl⟩
      exact ⟨⟨(p X hX).2.2.2 j,(p X hX).2.2.1 i j e⟩,(p X hX).2.1 j⟩
    have b := Submodule.finrank_lt_finrank_of_lt a
    have c := Submodule.finrank_lt_finrank_of_lt d
    rw [Submodule.eq_of_le_of_finrank_le l (by omega)]
    rintro _ ⟨X,hX,rfl⟩
    exact ⟨⟨(p X hX).2.2.2 i,(p X hX).2.1 i⟩,(p X hX).2.2.1 j i e.symm⟩
  · obtain ⟨g,hg,gj⟩ := hj
    rintro _ ⟨X,hX,rfl⟩
    refine ⟨(g i / g j) • X, S.smul_mem _ hX,?_⟩
    funext k
    have y := (p X hX).2.2.2 k
    have m := H.sub_mem (H.smul_mem (g i) y) (H.smul_mem (X i k) hg)
    have c : (g i • X.col k - X i k • g) j = 0 := by
      by_contra n
      exact z ⟨_,m,by simp [mul_comm],n⟩
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply] at c
    change (g i / g j) * X k j = X k i
    rw [(p X hX).1.apply j k,(p X hX).1.apply i k,div_mul_eq_mul_div,div_eq_iff gj]
    exact sub_eq_zero.mp c

lemma negative_pivot (h : G.IsSRGWith 99 14 1 2) (w : H ≤ eigenspaceF G)
    (p : ∀ X ∈ S, X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ i j, G.Adj i j → X i j = 0) ∧
        ∀ j, X.col j ∈ H) (n : S ≠ ⊥) :
    ∃ i, columnActive H i ∧ finrank ℚ (S.map (pairCutColumn i)) + 3 ≤ finrank ℚ H := by
  obtain ⟨X,hX,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  obtain ⟨a,b,x⟩ : ∃ a b, X a b ≠ 0 := by
    by_contra! no
    exact h0 (Matrix.ext fun i j => no i j)
  have ha : columnActive H a := ⟨_,(p X hX).2.2.2 b,x⟩
  have hb : columnActive H b := ⟨_,(p X hX).2.2.2 a,by
    change X b a ≠ 0
    rwa [(p X hX).1.apply a b]⟩
  by_contra! no
  let P (i : V) := X.col b ∈ S.map (pairCutColumn i)
  have st : ∀ i j, columnActive H i → columnActive H j → G.Adj i j → P i → P j := by
    intro i j hi hj e
    exact negative_image_step p hi hj e (by have := no j hj; omega) (x := X.col b)
  have k := negative_component h w P hb ha st ⟨X,hX,rfl⟩
  obtain ⟨Y,hY,c⟩ := k
  exact x ((congrFun c a).symm.trans ((p Y hY).2.1 a))

theorem negative_column_bound : NegativeColumnBound := by
  intro V _ _ G _ h H w S p
  suffices ∀ d : ℕ, ∀ U : Submodule ℚ (V → ℚ), U ≤ eigenspaceF G → finrank ℚ U ≤ d →
      ∀ R : Submodule ℚ (Matrix V V ℚ),
      (∀ X ∈ R, X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ i j, G.Adj i j → X i j = 0) ∧
        ∀ j, X.col j ∈ U) → finrank ℚ R ≤ (d - 2).choose 2 by
    exact this _ H w le_rfl S p
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro U u le R q
    by_cases r : R = ⊥
    · rw [r,finrank_bot]; exact Nat.zero_le _
    obtain ⟨i,⟨f,hf,fi⟩,c⟩ := negative_pivot h u q r
    let B := U ⊓ LinearMap.ker (LinearMap.proj i)
    have b : B < U := lt_of_le_not_ge inf_le_left (fun l => fi (l hf).2)
    have a := Submodule.finrank_lt_finrank_of_lt b
    have l := ih (d-1) (by omega) B (le_trans inf_le_left u) (by omega)
      (R ⊓ LinearMap.ker (pairCutColumn i)) (by
        intro X z
        obtain ⟨v,e,k,m⟩ := q X z.1
        refine ⟨v,e,k,fun j => ⟨m j,?_⟩⟩
        change X i j = 0
        rw [← v.apply i j]
        exact congrFun (show pairCutColumn i X = 0 from z.2) j)
    have t := restrict_rank R (pairCutColumn i)
    rw [show d-2 = (d-3).succ by omega,Nat.choose_succ_succ,Nat.choose_one_right]
    rw [show d-1-2 = d-3 by omega] at l
    change finrank ℚ R ≤ d-3 + (d-3).choose 2
    omega

end Conway99.Correspondence
