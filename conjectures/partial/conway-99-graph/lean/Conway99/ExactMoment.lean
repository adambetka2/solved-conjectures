module

public import Conway99.SlopeEnergy
public import Conway99.PrismBounds

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "N" => _root_.SimpleGraph.neighborFinset G
local notation "d" => impulse x y u v
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
local notation "Z" => doubleMove G

lemma matched_exact (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (l : G.Adj x a) (r : G.Adj y b) :
    2 * P (A * d * A) a b ≤ (if b ∈ across G a then 1 else 0) +
      (if a ≠ b then A y a * A x b else 0) + squareMatches G u v a b -
      (if b ∈ across G a then squareMatches G a b x y + squareMatches G x y a b else 0) := by
  by_cases m : b ∈ across G a
  · obtain ⟨i,j,w⟩ := circuit_of_across h m
    have s : (A * d * A).IsSymm := by
      rw [Matrix.IsSymm,transpose_mul,transpose_mul,adjMatrix_transpose,(impulse_symm _ _ _ _).eq,
        Matrix.mul_assoc]
    have t (p q : V) : A p q = A q p := (G.isSymm_adjMatrix (α := ℚ)).apply q p
    rw [sign_circuit h _ w,s.apply a b,s.apply i j,matches_pair h w u v,matches_pair h q a b,
      matches_pair h w x y,sandwich_impulse,sandwich_impulse,ite_eq_left m,ite_eq_left w.1,
      ite_eq_left m,t a x,t a y,t i x,t i y,t i u,t i v,
      show A x a = 1 by simp [l],show A y b = 1 by simp [r],t b u,t b v]
    linarith only
  rw [sign_apply,ite_eq_right m,ite_eq_right m,ite_eq_right m,mul_zero,zero_add,sub_zero]
  exact add_nonneg (by split; exact mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _); exact le_rfl)
    (matches_nonneg _ _ _ _)

def cornerLoss (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℚ :=
  ∑ a ∈ G.neighborFinset x, ∑ b ∈ G.neighborFinset y,
    if b ∈ across G a then squareMatches G a b x y else 0

def turnedLoss (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℚ :=
  ∑ a ∈ G.neighborFinset x, ∑ b ∈ G.neighborFinset y,
    if b ∈ across G a then squareMatches G x y a b else 0

lemma matched_split (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    2 * (A * (P (A * d * A)) * A) x y ≤
      170 + (∑ a ∈ N x, ∑ b ∈ N y, squareMatches G u v a b) - cornerLoss G x y -
        turnedLoss G x y := by
  have m := (mem_across (G := G)).mpr ⟨q.1,q.missing h⟩
  have t := sum_le_sum (s := N x) fun a l => sum_le_sum (s := N y) fun b r =>
    matched_exact (G := G) (u := u) (v := v) (a := a) (b := b) (x := x) (y := y) h q
      (by simpa using l) (by simpa using r)
  have e (a b : V) : (if b ∈ across G a then squareMatches G a b x y + squareMatches G x y a b
      else 0) = (if b ∈ across G a then squareMatches G a b x y else 0) +
      (if b ∈ across G a then squareMatches G x y a b else 0) := by split <;> simp
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,across_mass h m,pair_match_far h m] at t
  rw [neighbor_sandwich]
  unfold cornerLoss turnedLoss
  linarith only [t]

lemma matched_total (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    2 * (A * (P (A * d * A)) * A) x y ≤ 228 - cornerLoss G x y - turnedLoss G x y := by
  linarith only [matched_split h q,square_matches h q]

lemma corner_total (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    2 - (directions G x y : ℚ) ≤ cornerLoss G x y := by
  have m := (mem_across (G := G)).mpr ⟨q.1,q.missing h⟩
  let f (a b : V) : ℚ := A a u * A b v + A a v * A b u
  have p {s : V} (e : G.Adj x s) : (∑ a ∈ N x, A a s) = 1 := by
    simpa only [(G.isSymm_adjMatrix (α := ℚ)).apply] using common_sum h e
  have p' {s : V} (e : G.Adj y s) : (∑ a ∈ N y, A a s) = 1 := by
    simpa only [(G.isSymm_adjMatrix (α := ℚ)).apply] using common_sum h e
  have total : (∑ a ∈ N x, ∑ b ∈ N y, f a b) = 2 := by
    simp only [f,sum_add_distrib,← sum_mul_sum,p q.2.2.1,p q.2.2.2.2.2.symm,
      p' q.2.2.2.1.symm,p' q.2.2.2.2.1]
    norm_num
  have edges : (∑ a ∈ N x, ∑ b ∈ N y, A a b * f a b) ≤ directions G x y := by
    have g (a b : V) (l : a ∈ N x) (r : b ∈ N y) : A a b * f a b ≤
        if a ∈ tips G x y then if b ∈ tips G y x then A a b else 0 else 0 := by
      have xa : G.Adj x a := by simpa using l
      have yb : G.Adj y b := by simpa using r
      have cu : u ∈ common G x y := (mem_common (G := G)).mpr ⟨q.2.2.1,q.2.2.2.1.symm⟩
      have cv : v ∈ common G x y := (mem_common (G := G)).mpr ⟨q.2.2.2.2.2.symm,q.2.2.2.2.1⟩
      have cu' : u ∈ common G y x := (mem_common (G := G)).mpr ⟨q.2.2.2.1.symm,q.2.2.1⟩
      have cv' : v ∈ common G y x := (mem_common (G := G)).mpr ⟨q.2.2.2.2.1,q.2.2.2.2.2.symm⟩
      have no : ¬ (G.Adj a u ∧ G.Adj a v) := by
        rintro ⟨s,t⟩
        have e : a ∈ common G u v := (mem_common (G := G)).mpr ⟨s.symm,t.symm⟩
        rw [q.rot.parents h,mem_insert,mem_singleton] at e
        exact e.elim (fun k => q.missing h (k ▸ xa)) (fun k => xa.ne k.symm)
      by_cases s : G.Adj a u <;> by_cases t : G.Adj a v
      · exact (no ⟨s,t⟩).elim
      · by_cases k : G.Adj b v
        · rw [ite_eq_left ((mem_tips (G := G)).mpr ⟨xa,u,cu,s⟩),ite_eq_left ((mem_tips (G := G)).mpr ⟨yb,v,cv',k⟩)]
          simp [f,s,t,k]
        · have z : f a b = 0 := by simp [f,t,k]
          rw [z,mul_zero]
          split_ifs <;> first | exact adj_nonneg_rat _ _ | exact le_rfl
      · by_cases k : G.Adj b u
        · rw [ite_eq_left ((mem_tips (G := G)).mpr ⟨xa,v,cv,t⟩),ite_eq_left ((mem_tips (G := G)).mpr ⟨yb,u,cu',k⟩)]
          simp [f,s,t,k]
        · have z : f a b = 0 := by simp [f,s,k]
          rw [z,mul_zero]
          split_ifs <;> first | exact adj_nonneg_rat _ _ | exact le_rfl
      · have z : f a b = 0 := by simp [f,s,t]
        rw [z,mul_zero]
        split_ifs <;> first | exact adj_nonneg_rat _ _ | exact le_rfl
    refine (sum_le_sum fun a l => sum_le_sum fun b r => g a b l r).trans ?_
    have tx : tips G x y ⊆ N x := filter_subset _ _
    have ty : tips G y x ⊆ N y := filter_subset _ _
    have k (a : V) : (∑ b ∈ N y, if a ∈ tips G x y then if b ∈ tips G y x then A a b else 0 else 0) =
        if a ∈ tips G x y then ∑ b ∈ tips G y x, A a b else 0 := by
      split
      · rw [← sum_filter]
        congr 1
        ext b
        simp
      · simp
    simp only [k]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr tx,directions,Rigidity.mass]
    push_cast
    apply le_of_eq
    refine sum_congr rfl fun a _ => ?_
    rw [Rigidity.hit]
    push_cast
    exact sum_congr rfl fun b _ => by simp [Rigidity.edge]
  have g (a b : V) (l : a ∈ N x) : f a b - A a b * f a b ≤
      if b ∈ across G a then squareMatches G a b x y else 0 := by
    have xa : G.Adj x a := by simpa using l
    have n : 0 ≤ f a b := add_nonneg (mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _))
      (mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _))
    by_cases e : a = b
    · subst b
      have z : f a a = 0 := by
        by_cases s : G.Adj a u
        · have t : ¬ G.Adj a v := by
            intro t
            have e : a ∈ common G u v := (mem_common (G := G)).mpr ⟨s.symm,t.symm⟩
            rw [q.rot.parents h,mem_insert,mem_singleton] at e
            exact e.elim (fun k => q.missing h (k ▸ xa)) (fun k => xa.ne k.symm)
          simp [f,t]
        simp [f,s]
      simp [z]
    by_cases s : G.Adj a b
    · simp [s]
    rw [ite_eq_left ((mem_across (G := G)).mpr ⟨e,s⟩),matches_pair h q a b]
    simp [s,f]
  have w := sum_le_sum (s := N x) fun a l => sum_le_sum (s := N y) fun b _ => g a b l
  simp only [sum_sub_distrib,total] at w
  unfold cornerLoss
  linarith only [w,edges]

lemma loss_swap :
    (∑ x, ∑ y ∈ across G x, turnedLoss G x y) = ∑ x, ∑ y ∈ across G x, cornerLoss G x y := by
  let f (x y a b : V) : ℚ :=
    if y ∈ across G x ∧ b ∈ across G a ∧ G.Adj x a ∧ G.Adj y b then squareMatches G x y a b else 0
  have l : (∑ x, ∑ y ∈ across G x, turnedLoss G x y) = ∑ x, ∑ y, ∑ a, ∑ b, f x y a b := by
    refine sum_congr rfl fun x _ => ?_
    refine Eq.trans ?_ (sum_subset (subset_univ (across G x)) fun y _ e => ?_)
    · refine sum_congr rfl fun y m => ?_
      unfold turnedLoss
      refine Eq.trans ?_ (sum_subset (subset_univ (N x)) fun a _ e => ?_)
      · refine sum_congr rfl fun a s => ?_
        refine Eq.trans ?_ (sum_subset (subset_univ (N y)) fun b _ e => ?_)
        · refine sum_congr rfl fun b t => ?_
          simp only [f,m,(by simpa using s : G.Adj x a),(by simpa using t : G.Adj y b),true_and,
            and_true]
        · simp only [f,(by simpa using e : ¬ G.Adj y b),and_false,↓reduceIte]
      · exact sum_eq_zero fun b _ => by
          simp only [f,(by simpa using e : ¬ G.Adj x a),false_and,and_false,↓reduceIte]
    · exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by simp only [f,e,false_and,↓reduceIte]
  have r : (∑ x, ∑ y ∈ across G x, cornerLoss G x y) = ∑ x, ∑ y, ∑ a, ∑ b, f a b x y := by
    refine sum_congr rfl fun x _ => ?_
    refine Eq.trans ?_ (sum_subset (subset_univ (across G x)) fun y _ e => ?_)
    · refine sum_congr rfl fun y m => ?_
      unfold cornerLoss
      refine Eq.trans ?_ (sum_subset (subset_univ (N x)) fun a _ e => ?_)
      · refine sum_congr rfl fun a s => ?_
        refine Eq.trans ?_ (sum_subset (subset_univ (N y)) fun b _ e => ?_)
        · refine sum_congr rfl fun b t => ?_
          simp only [f,m,(by simpa using s : G.Adj x a).symm,(by simpa using t : G.Adj y b).symm,
            and_true]
        · exact ite_eq_right fun k => e (by simpa using k.2.2.2.symm)
      · exact sum_eq_zero fun b _ => ite_eq_right fun k => e (by simpa using k.2.2.1.symm)
    · exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by
        simp only [f,e,false_and,and_false,↓reduceIte]
  rw [l,r]
  calc
    _ = ∑ x, ∑ a, ∑ y, ∑ b, f x y a b := sum_congr rfl fun x _ => sum_comm
    _ = ∑ a, ∑ x, ∑ y, ∑ b, f x y a b := sum_comm
    _ = ∑ a, ∑ x, ∑ b, ∑ y, f x y a b := sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_comm
    _ = ∑ a, ∑ b, ∑ x, ∑ y, f x y a b := sum_congr rfl fun a _ => sum_comm

lemma corner_sum (h : G.IsSRGWith 99 14 1 2) :
    16632 - 12 * ((prismPairs G).card : ℚ) ≤ ∑ x, ∑ y ∈ across G x, cornerLoss G x y := by
  have t := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := across G x) fun y m => by
    obtain ⟨u,v,q⟩ := circuit_of_across h m
    exact corner_total h q
  have p : (∑ x, ∑ y ∈ across G x, (directions G x y : ℚ)) = 12 * ((prismPairs G).card : ℚ) := by
    exact_mod_cast prism_count h
  simp only [sum_sub_distrib,p,sum_const,count_across h,card_univ,h.card,nsmul_eq_mul] at t
  norm_num at t
  linarith only [t]

lemma double_square_trace (h : G.IsSRGWith 99 14 1 2) :
    tr (Z ∘ₗ Z) = ∑ x, ∑ y ∈ across G x,
      (A * P (A * P (Matrix.single x y 1) * A) * A) x y := by
  let K : Module.End ℚ (Matrix V V ℚ) :=
    (LinearMap.mulLeft ℚ A) ∘ₗ (LinearMap.mulRight ℚ A) ∘ₗ Z
  have k (X : Matrix V V ℚ) : K X = A * Z X * A := (Matrix.mul_assoc _ _ _).symm
  have s : Z ∘ₗ Z = P ∘ₗ K := by
    apply LinearMap.ext
    intro X
    rw [LinearMap.comp_apply,LinearMap.comp_apply,k,double_apply (Z X),
      (sign_proj h).map_id _ (double_signs h X)]
  have r : K ∘ₗ P = K := by
    apply LinearMap.ext
    intro X
    rw [LinearMap.comp_apply,k,k,double_factor h]
  rw [s,LinearMap.trace_comp_comm',r,trace_entries]
  refine sum_congr rfl fun x _ => ?_
  refine Eq.trans (sum_subset (subset_univ (across G x)) fun y _ e => ?_).symm
    (sum_congr rfl fun y _ => by rw [k,double_apply])
  have z : P (Matrix.single x y 1) = 0 := by
    ext i j
    by_cases m : j ∈ across G i
    · obtain ⟨u,v,q⟩ := circuit_of_across h m
      have n (a b : V) (w : b ∈ across G a) : Matrix.single x y (1 : ℚ) a b = 0 := by
        rw [Matrix.single_apply,ite_eq_right]
        rintro ⟨rfl,rfl⟩
        exact e w
      have w {a b s t : V} (q : circuit G a s b t) : b ∈ across G a :=
        (mem_across (G := G)).mpr ⟨q.1,q.missing h⟩
      rw [sign_circuit h _ q,n _ _ (w q),n _ _ (w q.rot),n _ _ (w q.rot.rot),n _ _ (w q.rot.rot.rot)]
      simp
    rw [sign_apply,ite_eq_right m,Matrix.zero_apply]
  rw [k,double_apply,z]
  simp

theorem prism_moment_bound (h : G.IsSRGWith 99 14 1 2) :
    tr (Z ∘ₗ Z) ≤ 232848 + 3 * ((prismPairs G).card : ℚ) := by
  have t : ∀ x, ∀ y ∈ across G x, (A * P (A * P (Matrix.single x y 1) * A) * A) x y ≤
      (228 - cornerLoss G x y - turnedLoss G x y) / 8 := by
    intro x y m
    obtain ⟨u,v,q⟩ := circuit_of_across h m
    have e := matched_total h q
    rw [← impulse_projection h q,Matrix.mul_smul,Matrix.smul_mul,map_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] at e
    linarith only [e]
  have s := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := across G x) fun y m => t x y m
  rw [← double_square_trace h] at s
  simp only [← sum_div,sum_sub_distrib,loss_swap,sum_const,count_across h,card_univ,h.card,
    nsmul_eq_mul] at s
  norm_num at s
  linarith only [s,corner_sum h]

theorem prism_square_moment (h : G.IsSRGWith 99 14 1 2) : tr (Z ∘ₗ Z) ≤ 235404 := by
  have p : (prismPairs G).card ≤ 852 := by
    have t := prism_endpoint h
    omega
  have q : ((prismPairs G).card : ℚ) ≤ 852 := by exact_mod_cast p
  linarith only [prism_moment_bound h,q]

theorem prism_upper (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 861 := by
  have t := joint_rank_test h (f := 3) (g := 1) (l := 120)
    (by norm_num) (by norm_num) 57
  by_contra! e
  have k : (862 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  linarith only [t,k,prism_square_moment h,slope_trace h]

end Conway99.Correspondence
