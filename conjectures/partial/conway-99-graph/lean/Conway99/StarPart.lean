module

public import Conway99.ThinRank
public import Conway99.BalancedPaths

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b k : V} {X Y W : Matrix V V ℚ} {f g : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "B" => potential G
local notation "F" => projF G
local notation "M" => edgeHalf G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "ℓ" => loads V
local notation "e'" => endpoints V
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def starEdge (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ) : Matrix V V ℚ :=
  trim G (endpoints V f)

local notation "S" => starEdge G

lemma trim_pair (X Y : Matrix V V ℚ) : entryPair (Q X) Y = entryPair X (Q Y) := by
  rw [dual_pair,trim_dual]

omit [DecidableEq V] in
lemma starEdge_symm (f : V → ℚ) : (S f).IsSymm := trim_symm _

lemma starEdge_trim (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) : Q (S f) = S f :=
  LinearMap.congr_fun (trim_twice h) _

lemma starEdge_loads (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = (-4 : ℚ) • f) : ℓ (S f) = (6 : ℚ) • f := by
  rw [starEdge,trim_load h,e]
  module

lemma starEdge_pair (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = (-4 : ℚ) • f) (g : V → ℚ) :
    entryPair (e' g) (S f) = 12 * (g ⬝ᵥ f) := by
  rw [endpoint_loads _ (starEdge_symm f),starEdge_loads h e,dotProduct_smul,smul_eq_mul]
  ring

lemma starEdge_square (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = (-4 : ℚ) • f) :
    entryPair (S f) (S f) = 12 * (f ⬝ᵥ f) := by
  rw [← starEdge_pair h e]
  change entryPair (Q (e' f)) (S f) = _
  rw [trim_pair,starEdge_trim h]

lemma slope_margin (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = (-4 : ℚ) • f) :
    commutator G (slope G f) = B f - (3/2 : ℚ) • S f - (18 : ℚ) • diagonal f := by
  have m := slope_mem G f
  have t : commutator G (slope G f) = B f + margin G (slope G f) := by
    rw [margin_apply,slope_boundary h]; abel
  have l : ℓ (slope G f) = (9 : ℚ) • f := by
    rw [slope_load h,halfLaplacian,mulVecLin_apply,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,e]
    module
  have s : margin G (slope G f) = -((3/2 : ℚ) • S f) - (18 : ℚ) • diagonal f := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases r : G.Adj i j
    · obtain ⟨k,a,b⟩ := Diagonal.triangle h r
      rw [margin_edge h m r a b,starEdge,trim_endpoints h f r a b,diagonal_apply_ne _ r.ne]
      simp only [slope,Matrix.of_apply,ite_eq_left b.symm,ite_eq_left a]
      ring
    by_cases d : i = j
    · subst j
      rw [margin_apply,Matrix.sub_apply,commutator_diag m,(boundary_signs h _).diag,loads_ones,l,
        starEdge,trim_off _ r,diagonal_apply_eq,Pi.smul_apply,smul_eq_mul]
      ring
    have z : margin G (slope G f) i j = 0 := (boundary_close h m).2 d r
    rw [z,starEdge,trim_off _ r,diagonal_apply_ne _ d]
    norm_num
  rw [t,s]
  abel

lemma slope_sandwich (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = (-4 : ℚ) • f) :
    A * commutator G (slope G f) * A = (-12 : ℚ) • commutator G (slope G f) + (72 : ℚ) • e' f := by
  have m := slope_mem G f
  have l : ℓ (slope G f) = (9 : ℚ) • f := by
    rw [slope_load h,halfLaplacian,mulVecLin_apply,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,e]
    module
  have r : A * slope G f * J = Matrix.of fun i _ => (-36 : ℚ) * f i := by
    ext i j
    rw [loads_ones,loads_mul,l,mulVec_smul,e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      Matrix.of_apply]
    ring
  have q : J * slope G f * A = Matrix.of fun _ j => (36 : ℚ) * f j := by
    have t := congrArg transpose r
    rw [transpose_mul,transpose_mul,onesMatrix_transpose,adjMatrix_transpose,m.1,Matrix.neg_mul,
      Matrix.mul_neg,← Matrix.mul_assoc] at t
    ext i j
    have w := congrFun (congrFun t i) j
    rw [Matrix.neg_apply,transpose_apply,Matrix.of_apply] at w
    rw [Matrix.of_apply]
    linarith only [w]
  have t : A * commutator G (slope G f) * A = (12 : ℚ) • (slope G f * A - A * slope G f) +
      (2 : ℚ) • (J * slope G f * A - A * slope G f * J) := by
    rw [commutator_apply,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc A A,adjMatrix_sq_rat h,
      ← Matrix.mul_assoc A (slope G f) A,Matrix.mul_assoc (A * slope G f) A A,adjMatrix_sq_rat h]
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    module
  rw [t,r,q,commutator_apply]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.of_apply,smul_eq_mul,
    endpoints,LinearMap.coe_mk,AddHom.coe_mk]
  ring

lemma potential_sandwich (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = (-4 : ℚ) • f) :
    A * B f * A = (-12 : ℚ) • commutator G (slope G f) + (72 : ℚ) • e' f +
      (3/2 : ℚ) • (A * S f * A) + (18 : ℚ) • (A * diagonal f * A) := by
  have t := slope_sandwich h e
  have m := slope_margin h e
  have s : B f = commutator G (slope G f) + (3/2 : ℚ) • S f + (18 : ℚ) • diagonal f := by
    rw [m]; abel
  conv_lhs => rw [s]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,t]

lemma starEdge_diagonal (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) : Q (A * diagonal f * A) = -S f := by
  have s : (A * diagonal f * A).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,adjMatrix_transpose,(isSymm_diagonal f).eq,
      Matrix.mul_assoc]
  have t {i j k : V} (r : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k) :
      M (A * diagonal f * A) i j = f k := by
    have w : (A * diagonal f * A) i j = f k := by
      rw [_root_.SimpleGraph.mul_adjMatrix_apply,
        sum_eq_single_of_mem k (by simpa using b) fun l m n => ?_]
      · simp [Matrix.mul_diagonal,a]
      · have q : ¬ G.Adj i l := fun q => n (Diagonal.unique h r q (by simpa using m) a b)
        simp [Matrix.mul_diagonal,q]
    rw [half_edge _ r,s.apply i j,w]
    ring
  ext i j
  by_cases r : G.Adj i j
  · obtain ⟨k,a,b⟩ := Diagonal.triangle h r
    rw [trim_apply h _ r a b,t r a b,t b r.symm a.symm,t a r b.symm,Matrix.neg_apply,starEdge,
      trim_endpoints h f r a b]
    ring
  rw [trim_off _ r,Matrix.neg_apply,starEdge,trim_off _ r,neg_zero]

lemma starEdge_sandwich (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = (-4 : ℚ) • f) :
    entryPair (S f) (A * S f * A) = entryPair (S f) (O (S f)) + 60 * (f ⬝ᵥ f) := by
  have m : M (S f) = S f := half_fixed (starEdge_symm f) fun _ _ r => trim_off _ r
  have n (X Y : Matrix V V ℚ) : entryPair (M X) Y = entryPair X (M Y) := by rw [dual_pair,half_dual]
  have a : entryPair (S f) (M (sandwich G (S f))) = entryPair (S f) (A * S f * A) := by
    rw [← n,m,sandwich_apply]
  have b : entryPair (S f) (M (e' (ℓ (S f)))) = 72 * (f ⬝ᵥ f) := by
    rw [← n,m,starEdge_loads h e,map_smul,entry_smul_right,entry_comm,starEdge_pair h e]
    ring
  rw [opposite_parts,m,entry_sub_right,entry_add_right,a,b,starEdge_square h e]
  ring

lemma starEdge_potential (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = (-4 : ℚ) • f) :
    entryPair (S f) (A * B f * A) = 954 * (f ⬝ᵥ f) + 3/2 * entryPair (S f) (O (S f)) := by
  have p : entryPair (S f) (B f) = 0 := by
    have q := potential_signs h f
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases r : G.Adj i j
    · rw [q.edge r,mul_zero]
    rw [starEdge,trim_off _ r,zero_mul]
  have d : entryPair (S f) (diagonal f) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases r : i = j
    · subst j; rw [starEdge,trim_off _ (G.loopless.irrefl i),zero_mul]
    rw [diagonal_apply_ne _ r,mul_zero]
  have w : entryPair (S f) (A * diagonal f * A) = -(12 * (f ⬝ᵥ f)) := by
    rw [← starEdge_trim h f,trim_pair,starEdge_diagonal h,← neg_one_smul ℚ (S f),entry_smul_right,
      starEdge_square h e]
    ring
  rw [potential_sandwich h e,slope_margin h e]
  simp only [entry_add_right,entry_smul_right,entry_sub_right,p,d,w,starEdge_square h e,starEdge_sandwich h e]
  rw [entry_comm (S f) (e' f),starEdge_pair h e]
  ring

lemma potential_square (h : G.IsSRGWith 99 14 1 2) (l : ℓ (B f) = (-135 : ℚ) • f) :
    entryPair (B f) (B f) = 540 * (f ⬝ᵥ f) := by
  have p := potential_signs h f
  rw [entry_trace p.symm,potential_pair h p,l,dotProduct_smul,smul_eq_mul]
  ring

lemma potential_rayleigh (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = (-4 : ℚ) • f)
    (l : ℓ (B f) = (-135 : ℚ) • f) :
    entryPair (B f) (A * B f * A) = -19629 * (f ⬝ᵥ f) + 9/4 * entryPair (S f) (O (S f)) := by
  have p := potential_signs h f
  have m (X Y : Matrix V V ℚ) : entryPair X (A * Y * A) = entryPair (A * X * A) Y := by
    rw [entry_right,entry_left,adjMatrix_transpose,Matrix.mul_assoc]
  have a : entryPair (B f) (S f) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases r : G.Adj i j
    · rw [p.edge r,zero_mul]
    rw [starEdge,trim_off _ r,mul_zero]
  have d : entryPair (B f) (diagonal f) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases r : i = j
    · subst j; rw [p.diag,zero_mul]
    rw [diagonal_apply_ne _ r,mul_zero]
  have w : entryPair (B f) (A * diagonal f * A) = 270 * (f ⬝ᵥ f) := by
    have t := path_diagonal h f
    have s : entryPair (B f) (A * diagonal f * A) = entryPair (B f) (P (A * diagonal f * A)) := by
      rw [← sign_dual h,(sign_proj h).map_id _ p]
    rw [s,t,entry_smul_right,potential_square h l]
    ring
  have c : entryPair (B f) (e' f) = -(270 * (f ⬝ᵥ f)) := by
    rw [entry_comm,endpoint_loads _ p.symm,l,dotProduct_smul,smul_eq_mul]
    ring
  have q : entryPair (B f) (A * S f * A) =
      954 * (f ⬝ᵥ f) + 3/2 * entryPair (S f) (O (S f)) := by
    rw [m,entry_comm,starEdge_potential h e]
  rw [potential_sandwich h e,slope_margin h e]
  simp only [entry_add_right,entry_smul_right,entry_sub_right,a,d,w,c,q,potential_square h l]
  ring

def negativeColumn (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : V → ℚ :=
  fun i => projF G i x

local notation "c" => negativeColumn G

lemma column_eigen (h : G.IsSRGWith 99 14 1 2) (x : V) : A *ᵥ c x = (-4 : ℚ) • c x := by
  funext i
  exact congrFun (congrFun (adjMatrix_mul_projF h) i) x

lemma column_image (h : G.IsSRGWith 99 14 1 2) (x : V) : F *ᵥ c x = c x := by
  funext i
  exact congrFun (congrFun (projF_mul_self h) i) x

lemma column_loads (h : G.IsSRGWith 99 14 1 2) (x : V) : ℓ (B (c x)) = (-135 : ℚ) • c x := by
  have t := load_negative h (c x)
  rwa [column_image h] at t

lemma column_products (h : G.IsSRGWith 99 14 1 2) (i j : V) : (∑ x, c x i * c x j) = F i j := by
  have t := congrFun (congrFun (projF_mul_self h) i) j
  rw [Matrix.mul_apply] at t
  rw [← t]
  exact sum_congr rfl fun x _ => by
    rw [negativeColumn,negativeColumn,← congrFun (congrFun (projF_transpose (G := G)) x) j]
    rfl

lemma column_mass (h : G.IsSRGWith 99 14 1 2) : (∑ x, c x ⬝ᵥ c x) = 44 := by
  simp only [dotProduct]
  rw [sum_comm,← trace_projF h,Matrix.trace]
  exact sum_congr rfl fun i _ => column_products h i i

omit [Fintype V] in
lemma negative_entry (i j : V) : F i j = (if i = j then 3/7 else 0) - A i j / 7 + 1/63 := by
  simp only [projF,onesMatrix,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.of_apply,
    Matrix.one_apply,smul_eq_mul]
  split_ifs <;> ring

lemma column_far (h : G.IsSRGWith 99 14 1 2) (w : circuit G a x y b)
    (e : G.Adj x z) (r : G.Adj y z) (g : G.Adj a k) (l : G.Adj b k) :
    -6/7 ≤ ∑ t, (c t x + c t y - 2 * c t z) * (c t a + c t b - 2 * c t k) := by
  have s : (∑ t, (c t x + c t y - 2 * c t z) * (c t a + c t b - 2 * c t k)) =
      (F a x + F a y - 2 * F a z) + (F b x + F b y - 2 * F b z) -
        2 * (F k x + F k y - 2 * F k z) := by
    simp only [← column_products h,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  have ax := w.2.2.1
  have xy := w.2.2.2.1
  have yb := w.2.2.2.2.1
  have ba := w.2.2.2.2.2
  have n1 : ¬ G.Adj a y := w.missing h
  have n2 : ¬ G.Adj x b := w.rot.missing h
  have az : ¬ G.Adj a z := fun s => w.1 (Diagonal.unique h e ax.symm s.symm xy r.symm)
  have bz : ¬ G.Adj b z := fun s => w.2.1 (Diagonal.unique h r xy.symm e.symm yb s.symm)
  have kx : ¬ G.Adj k x := fun s => w.2.1 (Diagonal.unique h g ax s ba.symm l.symm)
  have ky : ¬ G.Adj k y := fun s => w.1 (Diagonal.unique h l ba g.symm yb.symm s)
  have d1 : a ≠ z := fun s => n1 (s ▸ r.symm)
  have d2 : b ≠ z := fun s => n2 (s ▸ e)
  have d3 : k ≠ x := fun s => n2 (s ▸ l.symm)
  have d4 : k ≠ y := fun s => n1 (s ▸ g)
  have d5 : k ≠ z := fun s => az (s ▸ g)
  have o : A k z ≤ 1 := by rw [_root_.SimpleGraph.adjMatrix_apply]; split <;> norm_num
  rw [s]
  simp only [negative_entry,ite_eq_right ax.ne,ite_eq_right w.1,ite_eq_right d1,
    ite_eq_right w.2.1.symm,ite_eq_right yb.ne.symm,ite_eq_right d2,ite_eq_right d3,ite_eq_right d4,
    ite_eq_right d5,show A a x = 1 by simp [ax],show A a y = 0 by simp [n1],
    show A a z = 0 by simp [az],
    show A b x = 0 by have m : ¬ G.Adj b x := fun s => n2 s.symm; simp [m],
    show A b y = 1 by simp [yb.symm],show A b z = 0 by simp [bz],show A k x = 0 by simp [kx],
    show A k y = 0 by simp [ky]]
  linarith only [o]

lemma column_far_upper (h : G.IsSRGWith 99 14 1 2) (w : circuit G a x y b)
    (e : G.Adj x z) (r : G.Adj y z) (g : G.Adj a k) (l : G.Adj b k) :
    (∑ t, (c t x + c t y - 2 * c t z) * (c t a + c t b - 2 * c t k)) ≤ -2/7 := by
  have s : (∑ t, (c t x + c t y - 2 * c t z) * (c t a + c t b - 2 * c t k)) =
      (F a x + F a y - 2 * F a z) + (F b x + F b y - 2 * F b z) -
        2 * (F k x + F k y - 2 * F k z) := by
    simp only [← column_products h,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  have ax := w.2.2.1
  have xy := w.2.2.2.1
  have yb := w.2.2.2.2.1
  have ba := w.2.2.2.2.2
  have n1 : ¬ G.Adj a y := w.missing h
  have n2 : ¬ G.Adj x b := w.rot.missing h
  have az : ¬ G.Adj a z := fun s => w.1 (Diagonal.unique h e ax.symm s.symm xy r.symm)
  have bz : ¬ G.Adj b z := fun s => w.2.1 (Diagonal.unique h r xy.symm e.symm yb s.symm)
  have kx : ¬ G.Adj k x := fun s => w.2.1 (Diagonal.unique h g ax s ba.symm l.symm)
  have ky : ¬ G.Adj k y := fun s => w.1 (Diagonal.unique h l ba g.symm yb.symm s)
  have d1 : a ≠ z := fun s => n1 (s ▸ r.symm)
  have d2 : b ≠ z := fun s => n2 (s ▸ e)
  have d3 : k ≠ x := fun s => n2 (s ▸ l.symm)
  have d4 : k ≠ y := fun s => n1 (s ▸ g)
  have d5 : k ≠ z := fun s => az (s ▸ g)
  have o : 0 ≤ A k z := adj_nonneg_rat _ _
  rw [s]
  simp only [negative_entry,ite_eq_right ax.ne,ite_eq_right w.1,ite_eq_right d1,
    ite_eq_right w.2.1.symm,ite_eq_right yb.ne.symm,ite_eq_right d2,ite_eq_right d3,ite_eq_right d4,
    ite_eq_right d5,show A a x = 1 by simp [ax],show A a y = 0 by simp [n1],
    show A a z = 0 by simp [az],
    show A b x = 0 by have m : ¬ G.Adj b x := fun s => n2 s.symm; simp [m],
    show A b y = 1 by simp [yb.symm],show A b z = 0 by simp [bz],show A k x = 0 by simp [kx],
    show A k y = 0 by simp [ky]]
  linarith only [o]

lemma column_opposite (h : G.IsSRGWith 99 14 1 2) :
    -1584 ≤ (∑ t, entryPair (S (c t)) (O (S (c t)))) ∧
      (∑ t, entryPair (S (c t)) (O (S (c t)))) ≤ -528 := by
  have m (f : V → ℚ) : M (S f) = S f := half_fixed (starEdge_symm f) fun _ _ r => trim_off _ r
  have t (t i j : V) : S (c t) i j * O (S (c t)) i j = ∑ a, ∑ b,
      if circuit G i a b j then S (c t) i j * S (c t) a b else 0 := by
    by_cases r : G.Adj i j
    · rw [opposite_apply _ r,m,mul_sum]
      exact sum_congr rfl fun a _ => by
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by split <;> simp
    rw [starEdge,trim_off _ r,zero_mul]
    symm
    exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_right fun p => (r p.2.2.2.2.2.symm).elim
  have s : (∑ t, entryPair (S (c t)) (O (S (c t)))) = ∑ i, ∑ j, ∑ a, ∑ b,
      if circuit G i a b j then ∑ t, S (c t) i j * S (c t) a b else 0 := by
    simp only [entryPair,t]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    split
    · rfl
    · exact sum_const_zero
  have q {i j a b : V} (p : circuit G i a b j) :
      -2/21 ≤ (∑ t, S (c t) i j * S (c t) a b) ∧ (∑ t, S (c t) i j * S (c t) a b) ≤ -2/63 := by
    have ij := p.2.2.2.2.2.symm
    have ab := p.2.2.2.1
    obtain ⟨z,e,r⟩ := Diagonal.triangle h ij
    obtain ⟨k,g,l⟩ := Diagonal.triangle h ab
    have w : circuit G a i j b := ⟨p.2.1,p.1,p.2.2.1.symm,ij,p.2.2.2.2.1.symm,ab.symm⟩
    have u : (∑ t, S (c t) i j * S (c t) a b) =
        (∑ t, (c t i + c t j - 2 * c t z) * (c t a + c t b - 2 * c t k)) / 9 := by
      rw [sum_div]
      exact sum_congr rfl fun t _ => by
        rw [starEdge,trim_endpoints h _ ij e r,trim_endpoints h _ ab g l]; ring
    have lo := column_far h w e r g l
    have hi := column_far_upper h w e r g l
    rw [u]
    constructor <;> linarith only [lo,hi]
  have n : (∑ i, ∑ j, ∑ a, ∑ b, if circuit G i a b j then (1 : ℚ) else 0) = 16632 := by
    have n1 (i j : V) : (∑ a, ∑ b, if circuit G i a b j then (1 : ℚ) else 0) =
        if G.Adj i j then 12 else 0 := by
      by_cases r : G.Adj i j
      · rw [ite_eq_left r,circuit_total h r]
      rw [ite_eq_right r]
      exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_right fun p => r p.2.2.2.2.2.symm
    have n2 (i : V) : (∑ j, if G.Adj i j then (12 : ℚ) else 0) = 168 := by
      rw [← sum_filter,← _root_.SimpleGraph.neighborFinset_eq_filter,sum_const,
        _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular i,nsmul_eq_mul]
      norm_num
    simp only [n1,n2,sum_const,card_univ,h.card,nsmul_eq_mul]
    norm_num
  have scale (r : ℚ) : (∑ i, ∑ j, ∑ a, ∑ b, if circuit G i a b j then r else 0) = r * 16632 := by
    rw [← n]
    simp only [mul_sum,mul_ite,mul_one,mul_zero]
  rw [s]
  constructor
  · have w := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
      sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ =>
      show (if circuit G i a b j then (-2/21 : ℚ) else 0) ≤
        if circuit G i a b j then ∑ t, S (c t) i j * S (c t) a b else 0 by
        split
        · next p => exact (q p).1
        · exact le_rfl
    rw [scale] at w
    exact le_trans (by norm_num) w
  · have w := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
      sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ =>
      show (if circuit G i a b j then ∑ t, S (c t) i j * S (c t) a b else 0) ≤
        if circuit G i a b j then (-2/63 : ℚ) else 0 by
        split
        · next p => exact (q p).2
        · exact le_rfl
    rw [scale] at w
    exact w.trans (by norm_num)

lemma column_first (h : G.IsSRGWith 99 14 1 2) :
    39600 ≤ ∑ t, entryPair (S (c t)) (A * B (c t) * A) := by
  have t := (column_opposite h).1
  simp only [starEdge_potential h (column_eigen h _),sum_add_distrib,← mul_sum,column_mass h]
  linarith only [t]

lemma column_second (h : G.IsSRGWith 99 14 1 2) :
    (∑ t, entryPair (B (c t)) (A * B (c t) * A)) ≤ -864864 := by
  have t := (column_opposite h).2
  simp only [potential_rayleigh h (column_eigen h _) (column_loads h _),sum_add_distrib,← mul_sum,
    column_mass h]
  linarith only [t]

lemma column_trace (h : G.IsSRGWith 99 14 1 2) (R : (V → ℚ) →ₗ[ℚ] (V → ℚ)) :
    LinearMap.trace ℚ (V → ℚ) ((projF G).mulVecLin ∘ₗ R) = ∑ t, c t ⬝ᵥ R (c t) := by
  have a : (projF G).mulVecLin ∘ₗ (projF G).mulVecLin = (projF G).mulVecLin := by
    rw [← mulVecLin_mul,projF_mul_self h]
  have b : LinearMap.trace ℚ (V → ℚ) ((projF G).mulVecLin ∘ₗ R) =
      LinearMap.trace ℚ (V → ℚ) ((projF G).mulVecLin ∘ₗ (R ∘ₗ (projF G).mulVecLin)) := by
    conv_lhs => rw [← a,LinearMap.comp_assoc,LinearMap.trace_comp_comm']
    rfl
  rw [b,LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ V)]
  refine sum_congr rfl fun x _ => ?_
  rw [diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  change (F *ᵥ R (F *ᵥ Pi.single x 1)) x = _
  have d : F *ᵥ Pi.single x 1 = c x := by
    funext i
    rw [mulVec_single_one]
    rfl
  rw [d]
  change (∑ i, F x i * R (c x) i) = ∑ i, F i x * R (c x) i
  exact sum_congr rfl fun i _ => by rw [← congrFun (congrFun (projF_transpose (G := G)) x) i]; rfl

theorem layer_trace (h : G.IsSRGWith 99 14 1 2) :
    tr (negativeLayer G ∘ₗ doubleMove G) ≤ -8008/5 := by
  have t : tr (negativeLayer G ∘ₗ doubleMove G) =
      (-1/135) * LinearMap.trace ℚ (V → ℚ)
        ((projF G).mulVecLin ∘ₗ (loads V ∘ₗ doubleMove G ∘ₗ potential G)) := by
    have a : negativeLayer G ∘ₗ doubleMove G = (-1/135 : ℚ) •
        (potential G ∘ₗ ((projF G).mulVecLin ∘ₗ loads V ∘ₗ doubleMove G)) := by
      apply LinearMap.ext
      intro X
      rw [LinearMap.comp_apply,negative_apply,(sign_proj h).map_id _ (double_signs h X)]
      rfl
    rw [a,map_smul,LinearMap.trace_comp_comm',smul_eq_mul]
    rfl
  have s (t : V) : entryPair (B (c t)) (A * B (c t) * A) =
      -4 * (c t ⬝ᵥ (loads V ∘ₗ doubleMove G ∘ₗ potential G) (c t)) := by
    have p := potential_signs h (c t)
    have q := double_signs h (B (c t))
    have r : entryPair (B (c t)) (A * B (c t) * A) = entryPair (B (c t)) (doubleMove G (B (c t))) := by
      rw [double_apply,(sign_proj h).map_id _ p,← sign_dual h,(sign_proj h).map_id _ p]
    rw [r,entry_trace p.symm,potential_pair h q]
    rfl
  have w := column_second h
  simp only [s,← mul_sum] at w
  rw [t,column_trace h]
  linarith only [w]

end Conway99.Correspondence
