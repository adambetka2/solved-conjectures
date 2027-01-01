module

public import Conway99.CubeLoss

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs prism_count)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b k : V} {X Y W : Matrix V V ℚ} {f g : V → ℚ} {θ : ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "B" => potential G
local notation "E" => projE G
local notation "F" => projF G
local notation "M" => edgeHalf G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "S" => starEdge G
local notation "ℓ" => loads V
local notation "e'" => endpoints V
local notation "c" => negativeColumn G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma eigen_slope (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = θ • f) :
    ℓ (slope G f) = ((14 - θ)/2) • f := by
  rw [slope_load h,halfLaplacian,mulVecLin_apply,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,e]
  module

lemma eigen_loads (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = θ • f) :
    ℓ (S f) = ((14 - θ)/3) • f := by
  rw [starEdge,trim_load h,e]
  module

lemma eigen_pair (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = θ • f) (g : V → ℚ) :
    entryPair (e' g) (S f) = 2 * ((14 - θ)/3) * (g ⬝ᵥ f) := by
  rw [endpoint_loads _ (starEdge_symm f),eigen_loads h e,dotProduct_smul,smul_eq_mul]
  ring

lemma eigen_square (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = θ • f) :
    entryPair (S f) (S f) = 2 * ((14 - θ)/3) * (f ⬝ᵥ f) := by
  rw [← eigen_pair h e]
  change entryPair (Q (e' f)) (S f) = _
  rw [trim_pair,starEdge_trim h]

lemma eigen_margin (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = θ • f) :
    commutator G (slope G f) = B f - (3/2 : ℚ) • S f - (14 - θ) • diagonal f := by
  have m := slope_mem G f
  have t : commutator G (slope G f) = B f + margin G (slope G f) := by
    rw [margin_apply,slope_boundary h]; abel
  have l := eigen_slope h e
  have s : margin G (slope G f) = -((3/2 : ℚ) • S f) - (14 - θ) • diagonal f := by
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
    ring
  rw [t,s]
  abel

lemma eigen_commutator (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = θ • f) :
    A * commutator G (slope G f) * A =
      (-12 : ℚ) • commutator G (slope G f) - (θ * (14 - θ)) • e' f := by
  have m := slope_mem G f
  have l := eigen_slope h e
  have r : A * slope G f * J = Matrix.of fun i _ => (θ * (14 - θ)/2) * f i := by
    ext i j
    rw [loads_ones,loads_mul,l,mulVec_smul,e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      Matrix.of_apply]
    ring
  have q : J * slope G f * A = Matrix.of fun _ j => -(θ * (14 - θ)/2) * f j := by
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

lemma eigen_sandwich (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = θ • f) :
    A * B f * A = (-12 : ℚ) • commutator G (slope G f) - (θ * (14 - θ)) • e' f +
      (3/2 : ℚ) • (A * S f * A) + (14 - θ) • (A * diagonal f * A) := by
  have t := eigen_commutator h e
  have m := eigen_margin h e
  have s : B f = commutator G (slope G f) + (3/2 : ℚ) • S f + (14 - θ) • diagonal f := by
    rw [m]; abel
  conv_lhs => rw [s]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,t]

lemma eigen_star (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = θ • f) :
    entryPair (S f) (A * S f * A) = entryPair (S f) (O (S f)) +
      ((14 - θ)/3 - 1) * (2 * ((14 - θ)/3)) * (f ⬝ᵥ f) := by
  have m : M (S f) = S f := half_fixed (starEdge_symm f) fun _ _ r => trim_off _ r
  have n (X Y : Matrix V V ℚ) : entryPair (M X) Y = entryPair X (M Y) := by rw [dual_pair,half_dual]
  have a : entryPair (S f) (M (sandwich G (S f))) = entryPair (S f) (A * S f * A) := by
    rw [← n,m,sandwich_apply]
  have b : entryPair (S f) (M (e' (ℓ (S f)))) =
      (14 - θ)/3 * (2 * ((14 - θ)/3) * (f ⬝ᵥ f)) := by
    rw [← n,m,eigen_loads h e,map_smul,entry_smul_right,entry_comm,eigen_pair h e]
  rw [opposite_parts,m,entry_sub_right,entry_add_right,a,b,eigen_square h e]
  ring

lemma eigen_potential (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = θ • f) :
    entryPair (S f) (A * B f * A) = 2 * ((14 - θ)/3) *
      (18 - θ * (14 - θ) + 3/2 * ((14 - θ)/3 - 1) - (14 - θ)) * (f ⬝ᵥ f) +
        3/2 * entryPair (S f) (O (S f)) := by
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
  have w : entryPair (S f) (A * diagonal f * A) = -(2 * ((14 - θ)/3) * (f ⬝ᵥ f)) := by
    rw [← starEdge_trim h f,trim_pair,starEdge_diagonal h,← neg_one_smul ℚ (S f),entry_smul_right,
      eigen_square h e]
    ring
  rw [eigen_sandwich h e,eigen_margin h e]
  simp only [entry_add_right,entry_smul_right,entry_sub_right,p,d,w,eigen_square h e,eigen_star h e]
  rw [entry_comm (S f) (e' f),eigen_pair h e]
  ring

def positiveColumn (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : V → ℚ :=
  fun i => projE G i x

local notation "d" => positiveColumn G

lemma positive_eigen (h : G.IsSRGWith 99 14 1 2) (x : V) : A *ᵥ d x = (3 : ℚ) • d x := by
  funext i
  exact congrFun (congrFun (adjMatrix_mul_projE h) i) x

lemma positive_products (h : G.IsSRGWith 99 14 1 2) (i j : V) : (∑ x, d x i * d x j) = E i j := by
  have t := congrFun (congrFun (projE_mul_self h) i) j
  rw [Matrix.mul_apply] at t
  rw [← t]
  exact sum_congr rfl fun x _ => by
    rw [positiveColumn,positiveColumn,← congrFun (congrFun (projE_transpose (G := G)) x) j]
    rfl

lemma positive_mass (h : G.IsSRGWith 99 14 1 2) : (∑ x, d x ⬝ᵥ d x) = 54 := by
  simp only [dotProduct]
  rw [sum_comm,← trace_projE h,Matrix.trace]
  exact sum_congr rfl fun i _ => positive_products h i i

lemma column_pair (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    (∑ t, S (c t) x v * S (c t) u y) = -2/63 - 4/63 * prismWalk G x u y v := by
  have xv := w.2.2.2.2.2.symm
  have uy := w.2.2.2.1
  have xu := w.2.2.1
  have yv := w.2.2.2.2.1
  obtain ⟨z,e,r⟩ := Diagonal.triangle h xv
  obtain ⟨k,g,l⟩ := Diagonal.triangle h uy
  have s : (∑ t, S (c t) x v * S (c t) u y) = ((F u x + F u v - 2 * F u z) +
      (F y x + F y v - 2 * F y z) - 2 * (F k x + F k v - 2 * F k z)) / 9 := by
    simp only [← column_products h,mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun t _ => by
      rw [starEdge,trim_endpoints h _ xv e r,trim_endpoints h _ uy g l]; ring
  have n1 : ¬ G.Adj u v := w.rot.missing h
  have n2 : ¬ G.Adj y x := fun m => w.missing h m.symm
  have uz : ¬ G.Adj u z := fun s => w.2.1 (Diagonal.unique h e xu s.symm xv r.symm)
  have yz : ¬ G.Adj y z := fun s => w.1 (Diagonal.unique h r xv.symm e.symm yv.symm s.symm)
  have kx : ¬ G.Adj k x := fun s => w.1 (Diagonal.unique h g xu.symm s uy l.symm)
  have kv : ¬ G.Adj k v := fun s => w.2.1 (Diagonal.unique h l uy.symm g.symm yv s)
  have d1 : u ≠ z := fun s => n1 (s ▸ r.symm)
  have d2 : y ≠ z := fun s => n2 (s ▸ e.symm)
  have d3 : k ≠ x := fun s => n2 (s ▸ l)
  have d4 : k ≠ v := fun s => n1 (s ▸ g)
  have d5 : k ≠ z := fun s => uz (s ▸ g)
  have m : prismWalk G x u y v = A k z := by
    rw [prism_walk h w g l e r,adj_flip_rat]
  rw [s,m]
  simp only [negative_entry,ite_eq_right xu.ne.symm,ite_eq_right w.2.1,ite_eq_right d1,
    ite_eq_right w.1.symm,ite_eq_right yv.ne,ite_eq_right d2,ite_eq_right d3,ite_eq_right d4,
    ite_eq_right d5,show A u x = 1 by simp [xu.symm],show A u v = 0 by simp [n1],
    show A u z = 0 by simp [uz],show A y x = 0 by simp [n2],show A y v = 1 by simp [yv],
    show A y z = 0 by simp [yz],show A k x = 0 by simp [kx],show A k v = 0 by simp [kv]]
  ring

lemma positive_pair (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    (∑ t, S (d t) x v * S (d t) u y) = 2/63 + 4/63 * prismWalk G x u y v := by
  have xv := w.2.2.2.2.2.symm
  have uy := w.2.2.2.1
  obtain ⟨z,e,r⟩ := Diagonal.triangle h xv
  obtain ⟨k,g,l⟩ := Diagonal.triangle h uy
  have one (i j : V) : E i j = (if i = j then 1 else 0) - 1/99 - F i j := by
    have t := congrFun (congrFun (projOne_add_projE_add_projF (G := G)) i) j
    simp only [Matrix.add_apply,projOne,Matrix.smul_apply,onesMatrix,Matrix.of_apply,smul_eq_mul,
      Matrix.one_apply] at t
    linarith only [t]
  have s (N : Matrix V V ℚ) (a : V → V → ℚ) (p : ∀ i j, (∑ t, a t i * a t j) = N i j) :
      (∑ t, S (a t) x v * S (a t) u y) = ((N u x + N u v - 2 * N u z) +
      (N y x + N y v - 2 * N y z) - 2 * (N k x + N k v - 2 * N k z)) / 9 := by
    simp only [← p,mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun t _ => by
      rw [starEdge,trim_endpoints h _ xv e r,trim_endpoints h _ uy g l]; ring
  have o := column_pair h w
  rw [s F _ (column_products h)] at o
  have n1 : ¬ G.Adj u v := w.rot.missing h
  have n2 : ¬ G.Adj y x := fun m => w.missing h m.symm
  have uz : ¬ G.Adj u z := fun s => w.2.1 (Diagonal.unique h e w.2.2.1 s.symm xv r.symm)
  have d1 : u ≠ z := fun s => n1 (s ▸ r.symm)
  have d2 : y ≠ z := fun s => n2 (s ▸ e.symm)
  have d3 : k ≠ x := fun s => n2 (s ▸ l)
  have d4 : k ≠ v := fun s => n1 (s ▸ g)
  have d5 : k ≠ z := fun s => uz (s ▸ g)
  rw [s E _ (positive_products h)]
  simp only [one,ite_eq_right w.2.2.1.ne.symm,ite_eq_right w.2.1,ite_eq_right d1,
    ite_eq_right w.1.symm,ite_eq_right w.2.2.2.2.1.ne,ite_eq_right d2,ite_eq_right d3,
    ite_eq_right d4,ite_eq_right d5]
  linarith only [o]

lemma star_around (h : G.IsSRGWith 99 14 1 2) (a : V → V → ℚ) (r s : ℚ)
    (p : ∀ x u y v, circuit G x u y v →
      (∑ t, S (a t) x v * S (a t) u y) = r + s * prismWalk G x u y v) :
    (∑ t, entryPair (S (a t)) (O (S (a t)))) =
      16632 * r + 12 * s * ((prismPairs G).card : ℚ) := by
  have m (f : V → ℚ) : M (S f) = S f := half_fixed (starEdge_symm f) fun _ _ r => trim_off _ r
  have t (t i j : V) : S (a t) i j * O (S (a t)) i j = ∑ k, ∑ b,
      if circuit G i k b j then S (a t) i j * S (a t) k b else 0 := by
    by_cases r : G.Adj i j
    · rw [opposite_apply _ r,m,mul_sum]
      exact sum_congr rfl fun k _ => by
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by split <;> simp
    rw [starEdge,trim_off _ r,zero_mul]
    symm
    exact sum_eq_zero fun k _ => sum_eq_zero fun b _ => ite_eq_right fun p =>
      (r p.2.2.2.2.2.symm).elim
  have l : (∑ t, entryPair (S (a t)) (O (S (a t)))) = ∑ i, ∑ j, ∑ k, ∑ b,
      if circuit G i k b j then ∑ t, S (a t) i j * S (a t) k b else 0 := by
    simp only [entryPair,t]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    split
    · rfl
    · exact sum_const_zero
  have q : (∑ i, ∑ j, ∑ k, ∑ b, if circuit G i k b j then ∑ t, S (a t) i j * S (a t) k b else 0) =
      aroundSum G (fun x u y v => r * 1 + s * prismWalk G x u y v) := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
    split
    · next w => rw [p i k b j w,mul_one]
    · rfl
  rw [l,q,around_add,around_scale r fun _ _ _ _ => 1,around_scale s (prismWalk G),around_count h,
    prism_around h]
  ring

lemma negative_opposite (h : G.IsSRGWith 99 14 1 2) :
    (∑ t, entryPair (S (c t)) (O (S (c t)))) = -528 - 16/21 * ((prismPairs G).card : ℚ) := by
  rw [star_around h (negativeColumn G) (-2/63) (-4/63) fun x u y v w => by
    rw [column_pair h w]; ring]
  ring

lemma positive_opposite (h : G.IsSRGWith 99 14 1 2) :
    (∑ t, entryPair (S (d t)) (O (S (d t)))) = 528 + 16/21 * ((prismPairs G).card : ℚ) := by
  rw [star_around h (positiveColumn G) (2/63) (4/63) fun x u y v w => positive_pair h w]
  ring

lemma positive_trace (h : G.IsSRGWith 99 14 1 2) (R : (V → ℚ) →ₗ[ℚ] (V → ℚ)) :
    LinearMap.trace ℚ (V → ℚ) ((projE G).mulVecLin ∘ₗ R) = ∑ t, d t ⬝ᵥ R (d t) := by
  have a : (projE G).mulVecLin ∘ₗ (projE G).mulVecLin = (projE G).mulVecLin := by
    rw [← mulVecLin_mul,projE_mul_self h]
  have b : LinearMap.trace ℚ (V → ℚ) ((projE G).mulVecLin ∘ₗ R) =
      LinearMap.trace ℚ (V → ℚ) ((projE G).mulVecLin ∘ₗ (R ∘ₗ (projE G).mulVecLin)) := by
    conv_lhs => rw [← a,LinearMap.comp_assoc,LinearMap.trace_comp_comm']
    rfl
  rw [b,LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ V)]
  refine sum_congr rfl fun x _ => ?_
  rw [diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  change (E *ᵥ R (E *ᵥ Pi.single x 1)) x = _
  have e : E *ᵥ Pi.single x 1 = d x := by
    funext i
    rw [mulVec_single_one]
    rfl
  rw [e]
  change (∑ i, E x i * R (d x) i) = ∑ i, E i x * R (d x) i
  exact sum_congr rfl fun i _ => by rw [← congrFun (congrFun (projE_transpose (G := G)) x) i]; rfl

lemma star_ray (f : V → ℚ) (X : Matrix V V ℚ) :
    f ⬝ᵥ ℓ (Q X) = entryPair (S f) X / 2 := by
  have a := endpoint_loads f (trim_symm (G := G) X)
  rw [← trim_pair] at a
  change entryPair (S f) X = _ at a
  linarith only [a]

theorem opposite_trace (h : G.IsSRGWith 99 14 1 2) :
    tr (Θ ∘ₗ O) = -28 - 4/99 * ((prismPairs G).card : ℚ) := by
  let R : (V → ℚ) →ₗ[ℚ] (V → ℚ) := loads V ∘ₗ trim G ∘ₗ opposite G ∘ₗ trim G ∘ₗ endpoints V
  have r (f : V → ℚ) : f ⬝ᵥ R f = entryPair (S f) (O (S f)) / 2 := star_ray f _
  have zero : tr (Q ∘ₗ O) = 0 := by
    rw [trace_entries]
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    by_cases e : G.Adj x y
    · obtain ⟨z,f,g⟩ := Diagonal.triangle h e
      rw [LinearMap.comp_apply,trim_apply h _ e f g,opposite_half,opposite_single e e,
        opposite_single e g,opposite_single e f]
      have c1 : ¬ circuit G x x y y := fun p => G.loopless.irrefl x p.2.2.1
      have c2 : ¬ circuit G x y x y := fun p => p.1 rfl
      have c3 : ¬ circuit G y x y z := fun p => p.1 rfl
      have c4 : ¬ circuit G y y x z := fun p => G.loopless.irrefl y p.2.2.1
      have c5 : ¬ circuit G x x y z := fun p => G.loopless.irrefl x p.2.2.1
      have c6 : ¬ circuit G x y x z := fun p => p.1 rfl
      simp [c1,c2,c3,c4,c5,c6]
    rw [LinearMap.comp_apply,single_off e,map_zero,Matrix.zero_apply]
  have star : tr (starPart G ∘ₗ O) = 28 + 4/99 * ((prismPairs G).card : ℚ) := by
    have a : tr (starPart G ∘ₗ O) = LinearMap.trace ℚ (V → ℚ) ((starInverse G).mulVecLin ∘ₗ R) := by
      have b : starPart G ∘ₗ O = (trim G ∘ₗ endpoints V) ∘ₗ
          ((starInverse G).mulVecLin ∘ₗ loads V ∘ₗ trim G ∘ₗ opposite G) := rfl
      rw [b,LinearMap.trace_comp_comm']
      rfl
    have b : (starInverse G).mulVecLin = (3/11 : ℚ) • (projE G).mulVecLin +
        (1/6 : ℚ) • (projF G).mulVecLin := by
      apply LinearMap.ext
      intro f
      simp only [starInverse,LinearMap.add_apply,LinearMap.smul_apply,mulVecLin_apply,add_mulVec,
        smul_mulVec]
    rw [a,b,LinearMap.add_comp,LinearMap.smul_comp,LinearMap.smul_comp,map_add,map_smul,map_smul,
      positive_trace h,column_trace h]
    simp only [r,← sum_div,positive_opposite h,negative_opposite h,smul_eq_mul]
    ring
  rw [thinProjection,LinearMap.sub_comp,map_sub,zero,star]
  ring

lemma load_positive (h : G.IsSRGWith 99 14 1 2) (x : V) : ℓ (B (d x)) = (-44 : ℚ) • d x := by
  have t : liftLoad G (B (d x)) = halfLaplacian G (d x) := LinearMap.congr_fun (load_potential h) _
  have u : halfLaplacian G (d x) = (11/2 : ℚ) • d x := by
    rw [halfLaplacian,mulVecLin_apply,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,
      positive_eigen h]
    module
  rw [liftLoad_apply h (potential_signs h _),u] at t
  have r := row_inverse_right h
  have s := congrArg (fun q => (A - (11 : ℚ) • (1 : Matrix V V ℚ)) *ᵥ q) t
  have v : (A - (11 : ℚ) • (1 : Matrix V V ℚ)) * rowInverse G = 1 := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
    exact r
  simp only [mulVec_mulVec,v,one_mulVec,mulVec_smul,sub_mulVec,smul_mulVec,positive_eigen h] at s
  rw [s]
  module

lemma layers_first (h : G.IsSRGWith 99 14 1 2) :
    (∑ t, entryPair (S (c t)) (A * B (c t) * A)) =
      41184 - 8/7 * ((prismPairs G).card : ℚ) := by
  simp only [eigen_potential h (column_eigen h _),sum_add_distrib,← mul_sum,column_mass h,
    negative_opposite h]
  ring

lemma layers_second (h : G.IsSRGWith 99 14 1 2) :
    (∑ t, entryPair (S (d t)) (A * B (d t) * A)) =
      -7920 + 8/7 * ((prismPairs G).card : ℚ) := by
  simp only [eigen_potential h (positive_eigen h _),sum_add_distrib,← mul_sum,positive_mass h,
    positive_opposite h]
  ring

def balanceMatrix (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (26/45 : ℚ) • projF G - (5/11 : ℚ) • projE G

local notation "C" => balanceMatrix G

omit [Fintype V] in
lemma balance_transpose : (C)ᵀ = C := by
  rw [balanceMatrix,transpose_sub,transpose_smul,transpose_smul,projE_transpose,projF_transpose]

lemma balance_trace (h : G.IsSRGWith 99 14 1 2) (R : (V → ℚ) →ₗ[ℚ] (V → ℚ)) :
    LinearMap.trace ℚ (V → ℚ) ((C).mulVecLin ∘ₗ R) =
      26/45 * (∑ t, c t ⬝ᵥ R (c t)) - 5/11 * ∑ t, d t ⬝ᵥ R (d t) := by
  have b : (C).mulVecLin = (26/45 : ℚ) • (projF G).mulVecLin -
      (5/11 : ℚ) • (projE G).mulVecLin := by
    apply LinearMap.ext
    intro f
    simp only [balanceMatrix,LinearMap.sub_apply,LinearMap.smul_apply,mulVecLin_apply,sub_mulVec,
      smul_mulVec]
  rw [b,LinearMap.sub_comp,LinearMap.smul_comp,LinearMap.smul_comp,map_sub,map_smul,map_smul,
    positive_trace h,column_trace h,smul_eq_mul,smul_eq_mul]

lemma balance_negative (h : G.IsSRGWith 99 14 1 2) (x : V) : C *ᵥ c x = (26/45 : ℚ) • c x := by
  have z : E *ᵥ c x = 0 := by
    funext i
    exact congrFun (congrFun (projE_mul_projF h) i) x
  rw [balanceMatrix,sub_mulVec,smul_mulVec,smul_mulVec,column_image h,z,smul_zero,sub_zero]

lemma balance_positive (h : G.IsSRGWith 99 14 1 2) (x : V) : C *ᵥ d x = (-5/11 : ℚ) • d x := by
  have z : F *ᵥ d x = 0 := by
    funext i
    exact congrFun (congrFun (projF_mul_projE h) i) x
  have o : E *ᵥ d x = d x := by
    funext i
    exact congrFun (congrFun (projE_mul_self h) i) x
  rw [balanceMatrix,sub_mulVec,smul_mulVec,smul_mulVec,z,o]
  module

def balanceTest (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  trim G ∘ₗ endpoints V ∘ₗ (balanceMatrix G).mulVecLin ∘ₗ loads V ∘ₗ signProjection G

local notation "N" => balanceTest G

lemma balance_dual (h : G.IsSRGWith 99 14 1 2) :
    dualMap (N) = (-1/2 : ℚ) • (potential G ∘ₗ ((C).mulVecLin ∘ₗ loads V ∘ₗ trim G)) := by
  refine dual_unique fun X Y => ?_
  have p := (sign_proj h).map_mem X
  change entryPair (Q (endpoints V (C *ᵥ ℓ (P X)))) Y =
    entryPair X ((-1/2 : ℚ) • B (C *ᵥ ℓ (Q Y)))
  have b := potential_signs h (C *ᵥ ℓ (Q Y))
  have s : (C *ᵥ ℓ (P X)) ⬝ᵥ ℓ (Q Y) = (C *ᵥ ℓ (Q Y)) ⬝ᵥ ℓ (P X) := by
    rw [dotProduct_comm (C *ᵥ ℓ (P X)),dotProduct_mulVec,← mulVec_transpose,balance_transpose]
  rw [trim_pair,endpoint_loads _ (trim_symm Y),entry_smul_right,s]
  have t : entryPair X (B (C *ᵥ ℓ (Q Y))) = -4 * ((C *ᵥ ℓ (Q Y)) ⬝ᵥ ℓ (P X)) := by
    rw [← potential_pair h p,← entry_trace b.symm,entry_comm _ (P X),sign_dual h,
      (sign_proj h).map_id _ b]
  rw [t]
  ring

lemma balance_pair (h : G.IsSRGWith 99 14 1 2) (R : Module.End ℚ (Matrix V V ℚ)) :
    tr (dualMap (N) ∘ₗ R) = -1/4 * (26/45 * (∑ t, entryPair (S (c t)) (R (B (c t)))) -
      5/11 * ∑ t, entryPair (S (d t)) (R (B (d t)))) := by
  have t : dualMap (N) ∘ₗ R = (-1/2 : ℚ) • (potential G ∘ₗ ((C).mulVecLin ∘ₗ
      (loads V ∘ₗ trim G ∘ₗ R))) := by
    rw [balance_dual h,LinearMap.smul_comp]
    rfl
  have r : LinearMap.trace ℚ (V → ℚ) (((C).mulVecLin ∘ₗ (loads V ∘ₗ trim G ∘ₗ R)) ∘ₗ
      potential G) = LinearMap.trace ℚ (V → ℚ) ((C).mulVecLin ∘ₗ
        (loads V ∘ₗ trim G ∘ₗ R ∘ₗ potential G)) := rfl
  have q (f : V → ℚ) : f ⬝ᵥ (loads V ∘ₗ trim G ∘ₗ R ∘ₗ potential G) f =
      entryPair (S f) (R (B f)) / 2 := star_ray f _
  rw [t,map_smul,LinearMap.trace_comp_comm',r,balance_trace h,smul_eq_mul]
  simp only [q,← sum_div]
  ring

lemma balance_square (h : G.IsSRGWith 99 14 1 2) :
    tr (dualMap (N) ∘ₗ N) = 34244/5 := by
  have a (t : V) : entryPair (S (c t)) (N (B (c t))) = -936 * (c t ⬝ᵥ c t) := by
    have e : N (B (c t)) = (-78 : ℚ) • S (c t) := by
      change Q (endpoints V (C *ᵥ ℓ (P (B (c t))))) = _
      rw [(sign_proj h).map_id _ (potential_signs h _),column_loads h,mulVec_smul,
        balance_negative h,smul_smul,map_smul,map_smul]
      norm_num [starEdge]
    rw [e,entry_smul_right,eigen_square h (column_eigen h t)]
    ring
  have b (t : V) : entryPair (S (d t)) (N (B (d t))) = 440/3 * (d t ⬝ᵥ d t) := by
    have e : N (B (d t)) = (20 : ℚ) • S (d t) := by
      change Q (endpoints V (C *ᵥ ℓ (P (B (d t))))) = _
      rw [(sign_proj h).map_id _ (potential_signs h _),load_positive h,mulVec_smul,
        balance_positive h,smul_smul,map_smul,map_smul]
      norm_num [starEdge]
    rw [e,entry_smul_right,eigen_square h (positive_eigen h t)]
    ring
  rw [balance_pair h]
  simp only [a,b,← mul_sum,column_mass h,positive_mass h]
  norm_num

theorem star_layers (h : G.IsSRGWith 99 14 1 2) :
    34244/5 - 292/495 * ((prismPairs G).card : ℚ) ≤
      entryNorm (starPart G ∘ₗ sandwich G ∘ₗ signProjection G) := by
  have m (X Y : Matrix V V ℚ) : entryPair (starPart G X) Y = entryPair X (starPart G Y) := by
    rw [dual_pair,star_dual]
  have r (f : V → ℚ) : entryPair (S f) ((starPart G ∘ₗ sandwich G ∘ₗ signProjection G) (B f)) =
      entryPair (S f) (A * B f * A) := by
    change entryPair (S f) (starPart G (sandwich G (P (B f)))) = _
    rw [(sign_proj h).map_id _ (potential_signs h _),sandwich_apply,← m,starPart_edge h]
  have t := entry_below (starPart G ∘ₗ sandwich G ∘ₗ signProjection G) (N) (-1)
  rw [balance_square h,balance_pair h] at t
  simp only [r,layers_first h,layers_second h] at t
  linarith only [t]

lemma thin_layers (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ 166726/5 - 1193/495 * ((prismPairs G).card : ℚ) := by
  have a := trim_split h (sandwich G ∘ₗ P)
  linarith only [a,sandwich_tips h,tip_prism_total h,star_layers h]

theorem layer_upper (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 741 := by
  have t := edge_rank_test h (thin_layers h) (f := 5) (g := 2) (l := 206) (t := 51/50)
    (by norm_num) (by norm_num) (by norm_num) (1031/10)
  rw [opposite_trace h] at t
  by_contra! e
  have k : (742 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  linarith only [t,k,p,square_moment h,layer_trace h]

end Conway99.Correspondence
