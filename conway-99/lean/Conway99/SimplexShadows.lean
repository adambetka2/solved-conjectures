module

public import Conway99.SquareTensors

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X M : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G

def tilt (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V ℚ) (x : V) : V → ℚ :=
  (projF G * M * projE G) *ᵥ Pi.single x 1

def gramChange (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V ℚ) :
    Matrix V V ℚ :=
  Matrix.of fun x y => tilt G M x ⬝ᵥ negativePoint G y + negativePoint G x ⬝ᵥ tilt G M y

def KeepsRadii (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V ℚ) : Prop :=
  ∀ x, tilt G M x ⬝ᵥ negativePoint G x = 0

def KeepsLength (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V ℚ) (x y : V) :
    Prop :=
  (tilt G M x - tilt G M y) ⬝ᵥ (negativePoint G x - negativePoint G y) = 0

def KeepsMidpoints (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V ℚ)
    (x u y v : V) : Prop :=
  (tilt G M x + tilt G M y - tilt G M u - tilt G M v) ⬝ᵥ
    (negativePoint G x + negativePoint G y - negativePoint G u - negativePoint G v) = 0

lemma gram_matrix (h : G.IsSRGWith 99 14 1 2) (M : Matrix V V ℚ) :
    gramChange G M = F * M * E + E * Mᵀ * F := by
  let N := F * M * E
  have t (x i : V) : tilt G M x i = N i x := by
    rw [tilt,mulVec_single_one]
    rfl
  have n : F * N = N := by
    change F * (F * M * E) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,projF_mul_self h]
  have s : Nᵀ = E * Mᵀ * F := by
    change (F * M * E)ᵀ = _
    rw [transpose_mul,transpose_mul,projE_transpose,projF_transpose,Matrix.mul_assoc]
  have a (x y : V) : tilt G M x ⬝ᵥ negativePoint G y = N y x := by
    rw [← congrFun (congrFun n y) x,Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [t,negative_coordinate,← transpose_apply F i y,projF_transpose,mul_comm]
  ext x y
  rw [gramChange,Matrix.of_apply,a,dotProduct_comm,a,Matrix.add_apply,← s,transpose_apply,add_comm]

lemma gram_mixed (h : G.IsSRGWith 99 14 1 2) (M : Matrix V V ℚ) : gramChange G M ∈ mixed G := by
  rw [gram_matrix h]
  constructor
  · change (F * M * E + E * Mᵀ * F)ᵀ = _
    rw [transpose_add,transpose_mul,transpose_mul,transpose_mul,transpose_mul,transpose_transpose,
      projE_transpose,projF_transpose,← Matrix.mul_assoc,← Matrix.mul_assoc,add_comm]
  apply LinearMap.mem_ker.mpr
  rw [shift_apply,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc A,← Matrix.mul_assoc A,
    ← Matrix.mul_assoc A,← Matrix.mul_assoc A,adjMatrix_mul_projF h,adjMatrix_mul_projE h,
    Matrix.mul_assoc (F * M) E A,projE_mul_adjMatrix h,Matrix.mul_assoc (E * Mᵀ) F A,
    projF_mul_adjMatrix h]
  simp only [Matrix.smul_mul,Matrix.mul_smul]
  module

theorem mixed_tilts (h : G.IsSRGWith 99 14 1 2) :
    X ∈ mixed G ↔ ∃ M, gramChange G M = X := by
  constructor
  · intro p
    refine ⟨X,?_⟩
    rw [gram_matrix h,p.1.eq]
    obtain ⟨a,b⟩ := mixed_blocks h p
    have c : X * J = 0 := shift_centered h p.2
    have d : J * X = 0 := by
      have t := congrArg transpose c
      have j : Jᵀ = J := rfl
      rwa [transpose_mul,j,p.1.eq,transpose_zero] at t
    have o : projOne V + E + F = 1 := projOne_add_projE_add_projF
    have e : projOne V * X = 0 := by rw [projOne,Matrix.smul_mul,d,smul_zero]
    have f : X * projOne V = 0 := by rw [projOne,Matrix.mul_smul,c,smul_zero]
    have g : X = (projOne V + E + F) * X * (projOne V + E + F) := by
      rw [o,Matrix.one_mul,Matrix.mul_one]
    conv_rhs => rw [g]
    simp only [Matrix.add_mul,Matrix.mul_add,e,zero_add,Matrix.mul_assoc _ X,f,
      Matrix.mul_zero,add_zero]
    simp only [← Matrix.mul_assoc,a,b,zero_add,add_zero]
  rintro ⟨M,rfl⟩
  exact gram_mixed h M

lemma radii_iff : KeepsRadii G M ↔ ∀ x, gramChange G M x x = 0 := by
  refine forall_congr' fun x => ?_
  rw [gramChange,Matrix.of_apply,dotProduct_comm (negativePoint G x)]
  constructor <;> intro p <;> linarith

lemma length_iff (r : KeepsRadii G M) (x y : V) :
    KeepsLength G M x y ↔ gramChange G M x y = 0 := by
  rw [KeepsLength,sub_dotProduct,dotProduct_sub,dotProduct_sub,r x,r y,gramChange,Matrix.of_apply,
    dotProduct_comm (negativePoint G x)]
  constructor <;> intro p <;> linarith

lemma midpoints_iff (r : KeepsRadii G M) (q : circuit G x u y v)
    (e : ∀ ⦃i j⦄, G.Adj i j → KeepsLength G M i j) :
    KeepsMidpoints G M x u y v ↔ gramChange G M x y = -gramChange G M u v := by
  have g (i j : V) (a : G.Adj i j) := (length_iff r i j).mp (e a)
  have a := g x u q.2.2.1
  have b := g u y q.2.2.2.1
  have c := g y v q.2.2.2.2.1
  have d := g v x q.2.2.2.2.2
  simp only [gramChange,Matrix.of_apply] at a b c d ⊢
  simp only [KeepsMidpoints,sub_dotProduct,add_dotProduct,dotProduct_sub,dotProduct_add,r x,r y,
    r u,r v]
  simp only [dotProduct_comm (negativePoint G _) (tilt G M _)] at a b c d ⊢
  constructor <;> intro p <;> linarith

theorem square_tilts (h : G.IsSRGWith 99 14 1 2) :
    X ∈ squareSpace G ↔ ∃ M, gramChange G M = X ∧ KeepsRadii G M ∧
      (∀ ⦃x y⦄, G.Adj x y → KeepsLength G M x y) ∧
      ∀ ⦃x u y v⦄, circuit G x u y v → KeepsMidpoints G M x u y v := by
  constructor
  · rintro ⟨p,m⟩
    obtain ⟨M,rfl⟩ := (mixed_tilts h).mp m
    have r : KeepsRadii G M := radii_iff.mpr p.diag
    have e : ∀ ⦃x y⦄, G.Adj x y → KeepsLength G M x y :=
      fun x y a => (length_iff r x y).mpr (p.edge a)
    exact ⟨M,rfl,r,e,fun x u y v q => (midpoints_iff r q e).mpr (p.square q)⟩
  · rintro ⟨M,rfl,r,e,q⟩
    have m := gram_mixed h M
    exact ⟨⟨m.1,radii_iff.mp r,fun x y a => (length_iff r x y).mp (e a),
      fun x u y v c => (midpoints_iff r c e).mp (q c)⟩,m⟩

theorem kernel_tilts (h : G.IsSRGWith 99 14 1 2) :
    X ∈ edgeKernel G ↔ ∃ M, gramChange G M = X ∧ KeepsRadii G M ∧
      ∀ ⦃x y⦄, x ≠ y → ¬ G.Adj x y → KeepsLength G M x y := by
  constructor
  · intro p
    obtain ⟨M,rfl⟩ := (mixed_tilts h).mp ⟨p.1.1,p.2⟩
    have r : KeepsRadii G M := radii_iff.mpr fun x => (edge_diagonal h p x).1
    exact ⟨M,rfl,r,fun x y n a => (length_iff r x y).mpr (p.1.2 n a)⟩
  · rintro ⟨M,rfl,r,e⟩
    have m := gram_mixed h M
    exact ⟨⟨m.1,fun x y n a => (length_iff r x y).mp (e n a)⟩,m.2⟩

omit [DecidableEq V] in
lemma nonneg_kernel {Q : Matrix V V ℚ} (s : Q.IsSymm) (p : ∀ f : V → ℚ, 0 ≤ f ⬝ᵥ (Q *ᵥ f))
    {f : V → ℚ} (z : f ⬝ᵥ (Q *ᵥ f) = 0) : Q *ᵥ f = 0 := by
  let g := Q *ᵥ f
  have a : f ⬝ᵥ (Q *ᵥ g) = g ⬝ᵥ g := by
    rw [dotProduct_mulVec,← mulVec_transpose,s.eq]
  have q (t : ℚ) : 0 ≤ 2 * t * (g ⬝ᵥ g) + t^2 * (g ⬝ᵥ (Q *ᵥ g)) := by
    have b := p (f + t • g)
    rw [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,
      smul_dotProduct,dotProduct_smul,dotProduct_smul,z,a] at b
    change 0 ≤ 0 + t • (g ⬝ᵥ g) + (t • (g ⬝ᵥ g) + t • t • (g ⬝ᵥ (Q *ᵥ g))) at b
    simp only [smul_eq_mul] at b
    linarith
  have n : 0 ≤ g ⬝ᵥ g := sum_nonneg fun i _ => mul_self_nonneg _
  have c := p g
  have e : g ⬝ᵥ g = 0 := by
    by_contra m
    have o : 0 < g ⬝ᵥ g := lt_of_le_of_ne n (Ne.symm m)
    have r := q (-(g ⬝ᵥ g) / (g ⬝ᵥ (Q *ᵥ g) + 1))
    have w : 0 < g ⬝ᵥ (Q *ᵥ g) + 1 := by linarith
    have k : 2 * (-(g ⬝ᵥ g) / (g ⬝ᵥ (Q *ᵥ g) + 1)) * (g ⬝ᵥ g) +
        (-(g ⬝ᵥ g) / (g ⬝ᵥ (Q *ᵥ g) + 1))^2 * (g ⬝ᵥ (Q *ᵥ g)) =
        -(g ⬝ᵥ g)^2 * (g ⬝ᵥ (Q *ᵥ g) + 2) / (g ⬝ᵥ (Q *ᵥ g) + 1)^2 := by
      field_simp
      ring
    rw [k] at r
    have l : -(g ⬝ᵥ g)^2 * (g ⬝ᵥ (Q *ᵥ g) + 2) / (g ⬝ᵥ (Q *ᵥ g) + 1)^2 < 0 := by
      apply div_neg_of_neg_of_pos _ (by positivity)
      nlinarith [sq_pos_of_pos o]
    linarith
  exact dotProduct_self_eq_zero.mp e

theorem shadow_rigid (h : G.IsSRGWith 99 14 1 2) {Q : Matrix V V ℚ} (s : Q.IsSymm)
    (p : ∀ f : V → ℚ, 0 ≤ f ⬝ᵥ (Q *ᵥ f)) (r : ∀ x, Q x x = 6/11)
    (d : ∀ ⦃x y⦄, x ≠ y → ¬ G.Adj x y → Q x y = -2/77) : Q = projE G := by
  have g (x y : V) : E x y = if x = y then 6/11 else if G.Adj x y then 9/77 else -2/77 := by
    have t := positive_product h x y
    have e : positivePoint G x ⬝ᵥ positivePoint G y = (E * E) x y := by
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [positive_coordinate,positive_coordinate,← transpose_apply E x i,projE_transpose]
    rw [← t,e,projE_mul_self h]
  let D := Q - E
  have dd (x : V) : D x x = 0 := by
    change Q x x - E x x = 0
    rw [r,g,ite_eq_left rfl,sub_self]
  have dn ⦃x y : V⦄ (n : x ≠ y) (a : ¬ G.Adj x y) : D x y = 0 := by
    change Q x y - E x y = 0
    rw [d n a,g,ite_eq_right n,ite_eq_right a,sub_self]
  let S : Matrix V V ℚ := (3 : ℚ) • 1 - A + J
  have so : S = (7 : ℚ) • F + (88 : ℚ) • projOne V := by
    change (3 : ℚ) • 1 - A + J = _
    rw [projF,projOne]
    module
  have t : (S * Q).trace = 0 := by
    have a : (S * D).trace = 0 := by
      rw [Matrix.trace]
      refine sum_eq_zero fun x _ => ?_
      rw [diag_apply,Matrix.mul_apply]
      refine sum_eq_zero fun y _ => ?_
      by_cases n : y = x
      · subst y
        rw [dd,mul_zero]
      by_cases b : G.Adj y x
      · have c : S x y = 0 := by
          simp [S,onesMatrix,b.symm,Ne.symm n]
        rw [c,zero_mul]
      rw [dn n b,mul_zero]
    have b : (S * E).trace = 0 := by
      rw [so,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,projF_mul_projE h,projOne_mul_projE h]
      simp
    have c : S * Q = S * D + S * E := by
      change S * Q = S * (Q - E) + S * E
      rw [Matrix.mul_sub,sub_add_cancel]
    rw [c,trace_add,a,b,add_zero]
  have w (N : Matrix V V ℚ) (q : Nᵀ = N) (i : N * N = N) :
      (N * Q).trace = ∑ x, (N *ᵥ Pi.single x 1) ⬝ᵥ (Q *ᵥ (N *ᵥ Pi.single x 1)) := by
    have e : (N * Q).trace = (N * Q * N).trace := by
      rw [trace_mul_comm (N * Q) N,← Matrix.mul_assoc,i]
    rw [e,Matrix.trace]
    refine sum_congr rfl fun x _ => ?_
    rw [diag_apply,Matrix.mul_assoc,Matrix.mul_apply,mulVec_single_one]
    refine sum_congr rfl fun j _ => ?_
    rw [← transpose_apply N j x,q]
    rfl
  have f0 := w F projF_transpose (projF_mul_self h)
  have o0 := w (projOne V) (by rw [projOne,transpose_smul]; rfl) (by
    have a := projOne_mul_projE (G := G) h
    have b := projOne_mul_projF (G := G) h
    have c := congrArg (fun M => projOne V * M) (projOne_add_projE_add_projF (G := G))
    simpa only [Matrix.mul_add,a,b,add_zero,Matrix.mul_one] using c)
  have fp : 0 ≤ (F * Q).trace := f0 ▸ sum_nonneg fun x _ => p _
  have op : 0 ≤ (projOne V * Q).trace := o0 ▸ sum_nonneg fun x _ => p _
  rw [so,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul] at t
  have fz : (F * Q).trace = 0 := by linarith
  have oz : (projOne V * Q).trace = 0 := by linarith
  have k (N : Matrix V V ℚ) (e : (∑ x, (N *ᵥ Pi.single x 1) ⬝ᵥ
      (Q *ᵥ (N *ᵥ Pi.single x 1))) = 0) : Q * N = 0 := by
    have a := (sum_eq_zero_iff_of_nonneg fun x _ => p (N *ᵥ Pi.single x 1)).mp e
    ext i x
    have b := congrFun (nonneg_kernel s p (a x (mem_univ _))) i
    rw [mulVec_mulVec,mulVec_single_one] at b
    exact b
  have qf := k F (f0 ▸ fz)
  have qo := k (projOne V) (o0 ▸ oz)
  have qe : Q * E = Q := by
    have a := congrArg (fun M => Q * M) (projOne_add_projE_add_projF (G := G))
    simpa only [Matrix.mul_add,qf,qo,zero_add,add_zero,Matrix.mul_one] using a
  have da : D * A = (3 : ℚ) • D := by
    have a : Q * A = (3 : ℚ) • Q := by
      conv_lhs => rw [← qe]
      rw [Matrix.mul_assoc,projE_mul_adjMatrix h,Matrix.mul_smul,qe]
    change (Q - E) * A = (3 : ℚ) • (Q - E)
    rw [Matrix.sub_mul,a,projE_mul_adjMatrix h,smul_sub]
  have ds : D.IsSymm := by
    change (Q - E)ᵀ = _
    rw [transpose_sub,s.eq,projE_transpose]
  have tri ⦃x y z : V⦄ (a : G.Adj x y) (b : G.Adj x z) (c : G.Adj y z) :
      D x z = 3 * D x y := by
    have e := congrFun (congrFun da x) y
    rw [close_common ⟨ds,fun _ _ n m => dn n m⟩ (fun _ => dd x),triangle_common h a b c,
      sum_singleton,Matrix.smul_apply,smul_eq_mul] at e
    exact e
  have z : D = 0 := by
    ext x y
    by_cases n : x = y
    · subst y
      exact dd x
    by_cases a : G.Adj x y
    · obtain ⟨⟨u,q⟩,_⟩ := Fintype.card_eq_one_iff.mp (h.of_adj x y a)
      have b : G.Adj y u := q.2
      have c : G.Adj x u := q.1
      have i := tri a c b
      have j := tri c a b.symm
      rw [Matrix.zero_apply]
      linarith
    exact dn n a
  exact sub_eq_zero.mp z

end Conway99.Correspondence
