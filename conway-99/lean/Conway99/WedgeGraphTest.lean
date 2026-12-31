module

public import Conway99.WedgeGraph
public import Conway99.ImpulseLoad

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Rigidity Diagonal CornerForms TriangleForest Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j x y z u v : V} {S T : Finset V}

variable {X Y : Matrix V V ℚ} {c : ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "L" => shift G

def WedgeTurn (h : G.IsSRGWith 99 14 1 2) (c : ℚ) (Y : Matrix V V ℚ) : Prop :=
  ∀ ⦃x i j⦄, Corner G x i j → Y (mate h x i) (mate h x j) = c * Y i j

def WedgeSignal : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsSRGWith 99 14 1 2) {Y : Matrix V V ℚ}, Opposed G Y →
    WedgeTurn h (-1) (shift G Y) →
      loads V Y = 0 ∧ G.adjMatrix ℚ * shift G Y = shift G Y * G.adjMatrix ℚ ∧
      ∀ ⦃i j⦄, G.Adj i j → (G.adjMatrix ℚ * shift G Y) i j = 0

lemma wedge_readings (h : G.IsSRGWith 99 14 1 2) :
    WedgeTurn h (-1) Y ↔ ∀ ⦃x i j⦄, Corner G x i j →
      Y i j + Y (mate h x i) j + Y i (mate h x j) + Y (mate h x i) (mate h x j) = 0 ∧
      Y i j - Y (mate h x i) j - Y i (mate h x j) + Y (mate h x i) (mate h x j) = 0 := by
  constructor
  · intro p x i j t
    have q := p (t.left h)
    rw [mate_mate h t.1] at q
    constructor <;> linarith [p t]
  intro p x i j t
  linarith [(p t).1,(p t).2]

lemma WedgeTurn.edge {h : G.IsSRGWith 99 14 1 2} (p : WedgeTurn h c Y)
    (d : ∀ i, Y i i = 0) (b : ∀ ⦃i j⦄, G.Adj i j → Y i j = 0) (e : G.Adj x j) :
    (A * Y) x (mate h x j) = c * (A * Y) x j := by
  have r := mate_near h (fun i => Y i (mate h x j)) x
  unfold near at r
  rw [_root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.adjMatrix_mul_apply,← r,mul_sum]
  apply sum_congr rfl
  intro i m
  have a : G.Adj x i := by simpa using m
  by_cases n : i = j
  · subst i
    rw [d,d,mul_zero]
  by_cases q : G.Adj i j
  · rw [mate_eq h a e q,mate_eq h e a q.symm,b q.symm,b q,mul_zero]
  exact p ⟨a,e,n,q⟩

lemma WedgeTurn.diag {h : G.IsSRGWith 99 14 1 2} (p : WedgeTurn h (-1) Y)
    (d : ∀ i, Y i i = 0) (b : ∀ ⦃i j⦄, G.Adj i j → Y i j = 0) (x : V) :
    (A * Y * A) x x = 0 := by
  have q := mate_near h ((A * Y) x) x
  unfold near at q
  rw [sum_congr rfl (g := fun j => -1 * (A * Y) x j)
    (fun j m => p.edge d b (by simpa using m)),← mul_sum] at q
  rw [_root_.SimpleGraph.mul_adjMatrix_apply]
  linarith

lemma wedge_load_identity (h : G.IsSRGWith 99 14 1 2) (p : Opposed G Y) (i : V) :
    (A * L Y * A) i i = 2 * loads V Y i + 4 * (A *ᵥ loads V Y) i := by
  have b := congrArg (fun M => (M * A) i i) (shift_commutator (G := G) Y)
  have a : (L Y * A) i i = 0 := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply]
    exact sum_eq_zero fun j m => p.shift_edge h (by simpa using m)
  have f : (J * Y * A) i i = (A *ᵥ loads V Y) i := by
    change (J * Y * A)ᵀ i i = _
    rw [transpose_mul,transpose_mul,onesMatrix_transpose,p.symm.eq,TriangleForest.adjMatrix_transpose,
      ← Matrix.mul_assoc,loads_ones,loads_mul]
  have g : (Y * J * A) i i = 14 * loads V Y i := by
    have e := congrArg Matrix.transpose (adjMatrix_mul_ones h)
    rw [transpose_mul,TriangleForest.adjMatrix_transpose,transpose_smul,onesMatrix_transpose] at e
    rw [Matrix.mul_assoc,e,Matrix.mul_smul,Matrix.smul_apply,loads_ones,smul_eq_mul]
  rw [commutator_difference h,commutator_apply,Matrix.sub_mul,Matrix.sub_apply,Matrix.mul_assoc (L Y),
    adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,a,p.shift_diag,loads_ones,
    shift_load h,Pi.add_apply,Pi.smul_apply,Matrix.smul_mul,Matrix.smul_apply,Matrix.sub_mul,
    Matrix.sub_apply,f,g] at b
  simp only [smul_eq_mul] at b
  linarith

lemma wedge_center (h : G.IsSRGWith 99 14 1 2) (p : Opposed G Y) (a : WedgeTurn h (-1) (L Y)) :
    loads V Y = 0 := by
  have f : A *ᵥ loads V Y = (-1/2 : ℚ) • loads V Y := by
    ext i
    have b := a.diag p.shift_diag (fun _ _ => p.shift_edge h) i
    rw [wedge_load_identity h p] at b
    rw [Pi.smul_apply,smul_eq_mul]
    linarith
  have z : J *ᵥ loads V Y = 0 := by
    ext i
    have e := p.total h
    simp only [Matrix.trace,diag_apply,loads_ones] at e
    simp [mulVec_apply,dotProduct,onesMatrix,e]
  have b := congrArg (fun v => A *ᵥ v) f
  rw [mulVec_mulVec,adjMatrix_sq_rat h,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,
    smul_mulVec,z,smul_zero,add_zero,mulVec_smul,f] at b
  ext i
  have c := congrFun b i
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at c
  rw [Pi.zero_apply]
  linarith

theorem wedge_signal : WedgeSignal := by
  intro V _ _ G _ h Y p a
  have z := wedge_center h p a
  have r : Y * onesMatrix V = 0 := by
    ext i j
    rw [loads_ones,z]; rfl
  have t := congrArg transpose r
  rw [transpose_mul,onesMatrix_transpose,p.symm.eq,transpose_zero] at t
  have b := shift_commutator (G := G) Y
  rw [commutator_difference h,r,t,sub_zero,smul_zero,commutator_apply,sub_eq_zero] at b
  refine ⟨z,b,?_⟩
  intro i j e
  have s : (G.adjMatrix ℚ * shift G Y).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,(shift_symm (G := G) p.symm).eq,
      TriangleForest.adjMatrix_transpose,b]
  have q {x y u : V} (xy : G.Adj x y) (xu : G.Adj x u) (yu : G.Adj y u) :
      (G.adjMatrix ℚ * shift G Y) x u = -(G.adjMatrix ℚ * shift G Y) x y := by
    have d := a.edge p.shift_diag (fun _ _ => p.shift_edge h) xy
    rwa [mate_eq h xy xu yu,neg_one_mul] at d
  obtain ⟨w,i',j'⟩ := Diagonal.triangle h e
  linarith [q e i' j',q e.symm j' i',q i'.symm j'.symm e,s.apply i j,s.apply i w,s.apply j w]

end Conway99.Correspondence
