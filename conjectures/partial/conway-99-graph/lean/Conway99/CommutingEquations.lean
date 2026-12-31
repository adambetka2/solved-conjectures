module

public import Conway99.CommutingShortening
public import Conway99.BinarySaturation

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


variable {R : Type*} [CommRing R] {X Y : Matrix V V R}

abbrev RootRows (V : Type*) := V × V × V × V × Fin 14

def rootError (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (X Y : Matrix V V R) : RootRows V → R
  | (i,j,a,b,r) => ![
    X i j - X j i, X i i, if G.Adj i j then X i j else 0,
    if circuit G i a j b then X i j + X a b else 0,
    (∑ k ∈ G.neighborFinset i, X k j) + (∑ k ∈ G.neighborFinset j, X i k) + X i j,
    Y i j - Y j i, Y i i, if G.Adj i j then Y i j else 0,
    if circuit G i a j b then Y i j - Y a b else 0,
    (∑ k ∈ G.neighborFinset i, Y k j) - ∑ k ∈ G.neighborFinset j, Y i k,
    if j ∉ across G x then (X + Y) i j else 0,
    ∑ k, (X + Y) k j,
    if G.Adj x a ∧ G.Adj x b then
      ∑ u ∈ G.neighborFinset a, ∑ v ∈ G.neighborFinset b, (X + Y) u v else 0,
    if j ∈ across G x ∧ i ∈ tips G x j then X i j else 0] r

lemma rootError_iff : rootError G x X Y = 0 ↔ RootPair G x X Y := by
  simp only [funext_iff,Prod.forall,Fin.forall_fin_succ,rootError,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Pi.zero_apply,Fin.forall_fin_zero,and_true,ite_eq_right_iff,
    sub_eq_zero,add_eq_zero_iff_eq_neg]
  constructor
  · simp only [forall_and]
    rintro ⟨s,d,e,q,t,u,g,k,l,r,w,c,f,o⟩
    exact ⟨⟨fun i j => s i j x x,fun i => d i x x x,fun i j => e i j x x,
      fun i a j b => q i j a b,fun i j => add_eq_zero_iff_eq_neg.mpr (t i j x x)⟩,
      ⟨fun i j => u i j x x,fun i => g i x x x,fun i j => k i j x x,fun i a j b => l i j a b,
      fun i j => r i j x x⟩,fun j n i => w i j x x n,fun j => c x j x x,
      fun a b v z => f x x a b ⟨v,z⟩,fun j m i n => o i j x x ⟨m,n⟩⟩
  intro p i j a b
  exact ⟨p.signed.symm i j,p.signed.diag i,fun t => p.signed.edge t,fun t => p.signed.square t,
    add_eq_zero_iff_eq_neg.mp (p.signed.shift i j),p.other.symm i j,p.other.diag i,fun t => p.other.edge t,
    fun t => p.other.square t,p.other.commutes i j,fun n => p.supported j n i,p.centered j,
    fun t => p.incidence a b t.1 t.2,fun t => p.opposite j t.1 i t.2⟩

lemma rootError_map {T : Type*} [CommRing T] (f : R →+* T) (r : RootRows V) :
    f (rootError G x X Y r) = rootError G x (X.map f) (Y.map f) r := by
  rcases r with ⟨i,j,a,b,r⟩
  revert r
  simp [Fin.forall_fin_succ,rootError,apply_ite f]

def rootEquations (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (Matrix V V R × Matrix V V R) →ₗ[R] (RootRows V → R) where
  toFun z := rootError G x z.1 z.2
  map_add' z w := by
    funext ⟨i,j,a,b,r⟩
    revert r
    simp [Fin.forall_fin_succ,rootError,sum_add_distrib,ite_add_zero,
      ← sub_add_sub_comm]
    split_ands <;> abel
  map_smul' c z := by
    funext ⟨i,j,a,b,r⟩
    revert r
    simp [Fin.forall_fin_succ,rootError,Finset.mul_sum,mul_sub,mul_add,mul_ite]


lemma RootPair.rational (h : G.IsSRGWith 99 14 1 2) {X Y : Matrix V V ℚ}
    (p : RootPair G x X Y) : X + Y ∈ commutingPairs G x := by
  have s := Matrix.IsSymm.ext (fun i j => p.signed.symm j i)
  have t := Matrix.IsSymm.ext (fun i j => p.other.symm j i)
  have f : X ∈ squareSpace G := by
    refine ⟨⟨s,p.signed.diag,fun _ _ e => p.signed.edge e,fun _ _ _ _ q => p.signed.square q⟩,
      s,LinearMap.mem_ker.mpr ?_⟩
    ext i j
    rw [shift_apply,Matrix.add_apply,Matrix.add_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
      _root_.SimpleGraph.mul_adjMatrix_apply,Matrix.zero_apply,p.signed.shift]
  have g : Y ∈ squareDual G := by
    refine (dual_iff h).mpr ⟨t,p.other.diag,fun _ _ e => p.other.edge e,
      fun _ _ _ _ q => p.other.square q,?_⟩
    ext i j
    rw [_root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply,
      p.other.commutes]
  have c : Y * onesMatrix V = 0 := by
    have r : (X + Y) * onesMatrix V = 0 := by
      ext i j
      simpa [Matrix.mul_apply,onesMatrix] using
        (show ∑ k, (X + Y) i k = 0 from (sum_congr rfl fun k _ => (s.add t).apply k i).trans
          (p.centered i))
    rwa [Matrix.add_mul,shift_centered h f.2.2,zero_add] at r
  have u : Y ∈ centeredDual G := by
    refine ⟨g,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    rintro ⟨Z,r⟩
    change (Y * Z).trace = 0
    obtain ⟨v,rfl⟩ := Submodule.mem_span_singleton.mp r
    rw [Matrix.mul_smul,trace_smul,unit_trace h g,c,trace_zero,smul_zero]
  exact ⟨by rw [map_add,channel_square_fixed h f,channel_dual_fixed h u],p.supported⟩

end Conway99.Correspondence
