module

public import Conway99.WindowRank
public import Conway99.TernaryMoments
public import Conway99.NeighborPairs

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary.Wing

open Finset Matrix Transport Correspondence Rigidity Diagonal

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "𝔽" => ZMod 3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z i j k : V} {f : V → 𝔽}

local notation "A" => G.adjMatrix 𝔽
local notation "B" => G.adjMatrix ℤ
local notation "X" => exterior G x y z
local notation "Y" => exterior G y x z


lemma mem_side : i ∈ X ↔ i ≠ z ∧ i ≠ y ∧ G.Adj x i := by
  simp [exterior]

lemma away (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z) (m : i ∈ X) :
    ¬ G.Adj y i ∧ ¬ G.Adj z i := by
  obtain ⟨iz, iy, xi⟩ := mem_side.mp m
  exact ⟨fun u => iz (Diagonal.unique h e xi u a b),
    fun u => iy (Diagonal.unique h a xi u e b.symm)⟩

lemma mate (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z) (m : i ∈ X) :
    ∃! j, j ∈ X ∧ G.Adj i j := by
  have xi := (mem_side.mp m).2.2
  obtain ⟨j, xj, ij⟩ := Diagonal.triangle h xi
  have t := away h e a b m
  refine ⟨j, ⟨mem_side.mpr ⟨?_, ?_, xj⟩, ij⟩, ?_⟩
  · rintro rfl
    exact t.2 ij.symm
  · rintro rfl
    exact t.1 ij.symm
  · exact fun k q => Diagonal.unique h xi (mem_side.mp q.1).2.2 q.2 xj ij

lemma three_entries {R : Type*} [CommRing R] {w : V → R}
    (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z)
    (s : ∀ l, ¬ G.Adj x l → ¬ G.Adj y l → w l = 0)
    (m : i ∈ X) (n : j ∈ X) (ij : G.Adj i j) (p : k ∈ Y) (ik : G.Adj i k) :
    (G.adjMatrix R *ᵥ w) i = w x + w j + w k := by
  have xi := (mem_side.mp m).2.2
  have xj := (mem_side.mp n).2.2
  have nxk := (away h e.symm b a p).1
  have jk : j ≠ k := fun q => nxk (q ▸ xj)
  have xk := (mem_side.mp p).2.1.symm
  have c : ({x,j,k} : Finset V) ⊆ G.neighborFinset i := by
    simp [insert_subset_iff, xi.symm, ij, ik]
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply, ← sum_subset c,
    sum_insert (by simp [xj.ne, xk]), sum_pair jk, add_assoc]
  intro l il q
  have t := (G.mem_neighborFinset _ _).mp il
  simp only [mem_insert, mem_singleton, not_or] at q
  refine s l (fun xl => q.2.1 (Diagonal.unique h xi xl t xj ij)) (fun yl => q.2.2 ?_)
  have lz : l ≠ z := by
    rintro rfl
    exact (away h e a b m).2 t.symm
  exact (other_corner h e a b m).unique ⟨mem_side.mpr ⟨lz, q.1, yl⟩, t⟩ ⟨p, ik⟩

lemma exchange {R : Type*} [AddCommMonoid R]
    (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z)
    (s : ∀ l, ¬ G.Adj x l → ¬ G.Adj y l → f l = 0)
    (d : A *ᵥ f = 0) (g : 𝔽 → R) :
    ∑ i ∈ Y, g (f i) = ∑ i ∈ X, g (-(f x + f i)) := by
  choose t mt ut using fun i (m : i ∈ X) => mate h e a b m
  obtain ⟨σ, u⟩ := window_matching h e a b
  rw [← sum_coe_sort Y (fun i => g (f i)), ← Equiv.sum_comp σ]
  trans ∑ i ∈ X, g (-(f x + f (if m : i ∈ X then t i m else i)))
  · rw [← sum_coe_sort X (fun i => g (-(f x + f (if m : i ∈ X then t i m else i))))]
    refine sum_congr rfl fun i _ => ?_
    rw [dite_eq_left i.property]
    have w := three_entries h e a b s i.property (mt _ i.property).1 (mt _ i.property).2
      (σ i).property (u i)
    rw [d, Pi.zero_apply] at w
    exact congrArg g (eq_neg_of_add_eq_zero_right w.symm)
  refine sum_bij' t t (fun i m => (mt i m).1) (fun i m => (mt i m).1) ?_ ?_ ?_
  · exact fun i m => (ut (t i m) (mt i m).1 i ⟨m, (mt i m).2.symm⟩).symm
  · exact fun i m => (ut (t i m) (mt i m).1 i ⟨m, (mt i m).2.symm⟩).symm
  · intro i m
    rw [dite_eq_left m]

lemma center (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z)
    (d : A *ᵥ f = 0) : ∑ i ∈ X, f i = -f y - f z := by
  have t := congrFun d x
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply, Pi.zero_apply] at t
  have m : y ∈ G.neighborFinset x := by simpa using e
  have n : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm, by simpa using a⟩
  rw [← sum_erase_add _ _ m, ← sum_erase_add _ _ n] at t
  unfold exterior
  linear_combination t

lemma squares (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z)
    (s : ∀ i, ¬ G.Adj x i → ¬ G.Adj y i → f i = 0)
    (d : A *ᵥ f = 0) :
    ∑ i ∈ Y, f i ^ 2 = ∑ i ∈ X, f i ^ 2 + 2 * f x * (-f y - f z) := by
  rw [exchange h e a b s d (fun u => u ^ 2)]
  simp only [neg_sq, add_sq, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    twelve_side h e.symm b a, center e a b d, Nat.cast_ofNat, show (12 : 𝔽) = 0 by decide]
  ring

theorem balance (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z) (f : V → 𝔽)
    (s : ∀ i, ¬ G.Adj x i → ¬ G.Adj y i → f i = 0)
    (d : A *ᵥ f = 0) : f x = 0 ∧ f y = 0 ∧ f z = 0 ∧
      ∀ g : 𝔽 → ℤ, ∑ i ∈ Y, g (f i) = ∑ i ∈ X, g (-f i) := by
  have q : ∑ i ∈ exterior G z x y, f i = 0 :=
    sum_eq_zero fun _ m => s _ (away h a.symm b.symm e m).1 (away h a.symm b.symm e m).2
  rw [center a.symm b.symm e d] at q
  have n : f y = -f x := by linear_combination -q
  have u := squares h e a b s d
  have v := squares h e.symm b a (fun i a b => s i b a) d
  rw [n] at u v
  have p : 4 * f x ^ 2 = 0 := by linear_combination -u - v
  have t : f x = 0 := by
    exact (sq_eq_zero_iff).mp ((mul_eq_zero.mp p).resolve_left (by decide))
  have l : f y = 0 := by rw [n, t, neg_zero]
  have r := exchange h e a b s d (fun i => i)
  simp only [t, zero_add, sum_neg_distrib, center e a b d, center e.symm b a d, l] at r
  have o : 2 * f z = 0 := by linear_combination -r
  refine ⟨t, l, (mul_eq_zero.mp o).resolve_left (by decide), fun g => ?_⟩
  simpa only [t, zero_add] using exchange h e a b s d g

end Conway99.Ternary.Wing
