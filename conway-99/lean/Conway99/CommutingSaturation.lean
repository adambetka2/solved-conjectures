module

public import Conway99.CommutingEquations

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


abbrev RootData (V R : Type*) := Matrix V V R × Matrix V V R

def rootCast (n : ℕ) (z : RootData V ℤ) : RootData V (ZMod (2*n)) :=
  (z.1.map (Int.castRingHom _),z.2.map (Int.castRingHom _))

omit [Fintype V] [DecidableEq V] in
lemma rootCast_surjective (n : ℕ) :
    Function.Surjective (rootCast (V := V) n) := by
  rintro ⟨X,Y⟩
  choose i a using fun u v => ZMod.intCast_surjective (X u v)
  choose j b using fun u v => ZMod.intCast_surjective (Y u v)
  refine ⟨(Matrix.of i,Matrix.of j),Prod.ext ?_ ?_⟩
  · ext u v; exact a u v
  ext u v; exact b u v

lemma rootCast_iff (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (n : ℕ) (z : RootData V ℤ) :
    RootPair G x (rootCast n z).1 (rootCast n z).2 ↔
      ∃ v, rootEquations G x z = (2 * (n : ℤ)) • v := by
  have t (r : RootRows V) : rootError G x (rootCast n z).1 (rootCast n z).2 r = 0 ↔
      2 * (n : ℤ) ∣ rootEquations G x z r := by
    change rootError G x (z.1.map (Int.castRingHom (ZMod (2*n))))
      (z.2.map (Int.castRingHom (ZMod (2*n)))) r = 0 ↔ _
    rw [← rootError_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  rw [← rootError_iff,funext_iff]
  simp only [Pi.zero_apply,t]
  constructor
  · intro a
    choose v e using a
    exact ⟨v,funext e⟩
  rintro ⟨v,e⟩ r
  exact ⟨v r,congrFun e r⟩

omit [Fintype V] [DecidableEq V] in
lemma rootCast_binary {n : ℕ} (z : RootData V ℤ) (i j : V) :
    diagonalLiftReduce n (((rootCast n z).1 + (rootCast n z).2) i j) =
    ((z.1 + z.2) i j : 𝔽) := by
  simp [rootCast]

theorem commuting_saturation (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∃ b : ℕ, ∀ k ≥ b, ∀ Z ∈ rootResidues G x (2^k),
      ∃ X Y : Matrix V V ℤ, RootPair G x X Y ∧ ∀ i j, ((X + Y) i j : 𝔽) = Z i j := by
  obtain ⟨b,t⟩ := binary_correction (rootEquations (R := ℤ) G x)
  refine ⟨b,fun k e Z m => ?_⟩
  obtain ⟨X,Y,p,rfl⟩ := m
  obtain ⟨z,f⟩ := rootCast_surjective (2^k) (X,Y)
  have a : RootPair G x (rootCast (2^k) z).1 (rootCast (2^k) z).2 := by rw [f]; exact p
  obtain ⟨v,d⟩ := (rootCast_iff G x _ z).mp a
  push_cast at d
  obtain ⟨y,u⟩ := t k e z v d
  refine ⟨_,_,rootError_iff.mp (show rootError G x (z - (2 : ℤ) • y).1
    (z - (2 : ℤ) • y).2 = 0 from u),fun i j => ?_⟩
  have r := rootCast_binary (n := 2^k) z i j
  rw [f] at r
  rw [Matrix.map_apply,r]
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,show (2 : 𝔽) = 0 by decide,zero_mul,sub_zero]

theorem commuting_stable (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∃ b : ℕ, ∀ k ≥ b, finrank 𝔽 (rootResidues G x (2^k)) = finrank ℚ (commutingPairs G x) := by
  obtain ⟨b,t⟩ := commuting_saturation G x
  refine ⟨b,fun k e => le_antisymm ?_ (commuting_reduction h x _)⟩
  rw [← LinearEquiv.finrank_map_eq (residueFlat V) (commutingPairs G x),
    ← LinearEquiv.finrank_map_eq (binaryFlat V) (rootResidues G x (2^k))]
  refine binary_lift_bound _ _ ?_
  rintro _ ⟨Z,m,rfl⟩
  obtain ⟨X,Y,p,q⟩ := t k e Z m
  refine ⟨fun i => (X + Y) i.1 i.2,⟨_,(p.map (Int.castRingHom ℚ)).rational h,?_⟩,?_⟩
  · funext ⟨i,j⟩
    change (X i j : ℚ) + (Y i j : ℚ) = ((X + Y) i j : ℚ)
    simp
  funext ⟨i,j⟩
  exact q i j

theorem commuting_limit_iff (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ (commutingPairs G x) ≤ 90 ↔ ∃ k : ℕ, finrank 𝔽 (rootResidues G x (2^k)) ≤ 90 := by
  constructor
  · obtain ⟨b,t⟩ := commuting_stable h x
    exact fun d => ⟨b,by rw [t b le_rfl]; exact d⟩
  exact fun ⟨k,d⟩ => (commuting_reduction h x (2^k)).trans d

end Conway99.Correspondence
