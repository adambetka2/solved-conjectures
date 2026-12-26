module

public import Conway99.ParitySupport

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

variable {c : V → ZMod 2}

def triangleMap (G : SimpleGraph V) [DecidableRel G.Adj] :
    (V → ZMod 2) →ₗ[ZMod 2] (↥(G.cliqueFinset 3) → ZMod 2) where
  toFun c L := ∑ x ∈ L.val, c x
  map_add' c b := by ext L; simp [sum_add_distrib]
  map_smul' t c := by ext L; simp [mul_sum]

abbrev binaryCode (G : SimpleGraph V) [DecidableRel G.Adj] := LinearMap.ker (triangleMap G)

noncomputable def nullity (G : SimpleGraph V) [DecidableRel G.Adj] :=
  Module.finrank (ZMod 2) (binaryCode G)

noncomputable def binaryRank (G : SimpleGraph V) [DecidableRel G.Adj] :=
  Module.finrank (ZMod 2) (LinearMap.range (triangleMap G))

lemma binary_dimensions (h : G.IsSRGWith 99 14 1 2) :
    binaryRank G + nullity G = 99 := by
  rw [binaryRank,nullity,binaryCode,LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_pi,h.card]

lemma in_code : c ∈ binaryCode G ↔ TriangleParity G c := by
  have E {x y z : V} (a : G.Adj x y) (b : G.Adj x z) (d : G.Adj y z) :
      ∑ v ∈ ({x,y,z} : Finset V), c v = 0 ↔ c y + c z = c x := by
    have e : ∀ s t : ZMod 2, s + t = 0 ↔ t = s := by decide
    simp only [sum_insert (show x ∉ ({y,z} : Finset V) by simp [a.ne,b.ne]),
      sum_pair d.ne,e]
  rw [binaryCode,LinearMap.mem_ker]
  constructor
  · intro l x y z a b d
    exact (E a b d).mp (congrFun l ⟨{x,y,z},SimpleGraph.mem_cliqueFinset_iff.mpr
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨a,b,d⟩)⟩)
  · intro l
    funext L
    change ∑ v ∈ L.val, c v = 0
    obtain ⟨x,y,z,a,b,d,e⟩ := SimpleGraph.is3Clique_iff.mp
      (SimpleGraph.mem_cliqueFinset_iff.mp L.property)
    rw [e]
    exact (E a b d).mpr (l a b d)

lemma binary_size (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype (binaryCode G)] :
    Fintype.card (binaryCode G) = 2 ^ nullity G := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  rfl

lemma binary_balance (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype (binaryCode G)] (x : V) :
    2 * (univ.filter fun c : binaryCode G => c.val x ≠ 0).card ≤ Fintype.card (binaryCode G) := by
  let T := univ.filter fun c : binaryCode G => c.val x ≠ 0
  by_cases a : T.Nonempty
  · obtain ⟨b,v⟩ := a
    have w : b.val x ≠ 0 := (mem_filter.mp v).2
    have inj : T.card ≤ (univ.filter fun c : binaryCode G => ¬ c.val x ≠ 0).card := by
      refine card_le_card_of_injOn (fun c => c + b) ?_ ?_
      · intro c m
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        have k : ∀ s t : ZMod 2, s ≠ 0 → t ≠ 0 → ¬ s + t ≠ 0 := by decide
        exact k _ _ (mem_filter.mp m).2 w
      · intro s _ t _ e
        exact add_right_cancel e
    have P := card_filter_add_card_filter_not (s := univ) (fun c : binaryCode G => c.val x ≠ 0)
    rw [card_univ] at P
    unfold T at inj
    omega
  · change 2 * T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp a,card_empty]
    omega

lemma weight_total (h : G.IsSRGWith 99 14 1 2) [Fintype (binaryCode G)] :
    36 * (Fintype.card (binaryCode G) - 1) ≤ ∑ c : binaryCode G, (lit c.val).card := by
  let f (c : binaryCode G) := (lit c.val).card
  have E := sum_le_sum (s := univ.erase (0 : binaryCode G)) (f := fun _ => 36) (g := f)
    (fun c m => ((in_code.mp c.property).weight h
      (fun e => (mem_erase.mp m).1 (Subtype.ext e))).1)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,smul_eq_mul,mul_comm] at E
  exact E.trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; omega))

lemma binary_limit (h : G.IsSRGWith 99 14 1 2) [Fintype (binaryCode G)] :
    2 * (∑ c : binaryCode G, (lit c.val).card) ≤
      (cornerSupport G).card * Fintype.card (binaryCode G) := by
  let z (x : V) (c : binaryCode G) := if c.val x ≠ 0 then 1 else (0:ℕ)
  have f (c : binaryCode G) : (lit c.val).card = ∑ x ∈ cornerSupport G, z x c := by
    have E : (cornerSupport G).filter (fun x => c.val x ≠ 0) = lit c.val := by
      ext x
      rw [mem_filter,mem_lit]
      exact ⟨And.right,fun m => ⟨(in_code.mp c.property).support h (mem_lit.mpr m),m⟩⟩
    simp only [z,sum_boole,Nat.cast_id,E]
  simp_rw [f]
  rw [sum_comm,mul_sum]
  have K (x : V) (_ : x ∈ cornerSupport G) :
      2 * (∑ c : binaryCode G, z x c) ≤ Fintype.card (binaryCode G) := by
    simpa only [z,sum_boole,Nat.cast_id] using binary_balance G x
  simpa only [sum_const,smul_eq_mul] using sum_le_sum K

theorem binary_support (h : G.IsSRGWith 99 14 1 2) :
    72 * (2 ^ nullity G - 1) ≤ (cornerSupport G).card * 2 ^ nullity G := by
  classical
  have A := weight_total h
  have B := binary_limit h
  rw [binary_size G] at A B
  omega

theorem rank_trade (h : G.IsSRGWith 99 14 1 2) :
    (156 * (prismPairs G).card + 1296) * 2 ^ nullity G ≤
      133056 * 2 ^ nullity G + 1296 := by
  have A := binary_support h
  have B := Nat.mul_le_mul_right (2 ^ nullity G) (corner_limit h)
  simp only [add_mul,mul_assoc] at B ⊢
  omega

theorem rank_thresholds (h : G.IsSRGWith 99 14 1 2) :
    (849 ≤ (prismPairs G).card → binaryRank G = 99) ∧
    (847 ≤ (prismPairs G).card → 98 ≤ binaryRank G) ∧
    (846 ≤ (prismPairs G).card → 97 ≤ binaryRank G) ∧
    (845 ≤ (prismPairs G).card → 95 ≤ binaryRank G) := by
  have a := binary_dimensions h
  have z := corner_limit h
  have w := binary_support h
  have e (k : ℕ) (u : k ≤ nullity G) : 2^k ≤ 2 ^ nullity G :=
    Nat.pow_le_pow_right (by decide) u
  have r (k m : ℕ) (u : k ≤ nullity G) (b : (cornerSupport G).card ≤ m) :
      (72-m)*2^k ≤ 72 := by
    have s := Nat.mul_le_mul_right (2 ^ nullity G) b
    have y := Nat.mul_le_mul_left (72-m) (e _ u)
    rw [Nat.sub_mul (k := 2 ^ nullity G)] at y
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    by_contra q
    have := r 1 34 (by omega) (by omega)
    omega
  · intro j
    by_contra q
    have := r 2 51 (by omega) (by omega)
    omega
  · intro j
    by_contra q
    have := r 3 60 (by omega) (by omega)
    omega
  · intro j
    by_contra q
    have := r 5 68 (by omega) (by omega)
    omega

theorem uncovered_rank (h : G.IsSRGWith 99 14 1 2) :
    54 * (2 ^ nullity G - 1) ≤ (uncovered G).card * 2 ^ nullity G := by
  have a := binary_support h
  have b := Nat.mul_le_mul_right (2 ^ nullity G) (corner_count h)
  simp only [mul_assoc] at b
  omega

theorem full_rank (h : G.IsSRGWith 99 14 1 2) (u : (uncovered G).card < 27) :
    binaryRank G = 99 := by
  have a := binary_dimensions h
  have s := uncovered_rank h
  by_contra v
  have b := Nat.pow_le_pow_right (n := 2) (i := 1) (j := nullity G) (by decide) (by omega)
  have t := Nat.mul_le_mul_right (2 ^ nullity G) (show (uncovered G).card ≤ 26 by omega)
  omega

end Conway99.Cells
