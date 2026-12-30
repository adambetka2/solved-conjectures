module

public import Conway99.NeighborModeSpace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "Γ" => pairCutOperator G
local notation "H" => pairCutPair
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "L₊" => pairCutFiber G 33
local notation "O" => Diagonal.across G
local notation "N" => G.neighborFinset
local notation "U" => advances G

variable {B D S T : Finset V} {x y z a₁ a₂ b₁ b₂ : V}
variable {r s : ℚ}
local notation "M₀" => neighborModeRoot G
local notation "D₀" => neighborMode G

omit [Fintype V] in
lemma neighborMode_erase {a : V → ℚ} (m : x ∈ S) (p : ∑ i ∈ S, a i = 0)
    (q : ∀ i ∈ S.erase x, a i = 0) : ∀ i ∈ S, a i = 0 := by
  intro i n
  by_cases k : i = x
  · rw [← add_sum_erase _ _ m,sum_eq_zero q,add_zero] at p
    exact k.symm ▸ p
  exact q _ (mem_erase.mpr ⟨k,n⟩)

omit [DecidableEq V] in
lemma neighborMode_neighbors (h : G.IsSRGWith 99 14 1 2) (x : V) :
    (N x).card = 14 := by
  rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]

lemma neighborMode_root_cost (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ ↥(E₀) ≤ 96 + finrank ℚ (M₀ x) := by
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < (N x).card by rw [neighborMode_neighbors h]; decide)
  obtain ⟨b,n⟩ := card_pos.mp (show 0 < (O x).card by rw [Diagonal.count_across h]; decide)
  let W := (E₀).map (pairCutColumn x)
  let f : W →ₗ[ℚ] (↥((N x).erase a) → ℚ) × (↥((O x).erase b) → ℚ) :=
    ((pairCutPointEval ((N x).erase a)).prod (pairCutPointEval ((O x).erase b))).comp W.subtype
  have t : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    rintro ⟨_,X,p,rfl⟩ q
    have d := congrArg Prod.fst q
    have l := congrArg Prod.snd q
    have g := neighborMode_erase m (neighborMode_adjacent_total h p x)
      (fun i u => congrFun d ⟨i,u⟩)
    have k := neighborMode_erase n (neighborMode_far_total h p x)
      (fun i u => congrFun l ⟨i,u⟩)
    apply Subtype.ext
    funext j
    change X j x = 0
    by_cases w : j = x
    · exact w.symm ▸ (neighborMode_extended h p).2.1 _
    by_cases u : G.Adj x j
    · exact g _ ((G.mem_neighborFinset _ _).mpr u)
    exact k _ (Diagonal.mem_across.mpr ⟨Ne.symm w,u⟩)
  have d := LinearMap.finrank_le_finrank_of_injective t
  rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_coe,Fintype.card_coe,
    card_erase_of_mem m,card_erase_of_mem n,neighborMode_neighbors h,Diagonal.count_across h] at d
  have e := restrict_rank (E₀) (pairCutColumn x)
  change finrank ℚ W + finrank ℚ (M₀ x) = _ at e
  omega

lemma neighborMode_closed_root (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ E₀) (q : ∀ i ∈ N x, ∀ j ∈ N x, X i j = 0)
    (a : ∀ i ∈ N x, X x i = 0) : X ∈ M₀ x := by
  obtain ⟨s,d,_,b⟩ := neighborMode_extended h p
  refine ⟨p,LinearMap.mem_ker.mpr (funext fun j => ?_)⟩
  change X j x = 0
  rw [s.apply x j]
  by_cases n : x = j
  · rw [n,d]
  by_cases k : G.Adj x j
  · exact a j ((G.mem_neighborFinset _ _).mpr k)
  have c := Diagonal.two h (Diagonal.mem_across.mpr ⟨n,k⟩)
  obtain ⟨u,t,v,l,w⟩ := Finset.one_lt_card.mp (show 1 < (Diagonal.common G x j).card by omega)
  obtain ⟨e,f⟩ := Diagonal.mem_common.mp t
  obtain ⟨g,z⟩ := Diagonal.mem_common.mp l
  have y : circuit G x u j v := ⟨n,w,e,f.symm,z,g.symm⟩
  rw [b y,q u ((G.mem_neighborFinset _ _).mpr e) v ((G.mem_neighborFinset _ _).mpr g),neg_zero]

theorem neighborMode_root (h : G.IsSRGWith 99 14 1 2) (n : r ≠ 0) (k : 2*r+1 ≠ 0)
    (x : V) : D₀ x r ≤ M₀ x := by
  intro X p
  obtain ⟨q,b⟩ := neighborMode_iff.mp p
  have d (i : V) (m : i ∈ N x) (j : V) (u : j ∈ N x) : X i j = 0 := by
    have t := neighborMode_mixed q i j
    rw [b j ((G.mem_neighborFinset _ _).mp u),b i ((G.mem_neighborFinset _ _).mp m),
      (neighborMode_extended h q).1.apply i j] at t
    exact (mul_eq_zero.mp (show (2*r+1)*X i j = 0 by linarith)).resolve_left k
  refine neighborMode_closed_root h q d fun i m => ?_
  have t := (b i ((G.mem_neighborFinset _ _).mp m) x).symm
  rw [_root_.SimpleGraph.adjMatrix_mul_apply,sum_eq_zero fun j w => d _ w i m] at t
  exact (mul_eq_zero.mp t).resolve_left n

end Conway99.Correspondence
