module

public import Conway99.SquareSyzygyClawFlags

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}

variable {S : Finset V} {w c d l r : V}
local notation "δ₀" => squareSyzygyExtend G
local notation "I₀" => SquareSyzygyClaw G g t
local notation "F₀" => SquareSyzygyFlag G g t
local notation "S₀" => squareSyzygySource G
local notation "W₀" => squareSyzygyClaws G g t

lemma SquareSyzygyClaw.opposite (h : G.IsSRGWith 99 14 1 2)
    (s : (I₀) x S) (m : a ∈ S) :
    ∃ b d y, circuit G x b y d ∧ S.erase a = {b,d} := by
  obtain ⟨b,d,n,v⟩ := card_eq_two.mp (show (S.erase a).card = 2 by rw [card_erase_of_mem m,s.1])
  have l : b ∈ S := mem_of_mem_erase (by rw [v]; simp : b ∈ S.erase a)
  have w : d ∈ S := mem_of_mem_erase (by rw [v]; simp : d ∈ S.erase a)
  obtain ⟨y,e,f⟩ := exists_mem_ne (show 1 < (common G b d).card by
    rw [two h (mem_across.mpr ⟨n,s.2.2.1 b l d w⟩)]; decide) x
  exact ⟨b,d,y,⟨f.symm,n,s.2.1 b l,(mem_common.mp e).1,(mem_common.mp e).2.symm,
    (s.2.1 d w).symm⟩,v⟩

theorem SquareSyzygyClaw.move (h : G.IsSRGWith 99 14 1 2)
    (e : g ∈ LinearMap.ker (G₀)) (s : (I₀) x S) (m : a ∈ S) :
    ∃ y, (F₀) x a y ∧ S = (S₀) x a y := by
  obtain ⟨b,d,y,q,n⟩ := s.opposite h m
  have z : S.erase a = common G x y := by rw [n,q.parents h]
  have v : S = (S₀) x a y := by rw [squareSyzygySource,← z,insert_erase m]
  have w := s.2.1 a m
  refine ⟨y,⟨w,mem_across.mpr ⟨q.1,q.missing h⟩,mem_across.mpr ⟨?_,?_⟩,?_,?_⟩,v⟩
  · intro l
    exact q.missing h (l ▸ w)
  · intro l
    have r : a ∈ S.erase a := by rw [z]; exact mem_common.mpr ⟨w,l.symm⟩
    exact notMem_erase _ _ r
  · intro u l p
    have r : u ∈ S.erase a := by rw [z]; exact mem_common.mpr ⟨(mem_common.mp l).1,p⟩
    exact s.2.2.1 a m u (mem_of_mem_erase r) (mem_common.mp l).2
  rw [insert_comm,(squareSyzygy_flat_iff h).mp e a q,← n,insert_erase m]
  exact s.2.2.2

theorem SquareSyzygyClaw.center (h : G.IsSRGWith 99 14 1 2)
    (s : (I₀) x S) (p : (I₀) y S) : x = y := by
  by_contra e
  have d : S ⊆ common G x y := fun i m => mem_common.mpr ⟨s.2.1 i m,p.2.1 i m⟩
  have u := card_le_card d
  rw [s.1] at u
  by_cases a : G.Adj x y
  · rw [one h a] at u
    omega
  rw [two h (mem_across.mpr ⟨e,a⟩)] at u
  omega

noncomputable def squareSyzygyCenter (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (X : ↥(squareSyzygyClaws G g t)) := X.val.1

lemma squareSyzygy_claw_vertex (X : ↥(W₀)) : (I₀) X.val.1 X.val.2 :=
  squareSyzygy_mem_claws.mp X.property

end Conway99.Correspondence
