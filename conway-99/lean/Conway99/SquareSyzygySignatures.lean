module

public import Conway99.SquareSyzygySparseLabels

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}
local notation "L₀" => SquareSyzygyLevel G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
variable {l w : V}

def squareSyzygySignature (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (j k : V) :
    Finset (Finset V) := {{j,k},common G j k}

def squareSyzygyFour (j u k v : V) : Finset (V × V) :=
  {(j,k),(k,j),(u,v),(v,u)}

omit [Fintype V] [DecidableRel G.Adj] in
lemma squareSyzygy_four_count (q : circuit G j u k v) :
    (squareSyzygyFour j u k v).card = 4 := by
  obtain ⟨m,n,a,b,c,d⟩ := q
  exact card_eq_four.mpr ⟨_,_,_,_,fun t => m (Prod.mk.inj t).1,
    fun t => a.ne (Prod.mk.inj t).1,fun t => d.ne.symm (Prod.mk.inj t).1,
    fun t => b.ne.symm (Prod.mk.inj t).1,fun t => c.ne (Prod.mk.inj t).1,
    fun t => n (Prod.mk.inj t).1,rfl⟩

lemma squareSyzygy_four_signature (h : G.IsSRGWith 99 14 1 2)
    (q : circuit G j u k v) (m : (x,y) ∈ squareSyzygyFour j u k v) :
    squareSyzygySignature G x y = squareSyzygySignature G j k := by
  simp only [squareSyzygyFour,mem_insert,mem_singleton,Prod.mk.injEq] at m
  rcases m with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> subst x y
  · rfl
  · rw [squareSyzygySignature,squareSyzygySignature,common_symm G k j,pair_comm k j]
  · rw [squareSyzygySignature,squareSyzygySignature,q.parents h,q.rot.parents h,
      pair_comm k j,pair_comm]
  rw [squareSyzygySignature,squareSyzygySignature,q.parents h,q.rev.rot.parents h,
    pair_comm k j,pair_comm v u,pair_comm]

lemma squareSyzygy_same_square (m : squareSyzygySignature G x y = squareSyzygySignature G j k)
    (a : j ≠ k) (b : x ≠ y) :
    (x = j ∧ y = k) ∨ (x = k ∧ y = j) ∨ circuit G j x k y := by
  have t : ({x,y} : Finset V) ∈ squareSyzygySignature G j k := by
    rw [← m]; simp [squareSyzygySignature]
  simp only [squareSyzygySignature,mem_insert,mem_singleton] at t
  rcases t with e|e
  · have l : x ∈ ({j,k} : Finset V) := by rw [← e]; simp
    have r : y ∈ ({j,k} : Finset V) := by rw [← e]; simp
    simp only [mem_insert,mem_singleton] at l r
    grind
  have l : x ∈ common G j k := by rw [← e]; simp
  have r : y ∈ common G j k := by rw [← e]; simp
  obtain ⟨jx,kx⟩ := mem_common.mp l
  obtain ⟨jy,ky⟩ := mem_common.mp r
  exact Or.inr (Or.inr ⟨a,b,jx,kx.symm,ky,jy.symm⟩)

theorem squareSyzygy_four_disjoint (h : G.IsSRGWith 99 14 1 2)
    (q : circuit G j u k v) (s : circuit G x a y b)
    (m : squareSyzygySignature G x y ≠ squareSyzygySignature G j k) :
    Disjoint (squareSyzygyFour j u k v) (squareSyzygyFour x a y b) := by
  rw [disjoint_left]
  rintro ⟨z,l⟩ p r
  exact m ((squareSyzygy_four_signature h s r).symm.trans (squareSyzygy_four_signature h q p))

end Conway99.Correspondence
