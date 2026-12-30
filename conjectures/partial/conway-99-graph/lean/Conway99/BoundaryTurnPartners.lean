module

public import Conway99.BoundaryTurnFlags

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix (ZMod 2)
local notation "D" => bracket G
local notation "S" => evenSpace G
local notation "T" => turning G
local notation "I₂" => (evenSpace G ⊓ LinearMap.ker (bracket G - LinearMap.id))
local notation "C₂" => (evenSpace G ⊓ LinearMap.ker (bracket G))
local notation "R" => (balancedPairs G ⊓ LinearMap.ker (bracket G))

variable {X Y : Matrix V V 𝔽} {f g : V → 𝔽}

variable {H : Finset V} {p q r : V}

local notation "O" => outerPoints G H
local notation "U" => triangleFringe G H
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "δ" => boundaryTurnLoss G
local notation "r₀" => boundaryTurnRank G

local notation "E₀" => boundaryTurnFlags G H
local notation "P₀" => boundaryTurnPaths G H
local notation "Z₀" => boundaryTurnSquares G H
local notation "Q₀" => boundaryTurnFace G

lemma boundaryTurn_fourth (h : G.IsSRGWith 99 14 1 2) (m : ((a,p),q) ∈ P₀) :
    ∃ b, circuit G a p q b := by
  obtain ⟨⟨_,u,e⟩,⟨v,f⟩,n⟩ := boundaryTurn_path.mp m
  have d : a ≠ q := fun c =>
    disjoint_left.mp (outer_disjoint : Disjoint O U) v (c ▸ u)
  obtain ⟨i,j,z⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨d,n⟩)
  have w : p ∈ Diagonal.common G a q := Diagonal.mem_common.mpr ⟨e.symm,f.symm⟩
  rw [z.parents h,mem_insert,mem_singleton] at w
  rcases w with rfl|rfl
  · exact ⟨_,z⟩
  exact ⟨_,z.rev⟩

lemma boundaryTurn_opposites (h : G.IsSRGWith 99 14 1 2) (w : circuit G a p q b)
    (m : ((a,p),q) ∈ P₀) (e : ((i,j),k) ∈ P₀)
    (s : Q₀ ((i,j),k) = Q₀ ((a,p),q)) :
    ((i,j),k) = ((a,p),q) ∨ (b ∈ O ∧ ((i,j),k) = ((a,b),q)) ∨
      (b ∈ U ∧ ((i,j),k) = ((b,q),p)) := by
  obtain ⟨⟨mp,ma,_⟩,⟨mq,_⟩,_⟩ := boundaryTurn_path.mp m
  obtain ⟨⟨mj,mi,a₁⟩,⟨mk,a₂⟩,a₃⟩ := boundaryTurn_path.mp e
  have sep {c d : V} (u : c ∈ U) (v : d ∈ O) : c ≠ d :=
    fun r => disjoint_left.mp (outer_disjoint : Disjoint O U) v (r ▸ u)
  have t : (i,k) ∈ (separated G).filter (fun r => corners G r = corners G (a,q)) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr ⟨sep mi mk,a₃⟩⟩,s⟩
  have jn : j ∈ Diagonal.common G i k := Diagonal.mem_common.mpr ⟨a₁.symm,a₂.symm⟩
  rw [corner_pairs h w] at t
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at t
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [w.parents h,mem_insert,mem_singleton] at jn
    rcases jn with rfl|rfl
    · exact Or.inl rfl
    exact .inr (.inl ⟨mj,rfl⟩)
  · exact (sep mi mq rfl).elim
  · exact (sep mi mp rfl).elim
  · rw [w.rot.rot.rot.parents h,mem_insert,mem_singleton] at jn
    rcases jn with rfl|rfl
    · exact (sep ma mj rfl).elim
    exact .inr (.inr ⟨mi,rfl⟩)

lemma boundaryTurn_other (h : G.IsSRGWith 99 14 1 2) (w : circuit G a p q b)
    (m : ((a,p),q) ∈ P₀) :
    ∃ t ∈ P₀, t ≠ ((a,p),q) ∧ Q₀ t = Q₀ ((a,p),q) := by
  obtain ⟨⟨mp,ma,ap⟩,⟨mq,pq⟩,n⟩ := boundaryTurn_path.mp m
  by_cases z : b ∈ O
  · refine ⟨((a,b),q),boundaryTurn_path.mpr ⟨⟨z,ma,w.2.2.2.2.2⟩,⟨mq,w.2.2.2.2.1.symm⟩,n⟩,
      ?_,rfl⟩
    exact fun r => w.2.1 (Prod.mk.inj (Prod.mk.inj r).1).2.symm
  have u : b ∈ U := by
    have d := label_split mq
    have k : b ∈ outerLabels G H q ∪ fringeLabels G H q := by
      rw [d]
      simpa using w.2.2.2.2.1
    exact (mem_inter.mp ((mem_union.mp k).resolve_left (fun s => z (mem_inter.mp s).1))).1
  refine ⟨((b,q),p),boundaryTurn_path.mpr ⟨⟨mq,u,w.2.2.2.2.1⟩,⟨mp,pq.symm⟩,
    w.rot.rot.rot.missing h⟩,fun r => pq.ne (Prod.mk.inj r).2,?_⟩
  change corners G (b,p) = corners G (a,q)
  rw [corners_circuit h w.rot.rot.rot,corners_circuit h w]
  ext i
  simp only [mem_insert,mem_singleton]
  tauto

end Conway99.Correspondence
