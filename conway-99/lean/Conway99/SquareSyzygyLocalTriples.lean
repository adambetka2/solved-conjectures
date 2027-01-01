module

public import Conway99.SquareSyzygyBlockQuotient

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

variable {h : G.IsSRGWith 99 14 1 2}
local notation "T" => squareSyzygyTriples G

def squareSyzygyPathRow (p : Site V) : Finset V := {p.1,p.2.1,p.2.2}

noncomputable def squareSyzygyWingRow (h : G.IsSRGWith 99 14 1 2)
    (p : Site V) : Finset V := {p.2.1,mate h p.1 p.2.1,p.2.2}

def squareSyzygyPaths (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (sites G).image squareSyzygyPathRow

noncomputable def squareSyzygyWings (h : G.IsSRGWith 99 14 1 2) :=
  (sites G).image (squareSyzygyWingRow h)

lemma squareSyzygy_mem_sites : (x,a,b) ∈ sites G ↔ Corner G x a b := by
  simp [sites]

lemma squareSyzygy_corner_side (h : G.IsSRGWith 99 14 1 2)
    (t : Corner G x a b) : b ∈ exterior G x a (mate h x a) :=
  mem_erase.mpr ⟨(t.left h).2.2.1.symm,mem_erase.mpr
    ⟨t.2.2.1.symm,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr t.2.1⟩⟩

lemma squareSyzygy_paths_subset (h : G.IsSRGWith 99 14 1 2) :
    squareSyzygyPaths G ⊆ T := by
  intro t m
  obtain ⟨⟨i,a,b⟩,q,rfl⟩ := mem_image.mp m
  have p := squareSyzygy_mem_sites.mp q
  exact (squareSyzygy_path_mem h p.1 (mate_adj h p.1).1 (mate_adj h p.1).2
    (squareSyzygy_corner_side h p)).2.2.2

lemma squareSyzygy_wings_subset (h : G.IsSRGWith 99 14 1 2) :
    squareSyzygyWings h ⊆ T := by
  intro t m
  obtain ⟨⟨i,a,b⟩,q,rfl⟩ := mem_image.mp m
  have p := squareSyzygy_mem_sites.mp q
  exact (squareSyzygy_attach h (mate_adj h p.1).2 p.1.symm (mate_adj h p.1).1.symm
    (squareSyzygy_corner_side h p)).2.2.2.2

omit [Fintype V] [DecidableRel G.Adj] in
lemma squareSyzygy_path_point (t : Corner G x a b)
    (m : i ∈ ({x,a,b} : Finset V)) : ∃ j ∈ ({x,a,b} : Finset V), G.Adj i j := by
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨a,by simp,t.1⟩
  · exact ⟨x,by simp,t.1.symm⟩
  exact ⟨x,by simp,t.2.1.symm⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma squareSyzygy_isolated (e : ¬ G.Adj a y) (f : ¬ G.Adj b y)
    (m : i ∈ ({a,b,y} : Finset V)) : ¬ G.Adj y i := by
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact fun z => e z.symm
  · exact fun z => f z.symm
  exact G.loopless.irrefl _

lemma squareSyzygy_local_disjoint (h : G.IsSRGWith 99 14 1 2) :
    Disjoint (squareSyzygyPaths G) (squareSyzygyWings h) := by
  apply disjoint_left.mpr
  intro t p q
  obtain ⟨⟨x,a,b⟩,u,rfl⟩ := mem_image.mp p
  obtain ⟨⟨i,j,k⟩,v,e⟩ := mem_image.mp q
  have d := squareSyzygy_mem_sites.mp v
  change ({j,mate h i j,k} : Finset V) = {x,a,b} at e
  obtain ⟨l,m,n⟩ := squareSyzygy_path_point (squareSyzygy_mem_sites.mp u)
    (i := k) (by rw [← e]; simp)
  rw [← e] at m
  exact squareSyzygy_isolated d.2.2.2 (d.left h).2.2.2 m n

end Conway99.Correspondence
