module

public import Conway99.SquareSyzygyWingFibers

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

lemma squareSyzygy_path_shape (t : ({i,j,k} : Finset V) ∈ squareSyzygyPaths G)
    (n : ¬ G.Adj j k) : i ∈ common G j k := by
  obtain ⟨⟨x,a,b⟩,s,e⟩ := mem_image.mp t
  change ({x,a,b} : Finset V) = {i,j,k} at e
  have p := squareSyzygy_mem_sites.mp s
  have w (u : V) (m : u ∈ ({i,j,k} : Finset V)) :
      ∃ v ∈ ({i,j,k} : Finset V), G.Adj u v := by
    rw [← e] at m ⊢
    exact squareSyzygy_path_point p m
  obtain ⟨c,l,d⟩ := w j (by simp)
  obtain ⟨f,g,r⟩ := w k (by simp)
  simp only [mem_insert,mem_singleton] at l g
  have a₀ : c = i := l.resolve_right fun m =>
    m.elim (fun q => d.ne q.symm) (fun q => n (q ▸ d))
  have b₀ : f = i := g.resolve_right fun m =>
    m.elim (fun q => n (q ▸ r.symm)) (fun q => r.ne q.symm)
  exact mem_common.mpr ⟨a₀ ▸ d,b₀ ▸ r⟩

lemma squareSyzygy_wing_shape (h : G.IsSRGWith 99 14 1 2)
    (t : ({i,j,k} : Finset V) ∈ squareSyzygyWings h) :
    ∃ x ∈ common G j k, G.Adj i x := by
  obtain ⟨⟨x,a,b⟩,s,e⟩ := mem_image.mp t
  have p := squareSyzygy_mem_sites.mp s
  change ({a,mate h x a,b} : Finset V) = {i,j,k} at e
  have d (z : V) (m : z ∈ ({i,j,k} : Finset V)) : G.Adj z x := by
    rw [← e] at m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact p.1.symm
    · exact (mate_adj h p.1).1.symm
    exact p.2.1.symm
  exact ⟨x,mem_common.mpr ⟨d j (by simp),d k (by simp)⟩,d i (by simp)⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma squareSyzygy_independent (e : ¬ G.Adj i j)
    (a : ¬ G.Adj i k) (b : ¬ G.Adj j k)
    (m : u ∈ ({i,j,k} : Finset V)) (n : v ∈ ({i,j,k} : Finset V)) :
    ¬ G.Adj u v := by
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl <;>
    first | exact G.loopless.irrefl _ | assumption | exact fun w => e w.symm |
      exact fun w => a w.symm | exact fun w => b w.symm

theorem squareSyzygy_free_before (h : G.IsSRGWith 99 14 1 2)
    (e : j ∈ across G i) (a : k ∈ across G i) (b : k ∈ across G j) :
    ({i,j,k} : Finset V) ∉ squareSyzygyPaths G ∪ squareSyzygyWings h := by
  intro t
  rcases mem_union.mp t with p|p
  · exact (mem_across.mp e).2 (mem_common.mp
      (squareSyzygy_path_shape p (mem_across.mp b).2)).1.symm
  obtain ⟨⟨x,y,z⟩,s,m⟩ := mem_image.mp p
  have l := squareSyzygy_mem_sites.mp s
  change ({y,mate h x y,z} : Finset V) = {i,j,k} at m
  exact squareSyzygy_independent (mem_across.mp e).2 (mem_across.mp a).2 (mem_across.mp b).2
    (by rw [← m]; simp) (by rw [← m]; simp) (mate_adj h l.1).2

theorem squareSyzygy_free_after (h : G.IsSRGWith 99 14 1 2)
    (e : j ∈ across G i) (a : k ∈ across G i) (q : circuit G j u k v) :
    ({i,u,v} : Finset V) ∉ squareSyzygyPaths G ∪ squareSyzygyWings h := by
  intro t
  rcases mem_union.mp t with p|p
  · have s := squareSyzygy_path_shape p (q.rot.missing h)
    rw [q.rot.parents h] at s
    simp only [mem_insert,mem_singleton] at s
    exact s.elim (mem_across.mp a).1 (mem_across.mp e).1
  obtain ⟨w,m,n⟩ := squareSyzygy_wing_shape h p
  rw [q.rot.parents h] at m
  simp only [mem_insert,mem_singleton] at m
  exact m.elim (fun d => (mem_across.mp a).2 (d ▸ n)) (fun d => (mem_across.mp e).2 (d ▸ n))

end Conway99.Correspondence
