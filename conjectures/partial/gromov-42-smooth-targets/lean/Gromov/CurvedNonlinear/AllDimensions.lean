module

public import Gromov.CurvedNonlinear.InfinitesimalInversion

@[expose] public section

set_option autoImplicit false

open Gromov.Targets Set

namespace Gromov.Curved

theorem zero_source (q : ℕ) : Case42 0 q := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ h _
  refine ⟨{f | Smooth 0 q f}, ⟨fun _ hf => hf, ?_, ?_⟩, ?_⟩
  · intro f _
    let x := Classical.arbitrary M
    let c : Chart 0 M := ⟨chartAt (R 0) x, chart_mem_atlas _ _⟩
    let d : Chart q N := ⟨chartAt (R q) (f x), chart_mem_atlas _ _⟩
    refine ⟨⟨0, fun _ => c, fun _ => d, fun _ => ∅, fun _ => isCompact_empty,
      ?_, fun _ => empty_subset _, fun _ _ h => h.elim,
      fun _ => 1, fun _ => one_pos⟩, fun _ hg _ => hg⟩
    exact fun _ => ⟨univ, Filter.univ_mem, finite_empty.subset (by simp)⟩
  · intro f hf w
    refine ⟨f, hf, fun i y hy => ⟨w.target i hy, ?_⟩⟩
    simpa only [sub_self, norm_zero] using w.pos i
  · refine ⟨0, 0, fun _ _ => univ, fun _ _ _ => 0,
      fun _ _ => ⟨isOpen_univ, contDiffOn_const⟩, fun _ _ _ _ _ _ => mem_univ _, ?_⟩
    intro f _ g _
    refine ⟨fun _ _ => 0, ⟨fun _ _ => contDiffOn_const, ?_⟩, ?_⟩
    · intro d e y _ _
      exact (map_zero _).symm
    · intro c d x _
      exact ⟨funext fun i => Fin.elim0 i, rfl⟩

theorem infinitesimal_inversion {n q : ℕ} (hq : slots n < q) : Case42 n q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact zero_source q
  exact case42 hn hq

end Gromov.Curved

namespace Gromov.CurvedNonlinear

theorem nonlinear_inversion {n q : ℕ} (hq : slots n < q) : NonlinearCase42 n q :=
  case42_nonlinear (Curved.infinitesimal_inversion hq)

end Gromov.CurvedNonlinear
