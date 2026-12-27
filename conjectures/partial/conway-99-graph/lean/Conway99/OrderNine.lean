module

public import Conway99.NineGram
public import Conway99.NineSearch.Cyclic

@[expose] public section
set_option autoImplicit false

namespace Conway99

section OrderNine

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem orderOf_ne_nine (hG : IsConway99 G) (σ : SimpleGraph.Aut G) : orderOf σ ≠ 9 := by
  intro hσ
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := nine_orbit_matrix hG σ hσ
  exact NineGram.nine_false NineGram.Cyclic.search ⟨h1, h2, h3, h4, h5⟩

end OrderNine

end Conway99
