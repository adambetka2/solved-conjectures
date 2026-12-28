module

public import Gromov.CurvedNonlinear.CasesResult
public import Gromov.CurvedNonlinear.Tools.FrameSymbol

@[expose] public section

set_option autoImplicit false

namespace Gromov.Curved

open Gromov.Targets Gromov.Curved.Conormal Ambient
open Gromov.CurvedNonlinear.Characteristic.Simple

theorem finite_tests {n q : ℕ} (hn : 0 < n) (hq : slots n < q) :
    Ambient.FiniteTests n q := by
  apply Ambient.finite_of
  intro P hp hi
  by_contra ht
  exact no_bad_prime hn hq hp ht hi

theorem case42 {n q : ℕ} (hn : 0 < n) (hq : slots n < q) : Case42 n q :=
  Conormal.of_tests (Nat.zero_lt_of_lt hq) (finite_tests hn hq)

theorem conjecture42 : Conjecture42 :=
  fun _ _ hn hq => case42 hn hq

end Gromov.Curved

namespace Gromov.CurvedNonlinear

open Gromov.Targets

theorem nonlinear42 {n q : ℕ} (hn : 0 < n) (hq : slots n < q) : NonlinearCase42 n q :=
  case42_nonlinear (Curved.case42 hn hq)

end Gromov.CurvedNonlinear
