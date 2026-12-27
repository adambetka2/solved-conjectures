module

public import Conway99.SumSearch

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace SumSearch

def row0 : List ℕ := [2, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def secondRows : List (List ℕ) :=
  [[0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 1, 1, 1, 3, 2, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, 1, 2, 1, 1, 0, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0],
    [0, 1, 2, 1, 1, 0, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0],
    [0, 1, 2, 2, 0, 0, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0],
    [0, 1, 3, 1, 0, 0, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0],
    [0, 3, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0]]

end SumSearch

end Conway99
