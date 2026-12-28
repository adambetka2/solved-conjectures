module

public import Conway99.PlaneTransfer

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def linked (L M : Face G) : Prop :=
  Disjoint L.val M.val ∧ ∃ x ∈ L.val, ∃ u ∈ L.val, ∃ y ∈ M.val, ∃ v ∈ M.val,
    circuit G x u y v

def Corners.area (c : Corners G) (M : Face G) (Z : Matrix V (Fin 2) ℤ) : ℤ :=
  ((c.directions M)ᵀ * Z).det

def Corners.block (c : Corners G) (s : Finset (Face G)) (M L : Face G) :=
  (c.axis M)ᵀ * c.response s L

def Corners.coupling (c : Corners G) (s : Finset (Face G)) (L M : Face G) :=
  (c.block s M L).det

def Corners.rootRatio (c : Corners G) (s : Finset (Face G)) (L : Face G) : ℚ :=
  (c.turn s L - c.volume s : ℤ) / (c.turn s L : ℚ)

def Corners.Detects (c : Corners G) : Prop :=
  ∀ (s : Finset (Face G)) (L M : Face G), L ≠ M →
    (Odd (c.area M (c.response s L)) ↔ linked L M) ∧
    (Odd (c.area M (c.transfer s L)) ↔ linked L M) ∧
    (Odd (c.coupling s L M) ↔ linked L M)

def Corners.Moves (c : Corners G) : Prop :=
  ∀ (s : Finset (Face G)) (L M : Face G), L ∉ s → M ∉ s → linked L M →
    c.rootRatio s L ≠ c.rootRatio (insert M s) L

lemma binary_rows (T : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    T.det = 1 ↔ T.row 0 ≠ 0 ∧ T.row 1 ≠ 0 ∧ T.row 0 ≠ T.row 1 := by
  have b : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [show T.det = 1 ↔ T.det ≠ 0 from ⟨fun h => h ▸ one_ne_zero,
    fun h => (b _).resolve_left h⟩,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit,linearIndependent_fin2]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨by simpa using (v 0).symm,u,by simpa using (v 1).symm⟩
  rintro ⟨a,d,e⟩
  refine ⟨d,fun r => ?_⟩
  rcases b r with rfl | rfl
  · simpa using a.symm
  simpa using e.symm

def binaryRow (Z : Matrix V (Fin 2) ℤ) (i : V) := (Z.map binaryCast).row i

lemma Corners.area_rows (c : Corners G) (M : Face G) (Z : Matrix V (Fin 2) ℤ) :
    Odd (c.area M Z) ↔ Set.InjOn (binaryRow Z) M.val := by
  have p (i j : V) (r : Fin 2) :
      binaryCast (∑ k, pulse i j k * Z k r) = binaryRow Z i r - binaryRow Z j r := by
    rw [pulse_sum i j (fun k => Z k r),map_sub]
    rfl
  have u : (binaryCast.mapMatrix ((c.directions M)ᵀ * Z)).row 0 =
      binaryRow Z (c.x M) - binaryRow Z (c.z M) := by
    funext j
    exact p _ _ j
  have v : (binaryCast.mapMatrix ((c.directions M)ᵀ * Z)).row 1 =
      binaryRow Z (c.y M) - binaryRow Z (c.z M) := by
    funext j
    exact p _ _ j
  rw [area,← ZMod.intCast_eq_one_iff_odd]
  change binaryCast (((c.directions M)ᵀ * Z).det) = 1 ↔ _
  rw [binaryCast.map_det,binary_rows,u,v,ne_eq,sub_eq_zero,ne_eq,sub_eq_zero,
    ne_eq,sub_left_inj]
  obtain ⟨a,b,d⟩ := c.sides M
  rw [c.points M]
  simp [Set.InjOn,a.ne,b.ne,d.ne,Ne.symm a.ne,Ne.symm b.ne,Ne.symm d.ne]
  tauto

end Conway99.Transport

