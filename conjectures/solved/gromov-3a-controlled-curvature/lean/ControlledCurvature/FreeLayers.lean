module

public import ControlledCurvature.Statement

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

open Gromov.Curved

variable {m q : ℕ}

def FreeLayersAt (g : R m → Mat m) (h : R q → Mat q) (F : R m → R q) :
    ℕ → R m → Prop
  | 0, x => FreeAt h F x
  | k+1, x =>
    ∃ (p : R (m-1) → R m) (V : Set (R (m-1))), ExponentialSlice g x p V ∧
      ∀ᶠ y in 𝓝 x, y ∉ p '' V → FreeLayersAt g h F k y

lemma SubfreeAt.freeLayers {g : R m → Mat m} {h : R q → Mat q} {F : R m → R q}
    {k : ℕ} {x : R m} (hs : SubfreeAt g h F k x) : FreeLayersAt g h F k x := by
  induction k generalizing x with
  | zero => exact hs
  | succ k ih =>
    obtain ⟨p,V,U,hp,ho,hx,_,hk,_⟩ := hs
    refine ⟨p,V,hp,?_⟩
    filter_upwards [ho.mem_nhds hx] with y hy
    exact fun hn => ih (hk y ⟨hy,hn⟩)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (R m) X] [ChartedSpace (R q) Y]

def FreeLayers (g : Tensors m X) (h : Tensors q Y) (F : X → Y) : Prop :=
  ∀ x : X, ∃ (c : Chart m X) (d : Chart q Y), x ∈ c.val.source ∧ F x ∈ d.val.source ∧
    ∃ k : ℕ, FreeLayersAt (g c) (h d) (inCharts F c d) k (c.val x)

theorem Subfree.freeLayers {g : Tensors m X} {h : Tensors q Y} {F : X → Y}
    (hs : Subfree g h F) : FreeLayers g h F := by
  intro x
  obtain ⟨c,d,hc,hd,h⟩ := hs x
  exact ⟨c,d,hc,hd,m,h.freeLayers⟩

end Gromov.Controlled
end
